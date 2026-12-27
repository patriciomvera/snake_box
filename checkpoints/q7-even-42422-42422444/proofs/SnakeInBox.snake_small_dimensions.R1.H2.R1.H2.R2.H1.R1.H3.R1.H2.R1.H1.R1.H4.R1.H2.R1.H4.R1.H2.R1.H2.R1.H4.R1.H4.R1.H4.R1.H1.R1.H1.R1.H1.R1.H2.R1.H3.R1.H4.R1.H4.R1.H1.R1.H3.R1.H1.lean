import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s32978 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3375485) (lf 286731) (lf 286731)) (node (lf 10994736874783047434250) (lf 1053936877919043628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410416455883) (lf 16443179088) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485287) (lf 7305793448880598712356) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 774698310208405636) (lf 900819990092513334) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783085) (lf 1144019866924908608) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 738665111048454152) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 8191264204709729747014) (lf 2105589) (lf 2105589))) (node (node (lf 12282224791) (lf 1117015861950873696) (lf 12282224791) (lf 12282224791)) (node (lf 104466222563482) (lf 1008926170010091610) (lf 104466222563482) (lf 104466222563482)) (node (lf 794717) (lf 6272631652368769122316) (lf 794717) (lf 794717)) (lf 3227927)) (node (node (lf 123708011454609) (lf 13690830888) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 1103472078994309146) (lf 13356277955) (lf 13356277955)) (node (lf 1603340847750348836) (lf 6494019610548032061466) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3195211))) (node (node (node (lf 1597587) (lf 105562176487435) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 8043699250522946633782) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 134703462613062) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 855785095410728998) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 1008911876090232839) (lf 1302673) (lf 1302673)) (node (lf 417829) (lf 9150566955237920948296) (lf 417829) (lf 417829)) (node (lf 1108007568621060294) (lf 7453277314084833198088) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140203773386943)) (node (node (lf 7969822190145161576584) (lf 100065759494198) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575607) (lf 1117021358502264932) (lf 12953575607) (lf 12953575607)) (node (lf 15101321423) (lf 792710505600253964) (lf 15101321423) (lf 15101321423)) (lf 3211559)) (node (node (lf 15235063971) (lf 1144034160575987752) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 1103503965234642976) (lf 112713432342723) (lf 112713432342723)) (node (lf 15503777959) (lf 891797393983979546) (lf 15503777959) (lf 15503777959)) (lf 3391835))) (node (node (node (lf 1237127) (lf 94560953106443) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 9150566945342316298294) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 6493884492663606050824) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 972868784883367974) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 9150566957436944203852) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 7453376393276635529224) (lf 14564270233) (lf 14564270233)) (lf 3162371)) (node (node (lf 2214846491) (lf 119856968794202) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588483047582) (lf 1103490769484300296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332689952801) (lf 828752501456273430) (lf 53332689952801) (lf 53332689952801)) (lf 3211569)) (node (node (lf 94569074278532) (lf 8043645201829859950636) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893181639) (lf 1103478676869480486) (lf 13893181639) (lf 13893181639)) (node (lf 131407411962059) (lf 999900283084193824) (lf 131407411962059) (lf 131407411962059)) (lf 3506533))) (node (node (node (lf 1138699) (lf 136348502523944) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9150503900445091135552) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998051014) (lf 6272586614173472079880) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 107764488208452) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897432) (lf 139652607492186) (lf 105565532897432) (lf 105565532897432)) (node (lf 121510733439179) (lf 6051225687487578062860) (lf 121510733439179) (lf 121510733439179)) (lf 3260681)) (node (node (lf 14966579355) (lf 918834384642424872) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 1103500665357533196) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430691488) (lf 7453205266386399789082) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3408193)) (node (node (lf 819750800901554310) (lf 119858310889516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 134701583564842) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324271) (lf 7305676355290286866468) (lf 69826438324271) (lf 69826438324271)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 9150620983040286703660) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314784459) (lf 1103489673596534846) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485231) (lf 891802891542118436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 12214255627) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460909) (lf 9372062987713613070400) (lf 12953460909) (lf 12953460909)) (node (lf 14967054535) (lf 828753600028393480) (lf 14967054535) (lf 14967054535)) (lf 2007229)) (node (node (lf 119307817394327) (lf 136348502524004) (lf 119307817394327) (lf 119307817394327)) (node (lf 1581245) (lf 1053962166686482522) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 7453223273088327909388) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 1008911880453079184) (lf 1117004865827602472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 1103500666297057306) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 7969759136447480545306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 94568200896523) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 9150503894947532996662) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 134703731048522) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 101166210482214) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 105559827677195) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 1117002666804543560) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568620961942) (lf 891813890416492552) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1153061708313116862)) (node (node (lf 10671579283) (lf 1035933477612863552) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372719) (lf 134701181263908) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862815) (lf 909828289194442764) (lf 140202833862815) (lf 140202833862815)) (lf 3408169)) (node (node (lf 12013887651) (lf 126450683117608) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 1103478676735262756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892553) (lf 7305649331493499338784) (lf 1892553) (lf 1892553)) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 105557411561483) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 1144014369366769718) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7969624018563054534664) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 891813893100847152) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 981896874993221639) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 9150593979034708475980) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 909801896888844296) (lf 136904298930329) (lf 136904298930329)) (lf 3252619)) (node (node (lf 2080595991) (lf 819749693805658152) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1103503963624030216) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944727638820388896) (lf 7305658333195195957270) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391797)) (node (node (lf 1368103) (lf 8043681230626878980140) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1103489671985922086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139946) (lf 7969876233336327274528) (lf 130857656139946) (lf 130857656139946)) (lf 3424615))) (node (node (node (lf 614411) (lf 864785695515344940) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 693629114774667272) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 999907981276201030) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 136354475212896) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 100062269456424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7121298999747529801888) (lf 1103472078725873686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181492323) (lf 6493992588950267789338) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 128654404042796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 1103486374122078256) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538449985582) (lf 7453277329477995986980) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 15771984035) (lf 105565330604086) (lf 15771984035) (lf 15771984035)) (node (lf 8634004080183119200394) (lf 1103512763341062206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958065) (lf 972867685371740196) (lf 1958065) (lf 1958065))) (node (node (lf 253963) (lf 1144014369366392843) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 14564253847) (lf 7969741112153366380552) (lf 14564253847) (lf 14564253847)) (lf 69826438225983)) (node (node (lf 101715631349897) (lf 94568200896552) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211759) (lf 9371981937213971415130) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 8781388846397831544844) (lf 69825498701915) (lf 69825498701915)) (lf 3473693)) (node (node (lf 2617548835) (lf 15435874344) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1103478676466827296) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 792718202181648410) (lf 16040911075) (lf 16040911075)) (lf 3293521))) (node (node (node (lf 13221798021) (lf 105563317338123) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 126456051843126) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 134705073340496) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 7305766428382346068006) (lf 2007251) (lf 2007251))) (node (node (lf 1695879) (lf 1144019867529101376) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 123158993305676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 189122443157576) (lf 855758701360300040) (lf 189122443157576) (lf 189122443157576)) (lf 17249067233)) (node (node (lf 270363) (lf 1117004867975446604) (lf 270363) (lf 270363)) (node (lf 140200686117023) (lf 1103469878763061256) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 891789697402585100) (lf 140202699612367) (lf 140202699612367)) (lf 3195179)) (node (node (lf 6778298403) (lf 7084369473998944649260) (lf 6778298403) (lf 6778298403)) (node (lf 1630279) (lf 1103489671851704356) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 828753601639006240) (lf 61030211084363) (lf 61030211084363)) (lf 3408225))) (node (node (node (lf 1188989886728839174) (lf 327691) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4228243499) (lf 8043681241621995257920) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 14630469643) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1144026463994675276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1071931485487497224) (lf 52232909840411) (lf 52232909840411)) (lf 3326211)) (node (node (lf 6375596055) (lf 11543085096) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 1103469879031496716) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 882787995705966614) (lf 141302345490593) (lf 141302345490593)) (lf 3359031)) (node (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1103500667102363686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 972865486348484640) (lf 7315742797) (lf 7315742797)) (lf 3391851))) (node (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 26941189365801) (lf 981890278594658368) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502259728) (lf 7231844327605877866504) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445854497302812229816) (lf 891817185193279550) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252030385236402182) (lf 17046757502) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12685041835) (lf 16643981412) (lf 12685041835) (lf 12685041835)) (node (lf 999920078253801626) (lf 8781343810401557757964) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 6510092321) (lf 12885426216) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933327044768) (lf 134702523662358) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772442819) (lf 7969732114849716273178) (lf 15772442819) (lf 15772442819)) (lf 3227973)) (node (node (lf 26940786647049) (lf 981879283478380588) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270217) (lf 134701986218032) (lf 14564270217) (lf 14564270217)) (node (lf 17114718443) (lf 882806693040783396) (lf 17114718443) (lf 17114718443)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1103500669115629636) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 828759099599880230) (lf 1007735) (lf 1007735))) (node (node (lf 647199) (lf 12885426183) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 136352864600136) (lf 12282388643) (lf 12282388643)) (node (lf 16577716423) (lf 8781415865796572561416) (lf 16577716423) (lf 16577716423)) (lf 14093884496544365527102)) (node (node (lf 828750302635278472) (lf 11543969836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823216672799) (lf 1035951066443448416) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321435) (lf 6494019602851450667020) (lf 15101321435) (lf 15101321435)) (lf 3244321)) (node (node (lf 3422871587) (lf 1008926169741606952) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 1103490771094913056) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 891813891624452122) (lf 16040911047) (lf 16040911047)) (lf 3227993))) (node (node (node (lf 188423) (lf 1245319) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 8265123229802647207990) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960038027404) (lf 1103512765488545886) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023603) (lf 7453376409769309945894) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 13422911560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 882780299124572168) (lf 15101272265) (lf 15101272265)) (lf 17249018049)) (node (node (lf 761889) (lf 15436284006) (lf 761889) (lf 761889)) (node (lf 17114325167) (lf 1103478674856214536) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 7305604289999667413014) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 6778363941) (lf 819749696892747820) (lf 6778363941) (lf 6778363941)) (node (lf 12027736542807803314182) (lf 1103500666968145956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288176133265261609002) (lf 7305703374689027883040) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 6711214091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 112163071557696) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 8781325793804024987656) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 972874282441506864) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456905) (lf 1106020) (lf 11879456905) (lf 11879456905)) (node (lf 106115288719513) (lf 14630551642) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357895706) (lf 7305586270103599759372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3383707)) (node (node (lf 12819112095) (lf 1035922479140667432) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 1103489670241091596) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 6051252716781923729434) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277119)) (node (node (lf 88859811120685952352403462) (lf 8486421102795223040044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 134702523826218) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315497005) (lf 7453232293481722200100) (lf 7315497005) (lf 7315497005)) (lf 3162479))) (node (node (node (lf 95117487743109) (lf 1035922481355735084) (lf 95117487743109) (lf 95117487743109)) (node (lf 91880723694654925561987088) (lf 8634085138372831739968) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794259) (lf 828752500516749320) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 8191246189211708604484) (lf 1007725) (lf 1007725))) (node (node (lf 100615985504407) (lf 1053962168901124186) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819259547) (lf 139653412798566) (lf 12819259547) (lf 12819259547)) (node (lf 6510321755) (lf 7305631306099873546252) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 123708011454623) (lf 1116998268757737512) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 134700241387542) (lf 5033730115) (lf 5033730115)) (node (lf 1603340847750594628) (lf 7453232287984164061210) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3260743)) (node (node (lf 1400875) (lf 1008900881242652716) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 134703329247300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 972878685588357156) (lf 16040911055) (lf 16040911055)) (lf 3506553))))) (node (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 1116987273641754668) (lf 11745468587) (lf 11745468587)) (node (lf 129206509478091) (lf 134704671424600) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 882795692287361060) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 918813498284261508) (lf 918834384642424843) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702701) (lf 8634112159970596012096) (lf 11879702701) (lf 11879702701)) (node (lf 14967054547) (lf 7969732104954111623176) (lf 14967054547) (lf 14967054547)) (node (lf 2105565) (lf 972886377069412422) (lf 2105565) (lf 2105565))) (node (node (lf 6715326495144419672198) (lf 1117015862219309152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466222497946) (lf 8486511200076538052698) (lf 104466222497946) (lf 104466222497946)) (node (lf 761933) (lf 828752500785184780) (lf 761933) (lf 761933)) (lf 3277079)) (node (node (lf 864779649745617040) (lf 981896874993221672) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13624713411) (lf 134702523695130) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7305676349792728727578) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 1597603) (lf 123154362793995) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 8265060179407863906358) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140365) (lf 1103500669249847366) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007667) (lf 882806693175001126) (lf 1007667) (lf 1007667))) (node (node (lf 1433745) (lf 1008911878707740736) (lf 1433745) (lf 1433745)) (node (lf 20669939748) (lf 9371927884122838220872) (lf 20669939748) (lf 20669939748)) (node (lf 999917878626533526) (lf 792708306576998408) (lf 999917878626533526) (lf 999917878626533526)) (lf 1153061708850118878)) (node (node (lf 972878685320454280) (lf 1053942378564239414) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12953575599) (lf 1144042956669141092) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 7969786150348663422988) (lf 17114603743) (lf 17114603743)) (lf 3227943)) (node (node (lf 11476983971) (lf 123152013983784) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 1103512761327796256) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 1071941381092147226) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 1008906378800791606) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 7231754255613330292744) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 7305703380186586021930) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 1144024265575612488) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 1008918473428697164) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711884953) (lf 891787498379329544) (lf 16711884953) (lf 16711884953)) (lf 3187075)) (node (node (lf 2214846487) (lf 1035947771264024666) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1103492968507588616) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 7305649325995941199894) (lf 53332287299617) (lf 53332287299617)) (lf 3244337)) (node (node (lf 11074289796) (lf 864785693166534700) (lf 11074289796) (lf 11074289796)) (node (lf 15503794375) (lf 134702523793446) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962027) (lf 7305766425083811184672) (lf 131407411962027) (lf 131407411962027)) (lf 3539301))) (node (node (node (lf 106507) (lf 139647037456424) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 6493947543058389352456) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023607) (lf 999906881764573252) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 15436177510) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 15033204832) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 6272586616372495335436) (lf 121510733373595) (lf 121510733373595)) (lf 3293449)) (node (node (lf 12819095703) (lf 12214255656) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 1103503963892465676) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 720660608143589402) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1103500667370799146) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 7453250307880231714852) (lf 69826438291535) (lf 69826438291535)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 9150638997438796218412) (lf 15772000427) (lf 15772000427)) (node (lf 129207314800843) (lf 1103490773108179006) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452495) (lf 7969885242734605287460) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139275) (lf 1008906381149601846) (lf 139275) (lf 139275)) (node (lf 11879686289) (lf 112163608428616) (lf 11879686289) (lf 11879686289)) (node (lf 16577716441) (lf 7231871349203642138632) (lf 16577716441) (lf 16577716441)) (lf 1810621)) (node (node (lf 101715094462601) (lf 139646433263627) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548461) (lf 1117012562409193562) (lf 1548461) (lf 1548461)) (node (lf 123160135155916) (lf 738667310071709708) (lf 123160135155916) (lf 123160135155916)) (lf 3375389)) (node (node (lf 8265006124671624741008) (lf 14630469672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161600707) (lf 1103472079396962336) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 8781415875692177211418) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 100065759780918) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511147) (lf 119858981978166) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114897932) (lf 1103500669518282826) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13651140118577370775602) (lf 972878685722574886) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695883) (lf 1035933476472012864) (lf 1695883) (lf 1695883)) (node (lf 11437260579116744491030) (lf 1144024264971419720) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568218308758) (lf 101164197216264) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1148553160883421374)) (node (node (lf 14698143899) (lf 13423018056) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372703) (lf 16443179131) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 101164465651724) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 15235113123) (lf 136347495727144) (lf 15235113123) (lf 15235113123)) (node (lf 109964384813188) (lf 134702523777060) (lf 109964384813188) (lf 109964384813188)) (node (lf 2040009) (lf 7453223284083444187168) (lf 2040009) (lf 2040009)) (lf 3277151))) (node (node (node (lf 1188972292932182022) (lf 109960223064104) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 4228259887) (lf 9371981917422762115126) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8781280757807751200776) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7305766433879904206896) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1035940073541779532) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322663) (lf 1035940071327170636) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454455960) (lf 7969903241739952013320) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3260675)) (node (node (lf 4228112411) (lf 864785690750451752) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 1103512759717183496) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 7305703369191469744150) (lf 123710025212121) (lf 123710025212121)) (lf 3424565)) (node (node (lf 30239321546787) (lf 900814490185564204) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646665) (lf 1103490771497566246) (lf 1646665) (lf 1646665)) (node (lf 130857655943338) (lf 891800692518862880) (lf 130857655943338) (lf 130857655943338)) (lf 3457383))) (node (node (node (lf 1155211) (lf 864785690750451723) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 128655746220096) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 7969687068957837836296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161176) (lf 111063023091786) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1252030385236402182) (lf 16644104312) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12819341491) (lf 139653010145376) (lf 12819341491) (lf 12819341491)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (lf 3244301)) (node (node (lf 1318945) (lf 1035927976698888232) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 1103473178237517846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772475619) (lf 828752501724708890) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 26940786663461) (lf 136350985551916) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 1103489672657010736) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538181550126) (lf 792723699739787300) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8043645207327418089526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 1103490773510832196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17248936113) (lf 999889283538616356) (lf 17248936113) (lf 17248936113))) (node (node (lf 385035) (lf 900825483422728199) (lf 385035) (lf 385035)) (node (lf 450611) (lf 13422592072) (lf 450611) (lf 450611)) (node (lf 14967005383) (lf 7231889363602151653384) (lf 14967005383) (lf 14967005383)) (lf 14093884496544902529118)) (node (node (lf 119307817394313) (lf 100065759117352) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356211743) (lf 9150639022727563657306) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701855) (lf 828753600296828940) (lf 69825498701855) (lf 69825498701855)) (lf 3490077)) (node (node (lf 2885984291) (lf 15704342568) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 134702523744288) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 7969786158045244817434) (lf 15504007367) (lf 15504007367)) (lf 3342673))) (node (node (node (lf 882795696314450053) (lf 109961364430920) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915460059277) (lf 128655075131446) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 134706147213392) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 7305793449980110340134) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 13422362631) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503480342) (lf 13691027532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 189124053770312) (lf 7969849198544423469064) (lf 189124053770312) (lf 189124053770312)) (lf 17249067201)) (node (node (lf 2214813709) (lf 14630977626) (lf 2214813709) (lf 2214813709)) (node (lf 12819292335) (lf 1103472077786349576) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 7969885229540465754124) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 3020234789) (lf 7527091331768779194412) (lf 3020234789) (lf 3020234789)) (node (lf 56629748359235) (lf 1103490771363348516) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 7305658338692754096160) (lf 59930564976683) (lf 59930564976683)) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 1138728) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468971) (lf 900825485301841984) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 891809488611885104) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 8634112166567665778764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 8781623031379431981064) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 6375858207) (lf 981879282806915112) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 1103472078054785036) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890961569) (lf 7453376400973216923670) (lf 123709890961569) (lf 123709890961569)) (lf 3408183)) (node (node (lf 88859811084653856798556166) (lf 8043699245025388494892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1103503965637296166) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 828753601907441700) (lf 7315742765) (lf 7315742765)) (lf 3441003))) (node (node (node (lf 1155085) (lf 981879282806915079) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 8486484164185122619456) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 7305631303900850290696) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 972881979022901310) (lf 1040507) (lf 1040507))) (node (node (lf 87421443301523) (lf 17046683659) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685041819) (lf 17046683748) (lf 12685041819) (lf 12685041819)) (node (lf 990912328639266970) (lf 6051252709085342334988) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 10625756967207516225552) (lf 1008911876090232872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 1103486372377247766) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772442787) (lf 6494001596149522546714) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 1333091880732508196) (lf 8486484153190006341676) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 972888033719779464) (lf 1103500667773452336) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943823) (lf 891813892295540772) (lf 16040943823) (lf 16040943823)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 10201653259) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 8043681236124437119030) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1103503967650562116) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7305703377987562766374) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 139651399532616) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 828759097586614280) (lf 14966907031) (lf 14966907031)) (lf 140204310388959)) (node (node (lf 972865490711134344) (lf 981879286968041516) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11732417495893667069982) (lf 1053965465221365856) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195727) (lf 765688907835981836) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 11208532131) (lf 119853479051304) (lf 11208532131) (lf 11208532131)) (node (lf 1459208065542299714) (lf 1103492970118201376) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16040911015) (lf 7305793443383040573466) (lf 16040911015) (lf 16040911015)) (lf 3277145))) (node (node (node (lf 319495) (lf 1245195) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 981884781036519478) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 5534653800828964536328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 891803991053746214) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 1008916274136809479) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 7969876220142187741192) (lf 16711950553) (lf 16711950553)) (lf 2105569)) (node (node (lf 6241394701) (lf 15704719466) (lf 6241394701) (lf 6241394701)) (node (lf 17114325151) (lf 134702523547656) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051161) (lf 7453178242589612261398) (lf 53332690051161) (lf 53332690051161)) (lf 3457325)) (node (node (lf 10773348923201055662114) (lf 8486322023603420708908) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12027736546106405347334) (lf 1103503965503078436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176133265261412394) (lf 792721500716531744) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391845))) (node (node (node (lf 900799099506311300) (lf 9328951336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 8043699256020504772672) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 5903651732698609958920) (lf 14966972615) (lf 14966972615)) (node (lf 2089207) (lf 891817192172601406) (lf 2089207) (lf 2089207))) (node (node (lf 11879587985) (lf 819211) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 7453160222693544607756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761)) (node (node (lf 14966595743) (lf 1116987273641295912) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 1103490769752735756) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191840) (lf 828750302701420570) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309887)) (node (node (lf 100617059360931) (lf 8633995055385167888428) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120437257) (lf 1103489672254357546) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 747687703466000420) (lf 1957999) (lf 1957999)) (lf 3244399))) (node (node (node (lf 112709673787525) (lf 1116987274648551468) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 9150593972437638709312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (node (lf 1007709) (lf 909834882237677636) (lf 1007709) (lf 1007709))) (node (node (lf 10671562903) (lf 1144034160575987723) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 136355146301546) (lf 12819194011) (lf 12819194011)) (node (lf 6241869901) (lf 720652911562194956) (lf 6241869901) (lf 6241869901)) (lf 3326223)) (node (node (lf 106113677861009) (lf 13422362664) (lf 106113677861009) (lf 106113677861009)) (node (lf 5570601027) (lf 1103500666028621846) (lf 5570601027) (lf 5570601027)) (node (lf 1603340847750594596) (lf 747682205907861530) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3293511)) (node (node (lf 10994466657705893576714) (lf 8486511174787770613804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291179273090748661770) (lf 107764488560708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 999900283352629284) (lf 16040911023) (lf 16040911023)) (lf 3539321))))) (node (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 129204361732267) (lf 1144008871808630828) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 134705074077790) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 7969876235535350530084) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046280383705464964) (lf 12214255623) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 9150639008433912496192) (lf 12953460911) (lf 12953460911)) (node (lf 14564352199) (lf 8191093033839028895752) (lf 14564352199) (lf 14564352199)) (node (lf 2105533) (lf 999910174259544138) (lf 2105533) (lf 2105533))) (node (node (lf 88520954929289) (lf 126452897726564) (lf 88520954929289) (lf 88520954929289)) (node (lf 103366039781530) (lf 9150593986731289870426) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101305051) (lf 7231862344203410636812) (lf 15101305051) (lf 15101305051)) (lf 3293463)) (node (node (lf 1008894837821472912) (lf 112156897542184) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161584323) (lf 1103490770692259866) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 7453250302382673575962) (lf 65428391780423) (lf 65428391780423)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 10201653288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 918834386253217846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 1103503967784779846) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 1008911876090232843) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 1035937872303915080) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 7969786148149640167432) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1153061708850118846)) (node (node (lf 1269787) (lf 12886147136) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 1144050653250650212) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 882806691430170636) (lf 15101321375) (lf 15101321375)) (lf 3260711)) (node (node (lf 12013854883) (lf 1053965465221333032) (lf 12013854883) (lf 12013854883)) (node (lf 112163609419970) (lf 1103473179177041956) (lf 112163609419970) (lf 112163609419970)) (node (lf 9076870067985174806694) (lf 828752502127362080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139))) (node (node (node (lf 1630343) (lf 100064618266664) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7305541231908302716936) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 891813892698193962) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 13690830855) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 8486511192379956658252) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930377) (lf 7969885227341442498568) (lf 136904298930377) (lf 136904298930377)) (lf 3195139)) (node (node (lf 4228128799) (lf 1035951069798908000) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 134699301863432) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517664) (lf 7453223278585886048278) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309873)) (node (node (lf 94569074278532) (lf 7527172396562072010796) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 101166210834470) (lf 15503777987) (lf 15503777987)) (node (lf 131407411765419) (lf 7305793446681575456800) (lf 131407411765419) (lf 131407411765419)) (lf 3359079))) (node (node (node (lf 221195) (lf 139646432772107) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 7231817306008113594376) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 108863999836230) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 15704580202) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 126458870415456) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066955) (lf 828747003226963980) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 14966579351) (lf 981884780365135912) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 1103512759985618956) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 7969714100451206758426) (lf 6913040483) (lf 6913040483)) (lf 3473729)) (node (node (lf 1035927981061849222) (lf 11543543852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 1103512761998884906) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291503) (lf 828759099465662500) (lf 69826438291503) (lf 69826438291503)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 9371999926323713490988) (lf 11745452195) (lf 11745452195)) (node (lf 129207314768067) (lf 134702925742142) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372022478413690945710) (lf 8191246171619522560036) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 139271) (lf 100064618643510) (lf 139271) (lf 139271)) (node (lf 12953460881) (lf 8633995070778330677320) (lf 12953460881) (lf 12953460881)) (node (lf 14967054487) (lf 7305658325498614562824) (lf 14967054487) (lf 14967054487)) (lf 140753864720572)) (node (node (lf 119307280507017) (lf 1117019160485757030) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 1144034160576069722) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 1008911880453030032) (lf 15033172008) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235342531) (lf 1103473178908606496) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 7305703371390492999706) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 105563317338119) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1103512764146368586) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 1053947874981527616) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 9371999941716876279880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (lf 17249067257)) (node (node (lf 14698111123) (lf 1144024266716463176) (lf 14698111123) (lf 14698111123)) (node (lf 140200686117047) (lf 1103458883646619656) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 7305793435686459179020) (lf 17114587355) (lf 17114587355)) (lf 3522857)) (node (node (lf 8338730055520019054755) (lf 1117021358502264872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163408068740) (lf 101166076616740) (lf 112163408068740) (lf 112163408068740)) (node (lf 16644882632) (lf 738678305187987488) (lf 16644882632) (lf 16644882632)) (lf 3318163))) (node (node (node (lf 1188989885118226438) (lf 112159246352424) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449485359) (lf 7527172407557188288576) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 5682272789415183171592) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 7305793455477668479024) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 1053954470104891403) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 1053954470105088076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 972852292208951304) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1103464381473275916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212065) (lf 891813891356016662) (lf 123710025212065) (lf 123710025212065)) (lf 3473717)) (node (node (lf 56628540153895) (lf 8633977040986658373676) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1103492970520854566) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 7969885240535582031904) (lf 129207784521898) (lf 129207784521898)) (lf 3539303))) (node (node (node (lf 1269899) (lf 11543085063) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 8781343808202534502408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924184) (lf 118759604551760) (lf 25233924184) (lf 25233924184))) (node (node (lf 152834129715206) (lf 16643981323) (lf 152834129715206) (lf 152834129715206)) (node (lf 12819341483) (lf 15435874404) (lf 12819341483) (lf 12819341483)) (node (lf 999920078253867210) (lf 693631313797922828) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293453)) (node (node (lf 4362346527) (lf 1116992771199516712) (lf 4362346527) (lf 4362346527)) (node (lf 9445602264933595545760) (lf 1103475377260806166) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007363) (lf 7231862351899992031258) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 1103490772168654896) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361574202983892762670) (lf 7969786163542802956324) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 864791190724673590) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 1103492972534120516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105521) (lf 828755801064947750) (lf 2105521) (lf 2105521))) (node (node (lf 647179) (lf 900825487650652224) (lf 647179) (lf 647179)) (node (lf 417827) (lf 126457259802696) (lf 417827) (lf 417827)) (node (lf 14967005335) (lf 7305676339897124077576) (lf 14967005335) (lf 14967005335)) (lf 14093884496544902529086)) (node (node (lf 119309428072601) (lf 1245224) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956087) (lf 9371999951612480929882) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 7305658327697637818380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522845)) (node (node (lf 3422855203) (lf 16643981352) (lf 3422855203) (lf 3422855203)) (node (lf 42336097181763) (lf 1103486373048336416) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007335) (lf 8781442897289941483546) (lf 15504007335) (lf 15504007335)) (lf 3342675))) (node (node (node (lf 1105927) (lf 109961363914763) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 136351656640566) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960038027460) (lf 1103503968992739416) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023651) (lf 882796791798988838) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 126457528238156) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549304248956297288) (lf 7305793433487435923464) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 2105593)) (node (node (lf 221197) (lf 15033630816) (lf 221197) (lf 221197)) (node (lf 12819292319) (lf 1103473177297993736) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 6272586621870053474326) (lf 17114587295) (lf 17114587295)) (lf 3309867)) (node (node (lf 55528357437477) (lf 100067101294636) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027628456416746422278) (lf 1103492970386636836) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 747685504442744864) (lf 61030076604459) (lf 61030076604459)) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 123154362794024) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243495) (lf 8486403099391829803072) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7453160220494521352200) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 7969885249331675054128) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 15033171979) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 9150639015030982262860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 6272568601973985820684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 10805829787) (lf 1008900880973791272) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 1103473177566429196) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441441) (lf 891795194960723990) (lf 141302345441441) (lf 141302345441441)) (lf 3424567)) (node (node (lf 88859811120682653817520134) (lf 8265060173910305767468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 1103512761730449446) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 7231871364596804927524) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 5167751181) (lf 1008900880973791243) (lf 5167751181) (lf 5167751181)) (node (lf 35737416605737) (lf 1008911876358930496) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107586627) (lf 720650712538939400) (lf 6107586627) (lf 6107586627)) (node (lf 1007723) (lf 891820483728162884) (lf 1007723) (lf 1007723))) (node (node (lf 100615582834835) (lf 17046790270) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684976283) (lf 128658296356966) (lf 12684976283) (lf 12684976283)) (node (lf 999919527894007962) (lf 828750301761896460) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 106113677910169) (lf 105559827677224) (lf 106113677910169) (lf 106113677910169)) (node (lf 1597507) (lf 1103489670912180246) (lf 1597507) (lf 1597507)) (node (lf 1053968771877191842) (lf 828753601236353050) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3211591)) (node (node (lf 1333088032240467976) (lf 8634058105779951190060) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1663051) (lf 1103503966308384816) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 909828290805055524) (lf 16040943791) (lf 16040943791)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 9060024331) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 900819987743703094) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1103512763743715396) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 792724799251415078) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 8486484168583169130568) (lf 1466531) (lf 1466531)) (node (lf 16577716375) (lf 7231916385199915925512) (lf 16577716375) (lf 16577716375)) (lf 140204310388927)) (node (node (lf 972878685320454294) (lf 1053936881006100524) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11732696719620923834398) (lf 9150621011627589025888) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862875) (lf 8781415867995595816972) (lf 140202833862875) (lf 140202833862875)) (lf 3195173)) (node (node (lf 11476967587) (lf 1035947767908483112) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755778) (lf 134700912476192) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781959) (lf 882790194729222170) (lf 16577781959) (lf 16577781959)) (lf 3342681))) (node (node (node (lf 581639) (lf 123155503964256) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 8486484158687564480566) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960037978252) (lf 5682227753418909384712) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 109960223293512) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 981896875664425036) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272217) (lf 8191237149027105013768) (lf 15101272217) (lf 15101272217)) (lf 2105537)) (node (node (lf 1279072873855795212) (lf 16644243576) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 140200551833775) (lf 1103486371437723656) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 693636811356061718) (lf 53332690018385) (lf 53332690018385)) (lf 3522861)) (node (node (lf 94569074278532) (lf 9371765739143089799212) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 1103512761596231716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288167125515646877738) (lf 891813892027105312) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424613))) (node (node (node (lf 900803497552822404) (lf 126452897726504) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 918839883811356736) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 6051225685288554807304) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 891820490707484740) (lf 17114783927) (lf 17114783927))) (node (node (lf 792721505079361672) (lf 1138788) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 136901614297241) (lf 128657491050586) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350219) (lf 675616915288408076) (lf 122610379350219) (lf 122610379350219)) (lf 3211529)) (node (node (lf 10671579287) (lf 1144008871808172072) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 1103492968776024076) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564941984) (lf 7231844337501482516506) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3350935)) (node (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 1103490771766001706) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 7969741127546529169444) (lf 69826438324327) (lf 69826438324327)) (lf 3260783))) (node (node (node (lf 112711552868493) (lf 864791193073483830) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1035933474257403968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728659) (lf 7305649318299359805448) (lf 1728659) (lf 1728659)) (node (lf 893021) (lf 972885277557784644) (lf 893021) (lf 893021))) (node (node (lf 12282175639) (lf 123152013983751) (lf 12282175639) (lf 12282175639)) (node (lf 12013887643) (lf 139653681234026) (lf 12013887643) (lf 12013887643)) (node (lf 761947) (lf 7969714092754625363980) (lf 761947) (lf 761947)) (lf 3162391)) (node (node (lf 123705863905425) (lf 981894675969933352) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 1103512760656707606) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7969741122048971030554) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663)) (node (node (lf 90068884478223274941366282) (lf 9150593961442522431532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 134703463465030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718415) (lf 1071957877390688292) (lf 17114718415) (lf 17114718415)) (lf 3187075))))) (node (node (node (node (node (lf 1161964990027087878) (lf 3441021) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 11611234467) (lf 8634112148975479734316) (lf 11611234467) (lf 11611234467)) (node (lf 129206375243971) (lf 134706147819630) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485263) (lf 8191237164420267802660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918828891648401546) (lf 12214919222) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766673) (lf 9371999937318829768768) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352151) (lf 8781388844198808289288) (lf 14564352151) (lf 14564352151)) (node (lf 2007261) (lf 1071975465952673872) (lf 2007261) (lf 2007261))) (node (node (lf 101715631349911) (lf 128649974808587) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465551409306) (lf 1035947767908565082) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853197) (lf 7305649320498383061004) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 1008911880453079192) (lf 1035940071326973992) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235326147) (lf 134700509823002) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 765696604417376282) (lf 61029808136231) (lf 61029808136231)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 10200875019) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 8633995060882726027318) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947140) (lf 1103512763877933126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 105562176782400) (lf 1302667) (lf 1302667)) (node (lf 34638307680279) (lf 1053952271081832520) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108004269683425430) (lf 882806691161735176) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1153061708849987774)) (node (node (lf 1270064574955216906) (lf 981890282084319296) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 17114341567) (lf 9372063010803357253738) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 891813890684928012) (lf 140202833862863) (lf 140202833862863)) (lf 3309863)) (node (node (lf 15235080355) (lf 1117015860944044072) (lf 15235080355) (lf 15235080355)) (node (lf 918844288368394372) (lf 1103475378200330276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2040039) (lf 7010501426313609642016) (lf 2040039) (lf 2040039)) (lf 3162463))) (node (node (node (lf 1122313) (lf 105562176487464) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1035927976699265078) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 630578719991365640) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 891806190077001770) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 13690830859) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 8634085144969901506636) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622395033) (lf 8191246156226359771144) (lf 123709622395033) (lf 123709622395033)) (lf 3227907)) (node (node (lf 6375612447) (lf 136349643374692) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1103500665089097736) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600452128) (lf 828753600967917590) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375413)) (node (node (lf 11544076420) (lf 109962706092076) (lf 11544076420) (lf 11544076420)) (node (lf 15503843527) (lf 1103486373450989606) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139978) (lf 882793493264105504) (lf 130857656139978) (lf 130857656139978)) (lf 3408231))) (node (node (node (lf 352267) (lf 819749693805658123) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 12885721152) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 7305604282303086018568) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161176) (lf 972886383511928902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 945853788618670227) (lf 15704342539) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136351858475160) (lf 128657893703776) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066907) (lf 7231817308207136849932) (lf 122610245066907) (lf 122610245066907)) (lf 3178765)) (node (node (lf 14966841503) (lf 1008906378532012072) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 1103469879702585366) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 6125057707475405668378) (lf 7181475939) (lf 7181475939)) (lf 3506497)) (node (node (lf 1035927981531652230) (lf 126455380754476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 134702523875376) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 7305703376888051138596) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 7527136373262611120182) (lf 15772016811) (lf 15772016811)) (node (lf 8043708269824413548682) (lf 1103500668712976446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105583) (lf 8191264186018032074788) (lf 2105583) (lf 2105583))) (node (node (lf 253969) (lf 100062269456395) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 119860189937736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577667271) (lf 747672310303211528) (lf 16577667271) (lf 16577667271)) (lf 2089087)) (node (node (lf 119309428007063) (lf 1144042956669141003) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 9150621008329054142554) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 8191093036038052151308) (lf 53332690034767) (lf 53332690034767)) (lf 3440925)) (node (node (lf 1335331) (lf 819240) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1103475377931894816) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012120989734) (lf 7453277323980437848090) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 105563317919808) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 12214632502) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 134704670638160) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1071957877524906022) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 1116998269764829248) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 119860458373196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 7305766411889671651336) (lf 66526963769417) (lf 66526963769417)) (lf 2105599)) (node (node (lf 981871590588432522) (lf 13691453516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117039) (lf 1103464381204840456) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070879) (lf 882782498147827724) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 1351717) (lf 1144050653250650152) (lf 1351717) (lf 1351717)) (node (lf 112163609419908) (lf 1103486373316771876) (lf 112163609419908) (lf 112163609419908)) (node (lf 1925227) (lf 8191093047033168429088) (lf 1925227) (lf 1925227)) (lf 3342687))) (node (node (node (lf 9740205152083120300038) (lf 1105960) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 109964048269376) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 6051207670890045292552) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 882802289357127728) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 1117004867103031372) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 1117004865827799116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 999873890375827464) (lf 51133398212635) (lf 51133398212635)) (lf 3318163)) (node (node (lf 4228112407) (lf 918828887084204072) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 1103466580496564236) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 7305793441184017317910) (lf 123710025179297) (lf 123710025179297)) (lf 3522869)) (node (node (lf 56628540203047) (lf 9371846803936382615596) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 134701315129382) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 909815091028377632) (lf 7315742821) (lf 7315742821)) (lf 3359083))) (node (node (node (lf 1400971) (lf 11543830572) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292496) (lf 828750301493461000) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16711884985) (lf 7305793463174249873470) (lf 16711884985) (lf 16711884985))) (node (node (lf 152835740327942) (lf 16644137080) (lf 152835740327942) (lf 152835740327942)) (node (lf 12819341467) (lf 15704342628) (lf 12819341467) (lf 12819341467)) (node (lf 999920078253867162) (lf 7969687071156861091852) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326221)) (node (node (lf 6509830161) (lf 918839882200645672) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595480224) (lf 1103478675795738646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 7305649328194964455450) (lf 15504007331) (lf 15504007331)) (lf 3195205)) (node (node (lf 26940786663433) (lf 8265123224305089069100) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 1103492971191943216) (lf 13490495625) (lf 13490495625)) (node (lf 16040943847) (lf 855785095276511268) (lf 16040943847) (lf 16040943847)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 8486367065097252634678) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 134703328395332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819056) (lf 7305676356389798494246) (lf 17181819056) (lf 17181819056))) (node (node (lf 385055) (lf 918839886160166976) (lf 385055) (lf 385055)) (node (lf 1499315) (lf 128656283091016) (lf 1499315) (lf 1499315)) (node (lf 14161600663) (lf 765686708812726280) (lf 14161600663) (lf 14161600663)) (lf 14093884496544902398014)) (node (node (lf 119309428007049) (lf 119856968712232) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956063) (lf 9372063002007264231514) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 747674509326467084) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178785)) (node (node (lf 2886000675) (lf 17046683688) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 1103489671583268896) (lf 55530505150531) (lf 55530505150531)) (node (lf 16577847527) (lf 882806692369694746) (lf 16577847527) (lf 16577847527)) (lf 3178841))) (node (node (node (lf 73735) (lf 112160387686476) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 139650191573046) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 1103512765085892696) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 7969876236634862157862) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 13422362635) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 128656551526476) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297288) (lf 7453367386077380771848) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 17249018081)) (node (node (lf 270349) (lf 1245284) (lf 270349) (lf 270349)) (node (lf 17114325175) (lf 1103475376321282056) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161129118) (lf 6493947550754970746902) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326251)) (node (node (lf 6778331173) (lf 8043600165833586163756) (lf 6778331173) (lf 6778331173)) (node (lf 98531217785703672605851654) (lf 134701180911652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 7305676353091263610912) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 9060515880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 8633977051981774651456) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 675614716265152520) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 15033524320) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 6493929530858903093260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 10805829783) (lf 94564711235624) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 134702523580428) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564942040) (lf 972859988790345750) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522871)) (node (node (lf 88859811120685952419553286) (lf 918828888695078956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964745) (lf 1103478677137915946) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 7305658340891777351716) (lf 7315693613) (lf 7315693613)) (lf 3539307))) (node (node (node (lf 9887797121270329483274) (lf 94564711235595) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416572945) (lf 8486511185782886891584) (lf 35737416572945) (lf 35737416572945)) (node (lf 185823505571906) (lf 7969714090555602108424) (lf 185823505571906) (lf 185823505571906)) (node (lf 1007707) (lf 7969885260326791331908) (lf 1007707) (lf 1007707))) (node (node (lf 10268893331) (lf 1008926172627337306) (lf 10268893331) (lf 10268893331)) (node (lf 12819259563) (lf 136354877866086) (lf 12819259563) (lf 12819259563)) (node (lf 1810525) (lf 7231844329804901122060) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 123705863954585) (lf 1053947873035026472) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 1103490770423824406) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 7305658335394219212826) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 1333091880732491784) (lf 9150566939844758159404) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 58829979623499) (lf 134702926594110) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718439) (lf 101166076264484) (lf 17114718439) (lf 17114718439)) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 1103492972668338246) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7969786164642314584102) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 12886040640) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 8634058121173113978952) (lf 1466515) (lf 1466515)) (node (lf 16577519767) (lf 7305703361494888349704) (lf 16577519767) (lf 16577519767)) (lf 140204310257855)) (node (node (lf 972878684850667656) (lf 12215058486) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11732696719070564040734) (lf 9372063005305799114848) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 7305703363693911605260) (lf 123710025195679) (lf 123710025195679)) (lf 3162407)) (node (node (lf 12013838499) (lf 1117012562409111592) (lf 12013838499) (lf 12013838499)) (node (lf 1459221259950293061) (lf 1103500666699710496) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16577781927) (lf 7453376403172240179226) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 1122439) (lf 139648178380926) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 8634058111277509328950) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 5903588682303826657288) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1035937874518523976) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 8486484170782192386124) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 8781532959386884407304) (lf 16711885001) (lf 16711885001)) (lf 17248821441)) (node (node (lf 1302559) (lf 17046896766) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 1103489669972656136) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018337) (lf 7305631311597431685142) (lf 53332690018337) (lf 53332690018337)) (lf 3178801)) (node (node (lf 11544076450) (lf 105564659515436) (lf 11544076450) (lf 11544076450)) (node (lf 13490512067) (lf 1103475378334548006) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176132714901618730) (lf 101165807829024) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457381))) (node (node (node (lf 900803498022609030) (lf 128651921014824) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 8486421113790339317824) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 6125012661583527231496) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 909834889216999492) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350171) (lf 8781325796003048243212) (lf 122610379350171) (lf 122610379350171)) (lf 3227913)) (node (node (lf 12819095707) (lf 864791188308672552) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 134699570298892) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564909216) (lf 7305631313796454940698) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375425)) (node (node (lf 127005875364007) (lf 9371864818334892130348) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 1103492970789290026) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833839) (lf 828755800930730020) (lf 61030076833839) (lf 61030076833839)) (lf 3285391))) (node (node (node (lf 112711552835717) (lf 864791188308672523) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 1116998268758032448) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 7453223270889304653832) (lf 14698569923) (lf 14698569923)) (node (lf 208915397443676) (lf 909835981749305414) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12282159251) (lf 1053965465221333003) (lf 12282159251) (lf 12282159251)) (node (lf 104466222563498) (lf 139654620758136) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321741) (lf 6125057699778824273932) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 123708011454617) (lf 1117002666804314152) (lf 123708011454617) (lf 123708011454617)) (node (lf 5570617411) (lf 1103469879971020826) (lf 5570617411) (lf 5570617411)) (node (lf 13134568224772871192612) (lf 8781397861293667696666) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162443)) (node (node (lf 10994736874783114616842) (lf 1035922479141126188) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 113813212455107) (lf 134703731900490) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718383) (lf 7305766427282834440228) (lf 17114718383) (lf 17114718383)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p32978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c0c24ffd8a6e3fee23c84f29ff317c43adc6af0d510dc63d6875a86d30dc434283689fef00a47794ff5836e3a7a7f9c5ab05c53fc60218157057e040a7f7c19b1fdb09ac021859b03c53fae0ab80b88f57066c0e146f78786129a04dc09b0dee1f7c3d585149fd3099c30646d9807e00a402d44cf89a6133c36c4fe7804e16a402d4ebb804e3aea7f2c6f701353dee0858f7a9fc700a475d4fe1898e15827efc3e900b53dae7b580769f870f542364fc18ee61b6a378c09b1f821bc2369c03700d21b4c7e14fdd8fd21f1a7edc7750f031ffc3c04fd980de096c05c441380e2104a7ebc28b01713f5604d86f10ffa1b6c026441780e2105a7e9c78b08e13f46021825d01713f3e1ed846a9ef33de40b94fcd829601947e64f5185523d427e6c2a91ee13f2e20c846c9f93041c0c146f981361be43d687e10bd53f1e7bb87329f87110401b837d1f853f1601b8fc387aa0eda37ac6f501353f063fe878b08d91bd637a8f77009d1bee37d809a863f1a4418f40ed806e03b2755c5411d553efe7bb878e9f7b1bc404d4fbb87ca12920e3c1c703a51fa640287e90c553ee6124827e9f6f00dc0f6804a9f6b3ddc3a14fb3818a07bc7a84fb1868a09fa7d7c54108e13d4601b8f508eb31f7c3ac471781361c5c0b94fad842a0a3a39ac7ad0e691dc63f687709f57067411f477d8eba1df27b5cf6b01353ea60168fa784623e960ce81bc8de71bcc04d4eab813611c475586f09f473e441a84fa181aa0a3a7afc19b1ebd3e7e7bb86ea9f3b130408d41fb80ce07ea395c72b0fed1d2640287489f3709d41a84f998ed219b43b587fa8e571f9439581f29f2f1b2438c46ef8f261d743774f9581aa08dc1474f5380d6035411b8f529f2705fc2b04f918fe61d8a7c7c7f11e793e3612e81e09f1719a47c4c67f0fe220144014f878e9a3e163f2872a8f4320143d047f38fea1fca7c1c6f901353e062b28e9e901f20444078f3280af035c08280569eff117c29b471f81a21c7a7acc04102c60af4081473181363d64398472f8ffa1cba7bec3f1094d3dee06880569de300a477847238fda1c8a7bcc7191eef1fb436f4f75807607bc0254f73807203b27b8c03901e13d1e1518f319e6219a23a4c74905451ba63ff86e89d433d1c13d46d98c5619fc75087e68d2f1b6434b4f678db23cca390c0670076065c7b381fd0e423dbe3ff87309edb00ec7b34f6b8de21ff43734f658182087413d471f80d63d92369c77d01361b4c37d46c38e3e1b0c36d804e9ed31bd404d47778fda1dda393c7270f5a1dea7b3c19703a51c0637487ff0e811b263f6870081e3026c37a86c90e0203c23a2c09b0df209f4367c6cf0e891bf63fe86fc9ecb009c0404f5580723d527b1c039018a3d860258f4581363d1436d4f5f84d2010c15d81e08e131f7c3844f4d9e9a1c7a7aec7fd0e3d3d6e01f80568ee71ff43b94f598ffe1bca38bcf450e2d3d5e050828e9eab026c37a86c90e0203b27a9c02d01011c0e38187df0e493d46075804b1e9f1bf47a6c7fd0db53b360388ecc9e971b3c3934f4990261f4640287d0838f1c9c04d86cf0df106fe0df800f038d3d1e04d873f1e8b1ff4378405d807e01727a1c64d1e831a5436cc80f0db22006400867e9e7f0ec42534e958c8e3a5279ec6470cd13cee35785f70d491d5e33182d901fa0a6416846d78dae1d5a79cc1a5034e1902335c66b101d3cde07e82d29e6b19243334f338c8e3c72798c7f11e5f20143a446d58fe61b543b183488cd71b643f7866a9e5b09bc1a44f218cfe151c79088029e57195c32186b905b619c2794c6470cd53c9e76780249e4b193c34b4f238ebe1d4640887509e4320143d84f1f82e20d2a78ec6730d2d3c6e32586688e971d2c1a586d50ec53c6640788110e8d3c5e1498f15839a0ab23f5c7eb0c551e7e3cf88110e153c4e32986a49e2320443cf4f0f81b60a3a786c6d50eaa0aba785c30106060a741094f098fea1d2a783c36f1e0b0a3414280b89e07007c01085749e0306ac13382129dff098c1094efd8736001c3b687fd0d813bee283840908691ece3f987f50f653be6327831505593bde0cf819d06093bd619383009de700fc06c80569de300fc1f8805c89530e242544eef80e211541c484169ddb09ec38f87fd0e7d3bae18583049dd3028405285370cb6129a773c30d0d193b9605280b503093b8e76b84a69dc31de476fc7df0e053b761e48edb8b2616743204ed980de0c1276bc15b0cb614da76ac0ab01620092769c5811da319fc3de87f5100d3b3e0cf81a10c813b3622b84169d9719bc08a84ca9d93035c0ab810503053b1e22f80b89d8b142421c4ec38c6a18ec2524ec1888211ba75fc5110a8d3af606b8157020a061275dc0d7007e044402b4eb981ae00fc08983ed00b11e9e3fe87a69d6f142421e418d813e02b40c44187831a02840c34eb58c86194c3384eb381660622758c03f01b2016a757c03f07de016a756c46b0ee63aae3fe878a895301c422a840e894712a431b84a29d53056c0c181850d7e3a9e2a6868c9d4b19fc1a48803100a1d82751c4fb0cee0fdc2e884d50cfe1e7c750c81110013a7e334857b1d3b1fc43ddc8050f753a6e3188e998a121a3274bc67709f60fdc26d4e958cd21a543f78e939022203a748c0e5025d3a3e325866a9d1b19ac745c61f05453a260d1826303d1) (ReplayFast.packedGroup 6 0x64c10b81fca1b7115486d50e9828603c2873c5b9061e07e417f50e59e121d8a871c321052e0bfa870c5650af5205e2a287b5102d437e35c868ca1bb09941a050db87120f2286cc7bd0fa50ebe3398794874b0e9400883aea1af190c35a868ca1ab00bc2178383074d434e149874f0545434628884f90a8942762e7909ca19f03f4866c6630955432e33182d0a1931afc2ab50c78d761582862c293062a0aba2dec7950f9e16f2861c66301fa0b42860c20b1dd542fe1878300a17b141c20484eca177144426c50b98d7a1a3285bc47909dd3f5e1418fd6a16b0c2c34650b38bfe02e2856d0ad09dd42c67c8834aa15f05ac2ae50ad85de1a32855c65b0d4d42a63e78794a14f082c2e450a58a5a1a9a851c20b05fd42862f886a4a13f0674109509d80d2019c849509b8fe61f4a84ccf890ccd425e280806500c642560b8813ca127159c2de477b80761dec3bb8f4b1ed200040e9509180d6034c05c508f801a06f2846c68b0869422e28384f29fbb3f742c55089805e020a843c413082e0e0c75b5085876e3f0402750838ad6171a840c0c1083e01da83fc3d1076e41f67e0804ca0f71414284812f001a020a83cc027010541de009812e8a5714ac83ac47909d9139e2738e908abf131c2acc55f0d061562839c0d91d5f00ac7575003829e400a838c4790a0a14642765009820612340914fc98186108403b4e8581b63f22740c573201139fe7408445089e39fa740ce8508863a02837c0db030541b60598182a0d708e434642c38a46155a15cc2b905860e2e1c6838b0c810d9e284843486bf0d9c1af868ca0d317f4351506784be036c1ac828ea0cb055c0c141d183223edc7a681d0a0c71af41b650618a9a062282fc3e10791417622287b6a0b701040b180b8a0b30d6c34650578cb61ac429186a6a0ab0f7c829c04d20a31b943c984709f93055c7e4504f82ca040a826c6150d193f261b08fc8a09717cc2e550498be2172a823c4f90da14116130828ea087111c3784feb80823faa820c2531ed140fe35986a4a07b0d0414b8304a0770c9405c503982ce3b1a81bc56b0b9940d62a1846aa0670ddc1da50318be602e2817c583079140b61c283aa9d8f09b4763502b8046070a814c2a31e5e1d841a447038e060762813cf731dbe1b2a812c23b0d193f367e686da9f2f3e5c7b950238f5a17a2810c0150379407e7bb804ea03b0e041e4501b818e0f7c7d7501980523d6a80bc2150101405632d86a2a02705247b94ff187020f841d54fe78f1611aa7efc6a104da0d027e7ced10afd3f3637e80ec9f8b0e041d54fc38e7e09ea7dec67f0ed20d2a7d9c50903110e161c383850c813ec60a687b69f5f111c2364eb58d5a3ad27b5c6b10cb6148c3514f678ea21d1a7b1c4fb0fa93c963928edf0fc50b5633182d6859b0b3431c82d48e4f1c9c1db4edd80c63daa0e3c03b038d1a5e339869688eb11d477e4ed9808a3b7274ac0cf1f851b4e22486d28d8700f4361481182863d8a406c0c91f9d202e2228fae9013092c7d8480784aa3f32402c6731ecd1ffe3398e948ffb01b476c40eb828603aa3fac03f1fcd1fb60228fde81db050c07647eb82863eca3f3c4431f891c8612787208fcb19cc792404f806e013a025c0370095014601b8050809b00dc02645bf8cea16fa2ddc6750b7516f633a85bc8b7319d42dc45b78cea16da26cc67709b1135633b84d483a300ec0e8407780c601da0fec06703f9049e0328126877300f41dc43b7807a0eda1fdc06907f50ed601e83b4877b00f41de43bb807a0eea0eac03b03a9076601d81d883a700ec0e941d78076075a077c03901dd1f8e01c80ea87f301a41fc420180ce08021fec06907f91a4e339869289b719dc26d44d78cee135a34ac6730d291a66339869883ff019c0ff47e1820e3fc23ecc7f50fd51f263fa87c88eab1fd43aa47bd8fea1ef23eac8050fcd1ce640287388e1b201438646c78fda1b1a3ccc7ed0f311ede3fe8fbc8d831ff4360477f8ffa1f623b5c7fd0efd1da63b587688e9f1dac3a7473d8ed61cf2396c76b0e591c563b587148f6b1edc3da47a58f6e1e923c4c7b70f111c4e3db87128f9f1f943ea47cb8fca1f2a3c3c7e50f0d1efe3f287be8c57204431547c590221f3a3aec8110f8911de3ae84768fbf1d743f147af8eba1eba3cec75d0f391e4e3ae87928f5b1eb43f0479b8fbe1e6a38dc7df0e351b163ff86c48edf1ffc3b7471d8ffe1c7233fc80d0cfd200e405867e8fcf200c33f4795901219fa368c8070cfd18ae3f3862a88ef1e5423b40078da2001a366c6cd000d1b2e36580068d8f1b1c00346c58d8a001a360c6c1000d40460a582510635403e06880271eb53e360218f8c9e0301bc7804eff80de3bfa207c071081d02260358088810b01ac04241e180860782208c07108211056038841483d3010c0f441e5808607920f1c04303c5079e02181e6842701bc10943c9808a0f22081c0410205016601f805880bf00fc02f408380d6020a040c06b0101021e035808680b700fc02d46718c8619c2748c06d1d2104be036812e9d6300a47584eb980563ae2744c0431d114036358868c80af01040138056a01701040ab8107020540262b880248dbf1b7c3f6874304fd401e3a6873b8fca1cea7bac0c71ee94016186823c9ef7009c0208f7aa00700ec15480eaa0031e2c2374fff82b6)) (q (ReplayFast.packedGroup 6 0x21144279189191e38ec1eb85ab1169463e0228041094d3876021803f191e376c0f88e1ca31346242d388dea31307344434fb58b4e16ac8c4488d836e22340e68904908b468c41c82dd234e463c8d688449d0f07ac0f68ca49aaf441c15148458086390400480150386169c01f88451c2207b46664845908a355c42e4e739f6a09ea6abc0ad008a01046ab8e830552161c7398fdf1d0d467e05880ad008a01048cf8536a35b468c8d5c2df107146a62d58832a34f463c62651a58ede0e6a8d1d18f189a468605880ad008a01046c986ad0a6e19548cfc479094d467635c8d929e4b3c940ec519b862a1f941a491998ed220628c7c66f231d465e193919586120dba8c9c04300820cdc8c8c29705ad463e25f8045008600fc00b8009002a0eac0e18e651c5232ac7308df707a207b4425518d808600fc6448e1903e2374a8c5c1ef03da37928c4c881039a22fa8c3c1ef10494616022803f195207bc72451838012460600a81c2a2ff138c207517d8d1243d28bdc3f100bd45e637083d5009945de12481c68d871b0c0e951758c7618fc0d65173842645c614b916f86160c028b6c377079e0ed28b5c19122d3095c0e9516788d6407e80f878ea2cb009c0688058a2c711741e450698d5e41a28b0c0a501461a84306515f8706103a8aec0db06b206240c1854f023d456e32e86a4a2b309340608f68a2af3ce40f0478587f6179c3d68784863f054c12c831ea2ab00e40a88f82a2a7034c040515188f60e44320514f89d212a28a6c0d100b5452e858866ca28f451c3205149830215728a3c4590b820e4420851458f2a1f3c2db5143a10e3b12871c30921c545060bf811aa27f1fc43dd8578a27b1e7c09e513b86121a3289cc5f70cb21a8a89bc6630c8144be2ea912e9dcf1afc77351358ace15e2899c0fd0cc6444489850ff8cba0cb487f513188f213b486d84aaa25f0e642bc512d82b20baa3e0c7890f811e1e3ca8787085544ae33184a0a25313e428884d4a24f1ee43e285b6a24b0c541a55123805e022281bc07100de40da890cc891c460f44712511f8f861cb40f9511d9c2a389c2da8e2e9e77196479d511b8976364a88cc5092201445e0bf811ca22b176c34a51138faa1fc43365111898212927cbcf9702e5443e3258f8aa21b01ac005806f003643d2885c06b00de08fa884c57b220f1efc3a65105861a01ac0378289047d440e0dc8e9e90b706cc0dc885aa20301c40358438a1ff1acc35350fd8a1a135a87dc5910c8143e626190f78d6a364a87ac1c3048142a616f8d92a0fb1e543df8578a0bf1f3c2dc4fc784823e26005801b03853d7e85485b89cf739ec3344f4380e201b4786c4790a5a13d2753c07100de412274ecf0d102939ee36b87fa9b4701c40368ffa9b2b01347cf80769b2719543384ced826e04c46764d91861a0a241b94d8f8be2185a6c5c6670fe236263dd87d50c4215ea6c3cd03026635aa6c2c65509861ae43384cfd826a33f26c0c2630346078a6bfc25d1ae135f64c78981073225ea6bdc6730ba617747a14d798d0206a60d481ab0c8135ce32081ab060935c60cd81e28d8300ec0c886c09a7b0e0482f4d3b81b60d841474d358822105c28390b69a4701a422587b69a3b09540a98f689a37031c0648dea99e30354116808499d7193434a4ce381b6337e0ac80b899bb036c66dc15b017133561b083571c95203e40787ee98db3a743344c4d808231322bfc5670afd318e17580b900da0c12630c39907ee39ea62fcf891d1d316683e83b498ab0b843384c4d808a128a159c45d0d450aae155861f056508061ab82a504020b82620c4d107f130ee12f828e8e831ed44014737819211047aa42eb80de099405c420184020bac08a810706ae056431c863f094a18cc0c485511d4d086e36286dc840318fc08a8639020e1294253811106ae056415280a30176034c06d83410d1e14b435082f705f20a74100821b0e6e335461d8cdd19be091c3a084470db61dfc2f485af0b6a3bbc66d47378e6e04d469e47378e6e04d469a4737848e086439b81ff0e663ddc620813518991cde10c85af1dde1cdc62c85b518a91cde62086dd0dd201dc20e81351a75086e152821b0e6e347468d8ce3049a111c625c06502923d5239bc067048e1cdc0a48f731eaa3b7c3708741188e111c62547419eea31040f08d168e6f091c61e8ced19e2310422386db0efe17a42d785b51dde33aa10dc2a50436318c09a8c6118da091c10c84471a461cdc7b787df0e8217ac13d8583039a078c62f4d2383f6065c0f08c5e98c704d4634421b843604d46d18d8718c6093410c81971eea335e7e381fa98c707846bd421b98821b6c37186e50e5e1bf436787931ee6025c0a4821b19ae07846314cd783de335c6c58d21843234660cb81fa99af406c13d8419083a08642548d8498c735fc80d8419083a12a46bc421b9b12086410d827b1ae207bc7af8d7c98833dd4026804b07be0f6c0f881e11bba38dc2f6c031038508062f682011a4604d46c945ed98c604d462042018bda0f7c02686db0402346409a8d808bdb348409a8d908403335c3bf86fd0e5e3dcc04b8099029236546c782010bda065c2c181e91ae5363e2d785b51dde363a10dc193043607ea879c6b10d4543c606b811300b134de2b686610c81335e66b81351a6d43be143830d21db01f411f50eb848e) (ReplayFast.packedGroup 6 0x385c1238736839702b40098c4507b60d8c0978137047601141e581cb1a5a2d6c69c904d1a3e35de7e68f749a73005c0048507074d1fae2838438839702b4009812f0476311401f809f0082002404181cb0fd6046441c47eb8a0e0f2c8548045239241620e5cd3910aa027c0048083015a004c097850702860f6c0628045085e13a48e48e4d1cf21a340f787eb0a8211147a882a5039639bc8e588229a73027c0048083015a004c0978507079642a421a4855808a092412a824f1c960bec72141cb813e002404082150286031402280350f6e1bcc07886db1ede012c7ba918903963ffc0fd8e4286c704c40628045013e010c020803500122e1465b8d771b3234e46cd8083028610cc2178d9f20b201a42208d8d1eea09247a2423b988a011404f80430082002434286890d160d8c2ae8137026241dc1ed8855196e35dc6cd8083010210bc119823b1b3e366482c8d8300d2110469c9189049e204283bc04518a634c242ac51920ed0d8e8e18c45008a010c62981371a62345464a83632372347a1b1c043008a34543458689015e027c1b18855051e07b411a8d06a3870114020803f1cca046464a883ca35b1b2407581cb0d8d08e6057809f047146268e18045235a40860f68de699530114004801503862eca633c0092041314e04f800906160202622c03f008a32a46338c73026e314c6224c958a820702629c03f008a010462981431ee61c14367809f0012020410a91db231232528edc03f008a010462981431ee61bfc7b78043191a093c68c5189813e002404082150086011401f8c8d1ffe08b463e8c9f03d60924065827a9fff027c0048231010132be03381970d89319e022803f18ce32bc6624cc78d1e0d02657c1150086011401f8c8d0082314c056809f1ffe060c663836106ae054464f8caf1986092406782a9088a3dc48c4881e997b15446264c67807e01140568013197a476c0978c66a3b700fc0228cbd23b631142568b41013e0024041808123ba477c022804109460c2c34683650aa206328efc045007e10cc66183d91969477601f8045026231ca8edc03f008a41dc09a8c66997b12b40228041094614644128cbd11a54766022803f18e231d41e68c72a3af0f3464751d5988e0f3462151d3993a0f346514c5780c6092406086fa98a3010401f8c51079a315a41fc65b107d41ae10e80768f5f14543d78706a0b302bc04f8363051e1854835436386c641628e8c41908dd473e37d879308dd473631c84aaa39702bc05686bf0d620d02736c0c704923d52733ce6707ae0f547364e679cce0f7c73251c99842471e1ed8c12a38b441c2c04f6d849e3db20e8c1ed03a1375e8e180c7008a010c6eb8d15043a01dc7cf804aa38709bc0f791aca383203c79e51bf802e002428483a6a37b027c0048082a2ef07ac8bb51938cba464a6dfcdbf07aa36f28c8cdc507aa371a8c4c663232138f602280431c7a462471d51bb9c160f7c70451b983de21528dbc7791dbe3dca8dac5670b9e15ea8aec63b0c6a129a80bc30d2171357e70881ed1c8133a635e913a831702b404f818a900f0f4473041c183820114403803f1cd201046a680431c4a119c23480ad19d21b6c36e86e30dfa1ba436790031cb6357c69390171072457408c5017808a010c712809f001239248c282491c8b405c13d4d5f807e0114056804100ee04dc09a8dbd1b320bec8ae8e4504323922674c03f008a32a40218e251f6e460c6f94cb7996e357c09a8cf8996f04dc0988ce8838332dc1ed83df100e119c23483cb008a010c02080170012005441c83ab1cee353c71981151b8a03b437f8edf0dd21b847db8f751c0239340e08215046e01dc696481d903a1eda8d9c6fd1ee546c63238692a35310242e351a38a02151211cc239051d33067e68fb6996f209465b8cbd895e23aa65bc807007e01146638cbd08ca11a46628cb7022a31cc01f80450082314c0a18043191a3d541278255192a32bc17d813118cd32f601f804500d201946608c6709d241da65bc03f100e01144128cc50796132a0c5c1150315201e1e683d508ca119c234803f18b6329c65e803f079a01041ea8c5107a632ec1e58ecb18e2050c7b986ff0f02201c266813118ca13a465b91a186fa0fe2403c03f008231440a18043191602c405680130a6e201c0978c64900f01944038f55195a095c3508cbea0ef02b483b50a9802e00241d54c5b802e00241e583aa987f1d243f84c3d987a30fc09a8c5a987b04dc0988c3ca10b06e42eb85809f6b22346544e5d800a421245fc4190759209641c84c3104922361ea83db1cb9211636d877307692096412888d2351209644688bf108a01140218009002a3ed41ea8e3d215220927dac3cb008a00fc00b8009198a0f341d58cba911b22fc4228c4d23420b7442780450086002400a8fb5111a0f5471e90a983da070c705488d808600fc00480151922070c64185a711193ed60218009002a070c7da8ddd0b5622f60db88bc917f213c45f86b9215220e245fc8bf1072010401f82dd031a048245fc5ab117d40a61499028917f468c4228045007e005c00488bf07a60f7c1ec83ab196922fe44081cd0b4e22fa83fc37720fd46be0db88a6a34716ac8d151ad808a010c01f8c8d234f375c0f88e1aa347211445a9189808a010c01f83d307be3232422c045008600fc8d1883905ba))) (q (q (ReplayFast.packedGroup 6 0x184439a84510766161c08a91d9028600240b78cb9167e033411d904d01e2019c03188231926310c2848cf081e3095c05780ad007e00d407886fb054a0aa43ef8cad0bd60d54663416f831600fc10d81c104f2184439a84510766161c337811523b209bc1e68377168a41342aa816f03963b841de416f83160f3410d8279007e333c2a5816f109d155601f800900ce018c0348c97188e33242188cf082df062c1bb845104ae050c10d80350aaa46b4480816f1ed11cd666883cd197d155612b858708a20ddc8d687db0bd63cf43fb8f8503ee06443658edf0396400c8e043b3808600fc8eb8c8a8437062c1ea83d104f2070408a83cb0aaa1cd410d80c5076620447e6804b20b2460c70e4811818a0f2c1e883d50aaa35dc8c18fcd1f6e41646f543b3a30604dc06283d50086345c6608d0a84370f2c1e883d50aaa011402191911b6a086c67d9183076636b210dc21b230636b210dc0431b6a00d40c891bd085e41646e78dbb00d20df410d8f74876706440f68063017a3edc36d86fd1eba1b047b983b3012e074a39ac18b038209e41e881150796011439a90a923211cd61e590a903160f541e880ad00261cd4283812f0262367239ac18b07a20f5404f8009010604dc6974555a152305a1b1c137026233ba13cc27903160f541e883d7079642a473e42798796062c13c83cf07a600fc8548cb884f3062c01f82790886333213cc03f008209e408d8c77008632441b182a5055232cc01f8041023631dc0c583cb199a0f3411d8cbb107a46fc8e58560872b032c7aa43639036050c01f8035072a03c40668ccc84f307040c583cb007e33341e6844319760e542aa91bf06c61cd4408814f04f232ca408c03f006a03c403180691892332c21791bc8e6b00fc5a380c3019e312482c8ca484f30f2c01f818b199a0f3465d8555237e052463582ef04f10d8e05682a5038200fc666818b08860d8c057804319220aa465983410aaa0f2c1e68cbb237e472c16145558382062c01f8ccd08860d8c0c64395808600fc648824904ae32943088cd286c7010c01f8c91006a0d841ab8ca51966092406782a9029e03c440d82d9103d0c6e357868c85cb18dc31f82d684f300fc5a38cbd0d19070601f81c1079632ac0c583cd2152329a0e0cc5b038108d60a18f72839705447b941c183160f441ea8e608317062c6228041008a35340e582351cca03240e0854f1cd2054422282e50aaa154c5fe809f00121a34177830b1b32020409a8d26838331140c580450082353473280c90086389401a81c11cd20544222831b1c9209e41248f75103a1b6a18dc18b188a01040228d4d0396399406481c11cd2054422282e5015a027c1ac818885cb01040228d4d0086389401a82cd1cb60954154881f01e107060c58045039601046a682351cca12b40218e250a1a20940e0890105ca0c6c18782a9059a222a18dc0451c9205ac72d835911463e641a742e5988a01140c58e650a1a070402191b91c4908d662280451cce062e0e58c45008a08d40c582e51caa0f7c72942e583160c6c62280c705ca38f40f782491eea1b8c367836285cb031c1e580451c7a3dd436d86dd0dfa1ba48c182e51a620f7c69942e5802e0024172841907510b960228077026a41ac10c87351ade0bec6f0418b988a072c11a80450636460c8c4866f022a01041ca80c900961b6c37e8811230e352c8018cd51c96062c172854f054a395c0a887e2902301148c1866f046a010c70d8041008a010c6a480c9022a206c01a918900961b6c37e88111c62092c0a787b708c6110441b8dd7085e38e2408c041008a010c6a4811506ae0b940c582a50a9e1f8c0a88e3e8e6b01140208d43200637fa172c35705c90e5662281cb008a045411a80431c76461c729431b839631140228395022a20e211ac3cb008a0c6c11a83610e6a19bc08a82e88e6b0f2c022801700120e9c1cac39507be0f7473a43959cee0f6c741423586c2011405780ad013e0e548268d3b046a060c08a8e3d237607b442746ed829e3d421cac0ad013e3eca18dd0a92391072e6228045039636f44088db9063646f40228b9920b210cc6e283db1b950c6e0228cf9017a010469f80431b6602bc04f8cb70dda370c0a782550552400c7a8870503da0dc46d4831b06860a3c10a8229072a36da376c0af013e01141aa82fb1b6e3eb41cac043008a36cc0cb824f017a018c1e58035002e00240fd87330e6a1b1c376807708320e541d48dc49023011402081cb1a7e010c6d98c451eea092436d872f0dfa400c6e1881119f232dc17d8d211b6d204662281cb008a010c6d98f750dc61b3c12481ef018e0d8e04f80091c8909e60228043230a389211dc5391929072e62280c5013e01140218041001204dc09881cb1c7635546988da10286020410a823b1ea608b47048e471f6e06441278cd6847701040228d55008638ec72988551eea07bc7a886db1ce21cbc17d8d191c8d072e09b823b188a0314022809f0086010401a800907b60d8c0e58b771a9233646a78083010210cc2178215209a354c6a5885500d211047ba81ef0db61b8c3db86cf02da09e20e5c013015a31141ed8363025e04dc11d80450796027c02180090286072c5e58d151c6634e4041904d085e386c71c80690882347c7ff82fb231238c412588109a3f01140218e3900d234e45e5904d1c36) (ReplayFast.packedGroup 6 0x80c0fc83f522e6399c72ecd651c8a2b8c56c8af31cba28ba733ca6b15ce2bf45198add1cbb14448cd4e4d8ca6393272dc417070608b421e4169840e35dc20b8011038605a2726c64105ee1a9a725c2031c9602e2723c33b1c6505a61fa8d771dde386c20b8017071e004471d830b040e391c121843100e2080c03e80b902d2387618586bb1c7a1a348968e1c82d30c2c121807d02d2392e8968157239a45ba0b4c1f91c9a05a4187833b066a0b8c7228e4b1caf2bf457d8add1ca62b9a72ac0cf0de1394e28891c09c9b081c185820303f2058c8b98e3305c639146d38e4b9aca2b8c56c8af302e214446e04da795fa28cc5738aef13260c540b881b71b4d391e86b84310386090a71dcd77082e0e0c1c8838f1c360fd409282fd1c7608b48438e4704de07e421e86870c82392c7228d6515c62b640b883510ec2196c3d08d2715e5392e322826f15f629ac5738e4982e20d447c886689c8f105c1c8838f0c863642722ca6b1c8735945334e3b9aee081c1858e3b0486105c71fc011038538ee6bb8417004204bc0aa82fb024a386c18581f907ea01cc2188e331c7a38ec3cfcd6514ce2bcc571879f15b138f635d855c9c7738cc5358add15ce2bf43cfd0950f3e349a719c6af0d4e38c6316868c9c370c2c10186bd0512385c20b80170042004470d8e311c66090a71cc5971fd138ce10381c29c630a2470b807100fa10c405c9017064a3876319916e9c370bec097815506dd385e22c888a9bff0f0c62d4de18c86437a3d9c7b30cd9375e7eb82429aef141c6bb90b6901f203c3334dcf8ad217742df4dc3a1623a3a6dec7f31e79366604f807d1b3136ee3ec87d29b7305540c14db782aa02e26d9c289111536363ea8f8e9b0700e48744d779b0635dc6c645bd8cea16f26d6d09b1e6936a63238e9e9b2319543204d778a0e10f4200840503f204b41038d771b21368601a88b49aef01c41fa83a31aed36463428071075600240188d911b09367e2568c5a9b3b194c3534d9b82aa06226c6cd8309d6141c200840500e20c2c09682070d1a36346c28d99804a10f40188d918516090a6c6c62d1aa1360e202807f1b053616101812b0171353e6a7853d0a862e826c1c1f900e20fd409682071aef009447288d91acb19d42e78d649adf1fcc3874d658ace16f26aac6731aa7191c84c4d51808201142554d4f973e150461a4d4d82ba12aa6a5c2e31805086e0b8821a9a9303248b34785889a1e126a1c031075934fe0b29008988b03246224d39819245e2699c479226534c603191589a3b00ec68e4d2f888e3a52369c0c90da5325606d8c94988f01ac6234c578076315a696c15b20c1338e12f8ce29a4f13e485d4d2184a207ea405c0cd101520260658808992f13e475f41a5834a325a42ac44110a9208e08988229043058441041c182c207023edc0d50fb5347e35e8d908aff173c2bf4d19862a1f9268bc1671fbd1fd606887f481d700e407547ed81b21fb268ac0bd00ed342e1848ef499831acc660481b8b2a206a67ec6b7223533e6357913899e3009c8a64cef85be3612273c16109cd170e2e18f0099b31ab47894cd78c4a136a66ac4ef0c7e0c12669c0a3014a084c011841099a3117c13380b89943328463f81ef1bd132860f581ed1941333e33f8715027923ee339867711f5332e31c82fe844b06e41124cc98fe619a2663c297059d3306196915a997f13042514cbd836a175c8704cb384ba079a658c01f001a070a62ccfd500063162657c65b207d32b600680210755325e15b81e4992b0d840c44c9383360792635c00307691b0e06386c298d318fc1694c679e9e01321dcc37707711b0e72e86c298cb117c0b386a10a6d316e32d84790a5a1282629c52d216d314635886a686c70d8c67e8d649893198c24d82d2988f00fc0688ec6988b0f7c2a184709887034483c49018186111c76e43858c820e14451c56f004908e6323823891171af430b485586f2106c1fc484f8b32458a41ec1a31dfd20de8d381ef2041208e06b917a9043115c2748536903f15c420385c6903b082c11e481b8c6a18bc31d8f39102309740f147db845a1d0601780808e6b0ddc2218fc90dd619ae3bb83b48aab00ac1f780588a9706147738182876703648bd43958baa15e21adc6490aca44fc33442798baa3a7a11dc5650cd21fc43dd87e90cf215e20c5c58722d100d61e5818b006a42a40208c5107a20f546a842398cd61a4a01ac035107108be0c8917684371d042a4403598b600d20e0c4e9025d05be318862d095503c60a18394806b086c0c5803f01e200d40318c5323a900d6078818b04360ecc01f8279038204548ec8143006a08ec11c8cb902de0ddc657416f807e00d465c8c9706ee1b140c88c81045e319a078c18b04360ecc01f80f123a609e40e0811523b2050c01a823919720ddc0b7835b047632bc3628137192e06448ea8fff19010d6e01f806700ca208464b8c690d7a0bec1b7416f807e0d14658803f19720ddc0a183b3006a08ec657816f192d08ee37f8f728473062c10d83b3007e03c48e9824904f2070408a91d90196050c04f803500120f34221823b04720d14656813118ca0bec6498067026e473c8ea8419010508e606581431f2d05be01f813105f631a2078c21b04f2070408a818b23b203c401f835b047204dc8ea40f1831600fc10d81c104f2)) (q (ReplayFast.packedGroup 6 0x44cc4ca4ccb8cea0c2c8dd84eb2012332c52c85d10faa1fc45378647061635343334ccb8cea0c2c66586bb0a0a45dc31982ff061e472c2e8867f0ed242bc1a551cb8cea2aec55991bf8b9e3632665c675061646ec2759009237e332c2e8867f0faa1fc48c48f1b145946263a78769061605c48d68351052209bc8c482a299972aec5588a1f02e23eb42568ccaa37f19d42759009052e472c14b8abb1562191c8d687fb237e199a8e6c3151f79472e2e8867f0faa46b43f891c99e7a2baa8e1c0710a0a364420880171fae08fc8488e3ca37f12b48954d4d895a44ac665cd4d09420d0466551bd8c3e19a28ddc0a3016e0a0c208823f0022020a8dcc6bd051245a411e823f082200b481544eb8c7e13ac77551ad8e2a1da40b8830b1dd60bfc092830f212a0d34039826f047d469e2e885cf158546462e885cf159d46260d7823ca30f198425084ab01fa16a426551858bba41e28c0cafb15ce28cc5358dc382e2367c6e1517b8c9219a28bcc1af054545de35d91738a0a42d28b4c4590c2d459e240812d09dd45660db90e0a1bf1af41938e330d4e138c213c6391a150b260fc816906160fd421390df19f20b246b28afb156e2bd42b2864904f245360db8992859333e45778aed05922aca8a2c5d506b5437e35786430ca6367486b86a305ee13848a34da7866e1974353442783f205a480483f508f2437c6b28ab715fa175433988030f12391457d8da71d2a2a5c5738399084d437e5598af315de0b2433985d115da16f432f861b0942169c256909915e10b262e882c8884f119c2135009871211542084e4b89de18fc8b74ccf80e21164136907682d305a46678d6f1dea0c2c0388e4b0d0610c411f8241050632c486f9009207a02d40af84171dee38fa81ec12f2079402617f8303053a40240e150df861644fc19d90df025e41a431c8304a27f332c35350a994ce29bc85d8a6c9a9b42a46a6513994560c545705025852e0cd417f4e4b999e392c05a8417071e0c2c0b48eef204a42a60af8163239a0c12812c30b016a105c1c78eef1a9b0bfc18186391a99392e1858169199e35bc7258303060a18cc14e8297216a1abc1a080b70506105c71f823c9c970c2c0b48ccf1ade3bbc0978021053e105c17f80b71b22392a6b7c30b0d7a0a2411e823f1c2e10c481284170c6600847758d5185fe057c0974ccf82d20c2c2838cd5025604b409290d7080210140388d51202e02bc66788d315ce2b8c7eb823d035e446a667c30b00e235bc33a90a9113644e446c817100e6173c66750a9861601c47eb90a9047a08fc0cf81af00e60bfc187911b14ce3c7c84a870d0ec135be4728afb14d62bf47eb823f00e635bc84a51398012005487a5133836e446e33a85670b9e43b6768857a9adf35bc79e4c3f852630fa057c30b0d7638f42ab90b50c6618b417f90df0082010c04f80af03060d04874c11505a5437e7eb907704da185a85dc5cf1aa942a67eb8025212701fc11f50178a0e10041858071202e0a2487786310c6608f411f84ef05fe01fc0958323230202e26a8c30b0a0e10040b480711c8e1abc7198339216a18c43168d5120ed41e633a85670b9e451283bcfd721da02e2830c65f0c8140860509020a0b308ac30b504d816a0d0281fc65b0c81408609780a50042105a804c00d00223ffe09780b5082d3f7e1868de09f9b1f4c3de91349f671ab46ce4895806a22527d6c3151b853e6618582031dea41a4353841705ee0cec1c7839107061904631868700fa10f277ac0171de93e5e32186b70d193e3e13783509ea3173c8494f4f81fa32fa789c2e917553c0631482a29dff193c18a86949deb02c420b4ec79fae185a75fc65f0b493a5625d86550941335e40085bd1e22335a73cc5091dcd36f66de88149ce312f42504e6f82620d2a734c2d11ccf057472ec0df025d396e61f866c9c8b19cc6c64e438c8e370666487d29b4f195425f84a09aef0cd416842c98ad216f20b4cd7703f20fd470d8169014a02d41ff845905921a0c3438509086210b430b818904de08a46e08e3b1b4e390c6b28af115e639145714e5782e20d42722c1711f463cf271dc65b20d1370611480b5014a02c410382031dde01c42d385ab0aea1e7c32a8dc10986017c0198025053e38c623e86409b83195433884a3094218fc748916f057a0d023cfc65320d10b2622c83ff016a02940588e1b0616364416486bb0aae38f425e818285931e7c18590d71c363bbc0fc83f503120b247188e451aca2b8c56c8af302e214446e08e3b05c538c60c4822d087a00341d5829f040641cc1f58e4b22de037c08d893a859308b421e8e1b040e3bbc0388025025e0e8c10186150616435c34686310c6618b431785ad22de16941a082c92199364683486af1c611e7e1858e1b040e01c41fa86170d5e1aec0c48d91087a01fc3cf80249c9b0c3c8e04e4b868238ee23e80ff21991e7e14f823104061e7c8b7834101fe11f4073479f80e607e4092879f1b4f29ac5738afd15ba2bbc4c981710a2206dc6d74d91885e17b412141699aee386c0fc807107ea105c00b8e3b02d209bc116828b04523f5c8438e5b0d061a1c6c88da7061e0cec19a8e5d1cad369e103820303f20fd48b791730c721a9c72e8207040645cc20b838f002e3bbc0388a6b1c96369a6c8c417072209bc1c78e4d1cce0bdc6c84e67840e) (q (ReplayFast.packedGroup 6 0x449c53585d7037246d43dc85a70f8a2b3453451c382d624fc48c8937127606e42e991b50f721f0c2d387c50ed22b347cd89908b771aec2ab84ad1c7a01c41fa85bb217621bc89381b923a623948e18a6aa3a71aec03883f50ba6159c8da87b90f7e1f143fb85b70bb6185c79488eb23a629b2893ce3d0d7623648e18a6690df38f435d886f238626fa85dc6bb00e20fd457e88f113da2bcc53791d30ba606e42b38617224e46d22ddce8d0b7627a45778afb0bae06e432386671f1f1fc479782a30c4e3a7a2ddc16b2176174c2dd8af10372159c8da87b90f861f1472dc7690b6e176c7c786168b77174c32386670fe21fec3e8876906a209bc30b85db0b6e16ec31382171cb542ee4f289eb0b9e159c32386670fe21eec2bd8f51836e2542746cafd13da2bcc57f81b9236a1f0c3df874f0fee3a326a9cccf0a0e02bc1fa91dd1aa6190c6748f5114d6299c4df91db14c93d4685d8f50a3771efc65e8992a37306e48da50d393ca46144f350bb8cfa14045738ae313c606e42b385a70af647545724f518ce63d444f48aef15ce175c0b8867f0ed23e6c4c94f518ce63d442e987950f9e2b3470e90d29ea3279483c85dd1ea1354e1fa80af199e47746a991df07ea42ec8dd91b923c22bea8dcc4ad0ce6141c1fa91b915de29ac2eb81b919d219fc318893b23961d3c6cc8a32a37319cc2e987950f9e2b3470e84ad15da299c5718ce9095e18c431691b9152546ee8f18aef15f6175c6aa50bb93ca27a44f591bb2175354e8ef8d53095a19cc8dd91e515de2b9c2eb81710cfe24ec23c87692396449451951e59aa646ec8f086730ba636328ddc4ad13ca27a44f589e320f212bc2ee89c72376279a6a9cd5323bf19f42808ae715c62ba44f181b90ace36a26a9c67323be47945778afb0bae354a8f2d1df23c7174c6aa91e19c3a2bc28efc67313ca27a44f585cf1aa546ee23c91baa3bb2bf44f68af315d6476e0dc85012235476614b866105a5475e3b48f9aa25711e489551d58f721f145664c3f987e3a3a8e9c1791e09473e23c91cb8cc603f425251c3861233a48a4863302f23c1405c888b0646099c17f51bb8cbe46e61e184a0a2cf194c3514ccf815e333c3578da719f2459c4f48af51466226c57781b90aca46268848d98a2f30a4c8bbd1890e9a0a8a8b3c67b0d5e369c1fa917922ee459c2819180a313159c3df857aa30319d483c86d10bb63c243518653146a36ec4f551678ace274450f9167157145de33d867519f21abc1fa8ab315da2bc42819176a2f319ec33a8cf90d5e45e42b391810a061b4483c87f30bb61a8c3228668a303274455a8a1f0372194474f51798cf619d45598aed145e140c3288f8aa24f176c893516783720a4c32982a322ce1d328bbc5690f2a194c8b3c7cf21eb1a8c2ed85b6999f333c05790df0d76140c55d89d11a9a13dc804916721ea2ae28b3cab30372159c33e8da8a1eb190c89d82c908220e3c74a4ccf815e333c4f48ab700ea2bf41fa8aef0bb219cc401878908520e6454b8e450b562bea667c0af199d405e2ed8616999f333c72583f50cf619d43ca87cf159a405c70e8af121a7169c576501793d63d462d389e6999f333c7254e9b956636ec50f4e798cea3e2a725c9ed15e638760dc911a9b7706e46ccc293054536163ca87cf159933561848de0859302941644ccf8cea363433dc5cf0cf52b362b485dd0b6d2806869867e93b70c2414b83210601226e44d85d70baa276a44dca010bb22b3233dc5d30ba2275a275c25b04ce185a164c6b5016e0a3c8b440af87ea0c2c164867d09ee435c27580af0d5e369c7198e47216a18c431684ef0d460bec2ed8ccf11b2239447588870ace192c6e085b6815f13ac20082c909ee0c2c86b867d00e219ec66a812b202e02bc280830b00e22bac4698ae715d2191c7eb8ae3047a159c0d78e9e8cf70b2428084eb00e20b2427b830b22ce10141038d99080219ec70e8dbb11361aec73c8e9b1b66155c31684b9216e213c6c280410955387618590d711d62ba46c28e1c913713ac03882c909ee0c2c8b38405040e3664200867b1b761aec8bb8e9b0aae38f4319862d09de12b40b582fb025636140c1804111e2226c263811505a23eb401a88809b77080c0fc840100e20fd457588d315ce191c05c8d851c9613bc19a8473145a0a4c57185671b763d42275c2c909ee0c2c27586af1c66391c85a83390c6213bc17d91c321bf14042818ab089d70c2c16484f721ae0fd427591b91a9a370c6cf830b0cfa14042818ab1157645dc31982ff15660c3c2b38f3d0d761fc43fd87d10ed216dc1a485db215f09bc30b4e43805a020a275c2c907ea07e418584f721ae35342758dc38a062ae26cfc50314b135362818ab689d7140c55d8ab31c863d42164c30b00e205a416484eb21ae138c1818305053a0a5c6a68d9f0f3e104400b80111fae070c11e4d9fa37646e41a04d4d814202d42088011010643d2275c30b02d20b248dd900909d61abc67c913f1b4e437c187833b2386460433a8d4d157229b457485d1231219fa6a6cd4d0cea296453485d10c92367c84c4d4d8cea0c2c6a685d10cfe3a943a7918904de28b411e829322f135365588dc3143d332e0b88fbc89d70c2c0b482c9237613ac80491b919962bf457d8ab70ce6191c6a690990baa2bba665c16906160b248dc8ccb15e2) (ReplayFast.packedGroup 6 0x1d6c3cf80b500e20fd46c28d0f15b62b34187812f1e152b6e56d84fb156936165798abb13da28dc54d8af9132e0e640dc81cd1ba9343e33a8e4b1b0a343a6b7cae313c632f44c64d0f95da38744f34acd8bba2b347a48cea8fbb02bc2098085082a0084164875b0b4e1e7c05a80b70d6a190c1fa830b216a13dc81e81f91aca16f42b48aec8eb717442e78ab2863f190c14b86570c81021618f80af010a1d6c70b87dd15be2bc44f58ae909f238723eec0af0eb6385c3ee8459082e008c0108d0f061202cc1918267025e0c0a687c21321c6396c33a8d0e8fbb02bc3ad8e1711160a1472d86750fba343e6e0864b0cd21fc43dd8d0f0ba61f52687c9e512a2173c8f147dda1c6276c109801f00463ffa3adce1b1add021618f8ef5015e3bbc2098415016e1164011802100220e441c18db30426021456f8af1157213ec6d98e1d13d5021622c8db30cf60fd405b90e3016a0c2433a8085025e0c14148863923d2343c325875b0fba13f436890991e1212b41518559037205fc49b4d0f945e287c51589b509f63872042c45921c602946d98085038a343c325845921c602dc1fa91f11b663642703c1b92175343e5178a37143e28ac51689b5037214447098e070842343a6e0ca2f1c3a26d26c8c67b0cea19a43f88f2f0eb61f747b18e9a8fbb27944f68dc113cd1d6e56c8ae11b822b6a18fc31f0eb629b43578da7142233e453485690c9602bc53385cf1c76364488189be8eb70c7c0578e3b1b221abc6d38cf923a638ec73785091c7a475422c906922d21d6c322826f061e1f748148e8d95e206e44f54e6f8d5e369c1fa8e6f15be2bc457485cf09f24602737c6af1b4e33e48e98e3b0c961f742ed909a9cb713f42808ad68fbb1abc3ad8e33061e45a413786d58daa19a23acc6491f150c7e05787dd14c613f418f86bb015e1d643ee8a6f1cb614242ab84ad2151396e53183f514b213ec8c291f914d11f763ac80af0fba2b7c72d84fd0b9e19d43ca81690f7e46e44f54e5b95fe2b7c1fa8ab909f641e42ee91f48fbb1d642b385cf015e0c7c35d83f50fba142471e855702d612b473786470cce1fc43fd87d11cb539be18f86bb015e1d643ee85090aae12b457091db1d191f762e786bb07ea104c3ee86471b8239bc8fc84f71c7a155c73cc16b095a199c3fd876906a209bc8b44e6f95b62ad427d8e449b83191c2e78dc115991f762e7867515c22aec27d86d123f21fcc8bd8af88eb302bc18f86bb0cea2b645798af10eb21f742848557095a13f46aa47dd95b22acc27d8d8c8eb319f42e885d323ee2aca18fc0af23de0c7c5378a6d14ca191c0578a6309f2173c73c431f8b9e19d477783f5063e2b7c57f8ae90a2213e483b880310022bdc3d28e93225234642399187146914ee14b8306863f47cc1fa8eef0a7613f418f450f862a40a218fc5670b9e19d42de90790da2094c3f991c90da21fcc79e88030f4a1f543b085831f16187418f84d50a1e17aa18fc7dd0eb2187432584d509b60c7c73751f38b9e19d456b8ae11b5b14046c64c6d8b9e31b489a453b8b9e19d429d91f315f22b94323851109f2426440284af062a24e454a8f4f146114ee2e78ad715c22b6c6d685dd20ee14ec83c51ef815e47bc33a8eef15b22bcc5788a6715c6144427c91fb0c8e426434b84af062a24dc5498f4f145d47ee2e991f782d227928f7c3f523dd47c632f91e8a3df47bc2e791f115be2bfc574851109f241dc8fad1f915ed47c62e791f123ea47dc8fcc5cf0cea1e543df85a9223644d40db8d7ca3ef13ec27c8ab0a3eb2abc56b91f515c147c62e791f123e62be455a8ae523eb13fc72251f38b9e19d432486690fe21f443ea8acd09f22baa8f8caaf15ae2b8456d84ff230947be56c8af315e22b8c55984f90ba239128edc4fd02d13e8e7d18f289b5b173c6d68acca0ef2b347a491dea043175c3ea4ef58d5e02bc19391db0d52364477a4f998d1604bc1824ef588b2104a723c1b9036e252a719c4170706008c3578ef500e21d6c3518339067618e410980b92042185c18280d50d1610f26c8c6af015e3bd4038830b23ce42d46c88e331c8e18b419c8f9920ed476e3578309064e1aa489f84590bfe476c20b4e3b9c76104a8f6ced1226947ae0dc8ed2a3d307842d24e8b8e9e3a2a8f3c4f702d147963de8762a3c7159c0db857aa3c300c41d551df8bba193434951db8046084a8a4c2c9082614248ed8e3c9c2f0c2435e80710a1245246748e3d016e02d470b863306b23c2c17f812f23bb007c10951db8592475620b91d5210d452620b80110a12421c8a48080a3ab00448a951bb8a12155a81ec12f207a0c0a7c0c9e915de2bd45198afb037219447c050bb8366263a856c29721c60c8432b82db107a0b3a667c1b712b916ee32b82db059d02be66785bb0d5e369c67c80af215a27a45778af5146606e46cc91bb0e9942b628386af215a176c67c90bb21370fd48ea85d323b62bb484d8af0a3b7174c2b381b90b6e43648da509b8ad2426a8eac9e513d6279c2e78567213745ec84d85b6a3a728d44da8a2f1462174c2b381b9224d470e2b291278c923a7a315c2930ca218aa856c6af0eb61a8c31b862d215942ee6ce90d705de314a796cf9b1329354e1878f2c90df140457245bb999e141c20080af00e20fd46a986bb0aae38f42dd8643099233a48e190bb10de))))) (q (q (q (ReplayFast.packedGroup 6 0x42c433450b38bfa42ca942c52720d10cc61308cdc865f0cc419780b8a50706041b74e9b86123a6a8d1c17123454a0654b84af15cd49fe28887e4a4fb438c190822906dd49ee015805ca4f301ac038843aa4ef01b403884f2a45b48ac9164a5594aa177452b52758cc6129a939c63d0c6a0b42921d243146949c657b85dd15f546163319184a4df48a430b526d82b241da935c5f504b6185a934c5f50b91499e28c90b6a4cb17bc2e44e318cbe38c2928c07124a1498e29b882124c3059c18040a9813a02a4147525f859e42fc174525da45644de23c9136a4b73ff42785257816e495a12dc25b04c2172292cc27503ed3d5e0598f56a4af0294147525593b60b9a929c15d01be040a847c01f211d49461c18024a49f103c22b84a2a49b26340e68ae4a4970a241215249a2d2105a73fc44b1cfd491e2da81fca48b0e3c2075243945a12bc50c474b8e960a8a920c0fd1e6e432c91fc26903c548f6136860ca477116c1e4523985ae0b8a862c64f218936fe202843498df36fc6374f679b323d9c86252378cc641da91ac97f134e119c4c452338cc248ac320518b8bb2089a3c2c5b50f09326e64d8c792316374a918c1b304ea0882917c1b303e548b63318e30a4570a649154487890e1902914c0a3014a183264dd229193548ae14d802494f309ac0f14a7794f2177453b449d8916127408d522983e207ac64452278cc611f414d8640a13314346de4b1da1322bfa587c0fd2396128c23d83c88d331a646758b0f0a222c7279bc6631e6d4896331863f059d488e86784ca9f033e045364c9b9c32462c64d4c59807a3162910c7551029487e29784ee9e333c6477f521d839a3be290dc6110479421e4d381cd163936f66de91b0a0770c8c81d40178012005c01f8045075a0fca1ffcec5210e0ffc7664d578372355a90cc0a301420d022dbc5670b6d485e12f8340a42b0cdc79d5213866e415a908c6730cea2bf2907c3150691431e26390c6a41b148c67c4f5183723d42905c4b9218d4826193905685871ac416152078a1a15628f3d1e7044d481656f84fb1571480e19c85ff0d491aa629386a89cdf0ce473782fea4031af41b751ff888e094c7f24b05960a15ea451c65f0c8215b62b688a2a3fb0334378480f8c8e203a830c47b0ada41828fdc5d70b9e282a8fcc6af0d4d47de35786a4a3eb14cc35151f38d5e456a7e6cfcd0b7147c62eb85cf13d1333e0dc8cce8fbb06dc3ee4817902e3c728f7cd191e333c646cc45b98ace16e28f6c1b722f135ce6b982648d2f193434b51eb8cea47b28f3c73d0f85478e0dc9176a3b719dc33a8b08a0bf1e542b3905ea3af07342c551d58d5a336422f8d9c91374424151467b8cf6226a8e9c4a5094e116c29b51c98bb60c3c66c51b98ec23e6a8c3d1d70cfd461623d8640a3030fd41c98434a1bb0aec17f5077860a437418047d98ce615a483b87d907ea11cc2794e79864e39e2593c6730cea2c9a8b3c457082145263fb87cb0b1543d628690f4a2070b6486150e78cb6392a869c25b06dd42fe07e82d4a15b2a2c27f8a90a153188c151509b8c961924518509995d612bc54d50298526192c1564f819f0229927ffc27506913e062578a4e906700d44194f639dea0bfa525c6470c9619245254f4986020c0c0378ef49e0301b403783029deb0a7414f80248e6f01a439b4e7986060c0403786391cf1109e2138e4a9d370c9c1b64e798d660c9c78583031cdf099c35245c385fe170c3204e4b8d660c9c3534e3b8ad217748738cea9c6706cc1514e1d907a0c0a70dc74b1b31385e0928de1852e0cdc1804dc1852e0cdc17f4d91836636626bdc6ad22cd355e7c78f3c960b187c6ab435b8bae0d6a566c5d723d525560dc81b712a913e656684fb09f22b22566cb0509fe2b0253dc50109fa2c12132c305060209941094a01836e25623eec1b912a51e7e31e82fe882b140453d43918366268a164c29706660bfa0e2c5030a022b220b4c171224902be28887a3102a349c7998125217d02160e28085015e2b7433b8aef082a13f40b489e90372175c16490ad0fb90b2656e86770592105c1c78391140110560428aef038a02bc56e867707ea10544f481b90bae1e7c77a8e1715fa2b9c27c86d110063c243d28f0122511e7e0428aef082a27a42eb8afb015e29ac3cf8afd0d5e33e46d38f808f3f27a42eb8add0cee191c6c684f709f22b9c35d8e3d0aae39e48ea4415810a02bc56e84fd02d207160428ab70f3e27a42ec80af15ba13ec20a8391071e19dc57781b9038a2bec500c31f0fb90716042879f13d22adc2ec80af15ba13ec33b81c48fbb2804519479f815e021456e8ab709f610541c8838f0826116433b8aef1b6629ac2ea81c515f61ad43cf831f0c2e2bf4519826f03d30c5475241c58da21fcc8bd8af519f23cf457e408583d202140e28ef50b4e0c246f084f707ea2b3472541c583d2071404280af0b4e1ad48a48e5b0592105c1c78391063e0fd43ee85db1af63674187867520f2299c4f2898f0ba6361613a8ea49af741e45798a6715da28bc4f28d0f862a35ea3eec2c91c661f741fa91491cb62b3686985d31a1d1f765708af313da06e427e911a83d3071404286b50c86479c85a41c5810a02bc209841508b2008c00887dd1b660714209841500420e3c1c184590722169c18f80b7004607a42d58db30612) (ReplayFast.packedGroup 6 0x470e22f8281037e2edc2a18b8aa2db0a4c256823b1722046c152864302460b8c074864b0cd21fc43f78f2f0ea20abc1878d9923be381e703926512a139ee02080e90c5e18b434486810c8618c446b8ae915c603ec07e84a105c628b4149864b1cf60ac415781c9249a0c3c75f836f08be0a0496689e29e0f4c0c256823b1722046c02080e902461a243408643076245b407d80fd05c64b6c97b8ae915c628b4325829323860f1c73d82af061e3c1a8e1cae5249a15942c682b10f9b1b5c3e6516d895a08ec5c8849b02352e4611d84ad0d0e18b4321863122da470c5c9810b094e0fa467885ad16a216845c68b9120e62e5c5ce843d07b210845454b9196a206bc3448b91048608740f58950a3874c0c8b691c30476150c985810b18014c2e256862d0c62129c1f4930aa62304dc5ab530b99e2470c2a19307826e2d7a8b6c23b261645b45d5810b16d208d4383879d260e0f2c2588543176d45b69878029038606740df930922d94c3e01481c3033a06fc3448cf11d6208fa8b6c23b07960fbc987810b17f230045fe8543088612c48b687730f2d4c3e256930d8c5a18c4253530b895a18b43188b931716042c0df80290386067425393098d120fa43f68cf1047d4c1e6789305826e2d4a981c4ad0d0e1a042b05265836e27928e1cae3036e263211dc23b0feb190c49e423b926e24540db868704760e4c8e189390b5224ac1cc83dd07b224bc21e87f51689470e31786330d1245ec8e187ef0b9e175c749893b1232429c10585db0be20bfc49f830f19d508ee48a81b724ca24e4324823b0c523d1a932c4ad0c5e16a449584af126a11dc49f86471aae31b448c893b04164992980c6870d02155a7e0cfc111d54b362eb92cc88ef1a1c161437b8416438a003c37b08ee001a11dc5650c9219a411d87f105421eec2be52ff82ce0baa97ec3dd07be305a97dc24903a54be603e8242a5ef12b46a792f717393ab62218ead11d54bde29f854318614bd621783aca5e723ac1ba8383076a110c61452f187c22cfa977c56520f94bb61f08bf8a5d7032479352d9803a4b62974c6870d0205dc292855aa5cf1a1c34085210aad49a63179268a3d7173c8f552e58c9642c2971c53320d14b862578ae2a5bf18b4318815b02ae129296ec64311dd4b6e31986890ff9463e3168631231d4b66343800b00e210e41d652d7878e128a96ac66105ad4b4e2b585c8a3af19448eb4f879f0e48ba213c15b02aa109a968c2fd09ce170a967c2930ca20734719858b0eba1d1a1c7c38f09ca105a966c1b916090b1632085a51e720b12965c2071dd54b2664083d71c110b1613482c503c14b1e0db8b04a58b035c0c24e5187b63942916d22d00490cc622f8330a587196c29a86a6a583117c22b9082a4c3058493052bf88f2491295ec50709d93f9601b80c7048e3f926abc6470bae355a95dc66301fa129a8d8c51123614ae6282812ea56f1a2c11f52b384160c0c17f863d01c607042e64d5b8ad6499267ad2b31ab633d2776c21d01823bb295ac5ef21054ace09b8cf4a563051406686faa4e3176c93886a515fd4666359832f0d4d33de8cc912496ff33dc5bf8137169d33de09a813116a1339e6738135026233da673cce7026e357267accf5026233926adc1351ab54abe0db81b313710b060f381e305823ce2956c45722bd4aae266812ea553165432052a783e2012a952c2550f6d068e0d1826303c1071e0018005038d40d61e99034a5470e0c8b352a1807200ec158529f8812422a277c5050a3a13ba135c26b03cd3e3e28d8556960b3e3c30d8b049f1f3e3c3344e73818e39cc027529d888211b26c5cd8b0c36186487646938c921774349529b829e3dca94cc457081d4a5e31f863909494a468b485f30b8d4a3e2ed8db2a4a3140c72252018ace1efc3e792910af5477e186828924013eb601892509ecf193c7b346c384921b0a74ec64f1d3a1f92633cb210baa2b5237ac0370de923c6227916c91d711241be83b491cb037c0e0488786ee0f3c1cd483f8be217221b2c0c7009d06360628c6701d504862b590a6801319541b2818d001212b43318839008200fc1718120801323ac1b2883f105e0d9441f80090a1a01140208cbf112920fe4698171107e198c443483f9f5a196c478482b89fe1f52004c6450cce1fbc749882b06ca18d404f80450082002432f865b107e225445588b1098232fc8ef8239115a176c2e390a7104206340408362907f234c32286670ff21ed48d1482b907e0d94417880f062a198c415472788a2064439348df87ea171a45ac5c508210d96058865b015a22d462685370cbe23ac46f883906ca010401f811a86cb313432d8041007e20e408f835d0a1a18d4316836511e236f42ed85dd0d1a4a3c47248eb8caa23aa45ac0351072130445a52958cb6011402084790a5a12aa949c6af0c2d4a462dc81af03f208f2851c30b21454a3e26e85c6a51b429c105879ea5170e4c1f94e9b8d663a6a73fc50d1cfd480e35792028b6f173c2db45b98b9e16e289ac5cf2269311e0b38c46903b0c2c40e506b818241aa696c0d31a5936763568d9ca4cf141493352878cae1adc16e92868e4f161c393818a9e4f0f6c02640ed9a723b7c076428780523c9a140c287050202e2944c4fb0da1367632986a304da3672943c4c90ce139be35282671cde0c0c071812ea163)) (q (ReplayFast.packedGroup 6 0x1d265988b4910161e3c36487489eb73d6c995474982621d245c180df03962dc23a4c64305d20b8c15280f501d62cbc08b8748a65f1bbc2364b9b883a04dc5cd532d8d1209048be91e0a657190c1748b3aa2fb008c008917c9f8b00bc7e253298d0e0e94018843907060eaa993c43d16b2304c8048d15083a3052992ceeb02be0bfa991c1770ab14c860d7881ca63f14dc92d80b8a63b0f3c495531b9c8e25d298cca8b0baa1f5298bc02b00b54ab606c805e885b10b426e92aca62b01c4037806d06060c1c345863f09e533de67b8d18a4b702ac053807100da496a989c2511ee14c2e18487fc999714046654cf399e604d46ac53038dd61ddc47552f7852e1ff2979c06f00da0a5c775421b8a02086a978c07100de173296fc06f00da4b7a976c06f00da0c2c18152df86120c0a27ac47909e9416634285f120b220fa938d0db0871499633a85d12487140c3ea52398b9e47b28e1c50114c93ee6185822d04be0c140af80b89f0319f49634f758616375c1038f629baf00940968f489723082c185881d048203540414b6f8a5a405247ac5010fa9214e5f58ff117d91e763438681097a15823a4c19916f608d45cf47259f3e34521dcc3d51765098e20185c684772de45bb8b75019241fa0ebc62f0c5a1a24340849b07860f048cc80b91e0a49ac1b5923d0c2d0666131823b095a18b431883b903ae066408f83e9094d098e256918e8333098c5c884ad03324b7c64a47038f76189e3a486270af906660eb83b9095a18b4318819909670f0425343478baa2c120cccb91047604440eb8199077212b431686810c624b7c25384a50a1a0f8430b85db068e4bc45978703167a4a6c37f87070dd21e7425884b30a0236f4392806b01a642cc47a8af32266265a392cb450d0e2cb421e84211f924b345594703968a14343438643061e09b43509091165a10f42108ab923822aea1a3c1d7095a0ee4318862d094e0f0c340861707c212945c892df03321b7c02686db0dfa1c0c1a382a50e4a0aec136909101de1a1c21e8b7916d62dd45a681ef08422602392c62d0c661a2416b84779b020bfa1a3cb910c860b8c135834306ae11dc1a3470397222dbc94d80ef17d20a941ab8d168dbf03240638bf088ef1b6c37186fd0d9e4a6c5bc8b6b16de03240f78fb8868f2fa45e380c703de3dd412486de83af0ee41318b91047612b43168631231e4b7c25384a508b611dc64a86430d0216b42cc861683ab18b4319864319c60d847e89238833308ec5c883b9079600d432184ad25be18b431884a5094e116c23b85ad0b42375c38183df179e0ee41e5823b172200d43218263095a4b7c3168631094a129c22d84771bae1c0c1ef819905b20d5c1b0924303aa07bc4ca84af131907565f482a916f106661dc83cb04762e4401a864304c612b496f862d0c621294253845b08ee375c38183df0b5a16642d0858302d618cc7c082e3054a42fc187885303321c9476f80ef16f106660ea81d903ae06640f782a321ca0d1a429c257186507560c881ed03a91c0e25686310c5a098c32184a70b5a16642d08583172208ec0888b2f166a2d2c59f825710a63fc41718031054a2ccc07781910e05375e08883dd07b22d12429c1110c860b641ab924305522cf223bc4ad0d12047c06b8cf1261e016c5d5800b1bae381a1dccb910476041c082885304762e440838105167612b460080c9009a1b6c37087730f3611dc1c984b10a7a30141dc849b07e50ee632185ad0936160c1dc8bfc88ef2e4411d8107020a2cec60080c9009a1b943c986db0ee611dc0bd81570082098c2568bf925b6470c24d92ed180a14f454851c3980218bc31686810c622ff4250844325e623ac2368bff0832459c22b927090a72cec1ef8c0088ef2e4411d8107020a2cec0ab8263031202ec0698b5718020f7c02686db0dc21dcc3cd8b910476041c0828b3b07be04d42588b830a7a399c60284e909362ffc4758bfc84c72e4411d84ad02fe05dc13180fd08ed098e31684ad0c62129428684a708b6148c5c8823b231e05f40bb817f0c661a243218853238623745788a6715e602e48f791c1145e0c3c17f826305ad470e11d8b9102ee05f4256918f0c5a18c42528523094e116c286885323862c142e7926511eb18bc34088f515fa49c693580b8a4cb143431786330d121a046de85db0ffa02e493586171fae47c28e1c23b172205dc0be84ad231e18b431884a50a46129c22d850d10a6190c28c862f0d024b7456f80b909fa446c9358afa90a7190c4298af1036e2652429ce070c661a2442981b711ba470c57948538c661a244298997238702e48e0830f04060bfa8b6c64b1e62366272ec42f211111de23b86330d124c0428c8e5d20ed40ae0188f07a0560eaa1c8c955072227e274ec0fd023539ee31382a2972312b411d8b9102360104091862d0c8618c49818f071cf63a7407e82e325b628d407d84a10a1a45b418791c1064e28da8b6c963145e06dc3218a350c5a18cc344868106de470c3528a371e7a355c3f889b505fe1eec10591b514653a76256823b1722046c09193031e0e39ec8b686310c5a12b4250850d0c86265457881b701f60a4c15292db05c601040749265061e3a741938afea4cb18c431684ad0942190c4ca82a50c5e18cc344868106de470c352830105fe20840d185c71d7e49c457b81cd17a9) (ReplayFast.packedGroup 6 0x2d4c05e80630d12090401b86870c860a2c10a83cb0b5a18445db8bbd07b60f542238bb1176632a41d285a1083210e45d28d1508aa095c3738fd9027e1eda0f0c23707721bac0f083cb07b63f145d841e18dd60ee40f08237045a25fc03f802f176218445d3862f0b922ef48048447176a0de445f497f8dd601141dc81e1046e08b45d38067002a00dc343828b0506020c20c86111fe22ef421a844704a61154378813f21211bae30883b9046e2ecc1ea844303c208b45d3828b177a1bac38e8bb50b6a0df48448419101f203c236471d805e1c72375c237045a2e9c5de82530c5e17241dc8bb307aa110c0f0806700d600541418bb106ee22fc5da86eb00862e942c3907e8dd71bac22b8cdc917f106c36085b5101f1e343c083fa8dd72eec3758baf19c6021423046eb806e054c7ea43b9846e2eda0f0c23701922eda00ac2830512005406280bd17163e545a840158c86078400a83cb0c2216b4375823717622edc7e283b88dd70f2c01b8215032e2ec45db8bbd074a0f7c1ea841917722ecc24485a117762e9412b8b531202051c5c5419787961a1c317821504524ca42e48c17087a2f6c60e83d504a6304c99385a120121b9c5e48c150e5e065c923401583c20a0c1448215002a2edc60b8f95045200c45af917d047722fc6ca401583c208ec4078015172e04dc5ac4015845245f410a8031075a106400a8d9516a1005601881c3002a08a48be83ad083208546ca804d0dca1e4c375880b08da2d8c21f816101e9203e9828b8a8477078411b8bb1005e08ec38ec38325e908ee0f0823717622e2c5da804d08821b943c98c4508da2ee420c83eb074907861418289042a078411d8237176e0f6c0268f770dca1e3c38e86c117691c7611b8bb701de1e4c4058bbb03821c723c2c6110b911c760988b8084770854144828303c20e4c343843d026e2d7c5a983db045245f402686e50f26202c5b1823b08be1b045ae840f09d21bae0988b4e8d83106c94e423b8c5e2d942e4844722ce11b420d8b5c831740240c58c2883c32e2c5ce8f9507b62d447e486eb03773ddc026418b86f2107c3c240f58d120a2c7eb8fd900d63f1a079c53920aa3002077c0130032007c31686330c8618c41458283051203cc17480f501ce2dc407780b902be0b445fb81e1123e0aa45e140ef8c6618c407a80e701de0a2432180f305d232c45d58199180630040648021001a007c141818a81eb190c14480f305d2037c0dd815701e906ee5c18131172503d614480f30516060a079c283003e06ec319863101e6039c0af862d0512190c077804702aa046417182d703c6058407a86870d0215742d092230506007c0dd86330c6203cc073815f0c5a0a2432180ef008e055408c82e305ae16a40f141bb81ee32c407780f5002600647eb930d087e008400681bb176e2da411d83cb009a1b6c37286fd0f26072c2368bbb0832115c1d68bb508362ec211dc43f0c5a18c41d58bb107b63c9c372879308da106c5da845708aa12aa0ddc6330c62039c07780f50506004c00c8fd7261a0664010800d003e1b040c5c18b075610fc32186110b5a06ec11d86db009a3edc79383d517921684609423b8c8616b42c1843f0dfa1dfc11d871d078e160c317862d23d20a943f1809702a2053c2f5880f12fe0f548e3497f8c862aa40db897e8e3b160c60e8bd520fe1684613423b9eba1bf40f6900322d63db460882fb17c906ee2c18b7d16ea08ec79385a10db62dac7ae81ed22d5062e077843f0042003400f8283042a0f2c1f2804d0db61b7437286fd1eba1e4c2368419075a18442d481e303162df45bb8b6b0b0e08ea0c5c18b1792072c20d8bd308ae2f320c5c71d006e07b40c881bb0316304c1cb88510d89062e0e5818b183a30e420d845718591b0607780f50506004c00c8fd7261a0084006801f16f24cd436d86fd266e0f9461081cb1862115c2d48c2903c601a41be86c1179d4cde21f80370c860eac60b86110b5a30cc2c1907f1842115422d85a1185230c45e7815104ae348a99ac0ef00420034321804d1f6e0f2c5e783ab0b5a168460b933387a23082986c0c9018a2e7408a8c0081eb0664077804719620a245dc8d4b054a03d408f8b7b21d21f8c76f86e1261a01340648c2ea61b03bc010800d07960eac60c83db185d43a61528097011e053c0e88c0f05762f426a5c6431a954156064905481df003414582891eb603bc02d87ed07e203dc98647498982016a077cb45001a008407783ab03b30fac1db40ef8e920764144828b05062cfc0068f5b266203d400f862d0c6618445a5844701de16a40f182d31e9704541dbc199168d03be0068f5b266203d459782a50c8616b42c18f4b16820ddc1db87791dbe03ba7a5c0f50026006431686330b420b5c1e38ce28e930764144828b001a3d6c99880f5004218b4319864307960eac2d68b3f079a0f645a08b470b4243a20ecc289051600347ad933101ea2cbc1528cb1166600843218b310e920f2c1d585ad0c22050c3f18b3f0b062d2c38283cd1e962d042d08b3504ae06440ec53318c860b8c59d4749966203346588b3305120a2c0068f5b00420a0c3a486111696111c998878d08da10641d68b3f0842020c59653319696008400980190c5e18cc31882151ede04dc596822d0b922cdc129819303fa16d45a184571d9a02e427480f301cd))) (q (q (ReplayFast.packedGroup 6 0x63c01c80eb19e2019c37f83e707da1b145fe837717f11d2607785b5051203cc0c581d102d6005431686330d120a2c1688731004e090417d8b7e8e631d247ad45b580521eaa0e8c0f3002a0a240e88731265503ce0ea8643051203bc17182bb057e08540cc8b7b01e6303c075822d046e1bfc5f18bb91ede10fe0c98d2081df005414480ef166a10fc0cc8bd0887f062c5e140ef81de10fc2da4731821e2cea2dac289002a4cac07e9330887f03bc14481d1087e042c0ea443f8c8608ee17481d58332300a0e8c10d0316403c988418b8c86045c17440f5826e2d6a077c0ef002a03d45978b2d00c602fc5a286111696095c0e840f58512190c077931105d2045c0cc80f3826e2d82077c0ef045a184411d801501e6062c07a41d1888e360a0c5c027261103d611d862f0c5a190c31885a50b5a3df4079cb2f166e2d140a18067019a111c7b840ef8c2208b400a862d0c622d2c0138cf126123df200ac643051200540c5822d01e60b8c15280ef05760af407a80c50c2207540e8823b849e095c5f241d5818a00dc5df8b6b03aa2f3c5ea806702863b7c8ff41d581d62daa07ac0f30512190c17180ef057603d4152818b045a00545c78b8d049e07440648b9c81df03d4079864305120ba40ea810f01de2d9c5ca814f04760b8c1528611173a4c345d1844703c103be11d806701e6190c14482e903aa043c0c58037018a03bc5b9814504a218445bc8b7d088e3da47bb804d1e4e0f2c1ea8b751f8a2dda077c143018a005411d819300ce18cc31682890c8603cc17182e903aa043c16b8043054a062c035803701de03ac37f8edf0d8a1b841ba804d079616b430881dd0b420094017843f181a30cc610845103c110fe79383d5182508ee319862d0512190c07982e305d2075408782d701ea0a940c5822d16da2e3c07580c51dbe1b8402683cb0b5a16845f083d517b9075607a82890c8603cc17182e9008e3a7207ac2890c8603cc174818b045a01ac07786330516045408380f502ee075477541e180ce4c4a0eac6870d0204bc7c7918f03a903d6079864305120ba4083811505c60a940c5822d002a08540cc8be316f6064c87487e30dfe3dbc64a81591a42303a079c18b00d60a2c141828901ea03cc8328b71030e08ec29c86870d02300406481e11806155c82a8cdd088601145fe423b8a7210fc60080c920aa078460140f381ea062c035828b05060a2411d81091fd6055c601843f01e6062211dc18b01ea08b45ec801505160a245b88047023e064c0338037042a300498681e1031204fc0ad8159180a2fdc22282510e6234820f0c5390a9e3014222823b0db61e2c8e881e0847730140cbc151236503d65c980c5002a062c1168bd9032600dc0cb81ed178618440218c01180e111c07a86db009a3c9c1e583d504762fe207ac25300ce085439787b703fa04fc0a385b501ea301422b8bfe83c3013479383cb074a2fe20cbcb93018a062c116828b00961b943c98197083207845fc871d17fe3004220846d07960f5411dcfc517f907863088c01180e0f6c7d741978c5e42240418bf90022184460085c907b60ee43608bfe83170a240c581e10192013436d86fd032e2d5c4bf864305c60a9411d8115021e2d440758b4c847706645b0419783c203240c58015009a1b743748689035e090410a8d951f92106420e8aa905120a2c0c5821503c2032400a804d0dba1ba47e48d950db61a240d78241006e03bc11d841900c604dc09a819717362dfc5cb81c105f60e0c5d08b95077211140a985c50f6e09645d14197822a065c0cc8b88832f01bc17d81551b36065c0974aa997f22ffc1c1820b077108ee32182e9026e04d45c98db917050786321828915521a2400a81af048203bc145828900de2d7c09b8135173a2e1c17d8155025e366c60081978d0e18b431986810c860b8c08a8e8505ae3e3c7e8418b802a190c14483cb0c2216b42c1819716be30cc0c58bcf0b4230841eb8c2f18020ba408a81371739062e05e818a832f190c1e585ad0c22005414480c907be0f540cb81e10c8616b47db823b0b42308c5fe82e9022a118e09b8b988477190c5e18bd105d2045409b8b8c83c30f541ef83db0796085436d86dd0f4e1ba468a841908ce118c20e83a5182a306460984550952011424480f5099a306c09f8514832f160c5b28b5b0b422d540c5c1ed1f6e3d348b540158c86078400a818b04760f2c1ed8611032e16b211dc1e1002a08a48be818b04762d3c064861116ca111c23681bb83761e3a5a7c4191a8610640648b5908363c9c5ae86db0c221dcc31785c916ca4024223903316b508ee0c581e1002a08a48be86870c5e085411d843d169e10742108c150f0a0ee25a7c0c91b2908ee06480310475062e0f08015045245f410a818b265a00c41e583ad08322d7c373c0bd1b29062e3738015045207843438643079616b430885831ab6065c5af8be1087a30cc1e8825303163082373c1e116be085405e86e71b292aa61748c008dcf07843738b5e92ff190c1748b568dcf10640f08015045245f437383b91852107c60b46e7845218bc3c243b9a2ce021200acbb703c22d4c1dc80bd051201343728793042a365400a828b08422ec43738bb3088611c409a85391b362e02375c6431e251b9e1f083b903c22d4c05e8215074a184420c8bbd1a2a111c99743b983c2) (ReplayFast.packedGroup 6 0x15842869310a6271164207531182d633da7c8c34b1f223cf2986c5d520c94b4e1c490db109e4b4a984c66505c54bd603284d10896026a025c0bd00954ba620e84411db94b8e2c98d3ca5b30e2c76c52c595c6173c573521f926e366e2e7893a950f11e46cd921f03112a0654085cf150d3eee28c91ba84a309541288e1489573eec25552b78cbe19542d64f0b8be22dba159c53305652c0e7808f0a8def197c37b429b85362c0a959c30b25653f960338fe4a12b140484a51a1889246825b9c41b16e52e362218b8ca1431abc85052a7897a4ba293ec0bd009940161449004a4c7196c971524b80d64b623ecc64d0fb1473633991cc9cdf0ce47374287807e0a1a66bc67719ad1cd61e68734a48f115c93151778b9e45da62ac6b518a9488e186927ca3c7174c8f151798b9e45e2112c5d704493e662828f989b7f141c6df4fe1861a492a7e6c5091fc13ed62e78fcc9cf30c2473c47af8f5e3dca73bc1bf0386067495b4e7581a64222661c0d3010532e62178c42996b13a47664c6984ce171484f46f98c6e31a2348c1530d221be22ddc5bb13bf277c1eb83d3079e32e22ddc5bb196a0f741ec8cc2996b39d41ef8cb48b7716ec73b4e659f6a39928ddc6bb237509a613481e6a1270bf48498ef4a3ff0f9442750698bee3302298c53120d147de1448fd52495479e65e91e51f3506b60ee81aca3ab081c182500d8a1240328e8c56523ad473e82b8c331ed53b462b285d51da244ba8e3d1b30d7605dc0be90b30d4618b48d985090d7642d40428367087246de0179152a3671aec284855c9d0701f41ff45bb8b763a0a8bec51d1af5206e18686bd103545ae1d283ab005e3b12776c1eb1dd944ee32f84a6a1f7111c72a42d185a20b4c1348be49e473c8c15650e986420a5c861436b864e0dac725507f8a5a473a837c651055941b639481f4a0cb06dc3ca4d338a0e34ca82ec479217911b6221846c8f2b1e5433f87bf0e9e417282fc5d703721eec797905d9cf615ea828cccd0c764a7a818c8191e39407e16e90038986364a7eac1bf1f56070a740ce810b993f466e98def055235021f6c3ed0749184e309868c9f930cbc07790b29f8f166c135460b8c161a8a7dbc6491e8d0dae359836d06d60cc43524e7d88ae39f27d7c0a320d93e5606980869f1f00bc8164417887a141c20b84369f1b1afc89d4f7d8be23302620c44b18813db660884431089188604e80a7031115e636886210af13d7629085589eb73fa491e82fe9e9b1aec34646f789821bda7a5c5f11e73196c8fb4f278b4a176c11c4f258bb217544f84f1388124122755c57319993a7e014805c9d3b479c2bd4e9982ce3cea6dcc20b061609026bbc6bb1d312c562e7905e96230c9c8ea4b0393b6438c19080df1b020b5a07cc0f9052e35da090c5ef024117d62fa90309603188474f46838d0610f2469cdb9162a19245818f3b1b7226646dc8e9d1602192c6dc8a39162a0cfc47b88d3162219142eb89ef0d5e4b8c7634e9d9b724b1c5804db9962a2c447b54b158c8e2b821e2c47b078a129a588cdb90c8e192458885ef162a191c58686471342173c30f81b722ed36e62fb8db89d0b10f421c8e7d8706105a719c83d25a936e63248b030c92192c9098a3c99b701c422b8cda9b2b0c241b64d8382aa4b12662c5c9082d206e144836a8b77277c1ed8cc4890f190c32b86b91e5616ec168836b1036121a691c063048e086475042218442401c1514d218416173266fc5730422333620485cc997714045744ca98d0610d264ac63d0c6a0b3a61cc44502a61eda619c26d19bd2f6e0658bda985b033482e4c27886e3bbc283843c983b100c8414c1585c20b8c337811a8a2f150428b4b5587b62d52075c3db01d530461ea8b54980f0f7c29e905116a9013e7e0804e97ff011405c801d07912f9679c81e297b709347b44b4d87022d325ecc1471a451dee29c846a838f1dec0e383bc97ab45bc41e8306846f14f411b4b67828e2d9a5d1c44704b23da25d0c46b083212a428ac4cd0a292e6e062804c80a33d7436d8050972f0c2c1214b95a36e0ed2000c25500012e361e690329713031c9534b878b42078a5bfc0c90de92df606d8fea96e711041bc83fa96db0e2c1e44001829e0aa47b880011e4925360f8894c84f7091c10b827a96d7064c12781ed03a52d9e2228eaa96cb00fc06c80b896c7051412587b696b3019c1288f6896af05648374b558192013a228c0cf08e10eee22883ba871f115c1c74b5387c64c5a390c1eb042e1c825a8c4e91ddd2d3e2cb90fa969b0f844274aa99ffe439471949df93be32ec1ea8e7c93bf0f341e88ccc92ff24f449584af12691a662a1853d1b5d1a5634a86470d311eae2eb85d513bd1d2624784850c81168e2d1826a8e6315942c646c1976e2ec42108b52887f0c2c9924237888a41520e8c0fb023d062e33184a481df1abc96140eb8192407c36040158512005407580ef26562cc47a58015167603be0758643051203bc1748111031606645cf40ef81d62e4c0cc8823180503ae144864301d60a9417180ef262103ce364823481df0a2407582a5002a4cc4145802703321cc46a540eb82d60054144821501de0744079932b26622cbc08c82bb026e03ac59e8b2d0dfe08b411b8f6f166e10fc59940f381de16d414480f303160744344874903463e345b8824117b2)) (q (ReplayFast.packedGroup 6 0x3bd60048fac9867002461941d78012075a763c0091f713a6e0048f749d0700249194dd78012375a6d0c009263d342e004919899c700247b1428180120a02197c009065d337600490b298c7002492e4c4d801240ea5abc00924552a860048ef4953f00247a4438580120e1254ec00922592a360048fd89437002466e42eb80120baa4e6c00918c525f60048ce2921b00247eb490980124242482c009207123660048f048173002405c402580120092426c5f1041621321a6c6af0be2428418790af0699232e1878f389187002432d92630a46415c7b5920323660cec2f89091010a3b12425c0091095213641986a28c6f220431b484b8a46415c7b584bd067642cc0be85588087142402146378baa173c54644ef8be21474425884d1ff218dc41f82fb09dd230618790a0917b002488c86af0a523f5c30b85f11d0642ca455c6af0be222ac30b48afa56a16b2455c009051616b467c8f3b256a356c22b92fe914f1d0404080111d9922562eb85cf139922062f88f6a90f71abc2f88617002a16b46bb856b20b121e6963897a90d3002435792851d8d20ce8248833107d218e2b592b5258212a4207802323d121861fb937286e70c341b9485f8c7a0a5c68b85c890bb002494f812d217a102417d8e810b9640e403d87ea8e4f1c9c3398a9a8f3f082c3cf8d2087fb3f6c1fe42c38a0a0b0a393c7270cea2a5a393c72710af1abc78542ed85da356a426c5050a3a18ec31a84ed0b82212a056c5050a3a02b2425c51d21e5211e283868c8e4f1abc423884b0ec642bc393484b8cee211c31186190fe61d543348aa119b2169c187833712fa2a7478a8a1a8e4f19dc33a8a9f0e4e29449938348908f19dc33a85f1153d20e619c86090d4920ce2b892988e4f196c33b86f90cea2a7c19390a08df314b487340ad8cb642dc9299130813f14b47d940458a5a1292021c4bb058500d61ac8b56801300d400491ab10d101061bb8726802f1ef4458400980123682009c1eb166900260048839006a010c02082d90df22252004c0170026002441c4013802e02b40099295025e196c01a809f008a0104685863f094e13040c282e71d35005e00b8838904b131c1734017806a05fc00b403f8a0a3d3201ac03f006a20ca1cac443076902c6266840e807f00d41748868806b00d42608da0806b368401a8881109621a401a82dd10c2209442e8857016245ec3fd87690fee1f2c3f887bb0aca19246d08045007e005c35d816b07e60d441c9826f072a31b430b884d10be176c2f891bb0b12162c431850d108d212e43c8da110d200d416e80b1109624248c788a7002e22bc0b5830b23ce21ea425c84b10f320946d08869006a0b74482890d258e463c2eb85d510f2232c1858d771101229e01a8da11103464c004484b9b42011401f83f3072645ec3f887bb26a22362412c5a91b4100d601a88ab1102229c4608035109621a433780b1006a313428688250a46230c45e91ee916319dc94440178d763f3400b48af9aee005a004c009008a0104260919f197d023e047804c802f131c00b48ad861e3fe2455cff310d1229e9848868912b011402084c124e921a641c8da109824de2423c5871b7920ce2d58832897f12fc75a40b1912a02c42d488aa816302c4022804310d2460c42388979be6374c2c38dfc908f46bc423487d8d76185a434c869008202c40218897061e0b3443e85db0c92211c45381cd22f615948a448978bb602c402280430082225c43e82cd0df222b435090cc915b21a43ff88b0912f02c442381cd0c22460c8c64869912a16ac45740b1816222c49be919305c520be8d4863b21790d6e0f88c908163225405884c1105d02c644a85ab115e0d6c323868f016202b40228041007e0fcc626915d0b520e4c2868537114e22ac6de8c6d228a176c45691a9112d0d6e44a85ab115e011401f84b907e6463c2d48393114e22ac8a2835b112e21a41858d76a6fb16ac44a537b84220c121b5c309064e3c041b55379807e010408f53779bca19bc6f6433f867e03ba7e4cfc9065e3ce29bac41d1a294dce89a9371a1b216da9b7c4bd264533ee09a813119f54db61b38c429b6f01b46db4cf399e604dc0988ce0a6d71a043448372972b115495f40039eaa000c5ca44e589ca115c9224bd98a822f622f5c447049a17aa9b4c30b05fd4d9e33184a722ba18fc91653658882107423586ef00ed48b68c2922c8903190423fc48108fe00929b1c44708e107860a781e0a6c3141435b85190aad4d7e2b0815b0aad4d762199088a6b7348422c90a6a6b300b40e1535782fa03729aac30b041608fa9a9c12f060d22d622c88b49fcf04b424080e699a301bc6684fb180ca3ec25ecc441019a2f647f346c387aa1b0a9a8c565036e15f29a7c30905fd4d3623c84a4a697140c497506382c6055c8318f5686631a9419886a69b7f0e846df534980ce091c7b45347a3423f6e7ed88eaa68b175c13a81b51d391d0621c874108694d0e9a18acf0bb2280a9a1c5d70baa27728fdd1fb1406174c590534188b2457a897c565225d314632e851d18a14cfe2868ea2a67b1024841533b8c9a144478e4f239e460d2a742c68b1d094ce632d838105660f2299bc4c1266b03f408e4701a0d61c047b2532d8d4e4cae3da850d23454ca606b86d8a5d3030c9745327861e3d2a992c2e302394c4634586850aae) (q (ReplayFast.packedGroup 6 0x192c7c58f418b9e299a425c84b0c9619a43f8867525823ee26cfc5690bba475a425cd9f18da3d0432586690fde1d443f88f2f1096499455d90291301212e32586690ff61da41859057061e0d24137910b10954b06003905aa52b0c2c886884a9b3f367c33a864b1f16174452c4f419e82001c5714f418cea1d6c88780071e8140a618a902891eb19d447a4c6d98da24ea946c16b240d31b6636891ea5130e4c8f552838a1a46ea636c937000f192c33487f122da1fbc3a8829325421f4433a85cf0ace427463681b1221e1fa427e8006a4ff2bbc93ad253132549767979253836e3662928c13b0366089a814c64b1b321b540f59028a4873b340425233996609ac30b48cb84de18444658348a30707bc8c1522d94b20fdc531522b8d5e42d2305c5350c152a6e0568a9a91eb174c47a4129803204a228fc5050a3d34a619a8d288a4f14742935215819e4d8a900c4bb26c12c0630c8b008a2f111428b5035819a40d23cfc30b0f3d47de292936e8567196c1594aab815a2aaa7afc2fb25a13bb61248eec890f19d47af42db85b6121a7e1c0c31f853d8601b8f60917f110445f51ad8a0246b2785c2f31e15348e0608d229d3b175c74e4c078192301a87dc24d21f53b1e0358ec69cdf02cc7374f6d87aa3db258ac67516292c0633c8b0096c7032c5b14c2d828e30b228bc1470a2d375e98a8dd6a06b110c81a51afa35e27aa74dd2ed1d35338e7808ce2a3db055448451cf8526478a8e3c6bb216946be4e384af13c542ce1cc892e9b47368c85951ab89fa28aa4e6c33b067227328cfc68504793e4e35f8f92a3331afc0bf8fcca32713f4557518f82fe048a1b6cc4d06d946361859076a3070924739517d8a6a40528acc64b0c92291a58dd1a7163513ce09584f309e218fc93044f3825613ca54fc90d045210fa094c30b004200346718a9f040604a405c4f398d5e4b0c66e8f38a2932acc27d8ad881df0cec07746a98d421aa27f3c29f1fcd45162808503144544f62808a2c8a3f05e428f469188a61a42591c5d316453ace1848eb2a26347c44f285d315dd44b62818a1ea257140457150f38a02263285bc1711f350cbe197923c9397034c11f4895912a272c2e98aa6a16711e445150ad861617fe856823c867b0cf42ff91f2a01314b483a4f75a0e240247ba50af8a06260228fc51f0ab912ce26084b2928b05c44a250ad9c8608fa160c25d0581429605280b50311424e2ea85cf15a520ae2ea882a88ef0a5c23b50918a0a1a3223bc477217d35c66c08d710479416e2818ab2a0b305fc863503b8c7613b281cc0a1014a14da7fcc30d23ed38ce14b832113b6438c7338e329fe70ccc19a80b89fb70b3c169833320b53f6628387eb09da01ec23f4fd7847a4d6411f4f8f886a3e3c21c4fc9802a3d5a7dcc67b0fa93eb678785608b87170c05c4e69852e0c8473489da9ec703fc7b14f758a3244aa6cac3211b293d0627f8ab29e6b19cc7a04f158ce619d4591481782d60c3c40b432b865602e2782c30b25193bae23d88a2938b140c4e24eb3989a338a4e4c4fd13913a5e93f90d1061e05ac8ef4e8f82fe3952735c519269939862ea92509cab1aec28485609c2f173c9004de98c06181405c4d2b847e3b3c9ac4d29852e05940b08bd505ad349673382d699a318446bd4b118ca617c48508d7b02ce17c47538868917b0a3430b48b385263eda426c65b109922ae2808f8a8a4f149c45e484d8d5e213243dd13d09b521e632d90a48b731ee43e285b890bf028c7594183814a02d40c1460b8a6602e22a4c5490c16107420d8d248c17397c2108d288a9334ac735841f1cc10d3632d85330c1502b60568309064e0d3466c8fb30ca64284321885f1cf20584296854890bf0c2419392df19b23ecc3548b110ca64284901864319d2477c0ad89091fc247dc0088031082e14b428546a98d6614a4354928319b91aa614686b30d5120ce9318f048d53236466e86a88b8706042b0454989ce04bc14f85c2815b2a4c52780ad095a0d3432985a7152a25ec2a48a91036e14040b8911b23ce2a5c4e385f12142082c6bd90a720924b4c42f8eeb0c7618de47284a68a9315241a6ca93153221e454985d70b9e271c4558a96815b293c54980ad0c6e2a44280897b036e446c1a68a968c6f02b42a4c8c312f6190c54986af0a922a5c2b386370a3a14148be8cf91b4e42d42ed8a9514324b3c4e346379526152454b8a8b12f606dc5278653250a2a3c20983f70c6e271c0df807504ea34246f480d5010d18de549863715160c2c2d38a9512f606dc8ac91770f7247b43148f111432385c74b45499516293c27788330b4e271c54a897b0aca01d49a240ad949e2a4c45988b7153233443f887f90ff61ed43b480ad152221ec20c850102e2468c78f83510a9211140a9824b1ca921ee39390ad263102b65498a9919a21fc445c87271d1e02b454784fd20421f544e385cf10f62a5a056c6af0a3a13bc67c8da71e2a02b2747c727151618dc9214cd19d1e3cd450c9215152920ce2f8820b106635ea1a6c1710ca617c41a68d7b26561d9a004c00919a136de0048db69ec700249b344818012120223fc00908fd0dae004836a9e9b0024916433180120cc27a4c009239d3c5600491c69e1700248494e8180123a0266dc00919b515b6004856c9147002445145f5801217d2782c0091f91) (ReplayFast.packedGroup 6 0x218e2f788629ebf0bd47af50ad814242b27ecc09d1fb121ee27e887aa567053497a469184b21a425b3c0cd16cd22fe1bc88be8d87110c3614f0b80da3c2a763c0d51d8d44fe48c85d7126d0b0616082d6a1ff06dc8b64a2784164acc89f429b944e0a6c2fed0051fc20c9c10191df084e24242fe8db28537289c98490691efa43fc660865d06124bdc87189db1a520a6c66e8f5f19a604bc3439008a613289c332832725be0c24359865b24c620cc077836b11b20b9c0bd836ea3db18047b54a27a3da289c4cb9309157547b65138af2a15f2d1c5f981f1177141ee690935b081d289e83d90af0cca40147f08a2726f20b9c10191eca6f3347c40d8ee501a62a728f6c32113b6477c77291ec944f42bc144907b103a4dcc79e87f11e5e191c33990df26f23e2c2e785d51326494c5135379a1be191c33993711f154dce16c832110354dc63ad8aeea0f742bc8028fe126e20a2435f866504064dcc173832113b6477c661815503022424006907b22d204bc8e3851b0c6213b29b9c81b061e4a3c3ff537185121afc0bf91df061e405e80b87fe9b2b0b646ca5357a02e46c2883c30f0bb63c12857d107215e1eac96692c712b949de58092771f154c262ea92c6a15f441c8578eeb258d441e9ab8af2a10b441c84250afa15e4c229b7c39915354d9e63c83d11be54d5e82d8eeb1c8922ce0db88b29947328c57151d3926e06e448c495780aa4d5a4a7c94f12ad13c6036807109e13dd625e8f7481ff198c07f847d23a54d96061936491bf176c46f5071810a41c26a6c6691a9a3e2a646c65d214120de41b8c8d18f90b3687189db1b020b32874c2d921d10b3673382cc890715742418560835b0a640d64497892e4b529b1c17f097a4cd29b0c3eb0ac10b5619089db1cce0b529acc1cd15f14d360bf855e82470fbc1f58122a6570c9c7a5421f843e3432798cf311b214c7e35f888b0ac24d7c392c1810be9012e392804aa63305dc0be85f49f5b2204003425b8d76096c7d64e718c7218fc7384cc98c323322692cd2522dd43766c090dca62b1afc848494f8baa175c4a753098c8e19cc79e8f8b0fe2255c81085d5129d255e4ab85d913091ebe0a887aea44b403c21b44958cba489424a82d6a5ff141c18d52e7921a4b427fbd00f1fee08fa970d0db22c6172a969ce911cce129264fc98900ea256a646c837191a07ac64f52d18be24a4a945cb650235464620180b890d34a2c7da45b98b7246d234fc69f0d4221a2304c43f025d181e30486070171319e8c88c66a59f0a0c30b52c3836a43b20f2c4fd1315069e0f281a3034e20fa456d1a302e21434456834aa07f11e481f49fd8a0227f2896c00f0101335e4a28a9894170fdc66b4a03941647ac50146a78b92172c2b8840e892b11f424a8f590d4d35366a6912d0fe14b0629184bd161d4af62fa85c895a31c7c21c47ab8f562b42953c071013a1d02928d25125e149fe012840d1d0149de30d90eca4cb13f44f052518c7649da8fcc5d50cfd27562ea85d713a92b4656885d914092c5e3398677162d47d67928abc816702cc109913886830bfc1a0913985fe057c182504da272298a6e4cdc91ba20f6c63b4e718a3239c205bc0b72099462e54992e115e1455e33b8ae09dd73bac2ea85d713a13d361cc8a2e928b25145784eeb93ca17645594e8789fa2b7a4a2c399157124a64a289289ccb196c30391f49c9f4bc47a64407880e1732652c4570b950e2e1c584a699470e645584c9d81a610da645c3d11c111c5e64587169923324464e83dd07be393a64ecca307b23272648cc911949000606680009cb309748ab4e5180ea462a3a4c5930e9138c67188eeb004938de08e91649c6b38dc6444c8f80620ea2645cc8b191e0f7471a4c8b87be0f646454e419ab616b271bce2507aa38a270fc28506aa084c9a7435b86b63a1c64181ef1bd90d6e70f835b1bb9357e6418e1107aa382a655cd5f03da329e1ed8e049923394472c47178e2e324264ccdf307aa37da38bce3707b6390205fc0bf0e2d093e12782571931320605180b3030931ee63e8c81079a31ea446d371236905ce0628172900f399444688071955223644683cd194d464e39481f69cd7198c25e80fd1cd546062938e3ca25b49948c94c51866e31422dbc7bb0fa244d48c085b69f7713f456c4e838cfa3e6c13a925087ff0ffc8dd499989fa266269bcd370ada3a0a636c65d23f1001e63680071465301e2228c0698db31b400392a724fe12f48968fbb235544b6003912d24fd4a9e93f800722794a569638962a4ff001c33a8a2f0b9e46368328962a0af4b344f445798cd21fc43f987bb0af1011623c865b0089001e003864b0cd21fc4797927e9f7333c41214f39810a11e495e484b8616212c120c06f00d60902425c30b0cb6498c0779203121a4be405c412999e23222003c84b18da04a4453864b0cea001c8988f8a825331b44258f39097a14248e392951caa1aec7dd91bb0c664a9c00a92e702fa185c68b918d025204ba79cc84b1f72001c185910d0c9619a43fd87690cea443c2e792c522da05c478f8e49035e4494187826f15e64be479c4007800e44aa814c10b09453ee6814884b18da3ee4453c4bd0a1239547dd91bb02fa229c1ff50298616212c636910d1f7212f472a86bb252a46ec0bb850d0a42243430b85db1b7a29ba7dcd1c30cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46442e348d5a3d63b4c97781b9140d22f656692ef14111a6634c8e12910b100c7f9482f852e34da412ca791afe185a392c00b003a0eac93c470d866e331a303c1f91f6916de6f48c1c84c714dc7bf82628683008c71f42c3837e0a6a150c5d72585096e185820b1b7201fc03e840700d62a846719139139a181c20185ca816f0c2c105881d1b72101c035807f1542338c05b8ec683033c2c1814179858605e4003818104b63a9c357830b0416289c824833b08064b9a12dc34102f2096c0c0800705860c2c1058121221a101c52586690ff61da41508a3722da29bc0d78db9072e01fc55042a182f2292c33487f90f6a1fbc74987f10e1a0b0c20c85b7104a1c940b890971c920c5418b904d21a2325c44282a12361209633487fb0ed21fbc3a88e93145a23545728eff218a483c89285e50bc603c22dbc00714c6299428891b1220e47021a0c17904b6001c1618abb0301096e161817903021aec003850904b508ae35d85ef1ab6185c00a822b1aed096e185820b216a49a43198340830306042d4825b213619a212dc179000e096c2f892cd0d5e185c3fd8769119626c4723916c830316dc33292cd235e19b43f88f2f030116de12d81791f59147e28891a284b716dc0bc851f04b619a43fd87691aae26d44df816913c51aa6286882e8a3f191c325851e84b7096c2db8f3d0ff61da43f88f2f02f219cc33282c3000e1aa445e90210d76209472a91bb02d614346de85db0c2e09bc1a8894b24a626c2412c4c712311aa635d85a913a1096e16186bb0a1205e4003891d0bde15ac6ad861724d6068c12d8f0f0b6e12b42ae850d0912122c7934179904a05e42b385cf0cea1aa43258ff521e6443a354c5cf252905e6354882502f228dc91c89968d530b0c18483271e021afc6bb862d1c961aa43524825904a27bc519914d22d92aee283925b134127be16191050512082c9aa840721de01fc75985f31b6526f69668a0c923b19942d64825a0ae05e499585b7a59a27b228fd2cd13790db625e8f9282f33cf40bc836d0fee0c34144928f1c2d05e60bc8f3d0fe23cbc93a8a3286db209416181790a1244642db85db0ae2222c28f8741050a02147c6836d1d9a18cc0118e1e86db1af4042830919b6115c1b645b7858614240bc8f3d0fe236f42db850d23664b340bf891c8a3f147c88c85090ae2222c3a0840111b1237e8d888df225126862048d210f3e18ec42e49998416428c9ad90ef1899255628089988a4b13f428089ee82f30b0c35e8955061a1494144817913424c848b649a185121af479e87ef1d2628ac9ab8a2c8a4b211c318862f0a4925560bc88259e7a1fc433988250faa2c142808954904b3cf43f88f2f0bae06064da925312a105e60bc81810bde36ca0c0c2c302f24464284866505124c7c0c088250b5905e61618f3d0fe219cc0bc87d5157615ac4d04abb858619cc79e87f102f21f5435f866509fa27443ee8b0493a3142420487eb1df61d0406993610b5926862848f8d0c6222f4292d1a9217a176c84c4179858644644d085ef256a222c20188d902f214948d949a18586175c3328919233216b2392c1711f211c262d48d1f19023b943068db28d9b05e439246cb804204ba2bcc6730cee26820c0d1051b66206c68f85f3030230ca189c20b23590b0e1618127035e45b450f42c3824e06bc1a34127824e2acc18982c30536001c093905b0cca15e45778e45126e19d457991131f1612b48c5861d0c922bb483f83c315b24cfc7a74579824e4dc2189c2c30536001c093905b0af224dc7ba91db1a9a200430d87c50eb20c4c57745798586049c2e88aee8587049c365905b0d9a0b0c2bc875915c64c9c78f42c38d9a049c384905b0586484c3ac46cd824e1b2c3668eeb061644344e88af30d5e498c19f890d1b1d274679e87fb0ed2234e14b8396858712f43ac91ed058645647c5867715b11d667228af28d9b1b2c09386cd15c628bc0b892e5061e0c547a58af28d9b1b34775451b903a146c00a803e8a37146c5c8863d002241ea384c127126d1b3640e851b0c7a184485346cb8536049c53345798ec21d8c66487d4854312bc87d412785421b3415081270af21ac455d45798d96437c2bc46cb85421b2c366c6cd258e2602366c5cf156d1b2e1508127052e146c96689d08a3736e45c890c121462074763800d02be04bc95c935b0a36102c81d45798542049c14d8e451e7a1fec3b4829714b23bac1cbd0a31aa62072150c503024e175496692c7072e0cdc3478297053615e49b7895122de4da4851812503f2484c4c986751aca19fc3ac841f0e2a04f4150922d07ee05c456b46b1866e32321cbc5030baa391496389968627187432e85390d62314446983f721ea3a8a150d113095a37fc88984ad20fe24e2093c2a1024e43fc50f43118b0616b2150c5d5258e049e4c085030baa0c4458281b1259a0a6c33282e31c8a15e41cb82a112c6192c88786690cee2cac3f787512542049c4c6899713162544358917286230a6c4b841278c9619a43fd87690fe21c3472490971e3e1b34365831306221b3c38481271eca42522bcc5790c36186483e49f9958617644fc530987322a526c5ce45127d35566aa8ccf1b154bd6621908907e54606859892a917b4b3493246c38a1246022b7c1ef0d8506b62b781ac8a3f1afc28f45718d7a22f2203c571080d) (ReplayFast.packedGroup 6 0x344a639c1371a252e460688d131647035c587c1371b612b5617d8d74959f0f741eb8e2315472d347124a0998d238524e5c1331ae901de03b821912630bec70a48b9891a351a445cc891c5238d41ed8d3d1c4521be8f28cbc8d9b12b4332907f0d9a24e241fc275036619f43f887fb0e7220fc11346cd895a41fc6ff897e8aff0cf405c418389ee060c89581791976435c2bf90f3030644ac0bc8cbb227a494c3a687bf197a169c4374183a25613dc0c190d719763e0487941838afe1b340c1886f21e609d40d9912b0aca32f474e87c3107f1da409b8f9a8307060c366c3092385060e0c1857f861628220c1d0f30cc219f489592c71976140413a905f0e521d84917834903920c3c49a82dd198d039e0c18faf1b6e3fac0734557a11645d423f447d98ca491c2e543a78c7a3d2c17b883e857304b493f41e9897a3a3a0dec67303d1062e49b81791279040e25084a308fa402a00bc103048246ec1d291bb0d7609042ac8557002e049c9948e43035e141498085bb109e12a40de817d08f645b4497891f0a920ae40c541bd8ab246ec35d85570d16005c120812726520e9c2dd85050952213c01180110b32117472181af0cca3d240de854922da24bc5878a1e837b18440de89cb1fd24c6436682e8874f002c00e83a7109e16ea081c2411172176c35d85570a0a090400b91bb024e06bc54585590afe17440568a930ace22341fb8da91545005e12086bb0aae1a2c8dd85592602176c44581af002e4ca408186111f1206fc4e581f9152616e42bfca97263224aa081c3a5020616ea00bd1bb15721aec8dd824115e2335c44581af0aae14142ea8a9915be005c2bf912f15f617bc57b488b91162bc42ac91bb0482222c54c8cd7074a24c44ca81b71be2380c70285ad05d20f4c1ef8599022231f2498c55902fe24f2445c2410d76155c282868b0ab24c040818e951b26128c31f847d020e399c7ac83008207213c6c98655004211ec252810702ae0ae4081424195aa222c8dd86bb0aae141412093410ab239d449881270d1614e456782430b562d341f78e8d190a383c7068e1308924152567c559164605f40bf8acf20892b562ac86bb0aae46ec1208e75164605fc498868b0c22049c12185ab1d1a34346f68c9f14da09d44f5488ba3761aec2ab850504824d042ac8e75164624c4093868b11162b3c09385390b562d341f78e8d1cfe31f482a8e08959f156435d85572376090473a89310d162b3a445c3cb0a7212d43cb8773032e23ac4458acf8c22090a445c5ab1d1a37d40838d4484831564591817d26461aec2ab91bb1262049c28284f70d1614e412085ab07e64bd4088861104863a346f98dfb1be2222c6fc424182fa049c22e8acf0482243405c826713952b3e254845d02fa05fc7ca85ab1d1a23bc98c80b904ce2e44567911b15a92e462a482c905c52c8e8dd8931024e16ac49e49318c221aec2ab868b237615647c48341037e16ac2d48d431396067445a8fa9038600a41f9845d12624c64991817d19ba3fa2498d3551fd2482490982e9000e1524498488b879e23c43bc879b096921f627492988c6b18ec31e80e68817019c820437b86f6102c63a83d318ed102e1ea83d71ba10dee6e58c7307be373216ac9db21c6083c14b930b06f61af47be81bf05aa1714205863511160a3446c8db70256365443e829b2366396c49f913f1c8921f635e840b21c6083c4ed82d50b8a222c1468db71b2a0b6c49e4635a6160c24930882111b221f2205c2d513b602d422a845708163c9a16ac30921c6084414b92b517220dec0df86bd13b60c8416d82d50c5e18d464a82d705b2399c4238f8c85ab0c24871829706f606fc35e820f2616276c19082db0b8e17cc16a812b11b202e41b78b2312121fac7c6c29b12790b5618490e304220a5c95a8b9105a9333e6678af2964705ec6ca4a059e2a47048898b2314093e1e3f58ec520713a2e33f8e8b1f153dfe26193348fcb193c15692210fc93dd60e68e819b2209d47c34a53861e281a4ccc30904160a2480293551fae32c41a0802d03420a7477b8e8126b626648bf4a1d943a294c67b8aaa9abf357c7b2d2c907be0f4c63e4de79bce0f5c6f64eaf81ae3aba793ce671d224332785c30b041640f2776c2e10cae0ba276cc673127d0b0631a863d058249ca763caa1060d3a8e3208ecf01c63bd272cd0730c2d390e0698e42996732cc2cf8e588ddf1bbc2364e4783223bb40f592fa9387391c98d81b3138539a625384a308f240e2724c3ef24f538fe85d89e4905f4bdc4174e1f8bde16b24fcc4931db127564ea89f89c2f430431e8d209bd31fc43f787a11d26237a6dac0c126912036220841b1019363e068843688db0f342364d63809a4bac0628db49aa705640ad8fb29a9b3f1c30b4d37a4da45ba059c0b3025e0992135c26904d6336267dd3671be133b6712844f1c59339e2e2860c999301fc21e4c8d99f633b46b14c81a47e29e466c4c5199ce0d8c1e78cb6989b24241214b919b0248fc17f49cb939617fa586ccf1086d209633986771619066e0cd882496570c2c6f04acd87ea3a02561c501134d0b3619082cd0cc239a2525c07d01b9282628089e285b70a5c190830905b527be2eb89ee940f0a5c85149ef837243b24e8ce011c060f5463d470d8cba1c324e6d309156926c614b83372145247695e85f5041e)) (q (ReplayFast.packedGroup 6 0x8643b587931ba6385480d909f1c5e16bc2e28b731c4d06ee0ff809d014a001405181371b62286c70c8b91191216740dd86e68777110471341ff813a029400280a3026e36c450d8e191722322403180370a1a167471480bb0832107421184250842389c7118383254621f42d78d7503fe38bc223824d24fa1b6c3bf87b70bd2179c0a5869683ff10640028e29083a389c2108e2307064a8c2d7809d014a028c09b8db1143638645c884711c2a091c10c81ff0e5e3f0c6a18c9a84e3126c6a3407784e2344c5918076873b1214235407784e2344c71480771c4a00142ce80a50142028c04e83bb1b62153c50d839d046611b471183eb0822389c0568537099a4d1a236ce29017611b4242c78f0eee2e32119ce191ba608cc7cf906a88230e0c1f591e0873b02740528005014601dc7128271077636c450d8d131c52106420e84211c4e388c1c184111eee0e741194411883200141388d131c52107471384211c460e0c43e8d752546139404e80a5014601dc71283bb1b62286c70c8443007a2f0c245848d0c82351c2e081491a6238ba1ddcc8901da38a2138ce29000a01dc71280d11912034c6d880ed891a03b46a3414d81a23224712859d0176013436d8e29012f1dcc5c640778912001671480a5178638b403b853d1c56001471283e5091e121496c40058142028c0528e291c5a15046d889091a26035c64480db1c3214f4715859d012e389c0a68419084200147118e2f070609341388e7319360e761f58c8e84e338a42108e231c3206ee10a821d0432374c70a80311f49053604b8e270142028c0528e290a8236c44848d1300c6035c644803701b63864222859d029a085410e82191ba63854634909f1c5e16bc12690fb1a5e144c8118790829b028405180a51c5215046d889091a26035c64484450b3a02ec9978d14812f38a42a08db101b6386405080a3014a242468980d7191211142ce837d012e4c0c9ba40979c5210742ce80bb0146085410e82191ba6385484f85af101d01de7148e2d088a167403b8e25012e344c1dd8db101ae036c6448e19029a389c20e888b26ca09c46a4414d81ae322406d8e19037638a4222859d017600142358d490f1a326c3748d15042a0864504400581b6386406b8c891c5211142ce80a5083210842388e231c2a0e0c20885af000a0e7439940058432091c01e81fd21d6063c0028dd31dea19ac6da814d02a235d406f8d468777018c01e8e290b3a2d9c1dd8c8901b2386412582471c42385417d89ca88e3106421088b50706388a1ddc1471c5211142ce80bb014a0ed43c787a908d6106420e84211c4e388c28a915e876b16741cecf7724f906ee71781bb1c32036c6d8803d0b3a38a41ce880b0f1e1e2c1da87a70bca145a1dac59d0eee0eea1cecdb100c638a42ce8b668377018c01e8e290b3a093490a8b670f1e36c47bb80d710a9025e03b8e25007a38b42ce8e2901aa034c70c8db1012e389c03481bb1c5e09345b341bb9c4e0df40698db101aa38640688c89007a38a4716859d0bb60e740dd8e22873b1114406841b1a921e3c3c68bd903e21dc43c08247073a16e45b941bb9c4e0df40698db1028e035470c803d1c5211142ce80bb037638543359348837700bc71380d501a238a40dd8fa70467322464d8c1083770df471484450b3a211204bc0d31b62051c06a8e19007a38a4222859d0176025c36d86e51eee1dcc3c99349037611ac90a8e1506ea106445a8e2e812f38a4222859d0176025c23841bb8b3a38a422283b4812f034c6d8803d1c5211142ce878f0f161ddc04b8c6b1859025e06a8e1901a2322471480a51786092c12682471c4238bc70a85c5012e1044669837522a208cc3f3869d0b063d6a04bc0d51c32091c70a824d1c5e034464488bb1c5101de7148e2d088a01dc0dd8e270712025c68980d101aa322470c824d048e026c7178e150f1e22d47bb88bb80fa10bc6348e2319362d5204bce2d00ee025c228cb231911025e0dd8e27012e38a4222859d0176114436d86e50f4e1e4c5d044518b3a49f20ddce29088a16740dd878f0f1a3ddc3c084511c32035406c8d1310ab49f464444519c52092c12682471c4238bc70a88bb10aa134456a41bb8b3a38a405d846b083a344c06a84511c3101de7148e2d088a01dc68980d1013632242ce80bb03751a462488e2a8137167471480bb08e101de7148e2d088a167405d806300ee351c01c8151013501de0318e291c5a111405d80a5014602743488db101ae2df46448e19006e32547d88c391aea38846448e190b3a38a405d927d0dba1b94374879318fa01da64ac59d1c5202ec3c5846b18fb48542108e2f11772d34711488b991200dc70c80631c5211142ce80bb083a4d9423582190f1638547d88c391aea0bec71046919c5a051c0318e29088a167405d888b01371edc04d878b099a11ac20c841d0d21222e0b5859d006e32241f488bb092215622cece290b3a38ac1ef8c9e8d2312a4713459d98fa02942ce85991722222a2cecc7d014a2f0c64a8cbb1c4634f41c092e30b061d242ce8491090a351c5c886911c32035406d8c768d2302743488d13005e2a82348ce291c5e09341378e2d02a200e422380bb014a2f0c03191550d221eb471085e70b5e0bdc70a911d1a4634d47518c9a997738a41ed8c9f9722322264ac48918fb2e4471a4c77961e) (ReplayFast.packedGroup 6 0x388c71484191c56052404b8e2480af351c02b8db08293021c03b8d1303fa01fc2178431011a35d41c48e231c5638a41ec841900ca00145e181311b62056c2a581051a8e00e40a483e90fda213c70c90fb1c5d07f603b8d13010e10bc7118e29083200140408e2b07b2009c0168c891ba64bac36e876f1ea20e7a043c0771a260014043820f1c4602346ba80771a26001410a82ef0022009c01691671912374c2d781311b62336c12282051c2a064c0fe87331eee0ed69758e2885df01dc68980050105083e03b809b1a25025e04b8886811b01dc6898071000a0234716845702c202e40e0801f001a00840718081196a428c101830b04be3f5a073c7710f1e40d2046c0771a2638a411b80271c5614f42228071000a310c20c842f1c460f64046846b0f1e1ddc36487710f3223c40e5839b073e12dc7128d4706ea05e422a849f16ae3f6a046ce291c5601dc68983f5046e310c2178e2307b2106438f853d088a0494046808b019a033c6d88e19076a08b47a98d471c2a374c0c987af08ea21ea03bcb0f00ee0eec11b8e2d09d2322471580e71c4a0f5c0ad8457017a38a474888e51dc60bbc6a340e7877608dc716815b000a336c22b8071071204d46ba84e916a23a4409788e5001a038c107811f1d66039a1ddc3bb0822115403980051c5204d46ba8155076a36dc6a383e71c5a453c5a884e90d063adc76b88390a6d0f9e061844507cd10460028b52877738ac7128e2907a60eea02cce2b000a041402c802b263a388a1ddce251c5638a406181351aea0ed46a382ef082238b429e83ba882313a422b84e71dc50bbe2218005178614e41dd8e2d19b615442a682450006053c34682ef1c410eee22181971fa50ed60aa88e51d923af406f92b9219108de7158c89046e38a2163cfc1009907fe24481091c59047624d811c821312441da409b800a397201ac3eb006a026c24484911c5a351c0a88f731dbe1b8493e82c7191100d671480350776322201ac1371b6201dc1c18e2503fe030c02686e50f261b6c2088d4702ba1234716803d00c601c40028109006a116405c8c33048a30e471040359c4a110c061804d0db600f40318e2f006a388412c8c38806b030c02686e50f263ddc01a8e19242a34c405685131259104669c8edf0886404c0e58d751c5a3f2c43e43bba1aa344c06181ff0706389422180050056016416383bb020a2c3a1ddce2500e200146a384a322ba047422b8cdb048a000c625814f1aea388465a8a9d18661722163ceb9161d07fe71283d31c6a38ac65c8eb918ed026e1e5800501360eec163409b9c5a026c1e583a507961154002842f1c52344c061844507ce351c98b81fe87cf018c00281511eaa09146db8b0e81370f2c6ba83a5085e026a1ddc489046638aa1dac1cb1a8d0ece0ad81611b620da60988d7480bf0f9c089805e85fb4bac7df880c858f4c5c644423387be38a210cc419085e0eec23541ff9c5232241ef86911c6906ee25484a0829b106420f8c431a25052e22f80b882670f8471240eda5d6106c1bc91a50db9012e10e804a81c3152c38f4097812e1db205fc0050aaa388c24883f11de20ecc71291651ba63864689821d0e6902768078d1280ef04d46ba4005800a35d403b809b826a344a03bc0051aea034c0988db0800b38a403b8e2d088a001417c8e2105fa054c70a809b1a26034406a80d3191238646d88fe50a820d1438d81728137001417c8e2105fa385403b8e2d02a638a422280bb0136386406c8c89006e0ed45ac409b800a0bf470a806705f2388412880771c5a054c137821908a238a403b8e2d088a001431e86390c7e167405d8bc3008e00dc5bf92e91dba326c71384211d46388a03bce2900ee388c5c88c8925d61b6c3b986fd171a389424d8d47017e4a6c71040779c5201dc2238443154638ba03bc0051c5201dc04d8e2b091212347128d471722322469c8edf0139026e5c884ad00ee0014644809b01da351c16380e11a7d03b671484ad013636c405f87070f26311205fc09d0009026e002859d014a028405189091a2649f436d87730dfa026c6a3809da0260be46ba409b800a18f42ce8e29014a0b1c070849b209e38940bd839511d6486468b83751c4e0bdc62d8cc480ef001431e86390c7e167471480a5014602745e18e2100ee344c04d8db101ae286c6448e19049602fc0a5814f1aea351c24d8e2524fa1b6c3b9839511d60dd4713887d1d46106411940bf9912018c002859d01761bd464d819f0bd9026e710859d017605ac0a2809b1912036470c8369049602fc7158489091a38940018d46817f026c64480d91c320d14125814500ee344c2ce8e290a86018c05f88a11126255c416409b828a01dc6898063000a167405d803717361b6c3db825102660bf46ba40778b3a38a405d80d101aa034c6448e191b620d140a2809b00ee38aa04dc48901da389203bc5431ef22e6a002ce29000a06ec689809b1c4601dc5e18447088611047178e251c4e124c24c842f228d01de0dd8d1300ee38ac5c88c8901a636c4714854320a9026e03b8e2b172232240dd8d1301a636c4714854301aa3864002859d029a358c37086e50e361e4c90a8e2f013602640b98343068a38843508c49243106ee0dd8e2303fe02740528005014604dc6d88a1b1c322e4464480771c561674714927d0dce1b6c3728215043a))) (q (q (ReplayFast.packedGroup 6 0x107473a8d12806b00e401a8d470006389c712808111d6015c37f8781234213340438e2d09a235d40138db102aa0f2c097800d21e2023a043ce250006389c1be84491a8e00d404083bd00ae1bfc3c083fb0ad216bc8d084cd0e0a0dc42c188eb004e36c4002815b010e002470a80970132388404d8d75025e0034010830919c5026e1a185db0006389c5e284d3202219441538fdc8133117c350923c810f38940018e2706fa11246a3803501020ef402b86ff0f020fec2b491a10e0a0dc447583cb007200f40348005178a38bc88e85df0b0a16c42ee86d91ba61b140ca8087099e35d204bc0271b62056c0028096810f009c6d8815b000a0bec710814f010e025e0c4854f011f38a41e98e2a810f0d0c18e40578006389c7128d47006a020447583cb06fa112401c803d00d200140e59013253638b46ba8e210db2374c02b83fb0f061b1c0c9893080af001403689050006015a040c0031c4e0df422480050eea1de43c08edf07f6072c809929b1c5a35d4710806d120a015e17d911c8073351c71280031c4e322471a88eb0ef21df476f86e5011e3dca01ace290832000c71380271b62107420d8d131cea388a013c005026e344c02b8e23004e10648444027826e344c01c8027006e04a2013c0271c5203340018e270896051c03480871ed21bcc7b781311aea020401a80968103015c7118e29019a000c71380270896051c03483810102025e7aa8d468103001409b8d1300ae388c0178081042a01ac06f8e67004a3a6c17d818f03f63852043c1371a26015c71180871a8e025c01a8b4d1c5e09341298e190fb6385201ac039026e344c7148e25013238d41e9803522c902660018e2706fa1ddc1ca8e28812f009c7148541019a000c713878f1d81021e0138e290a8203340018e27089611bc079878e80af00e409b8d13004e38a42a080031c4e0bf40944039804e38a42a080cd0006389c22583cb0072388c1bc841b08d61e3c3b8839a807304cc1e581371a26009c7148541019a000c713800506fa015c71183950eee00e202bc0031c4e0df40138e290a820334225841b08d61e3c3bb839480731e3c05e4035821a38aa013c0031c4e009c2208e28804f015c71780351c56009c56781491911009e02b8e2f010e38840a28e2d0006389c0348005004e3224062809704a20ecc004402780ae38bc0438e211c5a00140738039004e0944004816106d100e6716803d1c4a00e413840279c5a015c717845f010e38840a280031c4e01a40028f830d9e04dc689806b004e04c40408d75042a058405c82611c320d1413e4097806e026202bcc73006a38ac716816b012e08cc64480571c51025e0438e2104b205140018e2700d2025c64480370135025e04b8e23010e388412c80351c5638b40b5809d1c4a00f471480031c4e01a400280cd0a864ac43c980bd8432422204ec3e3093638da04bc0871c4209640a280351c56000c7138069013a322405e80391a8e04dc689811d012e000c713837907361db43b583f9099a04c47338d74817b000c7138069006a38ac0438e21028a096404e8c89017a0526639811d879633c205ec0351c56021c71080bd01cf033471440bd8006389c034814504b2027464483791ed21dc40a6839a813b00dc1ee809b818a02667a28b9a812f10646214087806a38ac7148543010e41546444087826e344c01a8e2b1c52150c0668e2d02d6000c7138057012e38940438e230836039c04c408787de021a04cc41b110d021e09b8086812f001403589051c5e059c0018e2708b6025c05c82eb048a097c70a8e19242a1e4445f87ad1c46179c1c083e3205d015e71583cb07a6459408e8e24806b38b42448057006a04dc0438e34812f000c0028c4702ce0bac88e408d90122d8c39f408799e2344a01ace2d0912389400180351c4d015e2448e250006389c1e58035891a23ac04c8d468007021c6d88c73012e38a40438db1000638b42a08445019a106404690008007000c712848900ad000e0438db1012e38a420c80351c46000c6ba8065028202f404e809b00e2001412280b902ce388412c8251049638bc70c85c5045a44b410940bd879a110c01e91fc8007027404d8e29006a388c1e68443010e36c4066805700e200140b080b9048a12346a381430005027604b8e29006a388c1e68443010e36c406684191c5a15041ce409b812e38a401a8e23079a110c0438db1019a106422b84011c5a150423581310f1635d40cb8e671a8d02667708234812f38a401a8e2318863224975808d0db5021e71480351c46015c04686db25d632240898086811b00d471180570ee61bf45c681ff1c49021e04e80351c46015c0438113011a389471480c308422e3422183cd026a1ddc6ba878f0ef6360a046c087000a017c02b408780c6015c0028c89017a04d46ba808708aa0e2424484911b6e38b46a3824502a23d5422991ff1c5d021e64480351c46015c7129121009a1b6c3b986fd206602646768f73117101de1e6844303961c1c3be9032806b015c04d80351a25015e03b8d13012e009c0438e2d011a35d47158005010610bc7148e2307b214f425887970dfa072c0988056812f021c11b8e2c810f02346ba80771a2638ac0028bc3010e106421784311c52388c0fe809719124bac36e876f0262221c6d88e2502b6152c24d811e812f021c03b8d13085e) (ReplayFast.packedGroup 6 0x1445b5415782ae2efc5e58b35042e0f544a6415783d6064412481d30e461d0c13f827b171e2cdc5ee8bdf02da1b4a0a6cbb716662ea45d9856f1749052634482f3070904ce346863305fd04a6283840924a241447558f130b9a172c15c812b0c7617d4276807b1f0d048e21c8741023b03549374105950a29fc20a91ea81cf1a24319830480df039c20480850a5e041418482f10d12039c20480f3010a0e3c0728405080213ac0378213001e06ac0d4811d0d3638e208ec0b90a0e185c50d8b6501aa10f41c983ab0b524d842d5818318a644dc24e80071db2251c8fd88bc820b039c204850701e6314c28380e708120394079868d010a100486b838f080a0fd4933863304ca003c106806f24c20c04175830f0a1a04742b8861720ee286c06a8105087a47041d58ff107d6047e95d893e823b18cc132800f0bb63fa42d483ab087a454c0c1863306020c3c08287ff163a28146aa90790bae2832082ce8d170204c45c540f389d20212073c50701ce1a3417a8ffa81cf039c3f540ed83322ee2073c631211604b4072850709da190c0378741086a028c05280d500f6039c95a8211023a0092073c6170426008c1d585a90a5a3fa2072c5070616039c07284f301da1a3400a80f3048608f403e80090c2d03ce0728507061603b434680e701e608c43f540f3802a18cc185910d047e4da403e89050c2d03b618580f30d02039428386af0d76496c3f584f301ce0414486823d00fe03b4273811f0cbe34aa08fc5070616435c35d86af0d7a03cc07287eb00fa13cc07381051b420b240c482e30b5a10d4091818a823b36fc2d6410d85962f92084ca8902e22c7a082c50701ca14aa079c0e50a0e1abc35d925b0fd60c2c279807d040614ac05c40ed8616422c31f91d508fd0396073830b0a0e13a420080ed01ca03cc34640e5861618cc00a926122de0c14175807d01c903ce20080e700e203cc297890c81e703b420280e709d201c4283830b01e63bdc0128ef5199103ce1858243233e01fc103802481db039c202840109d201c4185801f001a0a7c6eb9261060a0bac486807d1962090a073c50709e2268479c40e5861608fc121843d040e3bd2070c1af0b71030e16c9362817f05c48a5866d061e4cb43fc40bd866e0a5c9a9409d839a000a04dd2571eae2a3204bd2bf037502062848f9680bf2b8c04e898d036e026c047864300be278c0c186b5010202f45739177236a18a43dc8f11216a2cac6d3812509be025a05ec09b00be26c44f14081811e263454880810b4e2b9402f89e3036e026c0c18aeb0ce6446c7688ae715620a5c185820b140e2aec86082c9204a11f478584071cce039497090cc8103020404dc05f13c6023c51680c3061a02fc9268289013608f40d180bd0005030e04785a715c628b44c680c324ba1d4a061cae314ca28b402f89e3131a2b9414981b722f2030c90e8ae7061e2bac1d390a281872b94926906e817f169c04740bd85be24d204dc08f05b6026c49a409d8b56023a04dca2d249a324c04782df0005023e5718ae902f2021e574805f13c6060c0438ae70cea0c2c0478aeb0cba0cdc6f08dc1024a07e49628f8b2226200c30d861d0c921e9424385db0d9a1aac04bd0fd15ad023e0438ae903064b14722408795d20204532805f13c6235c0c189b10416281c575830f1e7a39143ff87fb0bb61da42e5834915c609bc2ea9355156201f4442408180be278c9b9893480bf060c4c68ae30bae06d402f927715d1017e02f8a6501020b6c516408195c626340da85d71b221d343df85a721c22b9202fc05f145a0204574864b1e622632040c98d04ea017c51682150b4e2b8c572924d036a447c6b7405f931a017c57386b115d619cc0d9818301021e5457140818bae2b8a02fc6750ba6017c4c681830b4e2b9457185692585017e0c18ae91b1a2bac7c583371e761924572405987be37aa02bc509024d00e662e8d6703de35a201ac9ad0cea332c4d340198032007c7b14027932e4d6451b4005814e058431a80248007009c6d88005083200d47118e29000600e4713400580b2322400283cb1c52032402686e50f26000c94e8e26806b00141e580591912000c71380ed1c51001602c8c89000a388c01a83db1c5100d602b8e2d000a388c02c8c89006a017c0848edf0dc20ed202fc0051c46000c713805f083638a202fc0051c4624ac02c811f01ee07440018e2700ae38b4225837907361db43b583f9188213340978d7480af00147118059191200d424d8489023e38ac1ee892a800b01646448037006a009c6d880031c4e01a40028b4d1c5e113471480c900ae12242488e2d1a8e04240a886ff0d921cdc5d1840b0dd209141268e211c2a38641ac828f042a08b49ba8d1280af38a40018e27006a2d34717844d00b2322471583df00be38b429e805680bf016402f8035004e36c4002815b0936047c0c2405f874a000c7628fc50069016601a8411006a0fa471180031c4e38a420d80591c560f645868a8a80b300d40138db1000a017a01ac0351c4a009c6d880031c4e38a402c8ebd191238d406482c680b338a40138db1006a055c71280031c4e00145e18539010204140438d130186107475683cb017e0162043cc4301c210cc9b640819c52000c7138e250892322471a8057804e36c40018e2701920bf40268e230dca1e4c23584190073)) (q (ReplayFast.packedGroup 6 0xc3c19b893f240e3c72130c6430a121adc85a4259861a02044958915125e064416d891e827704ec9a242538f7606dc3134251a16624da122cc9b122908de2eb8794846b05c44af418b83160ee200cc00d003108ce16e8f7e815702ac2db422d9c92489210cc4bf0159085e3018c1c841f0724655420d8d7e170a102c26d259d080e294869e83ff11ec1c541fd856e43720fdc2d51c65078632583150da9074e14e8fd683a332c409741bba10e29120d6cff3140d06ae0c186d08353498c35785f122fa4b9a0cbcc9918f10656300881e832706dc13a905f232506461cc85d5036e4714929418f89de1474838418b80a2490a0abc6ad063e0cdc14b8494829b1acc8cb414985aa05e2096c46708561f048974129852e349208fc68b05fe0c0c14f92b8823b484c003410d8a1242d2082c6bb0a9a005c30b40f3864a4652072d257252102962a9854d002d014607280510d0a04340528105001e0a5c13280f3006b141c01a8434821b00d477d410581ca00d428380a5020a1d0402886bb0d5e0294008800f0d6a1af40038b2701ca1a140c18085196a099414891fb0da23c2474682a2820b01ec21e40a5806a014465480510d761abc35e86850d0203940a64035821a141c83a803501ca014435d8507021a1d0405287eb005e1a14279818307261abc92d86bd0d6a1a040ab8ffd1542338c6eb8479025a08446bc8da30cc6001c57b8b2723f620049778e930f8a2c9471d8b20806b039402886bb0a0e04343a087eb005e04141d8818307261abc92d86bd0d6a0c3c90c811d0a1a055c23c885d075600d41f591c1023d04762839075021b0144307810507621aec07286af0d7a1ad43428681081210140a6800f074616b40428cb5071e099431c863d0b4a0b1470e410580a21aec0c1839301ca1af435a86850a0e1854307810d001e004401883a3005e16b421c933d010a32d41328297000e04741718e8d1406041413a8de4821b043482e80850a0e41d4086c12900a2185407286bb0a0e1abc92d86bd0d6a1a14340814909e61d040528ffd025a055c0128cdf0219055e02886af0d76141c34280e50d021af40a484f30e8202947fe812d08f2028c30786b500460e041d083870b5a4adc41791e8821b141c3428681029213cc3a080a51ffa04b423c818324b62a8401288a31a7a0434671883d033a35e441b8663000e2bdc4bc89af12b626b4687896c821b141c3a080a51a7a11e40519219226e198c08681a11f1e20dc1f592bb122904a602880e50d76141c357925b0d7a1a14340871f087210240948084829b02140a4c50724b604a2099c1df1fe6497a094c4790a5e10242028cb5154248dc6b94035a3f6280c59381051b0a00d2028c05101ca06fa08ec007132901be02f8171137d0146037812900a210140428cb5071e039c08e8133052e14ec165833325520432099c0e7010a0e3c6598d4c823b01bc0948051010a14b4072806f025204cc2838051010a101465a80e719d2047493389c3199e14340918cf702734abc4b1411d8a0e01bc0948051010a101465a80e701ca0e3c286853b023a0c3c19b843d199e47040a68e8c8267141c09c80e500de04a4099814900a202142028cb50a7610f42008ff301ce33a41c7814d02ae16a41f583e122c24aec17488971271055e283806f025203940288405010a32d41c780e7029214ec09c843d029a0a5c2d68b4f0c2e419c679414d852e16ac32b831f0b4e15d4007902c829304e4283806f025201440428405196a039c674840101ca04cc21e81571a2e0c1c763829f005605240a682e31ad604d4681414d8b4e14b4306926710bd05263088d17029203740a6415796de185c283806f025201440428405196a039c67480e502ae486461d41578a0e04e421e861700de04a40288085080a32d40738ce907ea039409983071d8e0a7c1d1815701b633ca0abc2910a0e10f430b907304de14340a6818b05c630540ab85a70cde05ac9388d5f1439062e7e88df71bde377c6fe8d4118f2032422381e082af0b8c2d3866f24e2357c0c5818f233628620a6c49b209e39c45438cf2827304e4283806f025201440428405196a039c674850d08020394217871f023a05340c8861701aa30ec18382910c7a1464246849b03063afc0ab419181ca04a438f850701ce33a428681331a2e0c1c763829100f602e428c848d093617ec0c181578b760fcc39388950f2a1b445558aa50fb22a9a08ec05100de04a40428405196a039c20080e502660a5c29d83371fe6047403d80d5035a198424085910c2d0536072806f02521c7c02881390a0e02142028cb501ce33a40ab80d518760c1c148814d182a3f4408c892322ee24820a6c405196a05320c7ca55111a295a0c5c9cf23c62ab20abc0e500de04a438f80510272141c0428405196a039c67481330c2e345c763807b029205369338188829330547e88c9b0232244a09cc06f02520144297808480a3039402881338a0e4a9a091c39102e2270a028c5072012141c21c80e500de04a43a080d50c2e048c2cd805109da45d47ec40518a0e10e421a802f00de0394094874101aa185c091859b0aae04b42d385970b52160c5a680d301760e4c38f850d09ce05243468133061e0534746805118522fc45f08b9d168a2f3c10b8721027207bc4ae85b3100901460ab885317ae2f0459c81ed07aa) (q (ReplayFast.packedGroup 6 0x19f426d40978122010c04588d302f1019e43887390116018c033923110a1024e46d804302f20244021809311e64b344d8887081273984021409191b6010c473909d0fa61fcc79e8093012223ca049c06900ce060c6b240918086022c1a1811c8117010c048808b0466025a045c043044a026c048889d02f2022c79e8093121d089644e80430292024402182251e7a242a112d32b1139026e021809b044a08ce02180911e7a22744858093a0d2024a112c1af036e06e402180911e7a227443285fd1081025602186470129026e0bc8091012f223c32580958cd2010a049d17b11c1024644e87f10fa2236c84e80430292239a045d1b521b24272021c3b9011620c404583b91092022c1dc809110fe010c435806300ce36443a6873b0449024647683b9011601940319287114a1404048813d02d608ca048c7110e760ee4021808b10d6018c03382248117025c02188290086025c4208043012e23b435a808b203e219a045c043012e022c43a90970e1e3c2492988768117025c02188ed01160254048809310ee20a494388670b4e21044709253036e073432885650e9a1efc7c287cb26a207d42c683d118b1025e428809b012e2222110c73b0eca3e6a04dc09b037206cc42c409b91da169c02181bf11da195c321806500d2018c03388e1013634046848ce11b0233fc1108d110b0e341c2d590da844317147af80848137010c0df8221077201a4033871f076a0c7c6f18d811bb2209c04d8ca0863f010c38f831e876b16ac476431fa1aa436c1b88834844323b4021806900c60b742d385ab1bea340c86d90d50e3e33ec45b40978526018c033827503660882021c83b11da0ed4356901f076a010c47686ad063e190c1dc830b0d1a142c02f889d1112425c3878f091b3206bc425404391da0ed402184f70d5a190c85a404391da0ed4356831f077201940348067077a1c4438587cf1e220f8c26c84db0a1a18946bd8fb30bb60cdc25d8043012e16fc47343bd863e234441d88ed099201940348063027a05ac1de920709b10ef647692870f463c24428888924a6236a1dac3b500be0ef41f1c31f11a10ef618f88fb077a236c27e806500d2018c2ea91f91002200c38a8f110f1204f426c842902d614341cc883b0abe22da1dec30b11da020446343b591e60c7c032806907c6425c3858f111a4e234218fc3b9113a0f9c476831f0d5a0ed432183b900ca01a484b81710e1e1c4c78487671b320d441a581af04de0c3c7d9830b216a090c26f84dd1a5a358218fc31f11e50ed618f88f311da1ab4321830b216a22246f084df1b4d0c7e1f183e7076a23b428090970e161c5474983bd063e19cc32186b5216a0484470864d080218f414b90a70bb619fc77f85d5111d10061058400863f190c10586b5216a0484470864d063e18f4200d0c12146138c18791150b950c7e8538d210bb6138477f831f11050f9e476830b07cd0ed61f183bd061619cc47683b5119a140c86b850511fe425c38a867f0baa241a1dac30b076a23b41f3d0d70a0a017a1dac8ed00d2019c1da87d70e2a425a1f1c3b911390ef618588ed0a0e435a04dc0d50135089611288a8877712ec08143b991da33bc41d43b59b9e169c47043b3a68626241d38a61230e2772195c4cb12fe300a194c32906550e9e53081711591082610481c2812f082c32d830b1cca289c353833b1a2e4b4c04b8e1686bb34ac11e42c586ba37241ec82c4873f196c18586b321ce0c9c29685350a663c0473782810c1605ec0a6435d86ba31c21cecce30d960c0a1cdcfab04850e5642b884c86d30b8c57b8549131202745144209804615cc1048368871704bc1c3c02515424b2a1c2c7fd033e00921b8c9d118f60f6c64543698b924c4c2e6435d9b920f7c16242a187a60d8a0adc5650541052e0ad814a833f067c0ce86091ded0cc629f869885bf42146dd41038206467416f89148207169c08142c7875600bc12142699c1638141e68e10834b00ec95241038b56467416f8f2b034a040c74f82c704d200c47fc81be858f040c0168f07233a040c16f8e9f034a3cac134c9391256247c0e68716820709a4144919d05be3cac48f8103058e1f1a081d19d05be24e479586b9123e194414981cd04d20c2c081836f061e0ab43a982c7a4ba24da081d19d05be0cc449c80d3233a0b7c08182c7126d0cc67f08269a33a0b7c795891904d21d346c8891e84d31efc49c8cbd126d06968ce8f2b1d120694134934e820719548ce82df1e56190c081835d1d510c9623c8b95249d0ac614986510ea21d7431582b10b1a11cc0748f3e863b403c80c8242860f0f741ef8e02860b090c0148e7685fb029430b42f592fa0cc2179c90506dd0bc658d91a70baa2b1a177c67d16090b6e66e80b90d4a097c30b42cb92ee05c44d24235846a259a164c1f100950b1e1d8873085670acc5b642c59b9231d41ee8dc685730dec69e8dc8856f19bc29180171ed507ae14991ef062a466c0f587e4854f19bc64d427f8e9e39ea13ec56513dd09c6931833f0afd09968de82a284c3159492981b72211096612c85cf126d096633a8dac83fb21bc7ff41059232245413081050b4e1844495934b1ed624e449f86731da224ba082c5a7125606dc12c826121661adc321893926a21ee43e18e930e9e42d418582a30a0a187c25d810521ee3bb417081fd0252) (ReplayFast.packedGroup 6 0x46d453542039e76080c67c44558b4e1154536445188a23cec19b8a6702f2169c536445188a229ac2d38a6d024211664df8455a59a299a228ca6f0ce6060c2d38a6d1e823632225c5650ca249743a987c71e2e47248eb442f8d6a407c4924265a4c6190c18592ff04c910a62d58a4e87ff0a4c5544369800e0da21c4c05102390cfe3688e450cea26f478a432581861fc43ea8e4522ad04ce257805e81873cf419f84290266030c49f4133885204cc2158429067e1aec33684ad1e7a4ad42b585ef206e24fc07e8389085e0c948dd8e55042e0ffa217ce6b206e17bc2b592b50d764aec8e584a9078e39541ffc61724d6286a1c4c47b07124aea099c1330b5210a4215413388520cfc33684ad0cd21914332842b026610a4215866d1e7a0cfc49f833301fa12b48fb842f25ae0ffc2ac442f8cda10a479e833f085624fc8fb833301fa12b429082970d760ffc2b0868b00ae1ff40df8a9f05d6046a1ffc17d024e3e2405c4333852e0ccc0ef90be82670a5c35d911900a214248dd83ff1caa4d7c29080d302662422215c6690c923cf457c4429867e19b425686690c92191430c861b250a063c90682251102148c96091bb126e2b6c8c0909320f90cfe19f866d0cd2192479e8665163a16a457c433f80be060c19f92630cda19a43248f3d095e2a6c2d48aed11c6109448692d1132244cc57a442595da4b344f344239d1618643118f4688431084211818300be29b40b8842515f64c9c1a5876110ae2b7c33b902115e110962108a6d0846017c0b888f50ec23cb2211c88124262bc457d91cf146910869958215001b1acc32d830921ce39e419386f91cde14d409791dd0019010e0219042834b010c0d2408d8086023220bc043204d10460218f708817010c77e440980862d8a202c04317b50f9e0218c3887c7010c7b043bd80861bd2117c043045d03c602180f08773010c73643b58086455217ac0431a390b6e0218f54856b010c378424180861bea119c0431ed108ae0218ea08447010c3a24137823224f205ec22b0b59027e12081bf0b4e1f74119899d048208cc4a985d7065a04dc34780a91eae495c04f826f079615941ce90e112ca1f0c19e873d0e9e2d9411182a303f20a4415980bd195a0dc2119c1370d1e0cb412080a91eae495c04f86ad0ca608cc15a82db01b2065a15ac6ad0ca619bc16d80d91abd08ce09b8241065a495c347809f04660f2c35693390792008c0088c81056a19bc3f68ddd041e320a15aceb509123342119c137065a0904347809f07961ab432984ad1d6a169c30881bf0152495c7ab8cd91af60b6c17a80d91eca126c15982b5182904de1da8565065a09043ee83b90bae08cc44d8293142625949a2813723cd08ce11984ad1d6a0b74347809f0796169c12087dd076a0ee42eb90e10f861d3c1518291056606fc1968a63122e09d46f38192846709043ee83b9037e0cb49bb82331d6a0b745318275122d0ee612083b9077a19bc87c891a877b090475a82dd12350ee6347824112a61f740df83b50aca027c2d3826b136e497404e8651012207343e3866f0b1a0f5c6ee42b38d5a194c32182b2876b169c19682410d1e027c53989f3037206fc4ce819304ea01649bb439d8bae06e48c4434d9d3233e2196c653065909063298241065b040c337836a848309040328653069a0cb41ce85f12142059c6bd437b98de19bc1bd439d848201940c18add2266262a1a6c06b00e23a9c47b910d11f21a2c280928908750cb63478241013e0f2c9318264863f19bc403426580ca2434132832d25a20c7a196c6ad0ca6028c16d431f921a02e4525807d172e3a140148fd484cb243442f890925a23a14121834123c2105a032c653250a1b0c2938b1100ca44646a98d9d0171090613282b704810bae678830484cb0c2c28590d684833ad4119c4c31265069e337810282531d1c33c82b0813f2b8404f80ad046616ac2d4932b0d62069c094423395c2027c05685ab16262c2c4cf822514f644ca094caf7133e0b8c04e8a40813f027c1198ad902f21974196833d1efa41a4120830d051235c40944241a59a14944a9913313e908ce05682259ed612e42918240825b27849668ad8813f04b40568665013e026c003412d815a027c00383371e7604b43ee82ef259a446c4fa412d93e229c45838b0923b6266c32485d322f620fc7c5409f8cca16a435881a702f20b8c04f411d837e049a04fca3b160e02744cd409b8616370414b83370cba16a46c0925e812b07444ed409384d60272048c1cd24ba06dc836408b8b8a10da03dc2bf0b4501a658c89a3039a290a022ceb5008a0af404f400d825e00341ce40678baa13fc096406580fa450a030d0a304160c3c8d690308087019402180670fe219a432488e1012247b403085a90159019602180670fe2026a030c04300c2019c3f8866d095e018e332808680c3019c3f880431e36018403387f1012a2242030c0910116010c03387f122f6238430086590cca0d0c171856b00c2019403186af214233e49018d5b16de0d348be82fb05ee0bac108886319ca2e0c03d8e3080cf019c03480910086024c4d8809b9e7a23ca049c093035e019c02181270122022c1a1809784b602da049c0691e5e09940214069812201840498067118e268446d80670ff61da446887a11e5e010c0328069012e06bc1518b050c52))))) (q (q (q (ReplayFast.packedGroup 6 0x16e0df91d30dd5010e3218069127a005402d8643037e0a141618419028a2ccc5d28bb7175600dc30885ad019234ec1aa8bbd07962e2c5d782570085051600a8e068087051402140698c8616b400a81e3037e063496d828d10660a1402d86870c86130482c861100d22bdc7468ba5176e2ef45dc81bb0b0e150c29e8bb317162eec1e08a1a80d318443439059002a06fc96d828d050a05e41618277054e0ac471f8ba51716150c03442b18d0e18bc0ba8741123a336c04242a7837e38fc5db4277837e30bc6018bb917a22d1c61b80c9088e0d5409c81ed199e095c1f18319181d078e0c6805b002a09bc0f141e783ce0202139cc0103cf0f545fe41e38c8606fc17193310b5a000c6008bab09823a3409c81ed1386352c04d8c072336333a0c6c05b002a1a1c31986430c623cdc85f81bf05b2419c12f8fa124ae1e742d684c1257634f421e81830c86049c7468b290d820eca02dc01500b6063412e81e703c6360400f82230982097400a87f5013618cc34490e322720e2481e42238c8616b202dc25d0c5a18c440880d9001e006c02d8ef303ce0a3c07e875709660ca20c6cd7f04ba0054316863103ce078c152802303aa0afc69d84a5094e48ec1e58223076e474c5c5818d16d1088e12e81d51a760afc08d40818562169c04041b18faa19fc409822281032a54040842f12f62a4c8998a9681032a6c158845901023f7c056d105133102060568081009102b64bd8459015a160c1398277036224aa139ca9304e6116421785830e4e09dc9868a4c84ef0ac40818fdf061a0a2480282eb1b020a9a139c97b05622a4c35a81b71256407c1398a1883630ac435a8455016d02064bd81af03620204139c50f1e3207ac7b3827304ee178c16d41b186161162040ca19152615943268459085e2a4c0d7872721da175454582b10d6a190c0408847151e017c288829700c103c60db864d039a0a4c18a81b11ece143c0788f2283630c54149864d0aca33ac78c8813102a20640d887e90eaa1f243b48589218a0d2c1bf8143082d06f63ea88130ea63bfc18a90c51f7a06f4078c5e50bc603c222cc42f0e4e2a4c13e89c688ab407c158442f885e13dc15886430d6a42d44e48051138904ee09d91e6885f25ec5498cbd0f861cf43b484f7056233542818e8309fa29340288a5085632a4c1588a990e4e05e406187f3085e1b442e78a96885f10bc54c42b195320ac44e381210b5910be7c0897a85634b3454942719eae495c69d80a9251509461288df084cb024c04d8af104ca132449b42658126196c04d8af10d5a0adc338409381362bc422a8049012610bc1708271079628bc0c1898f11ba196c26185a701de2bb40e68f7513ca09941ca8ab315de174433a85690562200222ac0930136069c5784271813609c4578409381362bc421785a7145e263c04d8af101262bb2217c09b15e21ab41b5d01f126d0cb680f893a84e316ac05640bf836e42a4832409b850219941b5804900be09c422c832d01861fc40c1865b085e1f5435785cf23e202fc04d9280885f19d48a6842e84e30a0422c832d01861fec3b487f70f9611541b5865b00be012457788dd15da3c7c2b48649061e1abc8f98c6d017e176c25689370b161624138907f01fa07241d882e51dd1116622a836b0502196c22c805f00922bb40b88649118242c222cc6b102f111561b585a9015a04cc140865b00be012435780be88a3030c3f881830faa10be33c842288530a749bd4427a4ca4b347dd436ba4262204196c281000d0036359832710f200340bd865b064e4b7c18486b31c961a94737814a801b0cb4193842726561acc32d800d10f20dac21485fc873f1ecc2a2428185020dbe1938caf0be20032140d0e70a660c9c96f853505020c24359836f0df2196c737860b01a62e5c1cf836b0cca10a60e89254858f478416342db82a20b6a200c879207e0be478643af8696012217dc30b10be42946db81891a6e0cd418042d185164be213cc26722d2339a11bc2fb09e9088e77f8d1908a60c5414987690e9e1b5c1a4834b1b323be40658147045d080e6c890e51f3506ae33b9046812306e411b404992e2299c0db820314d215940248183012228440bc8a6d035629ac1118a6f0ce643b42eb89bf1b321d343a387cb0ea225c43288f17220e475a111c20314d2112c4b841aba36a1ef42e78675009206aa048c20314d215940488a6b0b9e10bc8938a6c812301240c1820314d225c404889bf0bae32f43df83af0d6229ba048c20314d2024453686b50c861594024805f044629642ea857b0f723a4c14b86b1140e42d4537830f0c9a4cec2008a628447024453682030cae190c18582970416430402890251cce3a4416882dd124902461018a690aca192422c80c304f21fbc52c8e930092017c1018a690d62281c0288a6f061e4cec531404992e2299c0db804914da024450880c30fe21eec533820314d211442b2889f0af615f48da85d5072629ac52c8eb706ce01f420181ac812301245368a67040622cc53440498852299c4b8820308a224949438a69142207340db8651042a159444c844b0122497453780490e521d4c3e381f31e2e475c12683190bc6088a228ca67137e1164536820314d225c465e87c30e9e364450892871249080e2d38a6d08a2299c44f8971036e11544df820314de3cf43f881210f76) (ReplayFast.packedGroup 6 0xd404080010d02185c5a283d307b22d045a68b3e806b00d45a3808d168202040258b3f079a2d12025c035168e000c025848d165d012e111803500b6012c81580010d02004c2cd861680b7160c0008b3900061a04017871d0c2e2d141d58b4308be17ec2cd806908820d0459a8b33045e04fc0a189091661012e1d28419006a40ac596800116721a2459982430e020924123824d166a2cdc5a585ef107900d60018001006a116c03d808d17e630641d28fc50702407420c8b6123c2016c0258bb8811b1224001407b806a02041ed8003091230ba01ac081006a023404083a5019900d6040803500f602361ed933280f703340404035806a308c0008bed018e1a1c39280030d02185c610807b091a2ddc0468439183e00bc22083ab00463fb45e581ef0dda0ee46058143120a034c5cc408d98421c740f38b5b1d96118a03dc0030a9e2e6403d8c1f0e3a03d203dc0030a9e2e6429c8c2100022fb40638cad083200dc1fa84411d8245ac3c7878d0f160dd4364878108120fe460584cd02ce04bc2468b8520262dda01ac6870e4a020400180010d020f5461780350a9e185c03d916b1852008c1ba844906822edc5ce800117e21b7c20c8037000607c45c4808d0db61b8c606876b0d9e241413683fb04f6292c2d7821317c101ee5ce871d260d00d604083d5185e10640018001091a2fc45bc803518520e0c38e91e116be0b245db403581020f540008bf10d02185c1fa84490446166c01a8bcf027e0ee201ac00308be17dc01a853680b71684009400380062cec00180c5165e06645a38491168200f45a28b49088a01a4321810f00b62cfc5c6877705ce0af415f81071679016e0cc8003168e0314597810f168a2d2422280690d0e1a0432183eb09960e9465685390aba10647ac846f0fc22cf43c58b3502a60692001c0c50332000434086170c5a190c31880370dbe05bc02d80fb00060f2c1ea83db02e60e946568b4d083212841398c2517da132c7ac84450a72302c080846e80070004321808100060f945f98c3518061114173807b057a2f440d18c0e80070204000862d0c6212841f5818d17fa2fe45f383771eda07c40f78bab1fde000a0c6c0010c860b9c15e82bf031a304c5f58c1b18122f2422181a2831b00040c68c2517da302c5e584450347054c12581ef0779063601b800108862e341bb87771eda06340838bf503de2f4a0c6c001178e07bc5f441078002054c17a823304962f0207dc0010dbe190c6178c3118021244610844f01f602041f582e7182e0af415f9033181a2f3c3bb82f481f730c42278c0100022fc436f86870d02190c1e583d10996305c2ae8cad0fc23d645e78c0d03de09240a98311038d016e00086810c2e03140b7819901f630bc2608491021e016a07dc0010d02185c062816f01fa4b6c07d86df033218b4318818d010213042508d4b020e075c0bd936a831b00043408617018a05bc0cc862d0c620f6c0b98b4d0942043c139417398321244066416f8c5a18c45bc84ab02de02045a683db16e9041e61a8445020e353c82941018f16092c1f340cd9826305c1ea8b3e818b03a400086810c2e18b43218631095605bc2cc85ac81530004857406980021b7c0678b38802701a40098b3303de2e92009c1f1002501a60008b39175207b45e0405b84e60202026c1f106c9010659f8b411666010459a404396f62e7c6178bd1181e308c15480cd04aa110c208401587e20752000c0430c5e005402680a9002a010c3178069018a016c0008633002a18b40b982cf06c2013408080fd00861a1c3408643078e0f0c24d80810512156c0df88d912fe2ee442d88432496083c5e840c580b6000431980150c5a05cc1678361009a03f402186870d02190c062818d0786126c956855b12fe2d1a0c6c015008618bc034417380b60d540ea80c5809a0054021862f01531244034c6111d7d013600a800100b6010c316863305a60d5496a40158002072402d826f0c86005407e804d0151005602185a10002016c318913b002a03140b98069167505ce343864320e60fc41448cf11d1a046621e82c2818b010c2d080010392016c13786430c6202a416c814517563ac459d40158c66016c00080c5039209bc3218047002a02a416c8118815324f448a872b01850056319805b0002031400a80a8818b0d841ac90ca8153000402d806917250056000805b002a2dc4034c2d9009b0a248e94015818a010c2d0816f0a1a18c489d800100b6166c66082a5068618cc32181430fc61b2476f87190dc205cc026853907960a242658e8d199e3934881400180b6010c2c1862f0c860054142828d037e4b6c308818d06aa0d840d18ebf078e02e403480a917162edc5b48baf177a2e9422380008347016c1aa863303464d3a0c6c015037e190c5d580a99d1a05e471f405b80b600547e4864305c606fc5d58e8d138604e404d9217199e0c545fb405b9f9218b4319864300b6097c12e925e80b7005492b81bf1e1e02a45b2805b0f3a063459981231661063600a8f0f00b618c402180fd0dee02040df826f0c8606345c58b9d1d1a270c1ef809b1f46333a0c6c1bf1f424c14787879d0245051626092ba8193036c0c4404380860054343862d0c8618c483985ad07e20fa425381d502163dec174843d058624f2034c6890c8603ec08082e720c5010e0348043002a)) (q (ReplayFast.packedGroup 6 0x1d447498037013e2b84339803d0b9e175c2ea804b05260c543278d191dfe431477c834b06924a84229815104ae032c004822b01e2179a025c03d147228fc4db8a2102e20d2c1a8830f04de0c2c10590a3080e0602021ca2b24a6262a020c1bd036100f60178048806f00bc024805f15be00dc01a80c30ff61da478f8a53025900de04d8501008100be021805f000200bc1848d76805f01342d7804b006e00bc01e80c30fe23cbc09381af05460a4418490e3033a423c059404d809600bc01e803705022b8416a89f51aae2c22025c04b0d7e0134027c0010219013601b804b0d7e276c017803d024e488c0aa80948097010c01b802f010d010e01b82d50a7200bc01e8281006e010c0c18324808719f4017803d05020106570867315ba46fc56c403d806e0b3416c893c806f00bc56f803582f22b62017ccef126500ae0da9258805339142e88abc802b0cd40e84013a3ea3c942eb89d2800f15cc00f8211053a10a46668d508007012404d82a502f22bcc0018315054a001c32586690ffe47043f787fb0ea21da41a4824d08a60c542d79125028e032c2f380098fbe1eb412083b500760aaa001c315054a000c0f0826f0d76405a001c1790c9619a43fd876902d2192c33487fb0ed21fbc3a883150ffe178c8e088fd224a0d240b684050d92268c0e681cb0555000603480030d12002400981bf0052070c0ce8ff7002a18c4000839b1ef618b4888800300121a2400981bf0052070c0ce8ff700020e6c7bd80d11f123f8c2da80150c5a18cc48282d70055004e00a800307e2066400992dd002a002400180010d12190c5dc83e907de30bc6118c191d1a090c11e80d11d763dec1338b9f16f6050c03b8c35120a010c2cd8d70802b000c0008689005e3ee400a402fa61e000a00ac0030012005408b80ed0026190c74640158fea004e00480030026044406b80010d0e1a24321831d201e155408c82e88027026c2ed80130a1a36f449f92db00260054015800905b2000c02a81170bb614346de809b120a29bc0cc8001181e2fcc1a28b9e8057000c02a80090216045c00086890d02190c99292db05e500560cc80130a1a026c00485db000600043218dbd127e045c5f985ad19e24c3c2c1859b16c22ee47238bd08027004c00183f10026000c316863107d21282009c0130012020400a80030c86045c2654015826630bc6a7805e80271a1c340855c8013002400a80028013002400186870c8602041958c0100562ff45a6859900262fe486d8c03091210d40898c05194615045c9402b9802020401583cd17f100ae001868700560e941d5838319e210e2004c0030d0e1a0400483f1005e2ff48ff8489002243c42ae402f8002000c00483f101022f9c60080cf0a721a1c01e8443079a2fe41f68eb900560eac20c8e3d17260e0c23784390f16311c2048bf680133004601801300122ff2009c003169a0fa45fc83d9010100260018c0107a60054040400380021a1c3408643000600d402685a90026059c00484b92416148430b83f304da0264925820d263208ea004c0010d02185c001801302ce002401a85a90d0e18c422f86a1013231947fe840d253e016a009c63300121a24180400980060024026862d0c6218dc01a84b90012000c41086430982026c49e4009806a00bc004804d07e600dc009803509822452004c07b005e000c0b081bf1f52000c000862f0d02185c00480dd1a42000c01a804d07e6123400086810c2e117c3438fa9087618b401b85a90c66190c04c8fe905ae00341b4402f80f61a1c054803700260e4c03d81f9006a16a400180010d02185c2ed845f005e023404d8fe8805f000434080350c2e176c0208037002601341e580030a1a00bc5f68bcb176609247398215009500be000803525a2000c0b0807b0d02185c133845f00821b7c1f586870c5e013c484802f0ac20144131404f806e004c01a83cb009e00dc0098035079600045f78bcd176a2d74124821d1ce500be000803525a216bc001816100f61a0430b800907d600dc009804107961a1c0178cc3075a15841ba9039099a01b47b68c2880db11241fe404180f6000c0b0806d009a00d41e5862f16822d0c224837d008216bc2e385f501762d14407841b03b22cfa020c03703f200d42d4800300021a1c34080410726185c2ed845f1fd2026c046801301530d047d484391a85023632189ad1f6a26aa020c0350c86013401b85a916860f2c0018687167e023400980411696117c7f48435168a026c20d8988811b01345a0800116723ea40df8b2d042a0304840841f0dde2d1203dc003006a18bc2d486330d121734034809905fd01a600086810c2d00de02680350796000c28680010d121a0430b85a91fde176c53c92331b0208f4007802300962ccc5db8ba91766346c5d38bab006e110c12382bf05762da45d7814f26920ad43bb8419075a2e345d8404b8c863a3404d804a80b722d4073404d809a00d41f283b6809b00d41e5800300021a0430b86df0b520f941f083bf033230645f98c2f00d22ee4054804d01d61b8c61586cf00b609ec04c8ecd17c621e413c406980022fcc01a85a907961a040df819b042a460c5e8405b80021a0430b85db0006143434486430be2171411e8e8d009736f4667403580b600d4040804b07ae0f7c610405b806a020402580010d02185c5a692fc8097) (q (ReplayFast.packedGroup 6 0x3bc57988df010d008e020829705b2007c33180fd022a0f14088809b02d60c2c17d80d301b639a49aa83c3058e00cc61385930b4206bc05490bf00120c3c06187fb0ed20d2c2288a811ca60bc200fc1830136010406187fb0ed21fbc74980fd0cc605ac3328059061605b4852801f052e01a423b80d301b60c3c9aa834b2482045407a8575015200241928a811ca629dc34a401f80b20104007801f00460a640a281a10152010a0a2c04102da217c852814500b20c2c23b816f82b225f4626416da1d201020a2c059023b0c2c886405981360104332811d00b21434699800901de2bcc288808681df4b34031851113d9016604d804101861fc43d087bb02d619940228059010e024e9668419084a27b44368f5112a23edc9a88629052a102c1bc80512252002202cc0c30ff61da43f78e9313ca2bb4579898f0d263e6c57782d5009101160c18133073e017a020c179145e05e4020804511ba012c01ec5a90079012e4c7809b15e62bb48bd87f722da1f2c71f8d9f00522bba022c179009501060bc8343008100ee3548008805700ac08b805e805712b4081804904ca169c08b816f030606fc356803b203e00ac4f3844b136900ae2eb82751b121ca43b0802b1196016201dc10304ca169c3298c55123224e40228cbd0bae00243de81aa807306fc93183cb0ca61ab480f90030986169c0778d3d04d6436c1e482b3003a00841c682912406000405c8009017619dc0b6803b012610dc6c78c9d025e0b1406a8ca1182a0d6c648849b02de09240f78331190a4acc01c40938b4e045c0c1809302de09947758ed281270f2c0a281cd139a024a0b6c5a704d606fc0b6816f1bb905b613581bf02da04e46ea83d91bb505b60b68a691d02279a0b6c16d089636444f2416f836e09920b6c6510e9a1d1c3e587510b1e47241564153898a040a03bc0770385005e2a68553002e36ca0a8c30b018d0236284808c829f16542cf8052828f480400441459e9a287a09fce631cbe13446cb413ba3a60942098cc8d054232da096c269025a380c1e78e08825b0f4c1ec8e00823316ec1f98080822f12ec15b8eb480030004200411380020d72087c0010581043600089f8820f00045f24105800242e201fc001007d0406000931481f7000418d40f5800207fa076c0011db503ae000909081cf00043a440dd800248aa067c00120c1033600091c68197000480640c7800235da062c0010c2503060008286816700048c240a9800244da053c00118c5027e00090b4812b0004674408d80023b9a03dc00106bd01de0008ece80db000434640538002190200dcdaf1ab213446d540198cca0ba402981110216006c1f48019197d01969798a07041606b44828ca4803300042868297095a030c3f887a100ca060c0a2801922ba44dc72792f108e600241088acd09a90016000801f244e03fc0028ec280370fa400d406986164bcc7f98476803700040a2847900123d3c1c7847b08e61434256801907de044404d80550216014c06187f10f421fcc034801b00da01dc0c184d7024a0e1c33d833e80ef006c7ae91f70172076c7f982e480db0004256805301360fbc7a78019028a11e423d838f00d2006c00484730a1a030c3f887a106ce10dc0c184d7024a0e1c38f40698386009476a80a70a6e0d9c0934065a18e395402b8505041206fa02dc00f002215d2026c9b3216e288a01ec1790079012e0018a14807b00f4020c003145d00f601e8179126d00f601e8051009500f60bc8a2f01020a040bc804d15e6191c099805f1f7600242888665104a010462f8667047244c43f887f90bb61e843da803d07ea420c2d6404d83d2012e161804182f20204020804b024e06bc02684af22da290a026c127035e0a040bc804d187e2922026c127035e05e479487f11e5e3664517404b8082020402f800102660a040bc8af3061a28bc026804b0011013679487f90f6a1fbc7498e968097141c85c404180021afc186868d00ae06bc0bc916d145d00f657990d10262349a01bc673008100be14983150e9500a6000899919d1004e2ea86731f9e09fc8fc400995b2002401e8013006e00a4017899f250e027c4b285a715c215e44ce81e5037900be017802915bd00be0db803d002600dc00492870992027c2d38ae10ce600bc51e81b123de4a0c56d402f813e2b843398009006e4a1c009826123564192009c037001200bc025804d250e1324009805b0bae29c451d8e55133605ac101405b8096002401b804d250e19e401789f1136e2704439809f0b4e2b844f980f112a5013601489f70bae2c2a025c0090d7600a4004804f00962b042ea8b0a80970024027805b0cf200dc943804b009a169c56c85d5144223240788abe80b700bc52d85d514e101360008009006e1324943899b12ca17544c193111aed012e570809f1622019455e85d1161100de4a08029001224f448a802f124e027c57086730b56169c08289430122159409d40358b560412014c09b15c200d401b8fbb1612012c0144037806a026c570867300122b748df84f7006d00d601a803d01861fec3b4804d1f760bbc21381af11a5013601a809b064a012c56c85d5155d012e004850915b200de000809b15c2355c01b404386160e1201bd1c713c100264998ad9006e1ad480f8037013e2b8433980430e9e00240c1867e8013010c79787610e8e) (ReplayFast.packedGroup 6 0xc3414485ff046e142a006c0030bb60c342d482890b5e00340bd85ff021e07e422e85b9035e3f8426092f4801b046c0ac83570d7a16bc2d4830d220a003466e806d002e1c22070c1f901c1046e2d785a923be046c006c00d2451046e40d91df0d7a0a242d785a90bb6000c186811b016a117403680170bfe06140fc8115022221a208dd1df0512043e18685ff001a3fa2014c00305121af401980290f72185c2d4875d0bb603d48e8937300b100a60018033036e44148da80290009015e0db80568007000c57841098006108207fc003026d03f600183a681f3000c08440f580062bda077c0031d1903b6001923481d7000c56140e780064812072c00313f9036e0018cd681af000c58b40cf80061052061c0031d0d02f600189448167000c6e140af80064d0a054c0031279029e0018b268147000c27c409b80060712049c003119d021e001890280f7000c4774077800612d2037c0031571019600189dc80c7000c5304059800628d202bc003135d013600189ea8097000c544404180062bfa01dc00312f100ce00189948047000c474401f8006319a00ac07501020e64033400595f6000e0028015003e28bc001802306164434025401f800a24dc020803b002a007c02a83e900ca3d3a00fc0fd003e3e7200cc5110065005600a8005126d005601186650b5a005402681b3013606fc09380050046007c2608e5500b210ac8b687f71f0a28bc99b80fd05b2046c023871f0032087c0fb404d800a2792020c665004616b201ec04d141d008e01e82970076008c1058d5b0075008e01d80230ad602a4330805308e6015c031806f042e15ac978866100a6028c0ef80411fe6125a037c03b0a1217bc35d8617090601ec7874057807615ac004809b018600146f48af2804700ec2b580a90cc2014c239805700de026c00480c3007615ac01189d51bd21eaa037c03b0ad602a4059907a80af00ec2b580a9016641ec01d856b01521984029803b0ad60b0c95a86bb01ca4912020c56b0c0a077c75f403b8136015c00a803b000a2bcc79e80411c8901660c180050eb1015e01d91308083001427b89e5107e0254024403b813600ec0028af280770014577803b0d76033402784f700ae06bc3ad84228077017c79e87ef1d261fcc323809b000a3c541858041052e00ec00491b1015e16c4455403b8082096401d830f052e0c2c23b90bf08f2053a01dc04104b2014409382971e7a1fbc7498f330a1a198c23c80a900ee433c076805a806741740044015931e00160bc803b01861fc43dd8059035e46d40028347156e00cc1858297140e430401f80148077199401d80c30fe21eec02c81af236a2c0401980050092021c41580c30fe23cbc3fd8ab705460a441894059800a049a01dc00505361af4019830d01861fc43dd8005035e46d401d85d500b203ac011405981861fc40d787bb236a00ec58086651056021a01dc00502922ada002c0330cca05e406187f10fde1fe474987b5000a020401d830b00b2026c063805102660024043806f26e60a2435e9357127d01be024806f0b9e147c57e406fa4221f5202cc03309ee03340c1403b806605e401d80c30fe206bc381839300b208c4114808b0d06185a02cc0050cca3902022c30b052e01441058d51218100ee01d80050066199402280bd00b101a69798121041606b4032840725c2100c2f9846080b31994137817901861fec3b48058808b2074019403b800a00cc332830d1fc2041421888ae800b00cc022807f00d600ec04d817906160a5c02880c70cc6130407e80f5000a00941c3812f040e10fa022c03b006605e49b98045013605e406187f10f423cbc3dd80330cca1a2c27b85090a0e002403491b50e060e4c21b83f5010e0a8c314829109b644a409290c115f901a60bc80c30ff61da40198665035e090c13780598092395c043404582f2030c3f8843d07261c0c0d7803322020e8c1d08b5704a61eec89a87fb0ed201241cb89928077011402c809b02f200cc332893f010e294c01d405982a200ca022c03302a2026c0c18d9b1b1500ee06187ef1d261ffc7998e530bb600ea019d2cd008a27a40a48032808b00cc0bc80c30fe21eec14091b5199e4b34022803302f2030c3f887bb236a173c3f78e930fa20c2414b8e3b03f62802022c03302f2030c3f887bb236a06bc028829a8067011400484fd0cee05e406187f10066408448c404582f20a5c054856300a205e406187f10f76049c0d78eeb0af500ce0df8127006612f400f8e548067026c0df812702f2030c3f887a10f764b34031806f00a200240778033008a024a021c43d0e3e201a011c09b0012030c3f988b1064a45247c08980803f007c011854d0aa21484020817d02ee03f402191190172027c45385f524d63fcc19986170c76043a021c127013e06fa011c041003e39ac0bb8663097a4b4c07e8ec3252e05f40bf80c30ff61da40b58023037e049c02b88a7254e2472011d16f061e0eba00fc01f0136010407e866302d6008c14b91d921d20ccc07c80cf218607748528621031225f406b804309820204019830b058e039c4034043970e39a2011c04105b2188400f866301fa04541e2809b02d60a5c01982fb004602840218fe701fd010e2b680a7071500ce14b86650306030c3f78e930fe21e84331838900120c9489885a90ad60204029804508e6)))) (q (q (ReplayFast.packedGroup 6 0x60c2d580810cde196c0078c55001219dc005805b07623bbc01c908d0cf635f479088d508ce261202dc5bb0e3e0444628404f805a003c2f8805a80873d2c32d8063002e480c581868b002e1abc00e85ab2006086475a81bf0912013c021813a803b005c00e4025800a00a40c180170049018e00581611e96196c025405b99b20b8a016c01706dd003e016800b0b5a1abc6d38297066e016c01686b1002e0cf432e800b0566003c337870d17aa139c083405b8d5e0cdc8ad40578722332c4e14053873201d4033402d8d62005c00580290d5e16ac07a8005000603bc016915b1982446c18780e5019e07f4075402d802e16ac07780030d62001432e800b0d5e176c2dc81f9066e369c29d8d2910f2012a012c0530005003e040865d0b5a19c416e802500ba003c02d8fed02ad00960df91d31abd005e00b8ea70351005e32d8017004a212a00bc0dd00521abc285887901ba00a4285853124060474185800b0d5e0cec00f80b9121a16ac00b808100020e9401640018792436c1c68000809704bc74880e30095014e077911a809f06fc0408e4923a6065a025cf0300a500c6015835a805b0c7c2dd401d82120132005cf3b064e3cec00585a7003d002e2d4801d0b4e06fc00580ef1bca17dc6fe8003009602bc79d830f19f2160c014868f010200c40238cf11a064b446fb8005088e03b42f591b50fbe1f0c39681f518ae00b475780bd1be100b66788d03175a36940a081431ad6350406f809b005a070420e8df48063169c077804b037e002c01480810b4e37dc0cb80ed0b42326a00ec5a71e760cdc171400b8b5217dc3578b6f24c6002c2d38003009600a40518f3b001219dc040826f061e0d3448688d9015e03bc76983990061002e040804b0052002c00e80711d4e3d0c00485a7010e001404980030752119c630404b9e76013c12f804b069a33e401485a700ae0a2c18581830006443405c8457015610dc944800480af3cec027804b0bee1abc02b835324ae2dbc1768e8480af3cec19385a90b4e03ec01481831e76013c12f808119f20a3c92b80d9000606fc077911b000a4ad46ad8195085a0dc417b810c809f17dc949404b8bee1abc30b806b1e7633e412f80d50c1500a64618029022e01ba014c881022e063c004800507ee045c0028003044a3dac01485db111900a600281af0102063c7b580090bb600a446180bd10c206e4032402981023dac2ed80050616032c05e8fb503f2486a00fc04f003e000c1ca808f000600a4187800d00c619cc02b804a80c700a4006808c803f0c2c0368063047a09bc0278029061e001400f807c80c7013c014830f00c60e54002801f0cea003401f407f88ce0202031c04f00da00a41878063001a06bc025800300fe023e2ea806e809719cc311804b01f21d2a03fc041001a01246ad80f50c9a060c33f8f35011e176c853863d2359018e014800d009e0c3c053801f007d00c67528062804b0c2c886805119620d040cf818b004a01fc0188436811b0c3c01f408b85c603fa027c00300a200240368029061e003402780051ab603d4045808c80d30c2c168825b00d202da046c00d00be01240b8834b0ec2094c019408b861e022c2bb805f009205c41a5874b0ebe0a4c749805926760cdc020408b8cee00fa027c029061e16bc027407d801a19d404d8ea5009101b6014820b061e013e00680050cea000c2e7803f80be332c024402d81fa3ef4031402986161aec027803f0006039c0048029041600b2014c02900da0c2c066823d00fa32c47cc407d8616074a036c02906161aec02780b5067642b40fc820b05ee001400186170bb63d6c7da85a901b500a6185803f00121aec0278029001a01b405a833502c6057c0b382e30ab201f4045813f07da03fa045c5590972036a03ec30b007e1aec0278413081e0d0428d406d80fa1aec102806c805b19dc016407d86160cec046910d121900a60068159005201f490b86af01ba022c052854d2029023632d928481170034064407d82b200a41418337001a0324036c30b001a1aec027803f0006039c06b806d005b00b40db803280db0c2c01f86bb009e3c2c658851a805b007c3ca402980520564006830b2216217c0c490a501a605bc9aa81af000a000c2b385cf0cea060c87640298d760bf404f400d8052023400680db00520c34080828900da401411f802d038632c40cf406d85121af430b85db001a000c0fc8fb51c3e0012014c00d00060c3414486bd0052036c036850b0c2e176c2d685ef0b2e11e40028607022500a6014800d061a0a24163801106823fe4168935d012900a600680a9220a0a2435e802900fa185c2d685fb0bf202e40ba80f280531af4186806d0a0e0a2411f8fe10682185c21b808b249100360068005061a02b4082401781a20c12006c003061a0a2435e800d0c2e176c00b90ef01c20b4200bc6bd0512003430b8017016a1174087811506e600a404c4115801a005c1868029018e3b92087c30d0d7a477c40d806d011a061408a811107e610cc1d18ff8802f0a2435e86170b5216bc882832f23be005c1338fe90296196c68540178b520c3414486bd0c2e44142d7832f200a08fc016834119c500366d982890d7a046c0068373002e026619082e6802f0a2400685af0b52005c0a69228802f16bc2d4800d023602642af82890d7a44141979169012a) (ReplayFast.packedGroup 6 0x4f497485bc80230084066400f8082003c00f8029052e4da40fc800b0006002400285cf0022049418580c7162a178405388030f6a19fc38a8419042a0124011805f007e42540b883171202325a007c01f00520a5c9b481f9002204940018009000a01bc2e7800e8053000c00480050b9e00ca008c003001200142e7801f22e200ca004c01f25da0c2c1058a070f3e3c1485183030be618fc31c829f002200a40aa815d001200e420380c1011500a678285f325da17d4486802926a900462f9820b061608f404b8db9051603140128083002202c2014c20b26d20a7c18583030f3e028403c92ab00522a82019c0590016012401b80408063002c0268001008219cc0488002805b0a4c3278f22802f00c40a980a900621afc0bf84c70ac200c40a9807b02fe00cc2638017228201540168521007900b69a68030802f00c40bf855f0062054c006836d02fe00c400b810b007600b200bc03300621afc0bf8fcd098e445c8c78c4319ea037c95c8016806700c40a986bf02fe3f340378d9501e60164137800d006601340778d91200e394201ec0b906121afc19190d3023d00b60b284c70a72126c07b92b906c630f46468cb7005a1e6c69c403b8d7e05fc7e684c70e3e448c8a0855f09360462018c031007605fc006800301de01340df85d7007a39541d280db0b0237c43e182d90e9e366402c403d897a00c201dc4c9020500e61a080b080630eec054402d879601da015c4cd0a150026095800880531034004402589c60022010c5050011007623c80088037194478b401984ca2bca00bc6bf0ac100562868018801f13ec505400b816601440614001801600a400b800f005a00540108081004a00ac00e826b000206fc53e89c314ea285423381cd1bb5000601580250042005400d8017001e002c01486af0ca609ac2988001007200c44ff8b1902e2080a01cc139148626e40b880750bb209d41108226806302743378c5a8057009400a800f0036014401680170016297456589d71eea2892012c021002a003c00d8051005a005c00585ad004a00c40158a5f0896283a018c9d9089626ca015c0150016005c007802d0036014401281b700420204014905f04ea064c39487610f6207cc01e81cd24720b7c5628ad307ba22b2012c021010200a4007801b00a200541cc85d5036e06442c091450f861d3c05f4021801e006c0288017005a002c01485ab015e06fc07a809b000603bc1718565175a43b200ac0250042006c028802d002e00a401585ab12ea252c4b9801512dd00ae016803a804b00cc010800f0036014400b800b00521abc32985ab0a6202040008025129225a44b3805312c10096040894f004a268c4c2846718b612b4337821b074a35f45fd40258aca0e7462d84c312210086007801b00a2005c00580f50b56261c4ac896b135202041cc82de8037005c0058029003600ac014800b002e003c0168025061e006c01881b714d200e4014800b002e003c0168025061e007400d803120be1d840108275069e130c494402180360094187802d001e005c005802900560084018ca4713fe0ffc53e40218052002c00b801b005600840238025061e003c0db8031032600e64fd89bb02e2386a018c017005a007432986af0ce2003c62a80290016006c01580210216009419c8271142e48e49688a828057002433b895512b202444d44021803a1abc007802d003616ac0408017037e002c1358025067200a44c8802b0062184478792570572008499c812300b5008600b85ab0102003c329802d18aa277c01c8118803700742d58081002e06fc005800f04d6194c012830f005a00a4357804f0bb617c430886a100360ec45a69163056600840088291009619c462a929701d2402c08582c500620b2c11a85690ca20abc3e68588809719bc261805d0489006e005801d0ca6009419d804f0be2012c35080850b56005c1878009005a00a402b866f003643e404081bf030e49ec0cb812318dd006e3378081037e19dc03183710e3e208c6c3801a80c702041c889c302461404261831f1f7a08b433d4057803a194c007802d18aa1abc3388025009e1a84814801d004a17c42d58081002e06fc18780090cee00b40148d5f2262015a027c6af003a194c351850d0b560204007802506760c3c00b802d001600a402783910272270c091850106961d9c3da85450a8e12b41e983d908d211943388c5500c60194656812f00ce0dec38f813080cf00b435780250672005c787861680cb3714088811880c70c3c1a587630eaa194499c82b305220be410082af1e4635740e78c4a809f1abc00e86530d4616ac0408017037e002c007826b004a0ce419d802d009e4ce486d845b17fe122424d82b3017619c462a82f905ee018c38f811119e5018e38b8063060e31fc62e8c4f049e321c2268c4a80c738446538c82809f00742d58081002e06fc005800f04d6225c337804f00b702043578e591abd013e44b866f0259010e1cc8080804b1abc855801700c6010c027865b24062c0c012868b0cb6498c016800f002e002c2d5866f18aa06fc040805b00ca04b41d88eef079200e48468011011235f468281351ad901960408d3d074a39f45688d5e80b716ac040868b24c614340168017001600a41c889c302e2016c69e83a51cfa10e43a080d1236e0dea02dc01700520e4401689c302e2)) (q (ReplayFast.packedGroup 4 0x34017800b1369003681091b88017000c35a901f0b4e24640ad89388013000c35a800b000e00140248171001e001402485d722623bac4da801519ed001e0038009001a00442e78992802300140248171001f47344b1400d8006002435a800ba03e2452004c005000e01240b8800b0012003433985cf20c9003600186b50659002e892925d0ec100268998a32800f000c002804902e2169c00585ab0616003451880090c9a287c00a820b000e01847eb863d0f090036001830b221a435c2d586550a720034015801d140e0a5c10583352182044c4868025209500360028045196201a2004c673008601fc2ea91f90f0e00243b48073035e0d441378b96801700140248171224a33dc8e687610baa3cbc92980151301001600181a70006002c48a85ab001e24e4000893f0c9a005c02f81831db2040c256800d04fa41940028919243e24bc68f881b002a205a007c5a7000500360018cef126d002e6778002800b17540024009808613fc009400580864bba001c00100620034007801d0012029c00780110082017c0058003000a173c2b3801f0046012401b80210435008e02484ad000a173c0058567006e008c2868059239602a2011c1710016007c790802182e2002c33f87150ed208540118059052e45c41a88fbd26d20494125831703f2) (q (ReplayFast.packedGroup 3 0x17c0b487630eaa0014001801900920c542d3801b15d9003600280030032012451783150976169c57681cd03d64a34016400980061ad41b54007931e0006000805f000e000c943800b0cee024401a8002800f000402f80070011002e0a380028013000c0028cfd00120b82003c00100be001400180490ce6024400585d5000e287c46289810b4e03c455a400b800a012433980372319001e00280030a1212ec0248e55237605ac2868cf7136a0c2c86b40018006001c00580010d6a407c49f400b8012000449f40098006130c32a80010b4e28dc4cb8af9004e494c2b2812904c1001e0028673009205c40038009036e) (ReplayFast.packedGroup 0 0x2060c27e800a800300040038005003201240048a2f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32978 : (runProg 6 (evenMask 217) (s32978,get4 s32978 0) p32978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h84 h90 h93 h104 h106 h107 h114 h116 h118 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32978 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u29 29),(R Z5299 u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1899,(R (R Z6550 u28 28) u104 104),Z1899,Z1899⟩,⟨Z2862,Z7539,Z2862,Z2862⟩⟩,⟨⟨(R Z294 u78 78),Z4322,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1210,(R Z5642 u114 114),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z6801 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z7820,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4666,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5817 u114 114),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6947,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3425⟩,⟨⟨Z804,(R (R (R Z5138 u42 42) u84 84) u106 106),Z804,Z804⟩,⟨(R u65 Z1689 65),Z6238,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7332,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),Z5456,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,(R Z6634 u104 104),Z1937,Z1937⟩,⟨(R u57 Z2942 57),(R Z7588 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u26 (R u10 Z1296 10) 26),Z5685,(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨(R u107 Z2236 107),Z6833,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3257⟩,⟨⟨Z597,(R (R Z4807 u12 12) u114 114),Z597,Z597⟩,⟨(R u93 Z1580 93),(R Z5858 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2432 107),(R Z6987 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3500⟩,⟨⟨(R u65 Z847 65),(R Z5171 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,Z6338,Z1739,Z1739⟩,⟨(R u116 Z2649 116),(R Z7378 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),Z5486,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),Z6720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7623 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z5730,Z1376,Z1376⟩,⟨(R u107 Z2277 107),Z6863,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3317⟩,⟨⟨(R u7 Z707 7),(R (R Z4877 u12 12) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1604,Z6002,Z1604,Z1604⟩,⟨Z2463,(R Z7205 u28 28),Z2463,Z2463⟩,Z3546⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5239,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u107 Z1796 107),Z6406,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2757,(R Z7450 u28 28),Z2757,Z2757⟩,Z3782⟩⟩,⟨⟨⟨Z194,(R Z4182 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5606,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u104 104),Z6767,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3059 121),(R (R Z7743 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4571 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5767 u42 42) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2326,Z6918,Z2326,Z2326⟩,Z3355⟩,⟨⟨(R u71 Z746 71),(R Z5091 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z6086,Z1649,Z1649⟩,⟨(R Z2506 u104 104),Z7301,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3615⟩,⟨⟨(R Z964 u84 84),(R (R Z5269 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1847 116),(R Z6474 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2840,Z7505,Z2840,Z2840⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,Z5305,Z1056,Z1056⟩,⟨Z1905,Z6570,Z1905,Z1905⟩,⟨Z2866,(R Z7547 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4331 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1223 120),Z5652,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2220 107),(R Z6808 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3206 126)⟩,⟨⟨Z579,(R Z4686 u114 114),Z579,Z579⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5824 u114 114),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2388 126),Z6953,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R Z808 u78 78),(R Z5146 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1698 65),Z6278,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z7339,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5462,Z1103,Z1103⟩,⟨Z1949,(R Z6654 u104 104),Z1949,Z1949⟩,⟨(R u57 Z2947 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4447 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5696 u114 114),Z1358,Z1358⟩,⟨(R u107 Z2240 107),(R Z6841 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u93 Z637 93),(R Z4833 u12 12),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1584,Z5899,Z1584,Z1584⟩,⟨Z2437,(R Z6995 u28 28),Z2437,Z2437⟩,Z3509⟩,⟨⟨(R u65 Z854 65),(R (R Z5178 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u114 114),Z6358,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7404,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3753⟩⟩,⟨⟨⟨Z160,(R Z4139 u84 84),Z160,Z160⟩,⟨(R u7 Z1135 7),(R Z5498 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6727,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7690 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4521,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z5736,Z1384,Z1384⟩,⟨Z2287,(R Z6869 u104 104),Z2287,Z2287⟩,Z3322⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6018,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z7220,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3564⟩,⟨⟨Z917,Z5250,Z917,Z917⟩,⟨Z1814,Z6418,Z1814,Z1814⟩,⟨(R (R Z2767 u118 118) u125 125),Z7464,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4202,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5612 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R Z6774 u104 104),Z2048,Z2048⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7751 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4581 u42 42) u106 106),Z493,Z493⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5772 u42 42) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,Z3373⟩,⟨⟨Z754,(R (R Z5096 u84 84) u114 114),Z754,Z754⟩,⟨Z1653,Z6178,Z1653,Z1653⟩,⟨(R u57 Z2518 57),Z7309,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨Z969,(R (R Z5273 u42 42) u106 106),Z969,Z969⟩,⟨(R u116 Z1854 116),Z6498,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2849 u56 56),Z7516,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1067 93),(R (R Z5433 u42 42) u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1920,Z6598,Z1920,Z1920⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7557 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4367,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R (R Z5665 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u107 Z2224 107),Z6814,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3231⟩,⟨⟨Z589,(R (R Z4751 u12 12) u84 84),Z589,Z589⟩,⟨Z1558,Z5831,Z1558,Z1558⟩,⟨Z2404,Z6958,Z2404,Z2404⟩,Z3455⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6306,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),(R Z7348 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3999 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5468 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1959,(R Z6678 u104 104),Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z7598,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4466,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5710 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u43 43),(R Z6851 u104 104),(R (R (R Z2264 u12 12) u42 42) u43 43),(R (R (R Z2264 u12 12) u42 42) u43 43)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R Z4857 u12 12),(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1589,Z5970,Z1589,Z1589⟩,⟨Z2441,(R Z7017 u104 104),Z2441,Z2441⟩,Z3519⟩,⟨⟨(R u26 Z873 26),Z5209,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨Z2722,(R Z7413 u28 28),Z2722,Z2722⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R (R (R Z4151 u42 42) u84 84) u106 106),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨(R u7 Z1143 7),Z5590,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4559 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z5742 u114 114),Z1390,Z1390⟩,⟨Z2310,(R Z6877 u104 104),Z2310,Z2310⟩,Z3327⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6042,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R Z7267 u104 104),Z2490,Z2490⟩,Z3572⟩,⟨⟨Z938,(R (R Z5258 u42 42) u106 106),Z938,Z938⟩,⟨Z1822,Z6434,Z1822,Z1822⟩,⟨(R u62 Z2780 62),(R Z7479 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4215 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1183,(R Z5626 u114 114),Z1183,Z1183⟩,⟨(R Z2055 u56 56),Z6785,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3120,(R Z7777 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R (R Z519 u9 9) u43 43),(R (R Z4586 u42 42) u106 106),(R (R Z519 u9 9) u43 43),(R (R Z519 u9 9) u43 43)⟩,⟨(R u93 Z1478 93),(R (R (R Z5777 u42 42) u106 106) u114 114),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2345 u125 125),Z6931,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1657,(R Z6194 u28 28),Z1657,Z1657⟩,⟨(R u121 Z2550 121),Z7316,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩,⟨⟨Z982,(R Z5286 u114 114),Z982,Z982⟩,⟨(R u116 Z1864 116),(R Z6514 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2853 120),(R Z7523 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5444 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1924,Z6614,Z1924,Z1924⟩,⟨(R u57 Z2938 57),(R Z7578 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4429 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5670 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2232 107),Z6828,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z593 u74 74),(R (R (R Z4774 u12 12) u42 42) u106 106),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1572,(R Z5838 u114 114),Z1572,Z1572⟩,⟨(R u107 Z2428 107),Z6971,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3471⟩,⟨⟨(R u1 Z825 1),(R Z5165 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z6322,Z1724,Z1724⟩,⟨(R u116 Z2645 116),(R Z7355 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4010 u12 12) u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z5481,Z1116,Z1116⟩,⟨(R (R Z1974 u104 104) u118 118),Z6706,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z7612,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4476 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,(R (R Z5715 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u107 Z2273 107),(R Z6858 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R (R (R Z4863 u12 12) u42 42) u106 106),(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,⟨(R u93 Z1594 93),Z5986,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2454,Z7181,Z2454,Z2454⟩,Z3528⟩,⟨⟨(R u26 Z882 26),(R Z5216 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1789 u43 43),Z6386,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2741,Z7437,Z2741,Z2741⟩,Z3775⟩⟩,⟨⟨⟨Z189,(R (R Z4167 u84 84) u114 114),Z189,Z189⟩,⟨(R u7 Z1149 7),(R (R Z5598 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),(R Z7723 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4566 u42 42) u106 106) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1426,(R (R (R Z5762 u42 42) u106 106) u114 114),Z1426,Z1426⟩,⟨Z2319,Z6910,Z2319,Z2319⟩,Z3341⟩,⟨⟨(R u71 Z739 71),(R Z5068 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z6070,Z1640,Z1640⟩,⟨(R Z2502 u104 104),Z7293,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3610⟩,⟨⟨Z943,Z5263,Z943,Z943⟩,⟨Z1829,(R Z6454 u28 28),Z1829,Z1829⟩,⟨(R u62 Z2792 62),Z7495,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3818⟩⟩,⟨⟨⟨Z285,Z4234,Z285,Z285⟩,⟨Z1203,Z5634,Z1203,Z1203⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),Z7800,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z525,Z4636,Z525,Z525⟩,⟨(R u93 Z1485 93),(R (R Z5782 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2351 62),Z6939,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨Z794,(R Z5125 u84 84),Z794,Z794⟩,⟨(R u1 Z1666 1),(R Z6214 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7326,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3647⟩,⟨⟨Z1023,(R Z5292 u114 114),Z1023,Z1023⟩,⟨Z1893,(R Z6538 u28 28),Z1893,Z1893⟩,⟨(R u120 Z2857 120),(R Z7527 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1051 93),(R Z5301 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1900,(R Z6554 u28 28),Z1900,Z1900⟩,⟨Z2863,(R Z7541 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z295 u78 78),Z4327,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1212 120),Z5643,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2216 107),Z6802,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3202 126),(R Z7823 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z540,Z4668,Z540,Z540⟩,⟨(R (R u93 Z1497 93) u125 125),Z5818,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6949 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3427⟩,⟨⟨(R Z805 u78 78),(R Z5140 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1692 65),(R Z6254 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7336,Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3947,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),Z5457,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1939,Z6638,Z1939,Z1939⟩,⟨(R u57 Z2944 57),(R Z7589 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4442,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5686,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2237 107),(R Z6834 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z598 u74 74),(R Z4809 u12 12),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u93 Z1581 93),(R Z5859 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2433 107),Z6988,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R (R Z5172 u84 84) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z6346,Z1751,Z1751⟩,⟨Z2658,(R Z7391 u104 104),Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5488 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),Z6723,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7636,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4510,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,(R Z5732 u114 114),Z1377,Z1377⟩,⟨(R u107 Z2278 107),(R Z6864 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3318⟩,⟨⟨(R u7 Z710 7),(R Z4878 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨Z2472,Z7208,Z2472,Z2472⟩,Z3547⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5241 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1799 107),(R Z6410 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2758,Z7454,Z2758,Z2758⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4186 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5609 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2031,Z6768,Z2031,Z2031⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7745 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4572 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5768 u42 42) u106 106) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,Z6920,Z2330,Z2330⟩,Z3357⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,Z6090,Z1650,Z1650⟩,⟨Z2507,(R Z7302 u104 104),Z2507,Z2507⟩,Z3616⟩,⟨⟨(R Z966 u84 84),(R (R Z5270 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z6478,Z1848,Z1848⟩,⟨Z2842,Z7506,Z2842,Z2842⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1058 93),Z5308,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1911,Z6574,Z1911,Z1911⟩,⟨Z2868,Z7548,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z302 7),Z4342,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1224 120),(R (R Z5653 u42 42) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2221 107),Z6810,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 Z3209 126)⟩,⟨⟨Z580,(R Z4691 u114 114),Z580,Z580⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5826 u114 114),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6954 u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3451⟩,⟨⟨Z809,(R (R (R Z5149 u42 42) u84 84) u106 106),Z809,Z809⟩,⟨(R u65 Z1700 65),Z6294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z7342,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3990 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R (R Z5465 u42 42) u106 106),Z1104,Z1104⟩,⟨Z1950,Z6658,Z1950,Z1950⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7593 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z4450,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),(R Z5697 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2241 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4839 u12 12) u42 42) u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1585,(R Z5915 u28 28),Z1585,Z1585⟩,⟨(R u107 Z2438 107),(R (R Z6996 u28 28) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3512⟩,⟨⟨(R u65 Z856 65),(R (R Z5181 u84 84) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6362 u28 28),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7405,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z4142 u84 84),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨(R u7 Z1137 7),Z5502,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7698,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4534,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1385,(R Z5738 u114 114),Z1385,Z1385⟩,⟨(R Z2294 u106 106),Z6870,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3323⟩,⟨⟨(R u7 Z719 7),(R Z5060 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6026,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z7241,Z2481,Z2481⟩,Z3566⟩,⟨⟨Z919,(R Z5252 u114 114),Z919,Z919⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7469 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5613 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6775,Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7754 u28 28) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R (R Z4582 u42 42) u106 106),(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,⟨(R u93 Z1474 93),(R (R Z5773 u42 42) u106 106),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,Z3375⟩,⟨⟨Z758,(R Z5097 u84 84),Z758,Z758⟩,⟨Z1654,Z6182,Z1654,Z1654⟩,⟨(R u121 Z2544 121),(R Z7310 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩,⟨⟨Z971,(R (R Z5275 u42 42) u106 106),Z971,Z971⟩,⟨(R u116 Z1858 116),Z6502,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2850 u56 56),(R Z7517 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,Z5435,Z1072,Z1072⟩,⟨Z1921,Z6602,Z1921,Z1921⟩,⟨(R u120 Z2913 120),(R Z7558 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4421,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5666 u42 42) u106 106) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2226 107),Z6821,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z590,(R (R Z4753 u12 12) u84 84),Z590,Z590⟩,⟨Z1559,Z5833,Z1559,Z1559⟩,⟨Z2411,(R Z6961 u28 28),Z2411,Z2411⟩,Z3456⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z6310 u28 28),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z7349,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3696⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4002 u12 12),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1110,(R (R Z5469 u42 42) u106 106),Z1110,Z1110⟩,⟨Z1968,(R Z6686 u104 104),Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z7605,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4473 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5711 u42 42) u106 106) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2266 u12 12) u42 42) u43 43),Z6852,(R (R (R Z2266 u12 12) u42 42) u43 43),(R (R (R Z2266 u12 12) u42 42) u43 43)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4860 u12 12) u42 42) u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2444 107),Z7018,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3521⟩,⟨⟨(R u26 Z875 26),Z5211,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1768,Z6374,Z1768,Z1768⟩,⟨Z2729,Z7416,Z2729,Z2729⟩,Z3760⟩⟩,⟨⟨⟨Z182,(R (R (R Z4152 u42 42) u84 84) u106 106),Z182,Z182⟩,⟨(R u7 Z1145 7),(R Z5592 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z7713 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4562 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z5743,Z1391,Z1391⟩,⟨Z2313,Z6880,Z2313,Z2313⟩,Z3328⟩,⟨⟨(R u7 Z725 7),(R Z5065 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,Z6046,Z1634,Z1634⟩,⟨Z2493,Z7272,Z2493,Z2493⟩,Z3574⟩,⟨⟨Z940,Z5260,Z940,Z940⟩,⟨Z1823,Z6438,Z1823,Z1823⟩,⟨(R u62 Z2781 62),(R Z7491 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3805⟩⟩,⟨⟨⟨Z247,Z4221,Z247,Z247⟩,⟨Z1187,Z5627,Z1187,Z1187⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7787 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z520,(R (R Z4587 u42 42) u106 106),Z520,Z520⟩,⟨(R u93 Z1479 93),(R (R (R Z5778 u42 42) u106 106) u114 114),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2346 u125 125),Z6932,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨(R Z783 u12 12),(R Z5120 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1658,Z6198,Z1658,Z1658⟩,⟨(R u121 Z2551 121),Z7321,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5287,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1866 u104 104),Z6518,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2854 120),(R Z7524 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3895 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5446,Z1082,Z1082⟩,⟨Z1925,Z6618,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z7581,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4430 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5671 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),(R Z6829 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3254⟩,⟨⟨(R Z594 u74 74),(R Z4776 u12 12),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R Z1574 u29 29),(R Z5839 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2429,(R Z6977 u104 104),Z2429,Z2429⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R (R Z5166 u84 84) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1734 u2 2) u42 42),Z6326,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R u116 Z2646 116),Z7370,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4011 u12 12) u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5482 u114 114),Z1119,Z1119⟩,⟨(R Z1975 u118 118),Z6714,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),(R Z7613 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4485,Z334,Z334⟩,⟨Z1372,(R (R Z5716 u42 42) u106 106),Z1372,Z1372⟩,⟨(R u107 Z2274 107),Z6859,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4864 u12 12) u42 42) u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u93 Z1595 93),(R Z5990 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2455,Z7182,Z2455,Z2455⟩,Z3531⟩,⟨⟨(R Z887 u2 2),Z5217,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1790 u43 43),Z6390,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2743,(R Z7439 u104 104),Z2743,Z2743⟩,Z3776⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4168 u84 84) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),Z5600,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6764,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7734 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4567 u42 42) u106 106) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,(R (R Z5763 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2320,Z6911,Z2320,Z2320⟩,Z3351⟩,⟨⟨(R u71 Z740 71),(R Z5071 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,Z6074,Z1643,Z1643⟩,⟨Z2503,(R Z7297 u28 28),Z2503,Z2503⟩,Z3611⟩,⟨⟨Z954,Z5264,Z954,Z954⟩,⟨Z1831,Z6462,Z1831,Z1831⟩,⟨Z2825,(R Z7496 u104 104),Z2825,Z2825⟩,Z3821⟩⟩,⟨⟨⟨Z286,Z4246,Z286,Z286⟩,⟨(R Z1205 u56 56),Z5636,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6798,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3182 62),(R Z7803 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u107 Z526 107),Z4647,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u93 Z1487 93),(R (R Z5784 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2356 62),(R Z6941 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3390⟩,⟨⟨Z801,(R (R (R Z5128 u42 42) u84 84) u106 106),Z801,Z801⟩,⟨(R u1 Z1668 1),Z6218,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7327 u104 104),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3649⟩,⟨⟨(R Z1044 u29 29),Z5293,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1894,(R Z6539 u28 28),Z1894,Z1894⟩,⟨(R u120 Z2858 120),(R Z7528 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1053,(R Z5302 u114 114),Z1053,Z1053⟩,⟨Z1902,(R Z6558 u28 28),Z1902,Z1902⟩,⟨Z2864,Z7542,Z2864,Z2864⟩⟩,⟨⟨Z296,(R (R Z4329 u42 42) u106 106),Z296,Z296⟩,⟨(R u120 Z1217 120),Z5648,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2217 107),Z6803,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3203 126),(R Z7834 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z577,(R Z4674 u114 114),Z577,Z577⟩,⟨(R (R u93 Z1498 93) u125 125),Z5821,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6951,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3428⟩,⟨⟨(R Z806 u78 78),(R (R Z5142 u84 84) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1694 65),Z6266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z7337,Z2630,Z2630⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u12 12) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),(R Z5458 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1940,Z6642,Z1940,Z1940⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4443,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z5693 u114 114),Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6835,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3259 u125 125)⟩,⟨⟨Z599,(R (R (R Z4828 u12 12) u42 42) u106 106),Z599,Z599⟩,⟨(R u93 Z1582 93),(R Z5862 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2434 107),(R Z6993 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R Z5174 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1759 u106 106) u114 114),Z6350,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2665,(R Z7401 u28 28),Z2665,Z2665⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6724,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7645 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4513 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,Z5733,Z1378,Z1378⟩,⟨Z2285,Z6865,Z2285,Z2285⟩,Z3319⟩,⟨⟨(R u7 Z713 7),(R Z4884 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z6010 u104 104),Z1614,Z1614⟩,⟨(R Z2477 u64 64),Z7209,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3550⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5247,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u107 Z1805 107),(R Z6411 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2761,Z7461,Z2761,Z2761⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5610 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z6771,Z2035,Z2035⟩,⟨Z3071,(R (R Z7749 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4574 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1443 u90 90),(R (R Z5769 u42 42) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2332,(R Z6922 u28 28),Z2332,Z2332⟩,Z3359⟩,⟨⟨(R u71 Z749 71),(R Z5094 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,Z6098,Z1651,Z1651⟩,⟨(R u57 Z2509 57),Z7303,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5271 u42 42) u106 106) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1852 116),Z6490,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2843,(R Z7512 u28 28),Z2843,Z2843⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1060 93),Z5309,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1914,(R Z6582 u104 104),Z1914,Z1914⟩,⟨Z2877,Z7549,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z303 7),(R Z4346 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u120 Z1228 120),Z5659,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2222 107),Z6811,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z581,Z4702,Z581,Z581⟩,⟨(R u126 Z1541 126),(R Z5827 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6955,Z2401,Z2401⟩,Z3452⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5150 u42 42) u84 84) u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1701 65),Z6298,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z7346,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3997 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5466 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1955,Z6670,Z1955,Z1955⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4454,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),Z5704,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,(R u126 Z3291 126)⟩,⟨⟨(R u93 Z644 93),(R Z4848 u12 12),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1586,Z5954,Z1586,Z1586⟩,⟨(R u107 Z2439 107),Z7009,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3515⟩,⟨⟨Z859,(R Z5188 u84 84),Z859,Z859⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6363 u28 28),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z7406 u104 104),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z4146 u84 84),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R u7 Z1139 7),Z5587,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7705,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4539,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z5739 u114 114),Z1388,Z1388⟩,⟨Z2295,(R Z6874 u104 104),Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6034,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2484,(R Z7250 u28 28),Z2484,Z2484⟩,Z3568⟩,⟨⟨Z926,Z5254,Z926,Z926⟩,⟨Z1819,Z6426,Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),Z7470,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4213 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5615 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),Z6778,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7759 u28 28) u104 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z515 u9 9) u12 12) u43 43),(R (R Z4583 u42 42) u106 106),(R (R (R Z515 u9 9) u12 12) u43 43),(R (R (R Z515 u9 9) u12 12) u43 43)⟩,⟨(R u93 Z1475 93),(R (R (R Z5774 u42 42) u106 106) u114 114),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2342 u125 125),(R Z6927 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3378⟩,⟨⟨(R u14 Z761 14),(R Z5100 u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1655,Z6186,Z1655,Z1655⟩,⟨(R u121 Z2547 121),Z7312,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨Z973,(R (R Z5276 u42 42) u106 106),Z973,Z973⟩,⟨Z1859,Z6506,Z1859,Z1859⟩,⟨Z2851,Z7518,Z2851,Z2851⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5437 u114 114),Z1076,Z1076⟩,⟨Z1922,Z6606,Z1922,Z1922⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4422,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5667 u42 42) u106 106),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 Z2228 107),Z6822,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3233 u64 64)⟩,⟨⟨Z591,(R (R (R (R Z4758 u12 12) u42 42) u84 84) u106 106),Z591,Z591⟩,⟨Z1560,Z5834,Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z6964,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3458⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1713,Z6314,Z1713,Z1713⟩,⟨(R u116 Z2643 116),Z7352,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3706⟩⟩,⟨⟨⟨Z88,(R Z4003 u12 12),Z88,Z88⟩,⟨Z1113,(R (R Z5471 u42 42) u106 106),Z1113,Z1113⟩,⟨(R (R Z1971 u104 104) u118 118),Z6690,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7607 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4474 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,(R (R Z5712 u42 42) u106 106),Z1368,Z1368⟩,⟨(R (R Z2267 u12 12) u43 43),Z6856,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R (R (R Z4861 u12 12) u42 42) u106 106),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2446 107),Z7176,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3524⟩,⟨⟨Z877,(R (R Z5212 u42 42) u106 106),Z877,Z877⟩,⟨(R Z1787 u43 43),Z6378,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,(R Z7418 u104 104),Z2735,Z2735⟩,Z3762⟩⟩,⟨⟨⟨Z185,(R Z4162 u84 84),Z185,Z185⟩,⟨(R u7 Z1146 7),Z5593,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6758,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7714,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4563 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z5748,Z1392,Z1392⟩,⟨Z2316,Z6905,Z2316,Z2316⟩,Z3333⟩,⟨⟨(R u71 Z733 71),(R Z5066 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z6050,Z1637,Z1637⟩,⟨Z2499,(R Z7273 u104 104),Z2499,Z2499⟩,Z3575⟩,⟨⟨Z941,Z5261,Z941,Z941⟩,⟨Z1825,Z6446,Z1825,Z1825⟩,⟨(R u62 Z2789 62),Z7493,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4227,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1193,(R Z5632 u114 114),Z1193,Z1193⟩,⟨(R u57 Z2100 57),(R Z6788 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7798 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z522,(R (R Z4588 u42 42) u106 106),Z522,Z522⟩,⟨(R u93 Z1481 93),(R (R Z5779 u42 42) u106 106),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2347 u125 125),(R Z6936 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨Z790,(R (R Z5121 u84 84) u114 114),Z790,Z790⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨(R Z2556 u114 114),(R Z7322 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3644⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5288,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1871,Z6522,Z1871,Z1871⟩,⟨(R u120 Z2855 120),(R Z7525 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3903 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5448 u114 114),Z1088,Z1088⟩,⟨Z1928,Z6626,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7583 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4431 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5682,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2234 107),Z6831,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3255⟩,⟨⟨(R Z595 u74 74),(R Z4780 u12 12),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1577 u29 29),Z5845,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2430,Z6981,Z2430,Z2430⟩,Z3489⟩,⟨⟨(R u65 Z843 65),(R Z5167 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u2 2),(R Z6330 u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u116 Z2647 116),(R Z7372 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),Z5483,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6715,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4490 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5726 u114 114),Z1373,Z1373⟩,⟨(R u107 Z2275 107),Z6860,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z4866 u12 12) u42 42) u106 106),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1597,Z5994,Z1597,Z1597⟩,⟨Z2459,(R Z7183 u104 104),Z2459,Z2459⟩,Z3534⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5221,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z6398,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2744,(R Z7446 u28 28),Z2744,Z2744⟩,Z3778⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4170 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5602 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6765,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),(R Z7741 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4568 u42 42) u106 106) u114 114),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1430,(R (R Z5764 u42 42) u106 106),Z1430,Z1430⟩,⟨Z2323,(R Z6912 u104 104),Z2323,Z2323⟩,Z3352⟩,⟨⟨(R u71 Z742 71),(R Z5072 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z6078,Z1644,Z1644⟩,⟨(R Z2504 u104 104),Z7299,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3613⟩,⟨⟨Z958,Z5266,Z958,Z958⟩,⟨Z1833,Z6466,Z1833,Z1833⟩,⟨Z2836,Z7497,Z2836,Z2836⟩,Z3822⟩⟩,⟨⟨⟨Z289,Z4318,Z289,Z289⟩,⟨(R Z1206 u56 56),(R Z5638 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6799,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3191 62),(R Z7808 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4649 u114 114),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u93 Z1490 93),(R (R Z5785 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6942,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3422⟩,⟨⟨Z802,(R Z5130 u84 84),Z802,Z802⟩,⟨(R u1 Z1672 1),Z6230,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7328,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3651⟩,⟨⟨Z1046,Z5296,Z1046,Z1046⟩,⟨Z1897,(R Z6542 u28 28),Z1897,Z1897⟩,⟨(R u120 Z2859 120),(R Z7530 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3876,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u93 Z1054 93),Z5303,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1903,(R Z6566 u28 28),Z1903,Z1903⟩,⟨Z2865,Z7543,Z2865,Z2865⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4330 u42 42) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1222,Z5649,Z1222,Z1222⟩,⟨(R u107 Z2219 107),Z6805,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3205 126),(R Z7845 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z578,(R Z4679 u114 114),Z578,Z578⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5823 u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2382 126),Z6952,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3430⟩,⟨⟨(R Z807 u78 78),(R Z5143 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1695 65),(R Z6274 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z7338 u104 104),Z2632,Z2632⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3979 u12 12) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),Z5460,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1945,Z6650,Z1945,Z1945⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4446 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1353,(R Z5694 u114 114),Z1353,Z1353⟩,⟨(R u107 Z2239 107),(R Z6840 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z625 u9 9) u29 29),(R Z4830 u12 12),(R (R Z625 u9 9) u29 29),(R (R Z625 u9 9) u29 29)⟩,⟨(R u93 Z1583 93),Z5871,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R Z6994 u28 28),Z2435,Z2435⟩,Z3505⟩,⟨⟨(R u65 Z853 65),(R Z5176 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u106 106),Z6354,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7402,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3750⟩⟩,⟨⟨⟨Z141,(R Z4138 u84 84),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5494 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z6726 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z7668 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4515 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z5734,Z1379,Z1379⟩,⟨Z2286,Z6866,Z2286,Z2286⟩,Z3321⟩,⟨⟨(R u7 Z714 7),(R (R Z4892 u12 12) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6014,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2478 u64 64),(R Z7217 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3563⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5248 u42 42) u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1808 107),Z6414,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7463 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4195,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5611 u42 42) u106 106) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6772,Z2041,Z2041⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7750 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4575 u42 42) u106 106),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5770 u42 42) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2334,Z6924,Z2334,Z2334⟩,Z3372⟩,⟨⟨(R u71 Z751 71),(R Z5095 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,Z6174,Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z7307,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3618⟩,⟨⟨(R Z968 u84 84),(R (R Z5272 u42 42) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,(R Z6494 u28 28),Z1853,Z1853⟩,⟨(R Z2848 u56 56),Z7515,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1064 93),Z5432,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1919,Z6586,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7554,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4347 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5664 u42 42) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2223 107),(R Z6813 u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3211⟩,⟨⟨Z582,Z4719,Z582,Z582⟩,⟨Z1553,Z5830,Z1553,Z1553⟩,⟨Z2403,Z6956,Z2403,Z2403⟩,Z3454⟩,⟨⟨Z811,(R (R (R (R Z5151 u42 42) u84 84) u106 106) u114 114),Z811,Z811⟩,⟨(R u65 Z1703 65),Z6302,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2638 u52 52),Z7347,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R (R (R Z5467 u42 42) u106 106) u114 114),Z1107,Z1107⟩,⟨Z1957,(R Z6674 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7596 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4462,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R Z5709 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6849,Z2259,Z2259⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4849 u12 12) u42 42) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1588,Z5962,Z1588,Z1588⟩,⟨(R u107 Z2440 107),(R Z7011 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3517⟩,⟨⟨Z864,(R Z5192 u84 84),Z864,Z864⟩,⟨(R (R Z1764 u106 106) u114 114),Z6366,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2719,Z7408,Z2719,Z2719⟩,Z3757⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R (R Z4150 u42 42) u84 84) u106 106),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u7 Z1141 7),(R (R Z5588 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z7707 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4548,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5741 u114 114),Z1389,Z1389⟩,⟨Z2304,(R Z6875 u104 104),Z2304,Z2304⟩,Z3326⟩,⟨⟨(R u7 Z722 7),(R Z5062 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6038,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,Z7265,Z2487,Z2487⟩,Z3570⟩,⟨⟨Z935,Z5257,Z935,Z935⟩,⟨Z1820,(R Z6430 u104 104),Z1820,Z1820⟩,⟨(R u62 Z2777 62),(R Z7474 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4214 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5616 u42 42) u106 106),Z1182,Z1182⟩,⟨(R Z2054 u56 56),(R Z6783 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u116 Z3117 116),Z7769,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R (R Z517 u9 9) u12 12) u43 43),(R (R Z4584 u42 42) u106 106),(R (R (R Z517 u9 9) u12 12) u43 43),(R (R (R Z517 u9 9) u12 12) u43 43)⟩,⟨(R u93 Z1476 93),(R (R (R Z5775 u42 42) u106 106) u114 114),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2344 u125 125),Z6928,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3380⟩,⟨⟨(R u14 Z773 14),(R Z5116 u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1656,Z6190,Z1656,Z1656⟩,⟨(R u121 Z2548 121),Z7313,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩,⟨⟨Z976,Z5285,Z976,Z976⟩,⟨(R u116 Z1860 116),Z6510,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2852 120),(R Z7522 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5438,Z1077,Z1077⟩,⟨Z1923,(R Z6610 u104 104),Z1923,Z1923⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z7571,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4426,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5668 u42 42) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2230 107),(R Z6824 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z592,(R (R Z4760 u12 12) u84 84),Z592,Z592⟩,⟨Z1563,Z5837,Z1563,Z1563⟩,⟨(R Z2426 u43 43),(R Z6966 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3469⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z6318,Z1718,Z1718⟩,⟨(R u116 Z2644 116),(R Z7354 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5472 u42 42) u106 106),Z1114,Z1114⟩,⟨(R (R Z1973 u104 104) u118 118),Z6698,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z7608,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4475 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R (R Z5713 u42 42) u106 106),Z1369,Z1369⟩,⟨(R (R Z2268 u12 12) u42 42),Z6857,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u14 (R u10 Z663 10) 14),(R (R (R (R Z4862 u12 12) u42 42) u106 106) u114 114),(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨(R u93 Z1592 93),Z5982,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2451,Z7177,Z2451,Z2451⟩,Z3525⟩,⟨⟨(R u26 Z879 26),Z5214,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1788,(R Z6382 u104 104),Z1788,Z1788⟩,⟨Z2740,Z7427,Z2740,Z2740⟩,Z3763⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4166 u84 84) u114 114),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),Z5594,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6759 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4564 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1393,(R (R Z5761 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2318,Z6906,Z2318,Z2318⟩,Z3339⟩,⟨⟨(R u71 Z736 71),(R (R Z5067 u84 84) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R Z6062 u28 28),Z1638,Z1638⟩,⟨(R Z2501 u104 104),(R Z7283 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3579⟩,⟨⟨Z942,(R Z5262 u114 114),Z942,Z942⟩,⟨Z1827,Z6450,Z1827,Z1827⟩,⟨(R u62 Z2790 62),Z7494,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3809⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4231 u114 114),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1199,Z5633,Z1199,Z1199⟩,⟨(R (R (R Z2105 u9 9) u42 42) u43 43),Z6789,(R (R (R Z2105 u9 9) u42 42) u43 43),(R (R (R Z2105 u9 9) u42 42) u43 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7799,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4624,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1484 93),(R (R Z5781 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2348,Z6938,Z2348,Z2348⟩,Z3386⟩,⟨⟨Z791,(R Z5123 u84 84),Z791,Z791⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z7325,Z2579,Z2579⟩,Z3645⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5290,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1879,(R Z6534 u28 28),Z1879,Z1879⟩,⟨(R u120 Z2856 120),(R (R Z7526 u28 28) u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1092,(R (R Z5454 u42 42) u106 106),Z1092,Z1092⟩,⟨Z1931,Z6630,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7584,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4432 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5683,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2235 107),Z6832,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3256⟩,⟨⟨(R Z596 u74 74),(R (R (R Z4803 u12 12) u42 42) u106 106),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R Z1579 u29 29),Z5852,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2431,Z6985,Z2431,Z2431⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R Z5170 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1738 u2 2) u42 42),Z6334,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨(R u116 Z2648 116),Z7377,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u118 118),Z5484,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,Z6716,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4494,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨(R u107 Z2276 107),Z6862,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z705,(R (R (R Z4867 u12 12) u42 42) u106 106),Z705,Z705⟩,⟨Z1598,Z5998,Z1598,Z1598⟩,⟨Z2461,Z7195,Z2461,Z2461⟩,Z3545⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5237 u42 42) u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1793 107),Z6402,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2745,(R (R Z7448 u28 28) u104 104),Z2745,Z2745⟩,Z3780⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4174 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),Z5603,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4570 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,(R (R Z5766 u42 42) u106 106),Z1439,Z1439⟩,⟨Z2325,Z6916,Z2325,Z2325⟩,Z3353⟩,⟨⟨(R u71 Z745 71),(R Z5089 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R Z6082 u104 104),Z1646,Z1646⟩,⟨(R Z2505 u104 104),Z7300,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3614⟩,⟨⟨Z961,Z5267,Z961,Z961⟩,⟨Z1836,Z6470,Z1836,Z1836⟩,⟨Z2838,(R Z7502 u28 28),Z2838,Z2838⟩,Z3823⟩⟩,⟨⟨⟨Z292,Z4319,Z292,Z292⟩,⟨(R Z1207 u56 56),(R Z5641 u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),Z6800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7818 u104 104),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4659,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5788 u42 42) u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 Z2362 62),Z6946,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩,⟨⟨Z803,(R Z5136 u84 84),Z803,Z803⟩,⟨(R u1 Z1674 1),Z6234,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2585 u58 58),Z7331,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3661⟩,⟨⟨(R Z1047 u29 29),(R Z5298 u114 114),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1898,(R Z6546 u28 28),Z1898,Z1898⟩,⟨(R u120 Z2860 120),Z7532,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32978 ok32978)
