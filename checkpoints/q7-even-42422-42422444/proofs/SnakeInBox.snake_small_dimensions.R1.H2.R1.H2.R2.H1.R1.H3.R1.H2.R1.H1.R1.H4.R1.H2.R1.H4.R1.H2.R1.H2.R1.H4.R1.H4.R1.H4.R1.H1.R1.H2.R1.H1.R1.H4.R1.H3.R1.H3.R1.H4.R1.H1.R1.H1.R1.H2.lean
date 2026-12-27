import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944574500093963) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 963864884700430380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159879) (lf 5903624713299868942348) (lf 7047159879) (lf 7047159879)) (node (lf 3195149) (lf 7969849215037097885734) (lf 3195149) (lf 3195149))) (node (node (lf 774704907479523466) (lf 6346436649659320827928) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90068884532266470469812234) (lf 918834385984782390) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5839167571) (lf 936857583540027404) (lf 5839167571) (lf 5839167571)) (node (lf 3375425) (lf 7969876249829001691198) (lf 3375425) (lf 3375425))) (node (node (lf 117108525670547) (lf 6641584557038233780252) (lf 117108525670547) (lf 117108525670547)) (node (lf 797232803100295312) (lf 1053959967663194198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122060489179290) (lf 8781397859094644441110) (lf 122060489179290) (lf 122060489179290)) (lf 3539313)) (node (node (lf 120409073885339) (lf 819747497601056808) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 6124994647185017716744) (lf 1564735) (lf 1564735)) (node (lf 1630363545428901930) (lf 7453250305681208459296) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819747494782369803))) (node (node (node (lf 1597579) (lf 981901273039798283) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 7896026217641687826484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 6493929530858903093260) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227927) (lf 8781650069469870669862) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 7895981166252251250712) (lf 1695883) (lf 1695883)) (node (lf 33538124898341) (lf 981884781170737206) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295793812) (lf 7305604288900155785236) (lf 14295793812) (lf 14295793812)) (node (lf 3490125) (lf 8191327250706466537534) (lf 3490125) (lf 3490125))) (node (node (lf 84023517546404981246148614) (lf 810733701276532764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 693631316280950796) (lf 1482805) (lf 1482805)) (node (lf 14967062734) (lf 936859783234404374) (lf 14967062734) (lf 14967062734)) (lf 3539325)) (node (node (lf 88521223397517) (lf 8412670153098246389800) (lf 88521223397517) (lf 88521223397517)) (node (lf 499761) (lf 7969714090555602108424) (lf 499761) (lf 499761)) (node (lf 16040935598) (lf 8781505950983259668512) (lf 16040935598) (lf 16040935598)) (lf 918828891043889196))) (node (node (node (lf 319495) (lf 1026940568519524363) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 8412634130898297126964) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 8559982881516640485388) (lf 114912724082885) (lf 114912724082885)) (node (lf 3244321) (lf 7969903260431649685546) (lf 3244321) (lf 3244321))) (node (node (lf 10805715081) (lf 7896026202248525037592) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470564) (lf 954875277631717452) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976533143) (lf 7453232284685629177876) (lf 122609976533143) (lf 122609976533143)) (node (lf 3539291) (lf 8781650087062056714310) (lf 3539291) (lf 3539291))) (node (node (lf 5972893719) (lf 8043744272225569259548) (lf 5972893719) (lf 5972893719)) (node (lf 104465886920854) (lf 855777395541000234) (lf 104465886920854) (lf 104465886920854)) (node (lf 13134604255219358924836) (lf 7010510430214329516058) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 918817896196046872)) (node (node (lf 6375596055) (lf 6862999537914772619308) (lf 6375596055) (lf 6375596055)) (node (lf 6778560579) (lf 8560036922513145774088) (lf 6778560579) (lf 6778560579)) (node (lf 958565) (lf 6494001601647080685604) (lf 958565) (lf 958565)) (lf 954862086109429812))) (node (node (node (lf 106507) (lf 125353386098788) (lf 106507) (lf 106507)) (node (lf 128104447402121) (lf 8634058110177997701172) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448523) (lf 7305676342096147333132) (lf 14027448523) (lf 14027448523)) (node (lf 3391789) (lf 936856486444302384) (lf 3391789) (lf 3391789))) (node (node (lf 1237139) (lf 8634031073187070640152) (lf 1237139) (lf 1237139)) (node (lf 12819243183) (lf 8634040113371674230868) (lf 12819243183) (lf 12819243183)) (node (lf 14564384981) (lf 7010456384819777716246) (lf 14564384981) (lf 14564384981)) (lf 3359079)) (node (node (lf 119307817394313) (lf 774711501327269928) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584834534455803985946) (lf 1044957167193227358) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 108203214782563847118569510) (lf 936857584479551514) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 837755301926486044)) (node (node (lf 2617548835) (lf 8633895976193365557292) (lf 2617548835) (lf 2617548835)) (node (lf 6912794691) (lf 7453376393276635529224) (lf 6912794691) (lf 6912794691)) (node (lf 210014640652350) (lf 936853187104063524) (lf 210014640652350) (lf 210014640652350)) (lf 981884783385329718)))) (node (node (node (node (lf 286731) (lf 981896878281670732) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973254153) (lf 6493920523659648335884) (lf 5973254153) (lf 5973254153)) (node (lf 3162383) (lf 7453367402570055188518) (lf 3162383) (lf 3162383))) (node (node (lf 918828892453707914) (lf 7527028270378879615000) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 102815948431523) (lf 8043735279319965663286) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107586627) (lf 8560199054298754662412) (lf 6107586627) (lf 6107586627)) (node (lf 3457347) (lf 936857586895470654) (lf 3457347) (lf 3457347))) (node (node (lf 117110136316053) (lf 8043537106642709839900) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457376912) (lf 1026940568519573594) (lf 97318457376912) (lf 97318457376912)) (node (lf 6510338139) (lf 7453277321781414592534) (lf 6510338139) (lf 6510338139)) (lf 3473779)) (node (node (lf 8043618171440365453450) (lf 7822257249148155150376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 7969669054559328321544) (lf 516151) (lf 516151)) (node (lf 15973834922) (lf 7453277327278972731424) (lf 15973834922) (lf 15973834922)) (lf 981877087072370728))) (node (node (node (lf 873787397950750854) (lf 116557293076564) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 100617059377319) (lf 819754095073476660) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043708269824413548682) (lf 5903651734897633214476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3162395) (lf 7231979454286396899370) (lf 3162395) (lf 3162395))) (node (node (lf 927837190414745734) (lf 6715425574329711493144) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 26941055082509) (lf 1053942375477149750) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587159) (lf 6051252713483388846100) (lf 48934106587159) (lf 48934106587159)) (node (lf 3424597) (lf 936857587298123844) (lf 3424597) (lf 3424597))) (node (node (lf 819738705199775878) (lf 7822239228152575868956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148056213) (lf 855766400424722454) (lf 12148056213) (lf 12148056213)) (node (lf 1585320401457315872) (lf 1044949472826425366) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441023)) (node (node (lf 87971467575444) (lf 8412679160297501147176) (lf 87971467575444) (lf 87971467575444)) (node (lf 1597507) (lf 6493992579054663139336) (lf 1597507) (lf 1597507)) (node (lf 7449944113) (lf 936857584882204704) (lf 7449944113) (lf 7449944113)) (lf 981879282806915083))) (node (node (node (lf 1368199) (lf 1053962168632688730) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 954862083492184116) (lf 3288670245) (lf 3288670245)) (node (lf 114362968260804) (lf 6493974566855176880140) (lf 114362968260804) (lf 114362968260804)) (node (lf 3309861) (lf 972891880130543658) (lf 3309861) (lf 3309861))) (node (node (lf 14027071633) (lf 819738701910687768) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 963882476886474828) (lf 1433647) (lf 1433647)) (node (lf 999917878962077846) (lf 7231979442191768993812) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3408225) (lf 1071971074080358474) (lf 3408225) (lf 3408225))) (node (node (lf 2214797321) (lf 981870487116922908) (lf 2214797321) (lf 2214797321)) (node (lf 450585) (lf 999895882152001584) (lf 450585) (lf 450585)) (node (lf 127558718357668) (lf 7453250302382673575962) (lf 127558718357668) (lf 127558718357668)) (lf 83569326358539)) (node (node (lf 53328528777241) (lf 8043591158634331406380) (lf 53328528777241) (lf 53328528777241)) (node (lf 6778691653) (lf 936845488643506184) (lf 6778691653) (lf 6778691653)) (node (lf 974935) (lf 8191102056431446442020) (lf 974935) (lf 974935)) (lf 981883684142137396))) (node (node (node (lf 1155211) (lf 128652189450342) (lf 1155211) (lf 1155211)) (node (lf 128104984289417) (lf 1026919677932896308) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893198023) (lf 8781415867995595816972) (lf 13893198023) (lf 13893198023)) (node (lf 3522861) (lf 8191264192615101841456) (lf 3522861) (lf 3522861))) (node (node (lf 46732801122323) (lf 963853889986805784) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 8634058127770183745620) (lf 16040452267) (lf 16040452267)) (node (lf 119311374647448) (lf 936836693489877014) (lf 119311374647448) (lf 119311374647448)) (lf 3391851)) (node (node (lf 972865490711134344) (lf 7527082322370501181480) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12550758555) (lf 5682227753418909384712) (lf 12550758555) (lf 12550758555)) (node (lf 860263) (lf 8781559990880253329434) (lf 860263) (lf 860263)) (lf 981870490002604060)) (node (node (lf 6644129827) (lf 8633913990591875072044) (lf 6644129827) (lf 6644129827)) (node (lf 56630151012419) (lf 7969903241739952013320) (lf 56630151012419) (lf 56630151012419)) (node (lf 3195139) (lf 7453376408669798318116) (lf 3195139) (lf 3195139)) (lf 100064887046198)))) (node (node (node (node (lf 548899) (lf 1026932871938015243) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 94564845879340) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (node (lf 3293455) (lf 936859784308146214) (lf 3293455) (lf 3293455))) (node (node (lf 647199) (lf 756688306724732952) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 8634031089679745056822) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 5903633724897170210836) (lf 48933972254741) (lf 48933972254741)) (node (lf 3342663) (lf 936859785918758974) (lf 3342663) (lf 3342663))) (node (node (lf 954862087250813074) (lf 6862963500321660567580) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482915) (lf 8634103167064992415834) (lf 1482915) (lf 1482915)) (node (lf 6376087639) (lf 7969849206241004863510) (lf 6376087639) (lf 6376087639)) (lf 3187075)) (node (node (lf 18143888236557) (lf 8633913988392851816488) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316910) (lf 7453178234893030866952) (lf 12819316910) (lf 12819316910)) (node (lf 1957999) (lf 8781442900588476366880) (lf 1957999) (lf 1957999)) (lf 92368037265448))) (node (node (node (lf 4630585349) (lf 117654187327499) (lf 4630585349) (lf 4630585349)) (node (lf 819747502366670982) (lf 837768493180338228) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8634058124478159274122) (lf 6493947545257412608012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3293467) (lf 8191210146121038413866) (lf 3293467) (lf 3293467))) (node (node (lf 3288473613) (lf 7896017195049270280216) (lf 3288473613) (lf 3288473613)) (node (lf 11068316686594672508940) (lf 7822338323837052616762) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232641372183) (lf 7231844334202947633172) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359063) (lf 999913479639646276) (lf 3359063) (lf 3359063))) (node (node (lf 963870385950048390) (lf 7822257242551085383708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309015) (lf 1071941381562155034) (lf 4228309015) (lf 4228309015)) (node (lf 7181475939) (lf 6493974574551758274586) (lf 7181475939) (lf 7181475939)) (lf 9060532235)) (node (node (lf 2214846491) (lf 981877084589342760) (lf 2214846491) (lf 2214846491)) (node (lf 6644359235) (lf 8191093033839028895752) (lf 6644359235) (lf 6644359235)) (node (lf 202317522337840) (lf 8191264183819008819232) (lf 202317522337840) (lf 202317522337840)) (lf 94567060521004))) (node (node (node (lf 2751668233) (lf 125351037239307) (lf 2751668233) (lf 2751668233)) (node (lf 3288670217) (lf 8043744285419708792884) (lf 3288670217) (lf 3288670217)) (node (lf 114362968211596) (lf 7453205258689818394636) (lf 114362968211596) (lf 114362968211596)) (node (lf 3260711) (lf 7231979457584931782704) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 7896125281440327368728) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 112157031923788) (lf 7449485359) (lf 7449485359)) (node (lf 5973401685) (lf 936856484565254164) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 1044957173300133982) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 1026906483793362972) (lf 84122774184073) (lf 84122774184073)) (node (lf 335897) (lf 999903578733396030) (lf 335897) (lf 335897)) (node (lf 61029942616135) (lf 7231979445490303877146) (lf 61029942616135) (lf 61029942616135)) (lf 83569729011723)) (node (node (lf 87046200935750735069642768) (lf 8633886968994110799916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 7231979435594699227144) (lf 125907840311491) (lf 125907840311491)) (node (lf 7986667575) (lf 7969759141945038684196) (lf 7986667575) (lf 7986667575)) (lf 98965107032116))) (node (node (node (lf 1155085) (lf 6715317487938654404632) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957384) (lf 7896044233139708969014) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040714439) (lf 7231979437793722482700) (lf 16040714439) (lf 16040714439)) (node (lf 3277113) (lf 999913478297468976) (lf 3277113) (lf 3277113))) (node (node (lf 46732801187861) (lf 8634058094784834912280) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1026937270118940756) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 6272631657866327261206) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3539307)) (node (node (lf 50031738724379) (lf 810740298346299432) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 5534689829625983565832) (lf 4094124077) (lf 4094124077)) (node (lf 860201) (lf 8781650062872800903194) (lf 860201) (lf 860201)) (lf 85770967498780)) (node (node (lf 11476983971) (lf 8412634126500250615852) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 999913475613114376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3482023) (lf 7010555472807673069606) (lf 3482023) (lf 3482023)) (lf 1053942375476805643)))) (node (node (node (node (lf 1335431) (lf 1053954470104891403) (lf 1335431) (lf 1335431)) (node (lf 1026919682362613922) (lf 1053936877919060012) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 120410416455883) (lf 8559955859918876213260) (lf 120410416455883) (lf 120410416455883)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077))) (node (node (lf 1187975) (lf 6641602569237720039448) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 963870382661222454) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486509076) (lf 6051225691885624573972) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3375437) (lf 972891881472720958) (lf 3375437) (lf 3375437))) (node (node (lf 30238650343447) (lf 6715425576528734748700) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499283) (lf 128649974825056) (lf 1499283) (lf 1499283)) (node (lf 105784551419033653416149022) (lf 7453367393773962166294) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3416479)) (node (node (lf 10478020867438799962124) (lf 8412634124301227360296) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228358177) (lf 7231844327605877866504) (lf 4228358177) (lf 4228358177)) (node (lf 7449927759) (lf 936853186835628064) (lf 7449927759) (lf 7449927759)) (lf 810742494416699403))) (node (node (node (lf 2483200005) (lf 117654589980683) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 7822338320538517733428) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 7453178237092054122508) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3490077) (lf 7969876238833885413418) (lf 3490077) (lf 3490077))) (node (node (lf 9731940489) (lf 810731502655930392) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 954865382429720634) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215052822) (lf 7969714097152671875092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3391835) (lf 999913479773864006) (lf 3391835) (lf 3391835))) (node (node (lf 1677910037) (lf 8043735265026314502172) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 1044923082332766240) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139018789) (lf 7453205266386399789082) (lf 57731139018789) (lf 57731139018789)) (lf 819738704125280280)) (node (node (lf 2080595991) (lf 1053934678895755304) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 7453232278088559411208) (lf 13624729795) (lf 13624729795)) (node (lf 974947) (lf 1044949473497514016) (lf 974947) (lf 974947)) (lf 819754097556504628))) (node (node (node (lf 83572548509830) (lf 6845890571) (lf 83572548509830) (lf 83572548509830)) (node (lf 92919941079177) (lf 8634040095779488186420) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 7969732107153134878732) (lf 7449731147) (lf 7449731147)) (node (lf 3195179) (lf 7969849220534656024624) (lf 3195179) (lf 3195179))) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 8043744303011894837332) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 972891878654148628) (lf 6510288981) (lf 6510288981)) (node (lf 3424613) (lf 8781695136252470034526) (lf 3424613) (lf 3424613))) (node (node (lf 119307280507017) (lf 6715389554328785485864) (lf 119307280507017) (lf 119307280507017)) (node (lf 33539064422427) (lf 122059750285406) (lf 33539064422427) (lf 33539064422427)) (node (lf 61029808365607) (lf 8191210137324945391642) (lf 61029808365607) (lf 61029808365607)) (lf 810733698323546123)) (node (node (lf 10805805208) (lf 7896026213243641315372) (lf 10805805208) (lf 10805805208)) (node (lf 125358017388738) (lf 7969849198544423469064) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986864223) (lf 7453277329477995986980) (lf 7986864223) (lf 7986864223)) (lf 837769595577647158))) (node (node (node (lf 95118293082253) (lf 8043483061248158040088) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 837769593094619190) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912791199888) (lf 8191210129628363997196) (lf 114912791199888) (lf 114912791199888)) (node (lf 3473723) (lf 8781650074967428808752) (lf 3473723) (lf 3473723))) (node (node (lf 86321931657363) (lf 1026904284770107416) (lf 86321931657363) (lf 86321931657363)) (node (lf 401453) (lf 981902373356781654) (lf 401453) (lf 401453)) (node (lf 14899962058) (lf 7305658333195195957270) (lf 14899962058) (lf 14899962058)) (lf 3441009)) (node (node (lf 85232590957989897477251082) (lf 7527091329569755938856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 499741) (lf 7453151213295266594824) (lf 499741) (lf 499741)) (node (lf 61030076801067) (lf 7453232291282698944544) (lf 61030076801067) (lf 61030076801067)) (lf 774711497837576203)) (node (node (lf 29140078370853) (lf 8412670155297269645356) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 8781650052977196253192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3227913) (lf 8781442903887011250214) (lf 3227913) (lf 3227913)) (lf 981886982677020730))))) (node (node (node (node (node (lf 155653) (lf 963882476215304203) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 8412679162496524402732) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973270537) (lf 6051198665889813790732) (lf 5973270537) (lf 5973270537)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 918820095555379338) (lf 6641584554839210524696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 90068884532267569981440010) (lf 8412634131997808754742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 936859782563315724) (lf 6107603027) (lf 6107603027)) (node (lf 3408193) (lf 8560172060188781084734) (lf 3408193) (lf 3408193))) (node (node (lf 117110136283283) (lf 6715371533333206204444) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457409704) (lf 1026938369630568534) (lf 97318457409704) (lf 97318457409704)) (node (lf 1826911) (lf 6494019608349008805910) (lf 1826911) (lf 1826911)) (lf 3359091)) (node (node (lf 120409073868947) (lf 8412535045109425029160) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 7010438362724686807048) (lf 4228341815) (lf 4228341815)) (node (lf 1630361895557480490) (lf 8781415878990712094752) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819747500486737960))) (node (node (node (lf 1335443) (lf 116557561462868) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8043600170231632674868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439491) (lf 7010438364923710062604) (lf 120410416439491) (lf 120410416439491)) (node (lf 3277079) (lf 7010555475006696325162) (lf 3277079) (lf 3277079))) (node (node (lf 1433735) (lf 8043555118842196099096) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8634058111277509328950) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551593620) (lf 7453178241490100633620) (lf 118761551593620) (lf 118761551593620)) (node (lf 3539277) (lf 8781623061066245931070) (lf 3539277) (lf 3539277))) (node (node (lf 84023517546408279781031942) (lf 8412526031313100505116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074917) (lf 720652914045222924) (lf 4094074917) (lf 4094074917)) (node (lf 14967029966) (lf 7969903249436533407766) (lf 14967029966) (lf 14967029966)) (lf 3359103)) (node (node (lf 86322065875085) (lf 954855486825070632) (lf 86322065875085) (lf 86322065875085)) (node (lf 499745) (lf 8191075019440519381000) (lf 499745) (lf 499745)) (node (lf 131407344681134) (lf 7453367399271520305184) (lf 131407344681134) (lf 131407344681134)) (lf 918828887084204043))) (node (node (node (lf 581639) (lf 1026940571136852058) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 918833286875807796) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 8781343810401557757964) (lf 114912724082829) (lf 114912724082829)) (node (lf 3277089) (lf 8191264189316566958122) (lf 3277089) (lf 3277089))) (node (node (lf 11879456905) (lf 8043600154838469885976) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470540) (lf 954875278034370636) (lf 96768634470540) (lf 96768634470540)) (node (lf 122060287959238) (lf 7453250299084138692628) (lf 122060287959238) (lf 122060287959238)) (node (lf 3318163) (lf 8781695123058330501190) (lf 3318163) (lf 3318163))) (node (node (lf 2214797333) (lf 963856088607408156) (lf 2214797333) (lf 2214797333)) (node (lf 450613) (lf 909820591069544490) (lf 450613) (lf 450613)) (node (lf 128108474179749) (lf 7453232287984164061210) (lf 128108474179749) (lf 128108474179749)) (lf 954846693215076376)) (node (node (lf 6375858207) (lf 7527082324569524437036) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 7453250292487068925960) (lf 46734412128323) (lf 46734412128323)) (node (lf 958549) (lf 7453232293481722200100) (lf 958549) (lf 958549)) (lf 954862086377865268))) (node (node (node (lf 221195) (lf 125351171489803) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 1026919677798645812) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 7453250294686092181516) (lf 14027448519) (lf 14027448519)) (node (lf 3440941) (lf 7453376415266868084784) (lf 3440941) (lf 3440941))) (node (node (lf 1269907) (lf 8043744270026546003992) (lf 1269907) (lf 1269907)) (node (lf 16040468655) (lf 981901273442500692) (lf 16040468655) (lf 16040468655)) (node (lf 119311441764505) (lf 7453178242589612261398) (lf 119311441764505) (lf 119311441764505)) (lf 3424615)) (node (node (lf 720660063086346376) (lf 774711501729923112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414163272302936090) (lf 1071978764957499486) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1908841) (lf 936859783502839834) (lf 1908841) (lf 1908841)) (lf 918820090991050763)) (node (node (lf 2885984291) (lf 7822257251347178405932) (lf 2885984291) (lf 2885984291)) (node (lf 6912860231) (lf 936857583271591944) (lf 6912860231) (lf 6912860231)) (node (lf 210014640521278) (lf 7969849213937586257956) (lf 210014640521278) (lf 210014640521278)) (lf 981884780365135883)))) (node (node (node (node (lf 548875) (lf 112159246516300) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 981879283612598316) (lf 125906229436579) (lf 125906229436579)) (node (lf 7046995977) (lf 7010429357724455305228) (lf 7046995977) (lf 7046995977)) (node (lf 3211535) (lf 936856485773213734) (lf 3211535) (lf 3211535))) (node (node (lf 139275) (lf 7822176175558769311768) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 954863183003811894) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 8781559983183671934988) (lf 1744981) (lf 1744981)) (node (lf 3227975) (lf 7969885257028256448574) (lf 3227975) (lf 3227975))) (node (node (lf 117110136348821) (lf 756690505747988508) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318323159184) (lf 119853613318234) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510338135) (lf 7231979443291280621590) (lf 6510338135) (lf 6510338135)) (lf 3539315)) (node (node (lf 981886983751221386) (lf 7896044225443127574568) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341815) (lf 8191029983444245594120) (lf 4228341815) (lf 4228341815)) (node (lf 130857655943338) (lf 936845490254118944) (lf 130857655943338) (lf 130857655943338)) (lf 92368037216296))) (node (node (node (lf 872488965) (lf 116555078336523) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 8633895980591412068404) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 6051225687487578062860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3195163) (lf 7453340383171314171946) (lf 3195163) (lf 3195163))) (node (node (lf 1187857) (lf 6862999526919656341528) (lf 1187857) (lf 1187857)) (node (lf 33538393350157) (lf 1026920777444524086) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 6125039689778361270292) (lf 52232775721031) (lf 52232775721031)) (node (lf 3473749) (lf 7969885260326791331908) (lf 3473749) (lf 3473749))) (node (node (lf 963853893275631750) (lf 8043600157037493141532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148048020) (lf 909809595953266710) (lf 12148048020) (lf 12148048020)) (node (lf 193520556818464) (lf 8781650060673777647638) (lf 193520556818464) (lf 193520556818464)) (lf 3473791)) (node (node (lf 87971467575436) (lf 963862686079828008) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 7453223270889304653832) (lf 4765294659) (lf 4765294659)) (node (lf 24696963176) (lf 8560181050895361425440) (lf 24696963176) (lf 24696963176)) (lf 94567060471852))) (node (node (node (lf 1630343) (lf 1053962166686400523) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 8412670159695316156468) (lf 26940786647049) (lf 26940786647049)) (node (lf 936861435992506508) (lf 7010483400919983849484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162407) (lf 999913477894815786) (lf 3162407) (lf 3162407))) (node (node (lf 14027202705) (lf 8633895965198249279512) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 8412679180088710447180) (lf 3288719403) (lf 3288719403)) (node (lf 122060220711062) (lf 7453340371076686266388) (lf 122060220711062) (lf 122060220711062)) (node (lf 3440993) (lf 999917878491463768) (lf 3440993) (lf 3440993))) (node (node (lf 5972959257) (lf 1026906483659112476) (lf 5972959257) (lf 5972959257)) (node (lf 434217) (lf 1071953476190060592) (lf 434217) (lf 434217)) (node (lf 15369535652) (lf 936842191316533274) (lf 15369535652) (lf 15369535652)) (lf 83572212629528)) (node (node (lf 2214830097) (lf 810742497369554988) (lf 2214830097) (lf 2214830097)) (node (lf 5704818693) (lf 7969786148149640167432) (lf 5704818693) (lf 5704818693)) (node (lf 974903) (lf 8560036937906308562980) (lf 974903) (lf 974903)) (lf 98965106982964))) (node (node (node (lf 1269899) (lf 6198808653873847435288) (lf 1269899) (lf 1269899)) (node (lf 792726454291169416) (lf 8634103146174271488052) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 7010555458514021908492) (lf 14966972619) (lf 14966972619)) (node (lf 3424565) (lf 8560199074089963962416) (lf 3424565) (lf 3424565))) (node (node (lf 29139004497941) (lf 8634040080386325397528) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 1026937269984690260) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 7969714098252183502870) (lf 1794139) (lf 1794139)) (lf 3441003)) (node (node (lf 972865490711117960) (lf 7822230227550390878248) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155389082) (lf 5903588682303826657288) (lf 104466155389082) (lf 104466155389082)) (node (lf 860261) (lf 972891879056801818) (lf 860261) (lf 860261)) (lf 85768349646859)) (node (node (lf 11208532131) (lf 7822338316140471222316) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 8191264170624869285896) (lf 56630687948871) (lf 56630687948871)) (node (lf 3227907) (lf 8781623046772594769956) (lf 3227907) (lf 3227907)) (lf 1026920779659116598)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112157031759883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1053936877919010860) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 936830095748923404) (lf 58829979623499) (lf 58829979623499)) (node (lf 3178773) (lf 7969903258232626429990) (lf 3178773) (lf 3178773))) (node (node (lf 647215) (lf 8412471985918548705304) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 8043744286519220420662) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12544308436063486623812) (lf 7010438369321756573716) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3408201) (lf 8191264200311683235902) (lf 3408201) (lf 3408201))) (node (node (lf 954862087519248530) (lf 7822194192156302082076) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482899) (lf 1053962166686498906) (lf 1482899) (lf 1482899)) (node (lf 6376087631) (lf 8191210135125922136086) (lf 6376087631) (lf 6376087631)) (lf 3219847)) (node (node (lf 15944730714125) (lf 7822338313941447966760) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 936833394015420424) (lf 12819284142) (lf 12819284142)) (node (lf 7449960551) (lf 7231979448788838760480) (lf 7449960551) (lf 7449960551)) (lf 92365822165003))) (node (node (node (lf 1409392645) (lf 117657073090646) (lf 1409392645) (lf 1409392645)) (node (lf 819750800968704134) (lf 8412553066105004310580) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1679437) (lf 7010456379322219577356) (lf 1679437) (lf 1679437)) (node (lf 3375389) (lf 8560145027595900534826) (lf 3375389) (lf 3375389))) (node (node (lf 2214731785) (lf 8043591147639215128600) (lf 2214731785) (lf 2214731785)) (node (lf 11068316684945203691532) (lf 8412634134196832010298) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 103367511432038939215151174) (lf 7305631310497920057364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3424599) (lf 1044949475913433156) (lf 3424599) (lf 3424599))) (node (node (lf 1253401) (lf 7896044218846057807900) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 909815093511405600) (lf 3691307031) (lf 3691307031)) (node (lf 7181492323) (lf 7010483408616565243930) (lf 7181492323) (lf 7181492323)) (lf 702645114081869848)) (node (node (lf 2214846487) (lf 8634058103580927934504) (lf 2214846487) (lf 2214846487)) (node (lf 97322144410151951708749891) (lf 8560027915313891016712) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 24696913968) (lf 8781559994178788212768) (lf 24696913968) (lf 24696913968)) (lf 94564845453323))) (node (node (node (lf 79790579942186610048679940) (lf 125353654517856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 963869282746941492) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 7969714092754625363980) (lf 1695823) (lf 1695823)) (node (lf 3309863) (lf 7305766433879904206896) (lf 3309863) (lf 3309863))) (node (node (lf 1812111379) (lf 8412634115505134338072) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1026932872072429644) (lf 3154468903) (lf 3154468903)) (node (lf 6510288983) (lf 7453376399873705295892) (lf 6510288983) (lf 6510288983)) (node (lf 3539297) (lf 1071978771064406110) (lf 3539297) (lf 3539297))) (node (node (lf 119307280507029) (lf 8634103132980131954716) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405152774043533336) (lf 114362497802310) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 61029942616103) (lf 7453340374375221149722) (lf 61029942616103) (lf 61029942616103)) (lf 1053925885017407512)) (node (node (lf 88521223381137) (lf 6863008545114027376684) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182403) (lf 7305766411889671651336) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908953) (lf 8191120070829955956772) (lf 1908953) (lf 1908953)) (lf 98962892029963))) (node (node (node (lf 42334217805837) (lf 6862891440528599253016) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915941000) (lf 8043618185729653817398) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040845519) (lf 7453340366678639755276) (lf 16040845519) (lf 16040845519)) (node (lf 3359035) (lf 1071971072335527984) (lf 3359035) (lf 3359035))) (node (node (lf 83417800140907063963435012) (lf 1026904284635856920) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 8634103163766457532500) (lf 3288703017) (lf 3288703017)) (node (lf 1558297154224209946) (lf 6493992586751244533782) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3285391)) (node (node (lf 32437673615379) (lf 8412526037910170271784) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094124061) (lf 5682263782215928414216) (lf 4094124061) (lf 4094124061)) (node (lf 15638241449) (lf 7453223284083444187168) (lf 15638241449) (lf 15638241449)) (lf 85768752300043)) (node (node (lf 1368227) (lf 7896161321232462676012) (lf 1368227) (lf 1368227)) (node (lf 113263053914246) (lf 1044949471886901256) (lf 113263053914246) (lf 113263053914246)) (node (lf 3383707) (lf 7453277330577507614758) (lf 3383707) (lf 3383707)) (lf 918836583665713163)))) (node (node (node (node (lf 1597575) (lf 1053954472319729740) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 6863008549512073887796) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129206509478091) (lf 8781316788803793485836) (lf 129206509478091) (lf 129206509478091)) (node (lf 3293461) (lf 972891879862108198) (lf 3293461) (lf 3293461))) (node (node (lf 1433745) (lf 6715389545532692463640) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8634040096878999814198) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 6125012668180596998164) (lf 119311307415701) (lf 119311307415701)) (node (lf 3391821) (lf 999913479236993086) (lf 3391821) (lf 3391821))) (node (node (lf 47830836387863) (lf 6862999529118679597084) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532067) (lf 1053967664244637796) (lf 1532067) (lf 1532067)) (node (lf 122610245099727) (lf 936856484699471894) (lf 122610245099727) (lf 122610245099727)) (lf 3441021)) (node (node (lf 10478020865789331144716) (lf 7896161319033439420456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516145) (lf 7305631303900850290696) (lf 516145) (lf 516145)) (node (lf 7449960551) (lf 7969849211738563002400) (lf 7449960551) (lf 7449960551)) (lf 810742500255236140))) (node (node (node (lf 4630683653) (lf 1053959967663112203) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 7896125296833490157620) (lf 2751782949) (lf 2751782949)) (node (lf 182524098199564) (lf 936833394283855884) (lf 182524098199564) (lf 182524098199564)) (node (lf 3522845) (lf 7453376411968333201450) (lf 3522845) (lf 3522845))) (node (node (lf 10805715085) (lf 8633886957998994522136) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 8634031091878768312378) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 8560009907512451268628) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440987) (lf 1044949476047650886) (lf 3440987) (lf 3440987))) (node (node (lf 18143619768329) (lf 954848889352650780) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292311) (lf 1071944680097038368) (lf 12819292311) (lf 12819292311)) (node (lf 13134604255219359170628) (lf 936836693758312474) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 819738698689216523)) (node (node (lf 4228112411) (lf 1026913080863129640) (lf 4228112411) (lf 4228112411)) (node (lf 111063963566275) (lf 936839991085285384) (lf 111063963566275) (lf 111063963566275)) (node (lf 974931) (lf 1071971071261786144) (lf 974931) (lf 974931)) (lf 837768490630152203))) (node (node (node (lf 92368641532038) (lf 9328967776) (lf 92368641532038) (lf 92368641532038)) (node (lf 128104447402149) (lf 981883681256456244) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 7010510422517748121612) (lf 6375989319) (lf 6375989319)) (node (lf 3244331) (lf 8191210149419573297200) (lf 3244331) (lf 3244331))) (node (node (lf 10403094675) (lf 954846690329395224) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 963886874932985940) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 999913476418420756) (lf 53332287332377) (lf 53332287332377)) (lf 3457381)) (node (node (lf 88520954912905) (lf 7822194198753371848744) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 127557308424296) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 8781505947684724785178) (lf 61029808136231) (lf 61029808136231)) (lf 810733704162213916)) (node (node (lf 10805805200) (lf 8043600165833586163756) (lf 10805805200) (lf 10805805200)) (node (lf 125358554259650) (lf 8191210127429340741640) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986864191) (lf 7969786163542802956324) (lf 7986864191) (lf 7986864191)) (lf 918834384642424843))) (node (node (node (lf 112710479126669) (lf 8412417942723020161048) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 7822338321638029361206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 7453367388276404027404) (lf 114912791199888) (lf 114912791199888)) (node (lf 3506491) (lf 7305793463174249873470) (lf 3506491) (lf 3506491))) (node (node (lf 99516071190675) (lf 8634103130781108699160) (lf 99516071190675) (lf 99516071190675)) (node (lf 401449) (lf 8634058128869695373398) (lf 401449) (lf 401449)) (node (lf 14899962010) (lf 7453232285785140805654) (lf 14899962010) (lf 14899962010)) (lf 3457393)) (node (node (lf 85232590957989897410068490) (lf 7822239234749645635624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074925) (lf 936830095480487944) (lf 4094074925) (lf 4094074925)) (node (lf 61030076604459) (lf 936839992695898144) (lf 61030076604459) (lf 61030076604459)) (lf 774711504212951080)) (node (node (lf 55528894308389) (lf 954857685848326188) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973270597) (lf 8781695088973470040072) (lf 5973270597) (lf 5973270597)) (node (lf 3260681) (lf 7231979452087373643814) (lf 3260681) (lf 3260681)) (lf 102263910301754))))) (node (node (node (node (node (lf 286725) (lf 981896878013235276) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 963864885103083564) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047012361) (lf 6124985642184786214924) (lf 7047012361) (lf 7047012361)) (node (lf 3260685) (lf 8560145025396877279270) (lf 3260685) (lf 3260685))) (node (node (lf 918828891648401546) (lf 6715371531134182948888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816082665643) (lf 918834386387435574) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 7969903243938975268876) (lf 5704933443) (lf 5704933443)) (node (lf 3522881) (lf 8781532989073698357310) (lf 3522881) (lf 3522881))) (node (node (lf 99516339658901) (lf 7822176177757792567324) (lf 99516339658901) (lf 99516339658901)) (node (lf 797232803100295312) (lf 8634103164865969160278) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332690034775) (lf 7453250300183650320406) (lf 53332690034775) (lf 53332690034775)) (lf 3391859)) (node (node (lf 837755303000948874) (lf 819747498003709992) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 516155) (lf 7453160220494521352200) (lf 516155) (lf 516155)) (node (lf 131407411765419) (lf 7010555469509138186272) (lf 131407411765419) (lf 131407411765419)) (lf 837761893560287243))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 819754094670823476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314800843) (lf 7453160222693544607756) (lf 129207314800843) (lf 129207314800843)) (node (lf 3293463) (lf 7453277332776530870314) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 774702705234247704) (lf 1695879) (lf 1695879)) (node (lf 33538124898317) (lf 1026920777310273590) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 7969687075554907602964) (lf 1761367) (lf 1761367)) (node (lf 3375445) (lf 8781650082664010203198) (lf 3375445) (lf 3375445))) (node (node (lf 118209782161559) (lf 810733701679185948) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557072917) (lf 909804098395127820) (lf 3557072917) (lf 3557072917)) (node (lf 53332690018337) (lf 8560199059796312801302) (lf 53332690018337) (lf 53332690018337)) (lf 3383707)) (node (node (lf 88521223348365) (lf 8043744278822639026216) (lf 88521223348365) (lf 88521223348365)) (node (lf 401441) (lf 8560009900915381501960) (lf 401441) (lf 401441)) (node (lf 131407344681134) (lf 936856485370560544) (lf 131407344681134) (lf 131407344681134)) (lf 918828891312324652))) (node (node (node (lf 1122439) (lf 119853613269003) (lf 1122439) (lf 1122439)) (node (lf 2751782921) (lf 7896161325630509187124) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 6051252709085342334988) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195173) (lf 8560199070791429079082) (lf 3195173) (lf 3195173))) (node (node (lf 14026940553) (lf 819738701508034584) (lf 14026940553) (lf 14026940553)) (node (lf 95119165653132) (lf 8634031101774372962380) (lf 95119165653132) (lf 95119165653132)) (node (lf 122060287959190) (lf 8560054943508725055508) (lf 122060287959190) (lf 122060287959190)) (node (lf 3342687) (lf 972891882278027338) (lf 3342687) (lf 3342687))) (node (node (lf 1677893641) (lf 963856089010061340) (lf 1677893641) (lf 1677893641)) (node (lf 3691421737) (lf 909823889604427824) (lf 3691421737) (lf 3691421737)) (node (lf 15571132612) (lf 936839992293244954) (lf 15571132612) (lf 15571132612)) (lf 981868290979348504)) (node (node (lf 1318945) (lf 7822230229749414133804) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 7969759126551875895304) (lf 5704884293) (lf 5704884293)) (node (lf 958517) (lf 936839992964333604) (lf 958517) (lf 958517)) (lf 963869285364187188))) (node (node (node (lf 352267) (lf 125353654534244) (lf 352267) (lf 352267)) (node (lf 128104984289445) (lf 98962892390452) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966989007) (lf 7969759128750899150860) (lf 14966989007) (lf 14966989007)) (node (lf 3457325) (lf 936859784979234864) (lf 3457325) (lf 3457325))) (node (node (lf 1220629) (lf 963853889584152600) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8412697198885266473044) (lf 11745452199) (lf 11745452199)) (node (lf 14564384921) (lf 7010483406417541988374) (lf 14564384921) (lf 14564384921)) (lf 3457383)) (node (node (lf 972865490711134356) (lf 6715425583125804515368) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325099) (lf 1071984262515638376) (lf 12819325099) (lf 12819325099)) (node (lf 7047274597) (lf 8191264180520473935898) (lf 7047274597) (lf 7047274597)) (lf 954848892238331932)) (node (node (lf 2886000675) (lf 8412553061706957799468) (lf 2886000675) (lf 2886000675)) (node (lf 6912925767) (lf 8191246156226359771144) (lf 6912925767) (lf 6912925767)) (node (lf 210014103650366) (lf 8191210142822503530532) (lf 210014103650366) (lf 210014103650366)) (lf 100064618610742)))) (node (node (node (node (lf 286739) (lf 112156629106699) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 8634058105779951190060) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159817) (lf 7231790286609372577804) (lf 7047159817) (lf 7047159817)) (node (lf 3244303) (lf 936857585284857894) (lf 3244303) (lf 3244303))) (node (node (lf 253969) (lf 7895963151853741735960) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 8412670160794827784246) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369429) (lf 972891878117277708) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260743) (lf 8191246185913173721150) (lf 3260743) (lf 3260743))) (node (node (lf 810733705035423890) (lf 8633832917002489233436) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1499317) (lf 1053962166686449754) (lf 1499317) (lf 1499317)) (node (lf 6510338127) (lf 7305766419586253045782) (lf 6510338127) (lf 6510338127)) (lf 3252619)) (node (node (lf 1286173) (lf 8043618178033072422952) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 8559964864919107715080) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772237994) (lf 7969786161343779700768) (lf 15772237994) (lf 15772237994)) (lf 92365419511819))) (node (node (node (lf 1409359877) (lf 116557561512020) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 7822257255745224917044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478226456714) (lf 6125012663782550487052) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3244315) (lf 936853187506716714) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 7527082313574408159256) (lf 1140957193) (lf 1140957193)) (node (lf 11068316686594672508964) (lf 8634103147273783115830) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 52232775720983) (lf 6493974571253223391252) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490133) (lf 7969903274725300846660) (lf 3490133) (lf 3490133))) (node (node (lf 7896026202252887867526) (lf 8412535038512355262492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 909811794976522266) (lf 1499191) (lf 1499191)) (node (lf 193520556769312) (lf 6051252716781923729434) (lf 193520556769312) (lf 193520556769312)) (lf 3506559)) (node (node (lf 86321998758028) (lf 981877084186689576) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 936838891573641224) (lf 5033746499) (lf 5033746499)) (node (lf 202317522337840) (lf 936859783905493024) (lf 202317522337840) (lf 202317522337840)) (lf 94564442800139))) (node (node (node (lf 1122313) (lf 1053962168901124186) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 954862083894837300) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260748) (lf 7231844329804901122060) (lf 114362968260748) (lf 114362968260748)) (node (lf 3211559) (lf 1044949474168602666) (lf 3211559) (lf 3211559))) (node (node (lf 7674638256168252833928) (lf 8412553050711841521688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 8634040108973627719756) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 7969849205141493235732) (lf 1777753) (lf 1777753)) (node (lf 3473761) (lf 1044953874765250648) (lf 3473761) (lf 3473761))) (node (node (lf 5972893705) (lf 85768752857116) (lf 5972893705) (lf 5972893705)) (node (lf 434201) (lf 909831586185822270) (lf 434201) (lf 434201)) (node (lf 127558718357668) (lf 7453277323980437848090) (lf 127558718357668) (lf 127558718357668)) (lf 1026904287253135384)) (node (node (lf 6509830173) (lf 8412526040109193527340) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 8560081958509419560968) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798679) (lf 7010528450110397169700) (lf 7986798679) (lf 7986798679)) (lf 98965375418420))) (node (node (node (lf 1400971) (lf 6346382606463792283672) (lf 1400971) (lf 1400971)) (node (lf 1044931881915957412) (lf 1053941275965571124) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714443) (lf 7453277316283856453644) (lf 16040714443) (lf 16040714443)) (node (lf 3522869) (lf 8781560002974881234992) (lf 3522869) (lf 3522869))) (node (node (lf 46731190542357) (lf 981868288093667352) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 116555078434900) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 8191075027137100775446) (lf 52232909840411) (lf 52232909840411)) (lf 3457387)) (node (node (lf 1269787) (lf 7896017203845363302440) (lf 1269787) (lf 1269787)) (node (lf 499771) (lf 7453115184498247565320) (lf 499771) (lf 499771)) (node (lf 7047258153) (lf 1044949473094860826) (lf 7047258153) (lf 7047258153)) (lf 85771235885084)) (node (node (lf 11476967587) (lf 7896125292435443646508) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8781559980984648679432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3293443) (lf 7453250308979743342630) (lf 3293443) (lf 3293443)) (lf 1026920777309929483)))) (node (node (node (node (lf 1138823) (lf 112159515000908) (lf 1138823) (lf 1138823)) (node (lf 810742502202319010) (lf 1026915279886385196) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291179273090748661770) (lf 7969660049559096819724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3195157) (lf 8191264187117543702566) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723245044590002182) (lf 756688307127386136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 963870382258569270) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544308436063486623764) (lf 7453160227091591118868) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244363) (lf 8560199081786545356862) (lf 3244363) (lf 3244363))) (node (node (lf 954862087519273109) (lf 774704904660156444) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1532087) (lf 125351171489888) (lf 1532087) (lf 1532087)) (node (lf 6376054863) (lf 8560145016600784257046) (lf 6376054863) (lf 6376054863)) (lf 3375485)) (node (node (lf 18143888187405) (lf 7896125290236420390952) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192430) (lf 6125039683181291503624) (lf 105015844192430) (lf 105015844192430)) (node (lf 909419) (lf 7305766425083811184672) (lf 909419) (lf 909419)) (lf 92368305700904))) (node (node (node (lf 2483134469) (lf 1026938369496236043) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 837768493582991412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 7231817308207136849932) (lf 42336231399437) (lf 42336231399437)) (node (lf 3391773) (lf 8781505956480817807402) (lf 3391773) (lf 3391773))) (node (node (lf 3288473609) (lf 810731502253277208) (lf 3288473609) (lf 3288473609)) (node (lf 11068316686594672459788) (lf 954865382027067450) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 103367511432038939215151126) (lf 7453205263087864905748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490135) (lf 8781695121958818873412) (lf 3490135) (lf 3490135))) (node (node (lf 18143619768341) (lf 8633913981795782049820) (lf 18143619768341) (lf 18143619768341)) (node (lf 7986405415) (lf 114359947665440) (lf 7986405415) (lf 7986405415)) (node (lf 6913024067) (lf 7231844337501482516506) (lf 6913024067) (lf 6913024067)) (lf 756688309610414104)) (node (node (lf 4228128799) (lf 1026913080728879144) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 6494001586253917896712) (lf 13356277955) (lf 13356277955)) (node (lf 958563) (lf 972891879459455008) (lf 958563) (lf 958563)) (lf 819754097288069172))) (node (node (node (lf 92919001391241) (lf 6845890567) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766601) (lf 8412679166894570913844) (lf 7046766601) (lf 7046766601)) (node (lf 5302214727) (lf 7010501415318493364236) (lf 5302214727) (lf 5302214727)) (node (lf 3326247) (lf 7453340386469849055280) (lf 3326247) (lf 3326247))) (node (node (lf 1812127763) (lf 918817893713018904) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 8634103159368411021388) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 936859783100186644) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375461) (lf 1071984268622545000) (lf 3375461) (lf 3375461))) (node (node (lf 88520954929289) (lf 1053928081826037788) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 999907976779907142) (lf 1531963) (lf 1531963)) (node (lf 65427989127207) (lf 936853186432974874) (lf 65427989127207) (lf 65427989127207)) (lf 756690501989793803)) (node (node (lf 88521156264080) (lf 7527091331768779194412) (lf 88521156264080) (lf 88521156264080)) (node (lf 125908377247941) (lf 7453340364479616499720) (lf 125908377247941) (lf 125908377247941)) (node (lf 1900760) (lf 8560054952304818077732) (lf 1900760) (lf 1900760)) (lf 1053941278180196404))) (node (node (node (lf 80999653353768227677749252) (lf 7822122132363240767512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 837769592691966006) (lf 1400875) (lf 1400875)) (node (lf 14027440332) (lf 936853185493450764) (lf 14027440332) (lf 14027440332)) (node (lf 3391803) (lf 8191327243009885143088) (lf 3391803) (lf 3391803))) (node (node (lf 83418980732527781374738436) (lf 83569729601560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 1053958868151615572) (lf 3288703017) (lf 3288703017)) (node (lf 1558295504352788506) (lf 7453223278585886048278) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375473)) (node (node (lf 85231410240267290920763402) (lf 810740298748952616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 499765) (lf 5903624711100845686792) (lf 499765) (lf 499765)) (node (lf 15638233256) (lf 8781388857392947822624) (lf 15638233256) (lf 15638233256)) (lf 1053928081825431563)) (node (node (lf 1400995) (lf 8043735273822407524396) (lf 1400995) (lf 1400995)) (node (lf 117661100425350) (lf 1071971069651173384) (lf 117661100425350) (lf 117661100425350)) (node (lf 3178761) (lf 7969786164642314584102) (lf 3178761) (lf 3178761)) (lf 963872580610506763)))) (node (node (node (node (lf 1204363) (lf 963886874261880843) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 6051207673089068548108) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162391) (lf 1044949473900167206) (lf 3162391) (lf 3162391))) (node (node (lf 1695889) (lf 6862963498122637312024) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 981884780768084022) (lf 33538393350187) (lf 33538393350187)) (node (lf 14497259716) (lf 7010456383720266088468) (lf 14497259716) (lf 14497259716)) (node (lf 3440973) (lf 1044949475510779966) (lf 3440973) (lf 3440973))) (node (node (lf 84022336846697872777953286) (lf 7896017197248293535772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532051) (lf 909801899371872264) (lf 1532051) (lf 1532051)) (node (lf 122610177982670) (lf 7453376400973216923670) (lf 122610177982670) (lf 122610177982670)) (lf 3473789)) (node (node (lf 10478020867438799912972) (lf 8043735271623384268840) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 516129) (lf 7453205256490795139080) (lf 516129) (lf 516129)) (node (lf 7449927759) (lf 8191210140623480274976) (lf 7449927759) (lf 7449927759)) (lf 819749693805658123))) (node (node (node (lf 73735) (lf 119853210615819) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 8043699249423435006004) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 7969687071156861091852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3178785) (lf 7969885246033140170794) (lf 3178785) (lf 3178785))) (node (node (lf 11879456909) (lf 6863008534118911098904) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 1026922976333529146) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881943) (lf 7453223277486374420500) (lf 122610110881943) (lf 122610110881943)) (node (lf 3473755) (lf 1071971073811923014) (lf 3473755) (lf 3473755))) (node (node (lf 2214797335) (lf 8412670146501176623132) (lf 2214797335) (lf 2214797335)) (node (lf 12282290327) (lf 855775196517744678) (lf 12282290327) (lf 12282290327)) (node (lf 13134604255219359170596) (lf 7969714100451206758426) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 819738704393715736)) (node (node (lf 6375596059) (lf 1053934678895804456) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 7969741112153366380552) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 8781650066171335786528) (lf 811091) (lf 811091)) (lf 918833285130780683))) (node (node (node (lf 92369178402950) (lf 128649974775819) (lf 92369178402950) (lf 92369178402950)) (node (lf 97318121824393) (lf 8412697181293080428596) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (node (lf 3260715) (lf 8781505959779352690736) (lf 3260715) (lf 3260715))) (node (node (lf 1220755) (lf 8412670144302153367576) (lf 1220755) (lf 1220755)) (node (lf 11879702699) (lf 8412679184486756958292) (lf 11879702699) (lf 11879702699)) (node (lf 5973385241) (lf 8781695095570539806740) (lf 5973385241) (lf 5973385241)) (lf 3506533)) (node (node (lf 119307817394325) (lf 7895981175048344272936) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371881812010) (lf 130855843307630) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 108203214782563847118798918) (lf 7453367395972985421850) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 819740897712504843)) (node (node (lf 10805772432) (lf 819749696624312364) (lf 10805772432) (lf 10805772432)) (node (lf 1026937276964839618) (lf 7453367386077380771848) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449862207) (lf 7231979450987862016036) (lf 7449862207) (lf 7449862207)) (lf 954863185621057590))) (node (node (node (lf 112711552868493) (lf 702645111598841880) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 7896125297933001785398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027440272) (lf 7969876222341210996748) (lf 14027440272) (lf 14027440272)) (node (lf 3522875) (lf 7453367415764194721854) (lf 3522875) (lf 3522875))) (node (node (lf 117108257235091) (lf 1053925882802782232) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 1026938369496318038) (lf 97318524526761) (lf 97318524526761)) (node (lf 122060489179290) (lf 7969741119849947774998) (lf 122060489179290) (lf 122060489179290)) (lf 3482023)) (node (node (lf 102814874558611) (lf 7896026211044618059816) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 7969660047360073564168) (lf 4094074909) (lf 4094074909)) (node (lf 1630363545429098570) (lf 7969741125347505913888) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810740295393411083)) (node (node (lf 55528894341157) (lf 8634031084182186917932) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047012421) (lf 5534689831825006821388) (lf 7047012421) (lf 7047012421)) (node (lf 3293449) (lf 7305766428382346068006) (lf 3293449) (lf 3293449)) (lf 1026922976333217803))))) (node (node (node (node (node (lf 548869) (lf 981896874993221643) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 981879283209945132) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047159877) (lf 6272559594774731063308) (lf 7047159877) (lf 7047159877)) (node (lf 3293453) (lf 8781505954281794551846) (lf 3293453) (lf 3293453))) (node (node (lf 7527046286980976582794) (lf 6862945483724127797272) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361732267) (lf 7896161326730020814902) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 8191264172823892541452) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 7453376422963449479230) (lf 3547567) (lf 3547567))) (node (node (lf 117108525703317) (lf 7895963154052764991516) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409680) (lf 1053959967663243350) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690034767) (lf 7010555464011580047382) (lf 53332690034767) (lf 53332690034767)) (lf 3424627)) (node (node (lf 981886983818403978) (lf 8633895973994342301736) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309023) (lf 936831194992132104) (lf 4228309023) (lf 4228309023)) (node (lf 15973834954) (lf 7305703374689027883040) (lf 15973834954) (lf 15973834954)) (lf 837761898996252712))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8412535051706494795828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 936831195260567564) (lf 129207314768067) (lf 129207314768067)) (node (lf 3326231) (lf 7969786166841337839658) (lf 3326231) (lf 3326231))) (node (node (lf 1695919) (lf 8412490000317058220056) (lf 1695919) (lf 1695919)) (node (lf 33538393350181) (lf 100062404018230) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721043) (lf 8559982885914686996500) (lf 52232775721043) (lf 52232775721043)) (node (lf 3391829) (lf 8781695118660283990078) (lf 3391829) (lf 3391829))) (node (node (lf 118209782145171) (lf 6863008536317934354460) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363716799950764670996) (lf 909808496441638932) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 193520556818520) (lf 972891878788366358) (lf 193520556818520) (lf 193520556818520)) (lf 3408255)) (node (node (lf 720662262378037388) (lf 963862685677174824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441185969645944864) (lf 6125057697579801018376) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 16040706222) (lf 7453376406470775062560) (lf 16040706222) (lf 16040706222)) (lf 963864887586111532))) (node (node (node (lf 1237127) (lf 119856096395354) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 8043735278220454035508) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 6125039685380314759180) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227941) (lf 8781559999676346351658) (lf 3227941) (lf 3227941))) (node (node (lf 11879587985) (lf 8412535036313332006936) (lf 11879587985) (lf 11879587985)) (node (lf 96768634421388) (lf 8043744298613848326220) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761685827734) (lf 7453277320681902964756) (lf 118761685827734) (lf 118761685827734)) (node (lf 3375457) (lf 999913480042299466) (lf 3375457) (lf 3375457))) (node (node (lf 5972893717) (lf 8634040082585348653084) (lf 5972893717) (lf 5972893717)) (node (lf 450601) (lf 114361021407280) (lf 450601) (lf 450601)) (node (lf 15571132580) (lf 7010528444612839030810) (lf 15571132580) (lf 15571132580)) (lf 83571944194072)) (node (node (lf 2214830105) (lf 7896017206044386557996) (lf 2214830105) (lf 2214830105)) (node (lf 6778626117) (lf 7453277314084833198088) (lf 6778626117) (lf 6778626117)) (node (lf 974951) (lf 7969741127546529169444) (lf 974951) (lf 974951)) (lf 981883680853491723))) (node (node (node (lf 614411) (lf 128649974824971) (lf 614411) (lf 614411)) (node (lf 128104447385737) (lf 1053941275965521972) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040730831) (lf 8191120057635816423436) (lf 16040730831) (lf 16040730831)) (node (lf 3506477) (lf 7969903263730184568880) (lf 3506477) (lf 3506477))) (node (node (lf 15944596496403) (lf 8412679151501408124952) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226795) (lf 981901273845153876) (lf 12819226795) (lf 12819226795)) (node (lf 14564368537) (lf 7453205264187376533526) (lf 14564368537) (lf 14564368537)) (lf 3359083)) (node (node (lf 972861642219094152) (lf 6862999535715749363752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 5460866824533992112136) (lf 105015911211163) (lf 105015911211163)) (node (lf 7047274597) (lf 8560199061995336056858) (lf 7047274597) (lf 7047274597)) (lf 981870486713761803)) (node (node (lf 6644097059) (lf 837764095536480300) (lf 6644097059) (lf 6644097059)) (node (lf 47834057990211) (lf 936859782294880264) (lf 47834057990211) (lf 47834057990211)) (node (lf 3162371) (lf 7453367401470543560740) (lf 3162371) (lf 3162371)) (lf 100062001020939)))) (node (node (node (node (lf 548883) (lf 112159514951756) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 1026915279752134700) (lf 125905692598437) (lf 125905692598437)) (node (lf 1477237858288304136) (lf 7305577262904345001996) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 3260687) (lf 8191246172719034187814) (lf 3260687) (lf 3260687))) (node (node (lf 385041) (lf 8043537104443686584344) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 954863183406465078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 1071971069919608844) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293511) (lf 8781541996272953114686) (lf 3293511) (lf 3293511))) (node (node (lf 954848893111279762) (lf 6641602571436743295004) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1532085) (lf 1026940568653824090) (lf 1532085) (lf 1532085)) (node (lf 6510338079) (lf 7453340372176197894166) (lf 6510338079) (lf 6510338079)) (lf 3449251)) (node (node (lf 18143888236565) (lf 837761896110571560) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819316918) (lf 5903651732698609958920) (lf 12819316918) (lf 12819316918)) (node (lf 130857655943338) (lf 8191147090228696973344) (lf 130857655943338) (lf 130857655943338)) (lf 1026913083346157608))) (node (node (node (lf 2483101701) (lf 117656804655190) (lf 2483101701) (lf 2483101701)) (node (lf 783718705347707014) (lf 8043618184630142189620) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8634058123378647646346) (lf 6272586616372495335436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3277083) (lf 7969849217236121141290) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 7822230218754297856024) (lf 2214731789) (lf 2214731789)) (node (lf 11068262641749675245580) (lf 1053942375477198902) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106488855) (lf 7010483405318030360596) (lf 48934106488855) (lf 48934106488855)) (node (lf 3539285) (lf 972891881875374148) (lf 3539285) (lf 3539285))) (node (node (lf 963870386017198214) (lf 8633895967397272535068) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228309031) (lf 114359545012250) (lf 4228309031) (lf 4228309031)) (node (lf 6913040483) (lf 6125039693076896153626) (lf 6913040483) (lf 6913040483)) (lf 3539327)) (node (node (lf 87971467526284) (lf 8412697174696010661928) (lf 87971467526284) (lf 87971467526284)) (node (lf 5570617411) (lf 7969732104954111623176) (lf 5570617411) (lf 5570617411)) (node (lf 24696963120) (lf 7969903254934091546656) (lf 24696963120) (lf 24696963120)) (lf 94567328907308))) (node (node (node (lf 1677860873) (lf 125351037239303) (lf 1677860873) (lf 1677860873)) (node (lf 7046766629) (lf 8634031088580233429044) (lf 7046766629) (lf 7046766629)) (node (lf 112713499443340) (lf 7305631306099873546252) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227943) (lf 1071971071932874794) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 7822338305145354944536) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1026932871938179148) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 7453367392674450538516) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490145) (lf 1071975472529522776) (lf 3490145) (lf 3490145))) (node (node (lf 88520954929301) (lf 1053928081825988636) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557105689) (lf 114361960931390) (lf 3557105689) (lf 3557105689)) (node (lf 57731273482279) (lf 936845489851465754) (lf 57731273482279) (lf 57731273482279)) (lf 83571944243224)) (node (node (lf 6509830169) (lf 810742497772208172) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 8781442887394336833544) (lf 117111747289283) (lf 117111747289283)) (node (lf 7986798647) (lf 7453250307880231714852) (lf 7986798647) (lf 7986798647)) (lf 1026919680415924276))) (node (node (node (lf 1663115) (lf 6641530511643681980440) (lf 1663115) (lf 1663115)) (node (lf 1044928033423917192) (lf 7822257256844736544822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966972615) (lf 7969786150348663422988) (lf 14966972615) (lf 14966972615)) (node (lf 3178809) (lf 972891880533196848) (lf 3178809) (lf 3178809))) (node (node (lf 46732801155093) (lf 8412697165899917639704) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 1053958868151566420) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 8560009908611962896406) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506539)) (node (node (lf 32437673631771) (lf 8043591156435308150824) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 936825697433911304) (lf 4094124085) (lf 4094124085)) (node (lf 7047258153) (lf 1071971070859132954) (lf 7047258153) (lf 7047258153)) (lf 1026906483658555403)) (node (node (lf 1351843) (lf 918828888426643500) (lf 1351843) (lf 1351843)) (node (lf 118211393151171) (lf 972891877848842248) (lf 118211393151171) (lf 118211393151171)) (node (lf 3318163) (lf 8560054953404329705510) (lf 3318163) (lf 3318163)) (lf 100064618659894)))) (node (node (node (node (lf 1204359) (lf 1053954472051294284) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102818) (lf 8634103141776224976940) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 113813212455107) (lf 8191020978444014092300) (lf 113813212455107) (lf 113813212455107)) (node (lf 3227925) (lf 8560199068592405823526) (lf 3227925) (lf 3227925))) (node (node (lf 1187979) (lf 8633832914803465977880) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 8412679167994082541622) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308434414017740820) (lf 936831195797438484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293515) (lf 8781560010671462629438) (lf 3293515) (lf 3293515))) (node (node (lf 1237015) (lf 8633850931400998748188) (lf 1237015) (lf 1237015)) (node (lf 1499299) (lf 1053967664244621408) (lf 1499299) (lf 1499299)) (node (lf 6376054815) (lf 8781505945485701529622) (lf 6376054815) (lf 6376054815)) (lf 3391869)) (node (node (lf 10478020867438799962132) (lf 8043699242826365239336) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516157) (lf 7010483398720960593928) (lf 516157) (lf 516157)) (node (lf 909415) (lf 7453340377673756033056) (lf 909415) (lf 909415)) (lf 1053934681110429736))) (node (node (node (lf 4630618117) (lf 1026938372113596502) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 8633913994989921583156) (lf 1384489) (lf 1384489)) (node (lf 182524098199620) (lf 7305604284502109274124) (lf 182524098199620) (lf 182524098199620)) (node (lf 3473693) (lf 7453367404769078444074) (lf 3473693) (lf 3473693))) (node (node (lf 3288604689) (lf 8412526029114077249560) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 8412670162993851039802) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 936836693355659284) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3359067) (lf 972891882009591878) (lf 3359067) (lf 3359067))) (node (node (lf 13745439023113) (lf 7896161312436369653788) (lf 13745439023113) (lf 13745439023113)) (node (lf 7986405399) (lf 999887086058979360) (lf 7986405399) (lf 7986405399)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 810731505138958360)) (node (node (lf 6375612447) (lf 92365822623784) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 7010510420318724866056) (lf 13624713411) (lf 13624713411)) (node (lf 958547) (lf 999913477223727136) (lf 958547) (lf 958547)) (lf 819754091852234763))) (node (node (node (lf 756688309946753158) (lf 9060532320) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121824421) (lf 963869283149594676) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 7453223273088327909388) (lf 6375989323) (lf 6375989323)) (node (lf 3162411) (lf 936853187909369904) (lf 3162411) (lf 3162411))) (node (node (lf 5570256915) (lf 7896161310237346398232) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 1053954470105104460) (lf 7449468971) (lf 7449468971)) (node (lf 5973401625) (lf 7969903248337021779988) (lf 5973401625) (lf 5973401625)) (node (lf 3391845) (lf 8781650096957661364312) (lf 3391845) (lf 3391845))) (node (node (lf 119307817394327) (lf 6641602578033813061672) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638710399003) (lf 118761215402072) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731273252903) (lf 7969849208440028119066) (lf 57731273252903) (lf 57731273252903)) (lf 810733703893778460)) (node (node (lf 88521156264080) (lf 7822239236948668891180) (lf 88521156264080) (lf 88521156264080)) (node (lf 116561924366530) (lf 936853185225015304) (lf 116561924366530) (lf 116561924366530)) (node (lf 25502318652) (lf 7010555471708161441828) (lf 25502318652) (lf 25502318652)) (lf 837769590141796363))) (node (node (node (lf 81000833945388945089052676) (lf 7895909108658213191704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 8412553067204515938358) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912791199888) (lf 7969849200743446724620) (lf 114912791199888) (lf 114912791199888)) (node (lf 3440955) (lf 8781623053369664536624) (lf 3440955) (lf 3440955))) (node (node (lf 83418980840616371656237074) (lf 1053925882802733080) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288702993) (lf 8412697199984778100822) (lf 3288702993) (lf 3288702993)) (node (lf 122610245001371) (lf 7010510428015306260502) (lf 122610245001371) (lf 122610245001371)) (lf 3408241)) (node (node (lf 85232590831888008332066826) (lf 6863008542915004121128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 499757) (lf 7010429355525432049672) (lf 499757) (lf 499757)) (node (lf 1925227) (lf 7010510433512864399392) (lf 1925227) (lf 1925227)) (lf 1053928084040663068)) (node (node (lf 1351717) (lf 954857685445673004) (lf 1351717) (lf 1351717)) (node (lf 117661570228358) (lf 8191327221019652587528) (lf 117661570228358) (lf 117661570228358)) (node (lf 3211529) (lf 8560081975002093977638) (lf 3211529) (lf 3211529)) (lf 981886979388424203)))) (node (node (node (node (lf 1335435) (lf 963886877818667092) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 7822239241346715402292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 6272568601973985820684) (lf 129206375243971) (lf 129206375243971)) (node (lf 3211543) (lf 8560289140584953397286) (lf 3211543) (lf 3211543))) (node (node (lf 1433739) (lf 7822194189957278826520) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 8412697182392592056374) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497259668) (lf 7231817312605183361044) (lf 14497259668) (lf 14497259668)) (node (lf 3457357) (lf 1071971073275052094) (lf 3457357) (lf 3457357))) (node (node (lf 84023517438318590189256710) (lf 8043591149838238384156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 837769598329962642) (lf 114358337052680) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 14967062742) (lf 936857584211116054) (lf 14967062742) (lf 14967062742)) (lf 3506557)) (node (node (lf 88521223397525) (lf 954855486422417448) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228259873) (lf 936836692550352904) (lf 4228259873) (lf 4228259873)) (node (lf 16040935630) (lf 8560145022098342395936) (lf 16040935630) (lf 16040935630)) (lf 837764092583575563))) (node (node (node (lf 188423) (lf 119856096346202) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 918833286473154612) (lf 3288670247) (lf 3288670247)) (node (lf 182524098150412) (lf 8191048000041778364428) (lf 182524098150412) (lf 182524098150412)) (node (lf 3211553) (lf 936859784576581674) (lf 3211553) (lf 3211553))) (node (node (lf 14026940557) (lf 7822239225953552613400) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 1026922976467779642) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441649815) (lf 7010510426915794632724) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490139) (lf 8560289158177139441734) (lf 3490139) (lf 3490139))) (node (node (lf 1677910025) (lf 8634031075386093895708) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 909818392046288934) (lf 105015642742935) (lf 105015642742935)) (node (lf 13134604253569890156580) (lf 7453223280784909303834) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 837753102903230488)) (node (node (lf 4228112407) (lf 6715425585324827770924) (lf 4228112407) (lf 4228112407)) (node (lf 5704818755) (lf 8191102041038283653128) (lf 5704818755) (lf 5704818755)) (node (lf 1666396741098553426) (lf 8781695102167609573408) (lf 1666396741098553426) (lf 1666396741098553426)) (lf 918833289358835764))) (node (node (node (lf 1138699) (lf 128652189450336) (lf 1138699) (lf 1138699)) (node (lf 128104984289447) (lf 981883681659109428) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 7010528436916257636364) (lf 7449862223) (lf 7449862223)) (node (lf 3309867) (lf 7453367408067613327408) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 954846690732048408) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 963886875335639124) (lf 11879702695) (lf 11879702695)) (node (lf 6510288921) (lf 5903651740395191353366) (lf 6510288921) (lf 6510288921)) (lf 3539301)) (node (node (lf 119307280490633) (lf 8043555127638289121320) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371881811994) (lf 999917872384557144) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 108203214782563847118798886) (lf 7453376403172240179226) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 837755296490422283)) (node (node (lf 1335331) (lf 819749697026965548) (lf 1335331) (lf 1335331)) (node (lf 125358554316997) (lf 936856483759947784) (lf 125358554316997) (lf 125358554316997)) (node (lf 210014640652382) (lf 7453340379872779288612) (lf 210014640652382) (lf 210014640652382)) (lf 963870384875814966))) (node (node (node (lf 112711552966797) (lf 8633778871607937433624) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 8043699250522946633782) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027423888) (lf 7453376395475658784780) (lf 14027423888) (lf 14027423888)) (node (lf 3350935) (lf 936856487383826494) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 6346436651858344083484) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390276241) (lf 117654590062678) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698496154) (lf 8560036930209727168534) (lf 14698496154) (lf 14698496154)) (lf 3506545)) (node (node (lf 120407060603027) (lf 8043600163634562908200) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009373) (lf 5903633718300100444168) (lf 4094009373) (lf 4094009373)) (node (lf 1630363545429098538) (lf 8560036935707285307424) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819747500218302504)) (node (node (lf 88253503491431971867082756) (lf 8043744281021662281772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 5682263784414951669772) (lf 4765294601) (lf 4765294601)) (node (lf 3178765) (lf 7453340380972290916390) (lf 3178765) (lf 3178765)) (lf 102261426962443))))))
set_option maxRecDepth 524288 in
private def p29015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc6f98ded1772350c67d904d026d1876032806904fe0a64040413781aa06ec1ad8065059e04dc0ba818d0c3a04ec6bc80bb0c5d18760dd80b5007a0d6c03282cf2002187431187110de617d4817865d05e609fa817c03d00ca3e84361865f205e0a0a317c13303a904de01e80650c5a18bc38686f30c421974800827f027604dc14c8d791fb233027bfd04b209a0b640209053172235346a48ce3016a090403281e5037e40547b78f7f1a72193c09b870d1946196c7ec829904f9414e16c804100c6418c1ad81e50506196c386864f20a63dba831d0631c490fe602583f8a0c70b640dd8d051786406e120901aa0c33fd4141505d89fe14827facff50c5d412e825905b209a417482fc39b1be541760dd82d920a20e6c5e38d0918da04fc0568f7ea03702d480d5051847e414282dcdff1caa2f5468782cd016a090409f90598372415e1998f7ea0ab0e6c7125053873641461228bc6a09f0e6c1ce8d88a09b0cbc1988cfaa097350c6a98b911a9a338c16c8241067202d409f81bf1efd412628589fea08f1c44314504581a204d408e5043804a0f6a02dc04500b53e167c282829ddf01b4777504181823e3281fc5691e79183e3078094a0270104809503d8196118c054503b819640e623280a8a06f0e244935035808e3dd2819c15100ad18663798618a06306340ea502f800a014a7cccf99012940b61698f6ea057032c814c06d05ba02a2216c06f08593e6e04a8f9b023d10c60378430a04f012416f80a8a04b0cbc7b75023850600340ba50218ab23bc280fc09d061140767e1865a8c13182404a4f719ee2088280dc13f1efd1c1638c87050b7d40661c28976a02f00f411e802f00a5405609d80b304820b347bfc03d1f421b0c329821f001a00147bf4fa1807a17f43128fa09f333e64112501381aa06e4032835b067205d480090119f3a18b2807c6c30cbd4036053847ca017011c25e812aa01307b416146918cfe1a42803c2bb03da0852802c60b01293f5e7eb80f2a0073f0c301500181aa047213dc35b04f53ffe243850509e13ff617083909ff72c3c2098ad29ff3019413d4ff78e4e19d638c86748c833e743204ff58de619727f9c0450186016a7f8c27d1fdf01d47f6c65f0d86181a7f5c0bd057a0c027f4c069017a0af40404fe79fce03ac077893e9fcf2384078887e9fcb1c9c35cc7190d713f8e7ce865a9fc3184404a46a78d6a1b4439646738e321a9a2f9c5f30ce53f7e2e4850b0bc53f7605c8fa5808a3e927edc38b06bd3f6605d8f949faf185438985f69fab055402e4fd388ce02a27e8c4730a413f3e05c8fae9f9b09f47c2c0951f0a19627e5c7110cad3f260f2855b044d3f1e386864e9f8b19047e1c70d0bf13eee02082411f753f0601f80951f36048a7dfc7250ce53ef606481dc9f7700b402946018e261802778c5bf0bae3bc43814fb98bc61c8e2eb8ef10e453ede77386d49f6b019402081e51f5209f43268fb38e2619627cccf990c9d3ec60208fa89f5f01a4040460d8c1a0252345c70d0d153eb629084c29f57194c361868e9f5307941104fa7834a07527d2c13300b13e8e1d684b107d93e86029800302393e7e037846101513e5e7cb80949f3b1c343104f9b8c423e66386860c9f2f183c791811c9f2b01a40d280809f271c4430e4f6d80a602547b685f49f231bcc3174f7b9ef6192a7c7c1b902393e3602280589f171c443254f89808a015a7c3c7130c553e16389860a830f01ac0c34f8381b204a27c0c6230de619427bfc11d00a63df630e8f7b8e2217d27bcc63f1eef1c4c30a4f7582aa01622f7c5ef0ca53dce39386e98e321ba27b8c653012a17bc308418b80d6062a7b7c1e5043d062e06f818a9edb1c443044f6b81360e527b4c04905d607ac116405d808a01727b3c72b0df716b42f8c5f10df53d9601382149ec701ac0c54f6180f611427afc1d3035d12ce2e683e509653d761c88f5b814e148a7a7c5d70a563d3c38b468183de00a22f9c5f30d013d662708f549eaf172c2f14f558216127a7a9c5271ea31a9c7a7c7190d913d360e9810703513d2e2718f49820e127a7a3c59707ca3af2383c7070b7d1aa638786a89e8b1afc368867a9e871a9435bc7250d6d1ac639286b09e830dac18d82908cd71c3c3354f3f85ca0a4279ec5df08ff16ac39187250de911d623a809d08fd3cee2e184d10902124a79cc02507ad3cde02280c304c6015a79ac04504ce0172799c32901ba0432782c3b91e093cc60378469077210c2797c0d902193cb65f78bf308022f8a795c09d0a413ca623784c10a393c9e02583f29e4b0114060815b00b11a363468f238de6188a790c04b08d20fca78fc0a1014a00a278ec5c10a823c6e2eb86d90e1e1c6a1f8c04b08d20fc2787c04501923c3a78cc47301513c5e232851c9e2b14242954f13818205540eb4f1181820114787c16100b13c36232847c9e170114061826300b53c26022826700b53c1e17185a69e0b01bc23484289e07118c780c04b076a0fca77fc46308f93bf602280c500b53bee23285209df3011423183f29def011406280589deb118c1f84ef3841600a2778c7250e293bbe17482929ddb104c2c046d78e321b5a775c2ad0bae199437e871c9dd3104c27a4ee78e4a1c8a772c2f90b653b8e1c18ee186da0d7276fc1f105ca08d276ec505090e13ba76dc2f90559) (q (ReplayFast.packedGroup 6 0x8dc7ea834080af015c310c39b1c55015e05c90350e3e015c68786211aa51c7e82f8dfe8e3b0b54812471b80823dc238cc0411f311c561dc8f208ca70b54329427b80ca09ea389c0431f91115e22b8fa28e23158c796470f818e076a386c1b320891c1e025903c8dfb06cc80a46f385a63ed2029c03d00a514fe2e0853e82eb018c0ba421f8082087a140c065050109f6032827c82ef018c0bb417b80c605ea03ac06100e91056033841487db010c1f6417980c605e2111c0410445089e020822684430104110422580820892091c03f0245047e01f811e824300fc090411d807e047203bc06100ed0c9e2e283268933170c24c44978b86125a24ac5c309290a0e03282828927170c249427f80ca09fa376c3771db515062e085408a77170429d453d8b8214f2373c04720651b8e38787068db31c3c37146b38e1e1aca368c70f0db11a6e38c87148d0f1c6434d46618e32198231ac7190c6917ae38685ea8c8f1c3432346178e1a185a304c7110c11179e38885e68d0b1a1c342467d8d0e19f2336c6870cd919a634386688c771a1c31d46cf8da21b3a35fc6d10d7d1ad636886b48d5b1b4435646a18da21a8231cc6d10c710ece37e83b28dcb1bf437646e18dfa1b9234fc6fd0d3d1b6e37e86da8bdb1c942f646c58e4a1b9a361c7250dc119fe33f86c48c931b0c32446718de619c22f4c7130bd1191638986448baf1c842eb47178e3e175a38ac7170bad1c2e38a85d68e131c742eb47038e36175a2dfc70b0b7d1a2638485be8bdb1c0c2df43b38d120eca009c5ed002517ae2f580128bd317a400945e78bce004a332c0412059197e06a803f1f1d195e0d886648c9f01b479f464b80963bd2321c0c91e1910a60378428811301a4044408580d20212116c049045910ae037842a885f01bc2174235809208d2118c049046108be024822e84670124119429780da0a5a147c06d051d0a460368290852701b4149429580da0a52094c047025104be023812e8263011c098408380d2020a043c069010d04b6023812c8257011c095418580d606120c4c06b03110fd602583f487ef012c1fb43f187720fc2314c0c51e1118560248ede8c2306940ad90008bf318741c3c355071d04de05c8f8c812b0bbc7e94081826e02546ff8e550c4638ac0f28d5300c639541668f831996020463980b1053e00cc0c98ff08103354c7c18ccb01a638ac0f280631caa0b340208b4d00d202ec0738bd5016a090401683f302663eec2fa85f70e221c4c2f3864b0cae18540098fa91ede09f429a85cf05320a74040818d059f03d42428ef081cf02ec81a4095826e190c3149067012a414c0738f9500c60b3c1ad81e505060e1c1209022870f0b3c5ce906116d9039e03182cf1bda2ee46bc8c5d06b602d40c8802b053e184204ad0551f060b3c023806520d2328c6a18b91187200b402081e5016a090414f827d0cb6197c38686c30bf2193c303860b1ede01d409980e7070e04a40128094a0d301947c182cf03760d6c83581e50506196c3869068a0db2de40c98b6ca0d7019462e8cc1053e034c0c9827f1fea05d27c1c047029e3e0a314c6430c52419e6a68df30cb33894031835b05b2079432c466580c6034c0c781748c5318a482a463f8dfa1992314c6430c5218fc82981e500ca0b3c1ad86598506196c38690668c5301941678643026e18a40f283f30266053c834870d0cb60a0c1ad8b911946182c7bd8658a0d30b3c833c64f0cb3010419790511edd182e05a8fba87e7011c0708128812b079402080650cb6196438687130bd6193c30580131f5202541f0845307e6357a314c0bb00ca0b3c32181371772350c01e80b503760d6c8328133029e3304128802d01a6014c2fa87110c52195c0ba818d0c39419605d81dca00302ec0ea4643826e190c6a690011be5418e02381550251400671282d903ca413c02381551e2604a40c680cf0ca5190e09b8643200201647ca500180b24002830c0b1053e0644812505b819e03643299031a06206440c78c10a06331440c98cb4a04b01941ad82830cbe1b0c3038653000601d2800d05303ca019402082cf06b60a0c32d870d0c9e0cbc80050238cb61c343278041059e40927f7c27d0cbe1b0c303903100e9194e03281bb06b641840ba464380b218fe1cf8d788c570194321863f0de61c4c32e862b204518467f7827e80b3011c0aa80c100b104de09b86111bfe39546a98e2b1a1e1884311c3a51b2d18860f280d50372018c16680410c4231cc14f827d0cb61c343278333200118860f282cd00820ccc11f8f6f0ca21bcc32786230e1a047432d813904fa332c14c8fd88c230e6c6a68df31c4a342403181bb06b6035416c81e50506196c32f870d0d8618843188f7f02ea04cc0e3818d1b1203040ea43e78162010402281e1047200d410f86530d8618442f68625012a004c09183a907ce129471d8ef51c7d40be7928cc09f2b0e7c6c04057859e40bc671833920b607940328041017201140998057046e3dbc327870d0cb609f414c813d02723e5469c505b867206fc167904b20a70e7c69c504b83ca019402080b9047e3dbc329864f0d861c34312865b023a09f406882991f2b3e54651502f83ca0194167835b0506196c386864f00820b3c8269001847e3dba7bfc1bb00820ce48004137826e416c6a9462f802e00941f94137a096) (ReplayFast.packedGroup 6 0x4cc8324cd788e23c02246c0bb091a334e0d281da891b02ec0f282cb19a619342f78fb30bfa09f4305848d053202142238cd499a741940f282cb043e0cb46928ccf070f17d47e583870505333e3058ccf02ae3252667c60b091a335c2018cd51e06334a246c0b50c16014c0188cce80770d0c079401384fe07941658013091a348c01d8c509a4707941658d1900762db268cc13320812f760f282cb190600ee14f803a891b004c099848d026e2e72303c6590cb5123605d801307d704cc0ee403b84fa196c7e38349043d004e13f8013015602c401d8c5116da40d468e403781563e32009c27f03ca0b2c01d801318a22e7414f827d0cb6403c7e38607043e0cb401b848d1a4a339c1a2c0d9025100de6289031068a32d2009c1e500820b2c0328d1916da0a7c379827d0cb6403c7ce8fc70c0e087c1968d231f062e140dc80d5023e3f8425283eb08a62f841fc83a9076a004c01b8bdc9a472db4836834516f1346679280c11f1a055468e829f1a3134766928c249a330794165827d201e181c6928c95184a00cc0c980748b330bbc23880a8868b00cc03a403b84fe00ec1a28b9d01723e34246c15101cd0d1605d81a503aa056c0a78d25170900ee13f805700762e741a281e505960a64379827d0cb63f1c10f832d1f52165c6d9439988a6166405482ef1b65039e6928ce6807709fc02b803b01cd03de177839081cf2de40698d25170a0be458e81e505961bcc13e865b0742185c7e39065043e055c196833506862fa41cc818d01ee12347d4902117d900ee05d827f01ce0a647e78085031a40940698f7d02aa05846928d231a4207940208065088e346401d849101ea184c2f383a907563be468e5033837a40b622d8fe0a04b3df40aa8c951a4b0ccc2a7c6651f02197a289c2ef0719039e05d827f03ca0b2c379827d0cb6185c7e3821f0b9e409419983a1068640b4069851301ee039c7c681551e1233d2073d02d0176039c81a8d2481cf153c81980e71e22348a819c5c3091a3bc2816c0bb206a3252812c18d0731408e05c805aa03b0cb41aa838ca02b1adc28384ee9fe30ed41ec4fed876a0f6a7e4c1e3005e17e613e901d00a509fe13f85f89f6b00d40f18fa380ea3fb413e45f9874a35e2254c299068b06a47e742f7853206347e7427f85ee317414f80b104fe17e411b80c11f1e33040c980d3006601d430186171f3a3f547c48cfb0266197c1a280f284ff3174058829f04fe33040c9803300ea180c7e184a917722cfe0a280528953317466080330162064c03a86031f3a185c069904102660554079835999f60d0c32f427f98ba02c414f8b3f05963c945dc802b1f4604cc0a7815d00a633ec70985f5037203543108f931f960cdc08f827f04fa12a41ac81e91de13e8e0ee80c91c211c7e196839285ef0bdc1248dc304a2094c5dc8e170c5238422fcc25117710bde2fc832d0176015c165871f1982034c2898dc320ca04cc7d180b51c222ee478781551c2633ec32f861f1eee3ecc17b827d000a0e640c680f5091612447048efd088e0f7c10780849f4704cc19680bb00d20b2c0328fa1177200b402985f51f26197c19d8cfa9f4304cc196804502aa33ec01f81b90cbe3c8c307845301520bbc70c845f20ba38527bec0bb1f191c7e1658fd90c221c9414c8bb90266053c05a8cfb03723e8432f900f1e4609f42fd800500a518860298f7d0cbd17e63108bb904a218845dc80b50176015c38f8cc1034a1c9404185f90266014c0188f959f6a382238fc0b50176034c016814500a617d42fb8fcb1eee3e542fc818d01ea1c7c67d81571c2612447048fa305323eee0428fb5888e38427d4c2ef07253e8e165838704fd17e62fa8fcb01760b2c2fc4f95a002063438f83f319f51c7e0168145016a014c2fb8f7701a603cc2fa8f9303720d0c08e462180ae184466080d3073206340738cfb037204e47088f0f1c26188408f84a5095a385427f8f168c43187c7c3838702e9144e165829b007202021ccc0bb03b502060f1832504fa07fc323865a80af0204196871f0082015c3108e551a9a38945a28c6d05aa0d6c0dd806303ca0a0c32d865d1f663f1c7c882270b8e3e546c48191015e0e640bc90050a2616747ccc7230bbd3e5672a81e51ee2331c16a835b065a0a0c32d8fc7043e08dc8288f8f8182056c7c44f7183261c827b7c7171e7f1b3c29346218c4241547154f33819211da796c18d0326330c0a78f329e4310dc77ac6a10e2d3b7e0c68f128c431c7c166805701020cb40f2862118720a7c76f827c8c43079416686211dbf196c7e3823f043d19667e386648c430a0c13e835b053e31ca02bc71f00ae188472a86591a99188e09d865e8c43188c3104edb8c16330c392c1a52001188e38f82cd00ae020419681e50c461c945ea82410cca19347d982f904f91c963928241073e2e72392c1e5059a0cb4332864d1f660a0c1ad90528c470794166832d0e4a2f5412086650c9a17bc7d985fd04fa0a647ec862319951c96196905103ca0b34332864d0bde3ecc2fe828304fa0d6c14c8b911fb2328c311c1450c15015e02b8623209e3952311c0570e3e020419686231b020e7c71546238c46414c6a94623847e188a390c0d30ca5188e0f282cd0cca19347d9828306b6188a02bc71f01020cb402b8e551a9a389416a835b03ca0a0c32d8fc7043e))) (q (q (ReplayFast.packedGroup 6 0x4c01d83a51b0100ee13f8013047e35241668057007602ac05880b51c7e318c5e180690bf20e1c155c0450cbe3b7c31285ef043e07846e786291c8a154c2ab8e470b3238ea01dc05704fe004c6a482ab0c16318c01d81bd1c86190c71f403b847e2f0c01580530bee3ddc30085f5208e0b3482c8d05070200ec0ab814f1c82330c069819302ea03cc07a807706de12441ae86790d3e10da01dc041059a018c11f8bc30056014c2fa860908a63e2c82390591a0a00ec10f800d098204ac01280d907f2330c71d819308b605dc71f8e4309d63c5a260cbc30982390c22d8e3f1c763c0c25f8e3708123902260c453098238ec22e8f6b1c8d00ee5e1802b00a617dc7bb832d02523e0c0678cc3032600ea305c01304fe35241558bc300ae182c0de8e431c7e119482e4da387661a2232cc2ef1e311846237906a8c1702ec03482cd047e4164682804700c60104308814f1986034c30585f5208e182422980a905de391c22f845d1c8638ec2608da30a39184605d8069059a08fc82c8d05008e018c02083811db61c9480085f50bee330c0c690470c123ddc069802d02ee05d422980f301ea120c1b780a905de0d74723867b08be4112155c0131a92030432c82aa87cf0c9403a80f30c2e180a155c0130c22318c13f823f1a92018c1668057070241040aa815b1a0a330c06a83330cbe064c01982ab07ce187c3128dcf0c023ddc2f7807501e6087c14c832103be085276fc3330cbe3e0411242ab8066064c069823f00c62d0c16683330cbe0f9c30f86251b9e18047bb8f870bde099c03a80f502ee05d410f82251c8a0aac241835d03ce15547f746118182015c13f8013047e352416685f90c2219660dc83868c23184466180d300d203040318b4300820e0432c821f044a00140f381e11b9e3b7c802860d1eee3e1c7ce811d1a0a05547ea900104ce0634722817702ea03cc07a855506de0d742418fee9dbf011422980a91c7e0bbc3148e470aa6391232cc0c10ca23c8c08e83868bf303041998387a06a3412009c27f059a0794009829f04fa196c7e38387047e0d24332438784fe07941668013053e09f432d8fc71f8602c40388387047e19941d2832d066634e46718f83194617e40198b911dbe3e8a009c27f070e30e411f8659026641a40098149026e2e42834c13301761c94651814520973e345c84659874a19626b2c1511f19196613f8387047e30e40f282cd1a7235947ec87250532053c13e8ce30cb60ccc32c4d65870e30e469c827f00ae35945c881e5059a0e04651860b0bea3f2c13e8283053a0d7c33e8b2d0bad359682580bb0c22328c834823f03ca0b340688333038219946b2864d0ca23ecc791828302420d542528f5ca0df1194291504b847e0b3482586110e4a2e440a780b520ae338a825d06f016a412c5c8506f994602ec11f806900ca0b34020904b1722182c2fa8f8b0c121994229833319c6011c05482ef1ad2117c22e8d651abe41ae26083f6a09702ec8259069a06a338a825c2cd0666412a7e2cfc503a1419e199865e9f6b0a8c7da4fa3853e3e8a13fcd4304fe37b2830c0270431417e05f82d303ca01040188e5f088e021414c827d0de63ecc8028f0307c6398a82ac0bb0816101472f8e63088e414e2318476a09f02ec23e50458d7e13ba6d1cda303b540f67df870aa067009c1ec4013802634e210bc1ef042d190629284ad03a2190408f502581520bbc73650218aa6155c73685991cc53fbe33e85be9ed70bbc2d34db1840a00a21c3c3a5070d348e14c8d22999f07bc10a4bdd865a0e321c3c27f047e004a167c3b507f1004e13f81e50596004c05a8387059e314414f802b04fa196c7e18daf00a50b3e1c3801304fe015c167809b01922f7405a81e50596333c6d885f51f163f2c10f827d065a0a7c7c18d1c9b63014c0158c82999f0b2c2fc85f5073307941cc45f9816a182c029802b18210b3e1c38013016a09fc0f282cb00ae0b3c6678133029e347414f802b0bf1333e05a81e500820b2c0328db1199e053409f8c85184a3e0c06c832d0256402c33284bf190e17bc8198c7e999f07946d88d1d164b0cec7c1448d88c63c9a167c387002602d413f81e500820b2c032848d02663494667829d053e2c9460880d3005a182c2fa85f71f863e2c7e585e71eee087c7d882830a6a0cd416783a908a60fa47938c7e859f18340b782ce999f04cc0f282cb04fa196c7e18cce891b0e1c2464db1816a0b2c032829f00563fba246c1ad03a90e1e00980b504fe0b2c2468daf070d368e2758da29b5f01940a28cb5026601040a6813f1b5e339c06c81290256402c19684bf1b6219946d381bd0bde40b26d1c18d02ed0e1e246801304fe015c7b58387017e36b21cccf8b1f96087c80e8282870f349467380d900d202d4165902502a636bc1cc8299010a0e1c19686650bde17f4029803120410e1e0348d2519ce0e6414c8085016a07941658dad088e368c018838700a50e6602380b503ca010416580650de609f432d900f07323f1c7f0821f037a100c1968db11b4e1304098502583ca04a419686650c9a17bc7d985fd04fa014c14c8031010a40866d684471b453fd60ba8ff505053dae246801304fe07941658057196a182c2fa8f8b1f96087c13e8283065a0a641aa8f6b1a4706a47d7448d802609fc02b8d2309193df60f7821a9a47) (ReplayFast.packedGroup 6 0x1401780311b86382415e8fba800b02cc0d8803d00c6014c2fa8fc31f26411c0028cfb01aa188c80e8174800b011c05484530c1a0b5c70c80951c21000e28c85f500a6000c00286528a330d6c16a90471f9616640068282850302cc05e818d1fd2370c0f1802f1f5e014c14c85f51f923f2c16a82d7050237fc70c835501ed0bde00980371bda350c28c82f71bfe17e6170827685ef02f45dc82f7034a3304069802d0ca616640ef81e30c5a370c30b82bd01e602141908e11042a111c1328e090816385a2ccc35b037605d228cc013031a0bde05e81da84ef0e4418a839280b30bdc0ba4037806e08dc7f98012806f350c6f680371af2016462e801300ae09dc2cc43598b1a1e5a13bc0af0322078c01a82a31f6a01d413b860319823e74323815106b207fa02cc0131a8637b401b8d79073a37fc17081b101860114034805707ce370c0f18059011e38440498e150a3205440af8cfb1c260354256811f0c3e3ecc13e85d985320c1a28cc3e71b86330401c84a90101024e170903a80b30f9c6e180690362030c022809300b20b5c70c8277198205440af8cfb1c26035432085f884ef078c0698039064a00ec309861b208e192432b827703fd0f9e170851280b3024c03482e1018601140f185191982054467d83e700b114660f180c301a600e4192803b0102186c14c8649010a080418082691c2e14e47ca409380d20b840d880c3008a018c0c6818f1f9e3fa466082991b8605440af81e319f6384c2ec809305ae386428c85f98cb2385228cc0d5036212b4292811f0c3e189c7d9867f050205c428c45d9807e09f47d9900507cf114c05443af81ba043a02cc1b100c600fc06a860f1fea3c8c1aa8bdd0cbd00de0098ded1a8600dc02c8c5d075e05540ad8cfb19820f9c0478599016300cc05843e78326035417080c307ce370c131830887cf00cc15183e68b333c2c6e143af9dee384202cc2e10186350c02b815502b633ec66081b901aa016404783af1b86144e1318fea875f0b840f1803901020a647e7818d1fea0bde1aa839080b3011403480a900b20b5c70c84671c2101666a1815519f603540dc803f008a01a4054845300c6183c7d08fe11f220e34807835500b2187202bc0c31f1900de6f68d43002637fc1ad803718ba015c6e182631faa0d04826836b12ed015e0f18f71205d00de6a18dff037637b41ad801300ae05540ad8cfb209a330406a811d006e187c6e18f871fd201660c6817480af37b46a18dff06b6004c79b8dc3006e33040d28f1306d60d0482688bc806f078c16a80d30072194c17b80808027004c6f98d4d1c4a0104169806300ae04cc01b8bc720a205240a6813f028a36247338d09198e1c947c180d918da0cb4805812b015a199473484bf0bde06f48168e62806f04cc6f98037048e08ec7358f351bb100de0998037026637cc71281e500c60b4c7ee8c6d1a3236240d88143029604f40c88cc71cce34247da80d9201637640958e691e6a12fc7358e630aae116c38d4057802635340318e251be60b4c020805700b22f1c8288d251a120ebc6c481b10166144c636802b0322014c2fa85f70c1218041cc845300ee026c21984771cc9144e28980bf1cc9144e03480b30362011c03182d30082144c73185f90c1217d4029905f1cc9144e03480b30362018c16980411cca417c04a80531cda17d430586088763036409843af9c4a349468481e500c60b4c0208b450a2602ac0568e6518da01a404a8e6d0b32398c2ad86f31f620a643268fd9198e034c01685e90c860ec41d790551cd216cc2ec85f10d111666231904e8a27079403180410a2631b401580530bea17dc7c586011eee19941968f83198e034c0c985e701ea01dc1d4848b08660f0c1eb8e5e8a27011c0f282d3008201a405d85130b3239a432c86111cda156c7314599817601a403181bd0b32114c22f90248b3340143048fb30bea09f40298299005a3f64663451385a61bcc7d882990bde3f642fe8cc7005a014a260cf8b1f610256023809480b3004c6f98059048e08ec7358dd90c52399202cc01300b236246f98e2503ca353403182d30082015c6928d09098202ac0578c6d1cca3e340a88159198e399c069818f0a26398c2cc8dd90c52100473545998072020401d82990c2602142f384470756397a289cd4d1b12331c0c780d300d23894022806308c6144c6ec86291cd6408469186f28a27079402080390076184c2f383a91e4d13066f98d4d1a4a34246c481b103ca018c169859902a205646638e6701a6063c7fa83550a2631b47da8dd90982054466381591cce144c6368033008a0b4c02d82671cd618f459284011cc518f602090050c123ddc31e80f509b20742592c453164a3b6e0108f268a270114169804100d202e42898e63164a182431e81d10c2214947344b2588a602a41778e6d0c17117c3088e688a27079416980410bf23f8438d85ef0ab61994736832d0a2517e6229845d204916667c684c1818a399202cc0c100b209fe11b805a81630a8c0404059802638946f98d4d1a4a0164684403b80720c94079401380ae09fc009803b01622f0c0a4813f028a36046828b25198502c6099823f1a92018c16680411a32360405b81b10286052c09e8cc31c82341406c812b0252402c25f832d1c8638ec22d8fe10e3217bc2ab821f1c8a078479a8dce8077)) (q (ReplayFast.packedGroup 6 0x122c24283c30d1239f41d983dd0aae150c74a41bd83762d3417b81bd05a6079403280410cba3f6466580d3005a014c2fa85f71f163f2c2f38f770cca3ec414185350b9e05bc07a84850e0a1c9c7ab43e98e3a3a5a001c013000a00dc33882d303ca0194020800307c60a0c1ad8b4d18e600ac02985f50bee3e2c30486011eee19947d88453065a173c1f48ccb1f06365c0c88077086611ec74843e9a08e0fa21f1c2d300ca010432d8fb31f863f1c80280531f62114c018802b07c631ec7808c7e8007004c00280370ce20b4c032804100061974042867f0bea182438e8e9708be117474986111d0d1c7617183068cff014c0188e7d088e3a42001c2d303ca0194020835b00060a0c0c6865b1f663fa47e18fc7200a405c0298fb108a600c41f18de71e0237a21f4c0d30326179c0bb807701ea14d41f484890786368a338c2d303ca19fc687835b00060a0c0c6865b1f86405c0298cf5005619c233fc2d320b119c67f48c248cbb0a6415e8fc91bbd00de00985f9006d191e6928cf48c5708ec6b94623847633d230bc1b10372339a06bc0e120c500de00980370186032c5f34037800a004c01b8d531722035c152c39d1a71035e16980d7031a144c61c82a51f6a338c3118d3e8a270694651832f0a26338c0aa8fd51e6e08dc69f8665064a183e328867106a5144e19781a5194606340df80d1023a187c3128f770bde00ec3328d3f048e3c246b340d785a607940bc8c39054a338c0aa8f371a7e0a8c06b42a585a6079419c81bf054a328c7c7823704c6199469f864d05463ecc13e42a585a6079403280410066034408e861f0c4a3c8c2f485ef0c1e0ea4113845307d23c9c6af417985a607947f48fcf1a7e0a6406bc23b04fa0cbc3034037800a0b4c0f280650082004c01b851305ee167430b8b1d17aa2e741ad86530e3a18ac14180d7054a074432e8fb31f224014385901502f1185e1698fb50c2e3c2c6ef461785a63ed40f28f712026182c45d81511e6e0e746b9459d80e20b4c0f2818d032240c45ce8d9706b60a0c32d8f9d0c8e3dfc673905b02a21b9c79b810d046e35cc1908035054607fa289c2d303ca019402081d50a262f541ad81bb1ee21c74809828316f20a645c2865b1f663e0c7e39005065a089c332859d046e185c5f6451385a63ed42898ddf04c63f5433f461785c60c12289c2d303ca0d6c3298f7120260a0c067865b1f8e12a40aa90631e6e0cb465e8665046e3e3a0eac07105a607940c681930a0e2f54836835b0506196c7ce8f7f170a053c0ea45078a0e332c7c782371a4a3c4c687450785a607941ad82830cb63e747e38f7f1e2612a664a8f8f046e11de8268664806f001416981e500ca0104009803708ee0bdc2548bd516da2e741ad901300d218ac1418b8503a219747d980471f2240140bc845309d6141c5f58f2901522f84171845d17d912a62548c73073a3142254c00500262c946b2872505a6079466580d3168a3a5c1718513095209f2289c65b0c2e00ec2898dde968b1c9466580d300b61306169823704c61302592c7250cff19fc687497785c63faa392c2d303ca0d6c32990130506034c32d8fc70c161c9445dc39d1969182e1ce8ce688ef00dc00281e508ee2f545b686532026034c5c28b79029e3e9a23bc037000a0b4c0f2860b18e60d6c32990130506033c0698c250cb6418c60886e71f8e0cb423b460b808a00dc00282d303ca0194020801300d225dc30581a50c3a332c31e865b04fa0a645928d0f02aa02a479b84530656377c3068325037a22ec74984730b152c966928991846e0c024bbc013006e001416982e303b6069430e8e971996034c33f8d0f02aa3f5479b8237098309a46ef8e950076154c26086128cff09fc692463d81a6185c7ce803b0a32377c311c2631fa9187616981e506b6194c809828301a6196c64a8fc70c7a3f5223bc2370cc900de00282d303ca019402080370c460bdc23b8bd516da0d6c30e447785a6079433f84768e4b18f4373467f831a0b4c0f28fcf053209f432d8f9d0cfe365c0c78ccb0e3f359428c467f831a3f3c14c805b0cb30794169827d0cb63f1c31ec2370c4f0cbc3324623806e063400282d303ca0194020860b17aa2db41ad81bb0c3b01a4141865b1f663e748028f7f08a62e1402380a88c17001416981e500ca010400980450c1631cc1ad81bb0506196c7d98f9d200a3dfc2298c2502aa02a41b5873e8c170b4c0f28fe91f9e0a6413e865b1f3a3f1c78985191efe413467a823b0cc914668338d0e806f0634002801305c6076c01b8bd516da0d6c7f4828117560bf41b5858b0476264201bc2d303ca00dc23bcc7320620d6c141865b1f3a3dfc6b28c24806f063401b42f7837606c46cb4281831a3eba01bcfcf05fa016a002c0131a8600dc5dc800518ba0a04170847705ee032c70842f7815a00ac17b85f70c02176403a4059a08e016223bc2e1015a00ac0c68191032635e466080c703aa053c67d82f70bea3e4c38f865e85ef014c11b8308850300dc5dc800518ba02b40158ded1a86004c6ff82810a32000c2ff823700ea01dc14c84331c22032c18080a708ed0a066a1800518ba004c0c681910e1e35e2002c0371772004c002823705020b841268feb1b850a0617b8d79073a37fa002c013017a01a401b8bb91a8637b417b8d7901660a040018dff05c2) (ReplayFast.packedGroup 6 0x17e4001800d016600140f2808b011a023c0208013009a365c65a8dad06b6034c01682831fea196c0c68fc70bd63fa41d48d73047a3ec41f0848d1b4d01360068005048a000c006808b011e02ac002801301620a04069802d06b2013404780ab04fe3fa47d781731bbd013601681e5008201341328ddf064a020414c8faf010a0634223803b1cfa184c30d85e70c920f04100404d809a09bc15e817982f20c1a140c1e5034e332a13fc3090616029c03f847a82f3029c82740b183ca069c748400d800602340478005002600345c881791aa60b8413f8c39015e358c69c81d501623c9465141d5846e05ba058c0b103aa34fc19982631faa338a13fc1791aa60b8405583e71a7e08ec6b18309060e09a414c8d670de6154c6b4822388ce169a0bcc22302f230e40578d3902b63e3c79b8d3f05461962111c08d011e328c0bc8c39015e358c69c832f03aa08ec1238d3f0c52359a0eac0b10cca34fc32882631e463f5467180d1023905e605582a50a2605e2006c0130bf200320e5c55b0bb21bca079c1ad1e250166134805a801b03cc02c800d000a000c0e58bd5073a2e720e5c0ab039609fc6928d651a1d072e0f2808f01560d6c80982830cb63f1c31382370dce182a079c059001a0014001808f03962f5407981e706b6053c7c1830d062a0d2c45541cb811e056c0e58ef71d21072e7c7823701ca07941ad90130506196c7e384a90cca0cb47c14059801a03940028003011e02ac00981d50b3a01640e58c5080b3004c0028003011e00340c68fe900b22eac11d81e680b3079404780ab05020a6413e865b1f3a1c7c0f2827d0cb63f1c07281d50b3a063402c86590dcd016602c847683ab06340ea850716da03cc11181e6801b00140f280030116023c0558013001a0ab41ab83c307ba332c0698e911e16377c11d81e5008200e4040803b0532184c04285e7088e0ea473e8ef907563a1a1eec1e50ca6034c45d43c38786034c3298c73015e365a1e1ccb5015e30421abc00503ca004c00180ab011e00341ab82ac86b307940d3435783ca187466580d30c7a196c13e829906ae34946878fd509820fa21abc24704763a547848dde855b2f543908b78801b063400682ad20623fa41ab818f0c550d5e11d8cbc855b003411b818d03aa01641118fd516d9088e11b8fe91faa08ec5d5405983ca03cc02c81e51fd23f3c14c827d0cb63e7428c8f7f0c4501666398059184903ce0f28bd5170a01661ad8f7f1fc60a0a006c18d03ce01640ea800d04c63fa47ea8d1c80b307940d380f2801b079c0c681d5001a3c4c02c41e783ca2f540d3c35b065e181c14140598c8e016468e80391f9e05ce14c808081e7332c0c78d9680b32f545c283390a9d00362838b788007004c2fc8059000635245a1800500260bc471582d9037609141979059012634146e781731c8a099400682d9048a0cbc0498dcf03762d0c17880d3005a014c2fa85f7208e3e2c300821f03be03cc6318193044503ce122802d00a617dc7bb80d3057a3fa410a818d064203ca0b9ce2b05b2091419780931b9e416468281bb16860bc40b9800d9986069c631802b00a617d42fb90471f16180410f800d03ce088e03a817506ae3baa0f3c1911e5a36020d3c2d9048a0cbc0498dcf057a3f641e1417385b20914197809320b234140dd80631686010417880d3005a014c2fa85f7208e3e2c30486011eee087c112845303ce154c2aa8e4705c605cc631819302ea05dc03a80f506ae120c15686690b7d05ce0238069017a02a2049c1e1202e3dec10f4059800600140098bc307ba12141708bc3018601146a4805918c605cc1808223058a3cdc0d38f8f0dce057c1ac8d810c2e341472080d50c82390c0498e3e834f3cdc6a48c6304460a64661858d0066243403a81a70c0605547ce90671a09088e0c9819119863e3c6c041738186098c1348dcf1c8a088c6828173006a0784031804101a60c940c981bd0c26186c30c85e70c9218141d4820100ee14dc29c843307b238da111c2631b9e00d40f082691c8a018c02080d50666419c30f86250bd217bc1d4821f04460b6c2ab8e471c760e1e2388f2680b301647f98bc280b32f0c0618d4900b206c40dc83871b0101665e183e71b9e030c325865d02e60b84069803b00b2184a32ec18d1e2636040c78cc302a20364086830d0251192e5e182691c8a0f9c6e781e11a0a0ccc83386250bde087c11182db0aae391c71d84711ed50f760098003178600141ee848584760bda1eec0031c56004c5e18d49000a0cbc1ee8dcf07860f8e79b826302aa0d042c6898687bb0cbc16c80c3008a078410f86511e463dfc682839d1eea36021e1c39d1b010ece1318fd50682162c4c342f79e16373a0dec0d3007505ce6b28cc28007004c2fc800282df032c1844037806e32241328304806f10142068c7f190a320c1da84bf0c95000e01b8003000a05bc6a98245187200ac02985f51f16189a0b7cd53054a354c16981e5048a0cbc332864d0bde3ecc2fe827d00a60a640168fd91945000e01b80050026000c05e80c701963a4417b82d303ca0d6c141824507c5000e01b8005048a00dc00282d303ca019402080130ce2000c0dd82f7169a06f4639802b00a617d42fb8f8b1f9618047bb86651f620a0c13e832d0b9e05bc0b982a31f0601dc2f38ddf199610cc1d4853501ea)))) (q (q (q (ReplayFast.packedGroup 6 0x11841dc8f2689eb0f9c24e44a98da21baa1f3c85907ce12a441583d510c6141c3d983bd03f215ac27a85c10e2e3c7434d863903ee1bdc0b985b30ee60bc429ac07f058d13d61ba837909e912a61f383bd03f20394033806510b2136410084990952211435584210a331b941ac88668a0f07e41f3850710560ddc1de81f901ca21642e184d90a270fac24c450781ca0f5428388630b82144c3e9810b0ee6216415681728a27018403281fd0566198c279c66b064d0f9e1de806100ce204c0fc83e7087a1a8c31d869f09e5141e1bf837b09e913ce279885902e60dd427ac77302161f4a279c0e500c601840cd877302161f4c23bc5c50e110f9e40981f9077a03940338061105610f434e86a90932136442c41f983f2127c415885909b201841f38477191a110423a43e783f2127c415885909b2019c25484751d8907e624f882b10b207e426c806700ca13cc1e483c510c6204c1f38e41089e0aec15c854d1cce15cc17d879287cf127c415885909b207e427983c5102601841f3845108c211f406481af18a607343b943e780fe110c3b980651c92336415d80f107cd13ce24f882b10b2136403380611d5a31f475784c1888611d20fcc49f1056170c3d981f910c60ddc17c856b09131c24157c5f10b6507e63d981f9055e12242a242af80c201942b185730f260bd42d982af0cc21bda244c49f1056216426c8061091212a42228441191912a60338061190a111c7624489893e20ac42c84d900ce01841eb83b7190a3b14242c0bf010911de2228439876e0f5a0fcc1f70a8e07dc2b9879303f20f9a1f5c6ad0e2d0fa6284852887cf0cac3e943e38ce61b5c29d85bd09250f861bd837107bb1f4c18787fe878701fc1e0c18103590ece033806109420ef41ea843910250eae0c08399884213fa1acc5950b010d5e1c2836085ef108427c42ad8c721c5a155c6c50d310a96339850b05071b242934281830213ea13fc50909e50806031806701e6120c35d81e78d5212520eac2e70721072e17c82b0837b03c40cd41a7851a16220c3c6bf09e905e63858fbf06c505de0338061087505d6085832a82e7018c0308379039a0662079c48309e9039e34f863680130104347868b0bde1834004822081af019c22c860881a701a405d80a88163032481c4095807e12c422b868d0245023e645855b18fd020628d84f880b3037c0c2404f86620472026c0e3061e0612009c0c300b1003606d819f0309001627c81868007004c001800d000a2f0c04781491b010036001800d009e003405580030266412c058800d009a000c099809501a62e74040813d170a036419d812881a700340558fa50005025605581331f1a0252058c00d01560fac001403b88e20eea006c003001a00ec05881491a7102c601d800d009a000c1698245029236ba006c04d05a607940208065000604cc009803b001a2e445ce81b1012a2f9c0658081029604f41708be9170a0364805812902562fac19684bf17c2116c8028fe11f6617bc13e86650532264204acb9d02862de2047c0c707d50206169835103cd0136001800d177200ec0a48d788077000c09980130073031c0ee403780ca0b541ad8f84801b004c00180058266015a001c013000a000c055808f011a003401b8bc3016602b46c08e3f18c6334c6a480391b9e3fa415e808504fe111c1328e370816391201cccc3047a00e41708081031a076a01cc23d03c2330c7158325065e183c10f4037801a3524001808b011a023c0558005002600dc6c080af18c638fc01c804d0076373c13183e70dce16347158341209a261a01dce3f015e318c055804d00d2023c01d8e2b1f1a05446828333055500ee0f0804d065e087c3288f2320ce359468240399b0235245a1804119863c2c069818f1b9e078401c81bd064a184c30d90471f16179c324865702ee122411d81e1043e088429a81ff06e20cbc19a8fef06b900de79280050006003401b8c631c7e01346a4808d011e004c661819300760b8417b808181a607840de8613208e3e2c0ba901d043d013611d82471b9e18a4722403b801a352401b8003011e0014009803b01e6341201dce2b06723dfc31285ef043e07841f18dce806f3c940098005000602ac006804d1a92023c661803b07ce373c0f08039064a00dc0c681bd0c263e4c7c59067043e341419680d6806f07847898fcf1a0a0a6401b9066809b08ec1238dcf1e12391201dce2b065e330c01d818d009a373c0f081bd043e3e2c309404d84c625dc1d9403b9e263fa47e78d051b9e0a647bf81e100720c9401bc1ff0c921892006c003011e02ac0028013001a02cc05680371a72358c61c824500d200ec17087071abe0ffc6ae844708e900ee6a981e5065e19943268fb304fa0a640bc40378006003405680b30116023404780ab000a004c0268c51190600dc01d85f918e500ee0f2835b0506196c7ce8fc71efe30947c1832d048a199201bc08118e60b840ea8c1101a6020463982e1005a079402083990c2634740ed818d1fea00ec07a835518ae0e3419686650c9a3ecc2f4827d077e0a6401b8c7a810309141ac404d8006003405980ab000a004c034804d048a02041708cd31b5a039c04a87071b66072c6d34081809a000c00680b3000a07940478081034e365a040c1e51fb20a6413e865b1f3a3f1c332832d1f06413428c404d8026) (ReplayFast.packedGroup 6 0x11462b84c918d62fdc5c58bbf17ca0ccc2578c250fbd31ae3588c570096029404c847d1d96100c75c4c57814a012c02384c70a4531560a08b7e98a704f45b84c5196fe04e45ba4c4b8292051409f8c908d631ac409987dd814a02640ee847d0fb9155e2ab8e1f1c1e154471045578aae3afc2a98ec08aaf155c2ad8ed88d631ac462546c78b021b1a358c4e509ce13346138c510d621fba628cc27014a139429180a30092011c1c987f987121fe2625cc270e721d1c26683891eae310679f872c984f028c0248047184b0d045f5c31507212fa6109854a8fbb011c02287dd17c32e1c09e8b9e8fbb052409f8ce88d631f943ef86b10fb92f3e1228bce8d63120425985270d621b1a5eec2cd0e352f5609f9056979b0784110c2db04412f1e24e811097873c7c7934bb9888a2eae1db8428824706e406a8122973b06fc0688139009d2e4604c8097170b0edc0144b79829e04aa040c41901012d3638486e50af92d16024822f003e02a25a1c3c9166314c429d4b2f824a2cb627c871509952c862848b210b7a16ec2be8b259ee6177a590c5090bf224c258ec4d90ad626461e483e2891f16f4247853e930f1a8436e4439887215124bbc2870b1110fe384869f087d24c628484ee9177164c299857c90cf01fc16148638da21be242fc06900da0b1242cc06900da084c16248459a2e0cbc680483f8666381a41cc06f00d21132415c5c30f25204e037806b09f91ffe61384351a351fe668983331c051f6630585288fa73b9c2f047c3871617623d9c5bd0656039424b4793871618f23b9c5910bc11db607281ac8ed332a40c88c028ecb0a8c14d8c6a8ec3315414f8dd68ea314c429e474389061252398c7310ea21cdc07887428ea303b407587c28e631ccc3ad80ef0ec91abe33686ae8d1300ac029465b8e621a2432d801d025204c404f838d0142027c04b806f00da1394345852103b6169c2c587610ea21da43b687770a121654752475182e21d423b0c06f00da01ac6a38d531aae35646998d5b0a4a15ec42f4751907e21342ca81cd1b411cc61c2865a8e4b1c242f885aa8e431b9433c46fb8df61c2238fc7090e0b1b6c29d46f38e46178231ec3710c791bae38486e78be216ba331c20d0589198633086628d7733340c98c768cc3198465781931895198e3318d328d4702b47eb80528d3b11f4226468f8a1213c2346cd571b36064463b468b80de01ac27f468980d201ac33f8f83035919fe034806b0355196e034806b0cb61d8433f8f83035519fe32d87610cef01a403581ac8ce31b8c39441e783ce1c0a1f5c3eb0925198e64e8195186519860c78191181519760c98c528cb706343ec806f013e0e34050809700d6076c3fd905d039a0e246ce84fd0cb314243fc465785ca07c4117425785be07ac12b822e8ca726841e389928c97049426284c7093a0ed4323c46f1e4d19062cd869b0e4e187231ec2790e163efc1ae462b83d6096c11743ad88b20eb42ad83ec8c0b035430246279b2606446a8462589f610c2311c23d03c207fa30ec5c70bc1186e23883f6856f0b7415b81ed051d186630c8bcd048a37da30cc253047e09445e04613808e184a30bcfe509e1184e02584c88c1f032405d8c1280eb400c03a460b8d9e1c5a304c06d05ce02a2303c0e31ec5181601f8f9a8597027404d85a484fb0b2c0f1829b04f9180e06f8130897712ec300c46f07ed17e635f872d0d7a1b942ca857d0bd716e42ef430b817a0212181c30b01360c0a2ecc2790b2a38d22dfc07f035d16762398f068b033b9c2ef455586f224c22a6c33119f914e6297853c8a33120426784948a0f157c36186d4873312041cc44f58a163f7c1f3c52907c31b3c3964399899e3f7c24a86a90e510d8e1c48f568403036c0c241f98b2a17820ccc20106c607e431c806107321dcc03181990d9e133442c81c90ea2139441c83dd8a16149a1b1c2010e2e19ec100806300ca17141b183dc873307e41cc884510b2133403180670a1209fc35c82828733018c030839907c2218c2e081f90ba613d43ff818107ce15ac62044f580c601941b6817887c30e64030806504020f843d982f90562198c35481f901ca13342e98545077a126c24c882a87c308041cc80e509ea0f843ff44f590b2018c032838506c219dc33e86a90e5e3f7c41c81f9099a174c270854510560ef424c43e187320f9c031806103022c840c0839900c6019c030806507ce30bc14685190e110ece270849e87331cc402f806300ce018403283b307321ecc0d681af030205fc0e287ff06da0e141b086790cea1b943418359074e219c17882c7058607bc14380290722109c639439980c6019c03283b30f6601fc40981770d323efc362835910ce0e640c087ff06af0db41ab43b380c201941f082f90562199c33486a10bae17042e18863076620aa1f3c06300ce01940d1839910ce0d642ca86ef0dca1a840bb881300fe1ecc1f384190b3e2cc41bb870887cf35246b482e90b410e661cc806300ce0184409843b0d42080438b8b2f165a118405f847a84030db41ba83dc83f3019c03281f901ca0f9c42c84f51056136410088450a0e1b2433986e909320d641e483c510ce218c409854b0a8a10842b9844f0b1a0ca4803450790b213d441581f901ca1364100884500c214b429381cd0a06142c3b984fb09f220e40d18c8d0986)) (q (ReplayFast.packedGroup 6 0x24be4aa85971bda0c54497494781e23f9c4aa85971b1237b4285892f165e251a7a1c4fb02da065a6f9c5c50e161c5c57a8ee70c72165c6c4850b15c213ec0b6893f032e37b47f38b2f1521359e1a183151551254e14088eb8dbe23ac20883750b8a1c2c34d8ee70d6e1bdc4a98df31ace2c4c76ec597161b0be42d7495395d23dd457a48eb9e6217142088aef161a284c241837b1e861c0c58086a909861334272849501de23da36fcedd050213ec0b68f470dbe3dfc1de8f2911d6245c4a9856b18af315c36b8e0f8dee3b9236fcf471dba0a047948a13162e07f42b58e0f077a315c36f866d069a23dc2738e87093d3d1e76e82811e5217142088f7f077a0f541db8469085611d42368f211e4a2b347a38ad69eff3b74707c2811c1e13ea7b9c3e517a93dc62e385970ad2142c79e4edd9e6210447b885c51dba3dca7bdc37b1eef2c4c57d85818e16171c2cb850b0b013b762e283750e163b9c35b8edd1e4a2c1c7bac5091b113dce506837b16261c2c2e385971dce177c2858f2515f53dc679885c508222c34509837b1e4a2c047a1c4870e2e14448224f37893a3cd62e985449e5b04a42654ead820e128a475c5c50e2e18e40cb8ead0b8a1c5c31c81cd032e1f6407280eb0a16127c1d984e711d53ca61be837b122d2bde2848af69e4b13842614e978a163a5a78cc50906c53c5e1c98f409e0302f47d749cf86ee273a77cc37713953bae1c0836a9dbf101c2008ea89db3144457e4ec1840e151a75fc49d1d630edc1ec4ead899a039424f4eab8b3622ec7b9861c9d4b144474bc8bb1ee639a2749c37906ee243a6f9c5c3141a37cc5094d699ad213942614e9189b20f242494e8781ca0c9a736c3b707b539ae1ce85289cd3166c2e385de9ccf120c1f54e4582da0daa36ece450db9399628585de8abb166c2ae4e63869a237272fc1cf0c150f7636783dc87d7170c1f54e49824a1312723c1cd038e22d24c3c59b14c914fe21e89870a7d391635684989c87142c3ec4469877211a42154e4187122a2271fc5310a7b3c6c29e4b4d8a622d3271dcc331886177461f4e3788c211f271ac1cd038e23ca712c17d0359387e28884ee9c3310c423084509c2f03f40144e15839a21fa709c02508612bde2858af69c2315ac78e4e0f893a128427380db0219382616e82969c0f008c0128297014e10c26ffc02502212c3e2cd8b0e9bef008c7b14df39ace1adc1ba870a891f1c0c36886a909b20f2424c8493064a123a6f6c5cb071217826f4c47d019206aa48dc3751235379e11d855e9bbf3d140794dd98d5a1b726ebc46d05d20a5c01384309b03291c6c08a4e924b0de44924dcf871228aa6e1c0c908f936ce23685a49b5f07340ce42ad839a0ab40ce4da78a5e159438f4da58dd2368e37b85aa9b13171c2cb85de9b03188c5244d7984320b1a6b9c59715e92b66284850b15b135a601284cb062a04a26b3c4831261359626c84d114a531ee18e8028881b103463d4d5f92623d0c2494d5d8a222bfa6adcc3d02d1006600c80a3052d15761f2855c9aa30f2479d4cc1899e03c40e68519998214626a6c5c91f7129667ef8a589a930d642ca86e50e5617826a3c5970c39350e0e6860a895312a429e4d3f8696268269ec56b1685065e0e681968eaf0dd41bc87569a6f134c56e4d2389a62b8268ec1cf10dd336e0f882e5052d32b6656839b195d331e5368f4714b132de1c58fdb1fee17820bcc36f02f132266448eb10a4a369248dc37906da246a644c49119b6149465b4c7f8166322201bc1bb006d313e12290588a0f15942834bd58b8e31fa3b2c24517a91d863b287608c97138c32540958382025259fc2cd20352c860168b3e8e27101462746238b2a2c8222bc02f0c450b560659052809f06fc027427b85aa09ea16bc2d70e25010e0218456815f02f46634033806602ba68cc5650a711c3601f870c97cb13845f24d0f88e60ba40544d0980ce20ec76e884a9a0b1c2434f843a9a0317242ef4cfd8d421bfa67dc2df046533d60f58230987b04bc1d8816a810f02fc0434b7d88da0ba42c285a28aab0db42aa4b718ce6125235dc6bb1aad197661e865d1a791c466258b8902722df20a3cc4b0282051c5b8440d881a1c42673c0c3061131ee5f9840d98f6103203ac02b00e9338e0f082d9043d336605c80828c9f07c43274075815a01d40294cd3829202cc02944f788d613dc2904ccd883e161a5e3c3b7061a2f1a2d0c1eb0469167e2cf80a70b41332e14682c08a0f14bc29c85970a0d331e15c8fae8443156c1104c91808e32441ff8d1a9987120c2494cc18ce61b242964bdd83c22f7265ec3e510ad182e305852c8a3b13ac28e4cb5842a152a61ec195031e30f208fc1c10962047a64ec3c909a23aaa64acea908163aea057c195015e01da648c047008a2e1a644c13b1f8a014a642c4450105320e13c8ee298ff165c2ae4c7d8b2e0e2430e4c7b88061014766423d83ca1c6a049c23d012531ae00783ec97bb08e45ee4be797ce10d45b7440d9d6e103475d4c4f87fa2f7a61bc52f0a752e3e0158f6c96eb2dd469b8193189d2dd60ca818f186d2dce210858696d701fc2284605837218125b4cb6916ea2d9c0c88b7296d32da45b58193171d2da60ca818f16d1315e0fe8540984b3b9c1b14bf7847208f45e54be58096011c26346b18d62028c0258049008e) (ReplayFast.packedGroup 6 0x29b426c82f90b2e39da4e1c59f0b2a136476b8efb1d9d0a0e00a8197061e0a0c5338a4913963be479f428385061a742a283d1061e00540cb89c30f820b624e1c283061e00542e189c314c2272470c8f30938714243588e5e85070a0c00a89c3061e28fa7a3c6b709e1270e0cb8283002a270c1878a3893870a0c00a89c3061e28f24e1c5c30506005418789c30a121c2c7738363062a2872141c015032e0c3c1414f4389a213744724f3b89a6137c46b4ead8a123ab23b6c4d9054b0a9479d42838506299c5248a5b1df2170c3858ee70d6e1b143b64283850629844e48a471c323cfe2e18f3085070a0c6c0ca4f08263602141c4d905053ab61e284d91ea6330a707c50b1b112c3636786fe950b0bec4af4015832e383c00a81810502140c3588e5f1d5900561ba80148fc30f141f540159e7e2c3400a85c5062a1a6c39386f70fc22a145508edd8b2a37b2542c59b1bda3b744ed47e1926214242098e6906c62a1200acf3f1c1e2c3418a8197002a05b403585451e860f4416c83430fc13d0e2e2869b0e2e1c9c35f85090d1e39a42ca8ded151d3cfe58685c5062a1a6c39383431e7d00562a28e5f07a20052707c3751c1e158c2e2869b0dee16542d54f1985f216b2707c5c51c1e0a042818aaf8d361c9c18a83631b122aba707cb0d0ac6171418a869b0e4e383c5068f1913c13cfe5518f75155d005605183930029397e34e8e5e9e6f13fc597c41d05b12c062688b00961b2cbc18a859506ea171434d87270dee37b458689dc9e630be42ca86ea9e5315cc2e983030b3e39da776c5cb0bbd3bae2ca8f989dd31c9c2f24ec788d610aa762c3c51e753ab621c84fe9c3f1b7c4e1428389060f147568cc3082619cc70f82829d5b0f1424984370d3e1aaa6afc483082613641e28d5e9d4b06a40d680bb01093a5e01383d68d1f120c3474e5f8a8a0f4416c47a187a2152a17ac2f5091100561b5801506361e82722c46b0a452b1e17c84888d3b01a4037809701421a7200ac06b002a27b23d0cac705b11cde0648f6089df11f42244197861e3cdc1ea847507a61e84217819709de3d2c2708be505b239143ea87bf0e6e1f2426f84131d8913be79b83d508ea1e841e981970a3e13ba722c7cd0f960b623d0c281030213fc23587a09c3f142453049c386ee270a70cc3771391359e1bb89c6998f14cc2c9857e98f7137c26988b089df13bc2cf83f5198e16547698c418a1614245284acd86ee2742277ca5b14a628fc533841309dd2b261bb8956958f028c14849ed86d601b416c481780d601b41b5480b812e077433f45259d3614946cc42d9863631ea049c2d9012520267988f2c900b06a483281ac8f4b386422741d1889e02fc23e40f581ea3de40e84197832e060427f828108d61e8450585228f430f541db842a832f065c3d083d30a3e138424f810106363c7c29047a1832e282c28f46df8826188a0cbc80b07aa065c2e2881708ea1e841ba87090be21e9426985950b56137c2b48af917ca3d2c3a286de8f4b1e941de843f0c1601c40e281af093616542cf8ece8f4b0f5440288090dbe1654563850b0b3e3b4a3d0c3d50b8a1424564837b0c46165420987a50f421b7c4f685c909a631042ef4ac98a121c2438586e51dce1adc564484d8a16134c3ec484989be397a40bc80b032e171440b8a0d1092213436f8f7a90371c5c28584d31e7d205e1de85c50a120dd438587170d6e1b3c40b843f1e9e01c40e281ab02da13c42dd839d1f71205e1ea881b102e1b7c29384d31599202e1ba880b032e17146b385951c3e142c2e48f989c3f17146b38595141627fc38485f11619359e5058f769017065c1ba85090b8a1c2438586e51dce1adc4058ac98b2a177c2f285b913df16ec1c0857f09e2203e13a8e449017171438b86cf0e163b9c2848d891e9e149c266814b0946041c47e4197832e0c543d7c34315391eae2f086e78dce1caa0cbcb2f032e359c1ea847510160dec3d587af13de1b7c2098a010a223b1a405cd6707aa2cbc2e285950e121c2c3728ee70d6e1db4405880f15921b7e1e984e1093e040436f4d679ace2cba564cac91a031444680476d8b2a104c776876d0afa09d41c085bd06d605b47744df389ce17526b3c5c506ea165438485f10b56158c2a24d0588ce11f267eccfd0b552cbe2e28a1306f61c242f88ee50ad22c62505c4e1093922ee7738e68832f065c2fcc46b0a41065e190819708220a0479885f911763c9431189ff1d2e282a45dc5f905023cc40cb85c508220dec18a8f2512621c2438586e51dce22ec5508af90b2a172c73249fd8ba61272498c70b0d6e1c24372850904fe24c40b685bd0b76160c7dc82751dd517e64fe819689df121c28885f909dd27f61408f31082227f45038f2514023a9450849fd88220a041bd85c50e161adc79883431e4a0c5454e8a95090e387a4a9c343069a23124a3c4e71d5924fe1a688f48edb16542be85b90bc119ae38186d11a322c62159c5c50e061c24335863f064e0acc038876c925f158c2ea49178ae61752475c4d909311b7e18d8028832f254c79486df0b8a10444758d67032e24bc79485c50d361bdc38b8639122e03c47a14917922e0be42d7859712a924be4fe8ac5127e01cc6824519899e14620cbcd670dbe254c79488eb083a37cc2e287170c721c2c7738419128e24bc0cb816d0c49))) (q (q (ReplayFast.packedGroup 6 0x387a159c2b3002a086c597830f0f3613947a588bb0c9e273450b89f906ea1654254464f8a1213941bb88e314d6171434d872706c6193a471c37705f2165425488e3149522ee5048b1114ba165417c88ba91c7171434d86f7125e16b23cdc30f0566005459784f10f3629ac2e2837511c51e6e00a8b2f05660c3c10d880b0f3627342e283751ea51e6e00a84f10b2a14243588377095227842f5ce63149513c627888ee895314242e1869b09521c9c2f542b38b820c3c153850905661e6c363c9d106ea1a6c39383630d8d1e6e15982a70a121ac4187821b0b2a22841ba879b1e5227ba450c5c10d361c2c39386b70d8a22824f7c375138a27867ba8a0a85670a9c284830f0b82086c1bb82f90d36175c38587270cd219b435b86c506c6362445088e31e962bd4347816d062a28ac0fe82b500e20aca471c5090d361c9c6c4884911f9228628485310b2a17944f785de854f0c3c10d8b2f054e27245068595069a228c7a58f2913e90a9e18785c104362cbc1bb82f9054e13947a588e30e12228436d8a6103fa346458948e3948e2ba42ca88bb8baa158c2d68f770ded0a9e187821b165e0a9c45d88a186ee203e2e087090db634f2153c8bb101e138450583bd0baa158c1538ee4901f23641a68a468aff0bec45044a98a121a6c38587270d6e1b142f2868f0afe0e0440742a790c62cc214ec5310b5a0a7415384a9159922862b685ac8f9b0ddc2e085d70cd21bb42bd86ea85673a1c0d6421b85660054597821b02da2bdc18788e311421f3450148a191c6005457b837713c22c144508a5493c317247ff86bf0e5a1c5c2ef85c50b2a29aa471c01514122c4452e837711430c546a6464f862a2ab2278c34d14b90ace10d816d165e0acc18785c109e224c432787cd138e0dd439188e28c9f24c42e089ff141a27242e4859506ea3e62278c5c106ee193c284869b0e161c9c35b8fff0d1e13c42dd8bf90bbe1654570464f86ee170434d87270c9e0d8c4508315152522862e485df0b2a0c54551464f8b82142c4e18afa8567086c0b68b2f056624c432787cd1142073c47188f18e5a1b3c78a48e386c60c544ec47cd8b923ffc35f872d06c6177c2ca86c7862a2782327c931114627fc50681cf09aa17242ca86c70a510ace2e0821b02da2cbc1bb870b0d6e1a6c393864f06c60acc7ff84f10b76177c2ca831515350ace1bb869b0e4e0acc0e787d9061e13543e642b391c60acc478464f9a560c3c1a68c4085671724692421b802a2cbc10d864f0a3e0c3c57b82b30b8a0dd418a8b491a9a3ee41c48aac9a9b171457b8b491dd534962ca85de969317242e58a968567273452a8a6b06ee172417c85950bbe1c9c34d85c316922d8c5258f4d0e39086e18a821a852317047bc421b965e147c14885c104360e041b5827506ea0e2438486e5056627842ca8acc856707f4159421b965e147c14885c1002a0dd46b8821b1a4a0d0c6a68a9a9ae32cbc4988fb90b92172c4ec49318a12412210dc29106ea170418781fd0636086c6928de506ca374c1a18d7112621a6c2bd8ee89ae317046a68a929a4b14242858343152529662e58fb885230c541878c4114b20e041b5831b05220b741748dcf1f36349252cc30f1ae231042e08a591a4a0ddc7dc4d718b92172c5104d258a6217044e489bf138e172c1b184870ce12fe60838a4f89ce127a327c01517f22cbc18a830f1e7e202c18d8a4f07020dac7a0864f05ba026c0ee81ab04363e525fccbf9061e0c54405831b002a086c6924d2b8a12142c4714d259e2e026c7c68d2506d6193c16e8f909a4b0bac1708f9097f30c3c4058315165e147c6208bf907020dac7a082dd05d2373c1c48f9b137d2fe6597830f0b822964620831d062a04b4405851f1e2e026c0ee8f8d0b2a179439386e9159a09d41b582eb05de0b847108d711a562fe46de8e79047e05246924f9b8b2a0be473c4f95826e3e461358f84949f3cfc2e2837515ee293a7c2c34d06860d2c4424acd8a6215fa527cd4d149d296652c8acd0e452cbe0c08b2f1efe1a2c140851b09fe11a4215830f062a0c741db8f171d4a282c04d8111010a13940d5814f098d2cbe0c0868b0502140c27f86b1165d3dfe0c082811ef7391427f4f799e362cc27bbc5c506f61a6a7bac3cf05b13d4e42488a69e7f289c1a488b69e6f218c2d94f298ad62c746d14e5f8686230a6f5c10b035d32d61bb8a08949f239c1a48a96917729841a688f08f9b0d3452847c186862a1a320c5c11c7d0a0e6ec8540832f1314263846f0a4100563208283002a065c18787c1149e0a0465a85031cbe16542b185ab149a22ec37a46418506060400a8641061e1f2c3e68f37196919062e18283002a190418782810a062b345574ccf813a148a320c5c30506060400a830f1e7e0a0428186b11cbe174c2b9859f199e13642a5859507a23ca46f589ed04920e04564864112e93cfe1878283196b06040cb828106360c7427f846b0856148c1db8ea5022213942ea857319693cc658685268dd70be41bb86ea9cef11ac2164e19842215226c0c4610859270e1bb8f30930f28e46c08a4685070a0c2b98563002a065c18785d31386299c52489cb1df2261c2e18b4b85f21bea4e1c3030b3e270c4e28a4f06ee165417c8b4b0911270e181859f138629844e484d90b2a0be473b49c38606167c28489c313a2) (ReplayFast.packedGroup 6 0x37f6171901f1e0d369609b826a9a2f03640964cbd824a05a2648c109065519c633885e2972b0f1c431c5ab10c614ea4f6c42709f1215e6a38fb71a3115f66d2857c839307241b9860a905f011c4f680df00511f96058846309851f2e0f982308ef701b403482bf0ef51f16062804520711ac620687c50686309c3ef440d8d6210321b7c36f06bd1ac628586b08f170cc46fe474787fe3aca309c04b0092011c68b8cf70ab63432206c40d0d62140c04c8049008a1e2c3e5882f0c2613943a3813f027a07745ca478b881a012c0248047008a2e0467c84050f1633fa3e5c40d0d62028c02580490962309c3f28331072637f2206ce630666215c73c8747014a026423e87cb0096011420684e5197a20ba42bcc270fca028c0258047065e0e4c68647cb814a026402580470f1611f468f478b8f961e2c052809908fa215c2b9801b19220f941ed8be5105d39e661383490fc9398e61387e48f970d2c1a387cb061a1f92283c5c70a0d2cfe1998b3e9cb701fc2274e3f86ea3a4a6ebc5851bad2de606c8b789c4f17043ec4e23807e3e5a710c55b075a3eac1124e1f82a62ba26fbc52707c2178a6e9c5c10d3537463398ec49b9b07dc2a04dbd839a14a26d1c5091ead363e10885469b1b01a4037844e9ae3049c6b2c4c70c8e13126afc3d50a8902e605c80849a9b3c440d749a5934a34f672c83a51b3522f61c288bc9a5708bc1a04d258cee041c4054d018412151a67ec1ab01b6044265ac17f01f206b2644c3191ec531be2858f6e93830db44e04c6588263aaa62cc3d30941313e6fb828e970b1d847118c5f055237325a6c06f17092d260828f5e968f2d1c7138c6f0546376a5a3cb4705360aa46324b4798b20a7c6e849d387120e144e94b31870a0d7a597c3d10a890c0604c80a306012c4e0bf84fa960b0b74171858895f707b414a4ae981be04a2570c0a7051d2b661b7835c959b0b9c14b4aaf82161282538c2eb045d1816258860494d704fc6274a6782fe299c76384fe94cf13e427d842b02fe3c7a530c3b51419291e1c49018945739646f1829b1c5d285e04d8390942703fc0144a0d86220c4c0144a09862e282208bc1170b11282618c8028940f0bb4117499595b22652500c38506da178c7fb836093ff13642698a448967121c28884b293eb00a4080849e93df3d8c0d649e180fe11324e8c1250681272e082832a82f317140bc49b5870a0e2453849a587360e746c64997870a3b824cacadb0a222b8a476cd2b11da1444472499389b23cea498c50b0a12269230cc61907360e946ce46199cb60e746c742538c3209541298247176922ee7c289650692220a374c09d03b911ee0e980a884ef17541a0815302ae06a208bc58d022e15142a3820f041209dc1db846d00de169c051802902fe13ec29180dd0952201213bc3b708da01bc2148bb910ce0b8c1848099018e00a42df80db0355045e2c6846d04ee163423685a704121634236806f0b22028c04d82e305da0bbc08b84270052174c0bf84fb070e148c07084c6822f0b0c038886708f6150c109820f0b1a10440a38f050852148401289310682045c2b185d30986127445d89b513960d2c4cb89951326142424384cf0dd126d61a5899f135a269c241851109a21ba245dc8bb136a272c6208a3b14860f9475c49cb99fa10ea4e1c3851a8d26d65248a530906359428886e892630824109831e91c72d1c24448d987220d0213bcf070581051e1468589028e06041b582ef04ed22ee52d8a3d148e1c461e284d91d5d0a861c482a0828f0a342c4858d08da22ec21483b70a8a0c542a58213041e3c142c885d30b4e3c1c7b5849d08ea026c161836b00b614840b681a10346130c0b5860311b2185c0a387111f0a22c20a3c14711ca136446b48d982d623643888f85116523660a388ed1912236245dc28d0b1a01bc2c4807f10ce107c16282e3041e08241848099018e00a40be81aa9143165479e47c18f822912407c129098d202604d839287eb0ed41fa47d3890226923e6c2e107251d462b585b28e473d1c38546e98b9212d42ef46178b92144424386170bbd1b161c487231a8d0a762b2859305391a9e73b88088d1f0f3c25044b58d4e12d2335c0e5077a128a150c5090d1e3f947ab429d8b820a7434d870b1c7e1bdc36285ad05362b3214ec29d0dee1b5c374875105422b321f3cb9108a1086e1a589b4802b086c00a83e70cd60c5455246e78fa61bd2335c3e704360054187834314c50f9e10d83e714260c3c53381fd06f6170433543e7861e0f9c10d86c70dce272c40789f71e960d3445246e7861e0f9c10d86e709c2282c1de85950baa158c3d7cb310f371b5c6d146e78d8e170438486db0dce07f469e8a488dcf17043e6859516991b8e2e484870a22185c2f143e784360c3c597831507cd1b1e1ba8ef887cf14c42e086c7140e28044ee8595090e37b41f387288d8f0be436385950dce37b46808a948d8f1ebc52d45d18da234621f3c5d10dc50ace1f385e2854f24c41bd8c408437005459782b3054e086c363879b061e142445086df14d6171434d87271b122c6a450c5091482171434d872706c60c54541479b94122c441878a5d0b8a270a363c375196a0ddc4e689f1142e3d646af89f88c9f0ddc4e644a989ca1752153c5c105660c3c153850909521b1c28485c106ee2aba254c8a106ea)) (q (ReplayFast.packedGroup 6 0x144199809480a303845fe80b7180a0ccc01fc27b181e11740708bfd03720104031803f1fc217bc05b8c050ab6033c7118719044e08e40f08c091806014408f409584f6303c0708bfd019e005c00e80ab0152304c2328461182e025460840b784f6303c0708bfd019e005c00e8023016e02ac6e58c1318120b7c8138fb3207608d411784611836305c196825f182230642a88094816f18b40708bfd016e0b9417582df180e302c6048331073d02de01180b68c5b09ec607802308ba306c17680b6873f03845fe80630372033c0208e23026600fc8028f870b3206341cf81d9180108f617082e71812301c6e58241047918361998c0484f73ec4317421f8c62403c3168fc703ca0ce413d82f3043d090e6e5855b17ba300c1218c12844311f46094123802e007405587a70151047e7858b6680830b240118041016f0c6411a4041980a005c60982db1836119c698400f85b612c42ad8122801730140f08c0f0442194432a8fc71e461a44005811f182e12ac2588cf28017117416d855b00820fb4005800f016e305c08fcfab182502de0998121180206dc08f860d17fa02ac05b815900b6302460a826919d53ece1718fd29f571194062847c9f4f0e347d54f0f83ea0a5a6e5c0b7016a30040908b6699ab02d45c4435586aa303262ac1491801102e2028c0e880f0e74605438d8242315210ed06f182d04860908c19043a3c4460a840118260d567818c0e843b048460c8c0d1e22101c60a412186aa303c090821c86ab03041aa8c0504c2016a1aac38d043b302c1aa8c6a8243048460d840b180a08743d3c4671825102e060805b04c230642058c0f18263c3c2008c14881701140608b7505d63ec4054438d9f6208721c3c40b1e4e0ed4606435584d20e6c604421d81823c2460181e1043a01143048c0705a631ac11b826918120afc7d3829b043e19343288fb31e463fe41aa8387181e048460d82ef01523354035838d0f4e2ffc7c681251b950e1e02280c10c12301c7848c0318d609a460482d303c208dc10e8fa7043e19347d9827d070e306c2bd871518213ec62318c129f57004c604438785de0e1c238802101513e9e0608c05066640d45fe4fa585920b7c1708c051816079419c8123844e3e040914f5f9e1a305a19fcbfd067e302a77bc12917f9372e0918bfc9b73011406180a89a87032c6094d399826114c0928cb9181e116c2918c169a630b341698c092056301a696c367142d33ce5fe8159182932a66548c0083d707ac12c822e8f8b116c3e28c1699d7100460c412199aa33cc5fe8013181233ac0998121180a0984635c0c100b50486168845d0472156c19982250ca21954791869118d6048266accd519e62ff266ac4af19a933ce0aa8ceb9dee304a66acf11182908f6032823c994b06dc0d98c17194a2ff2314c2250e323e2c0008f5e848708e416d855b08ba18a40628c19033210047c68c151e2205646008bfd016e06cc19987188473090c11c82411832300c5b3862918251f1622a8c11182601bc3e24b3f967e2ff2654c3a51811329625e906e98ab0e946004c2180f206ba60eceaf07fe2fba53cca69069a23e2489c389070a29da487c389070a29e2077c0ef046516862d08ba1027e33aa2d0c14d18a90a7e14f82a30536308214fcc1d053e33ca077c5a104e503ae65280eb122603bc48740eb81d603b44e24ca5913e21b40788898886b335421a8c1297830de46a1424f849e372c12a8ba6849f09341278bc099470e141c48a749943073c0e3890a98a7148434580a898a3038c0c24c4b9896314c6284c999d3a0e746dc4bf189ca147a3eac02707b51f265f884051d711efe08586768eb7041433b466380d201b433144138f921d6c3df87d50826326232ec65d19491e5e7ca8796993301bc034806b2062326469c819518713266037806900d640c46514c95813e01b4035831507260daa624c563080a3252623c3090585064e62481931a611da63b48c98988b3114696819319512dd67ca80a100de01ac82e84fd0d3a15a436f48698326311a423c09f012e0c1a40ac09f012e0c223c3cb7519410e3604f838c8dbf216c43488470dbe20523bdc7970ef609e43c34fa38e2a12342264fa1841a272a00cc2c5058e00648144f9d804a3e6e0c284fe9f2f0f3c20e844e9f2b01b4037858c9f230a346658f79858a3dde05e8082972b15ac5ca4f75a0c20f6a7afc5f500a53d4e22380829e9b14bc38f4f4785fe0b1a7a0c49f1e7f080427f4f3d841e151a79dc3d509393cde12682511e6e15022aec5690ab9256e17d895a9b1702cc6c54f29824a131a25ac4810b923f7c28584cf096903d606881b301e93c5e0928166890b170c2e288ae8887110c2424ef981b613ea775c5651d27165c2e38f3c836b06c40db81b51ab130b60ca818f185934d617482969973118c1fb4cab878e14ea626c5c30d3530d661a8193031e313261acc35032a34d2650cca1181d326e64d8c04994b305465281911971328665981911941326e64d819119552e260178e92829704f40a4814b17113ba601083d89dc307d41474eab836a3382749c24b00a5314e0a181c51896314a743c06500c630ba73cc02507b125360138025063d1e2e199878a90fb25340e7887c8e3722d428588b0845b149474c41f183e20b9411640118016004438d4e638a1621de0e781cd10ed) (ReplayFast.packedGroup 6 0x6f61be81bc8c1b0db459846098c12307420183fb17bd182675b8ea908122f8a175c2eb046517f60e78e148b3329b42b485970b561bd4773861d0b32373a2fac50b1bed17ce2e084888bdf0f846de42af855e1b320f6c1ed1a69177e2848df68b43165c2054087810e2c8a2ccc385062a28da0f3c5c303cd15861d8849e8aa705c439145518b82159c2978f1b195515266ec853a8a3b081c2a4451381e21262246c41d07a2113a23cc061007a02b45c7404f809e40442cc446b84760ccc5ce8f8119c51176070831e88ab16543d744458b1a161c17485a688171b9c2d5411f8b2e047a203c9931e86236c26b8ada855301947e6429f85520a7c60f43ed898e036440743558b2e0d521d6cf6514110e7e2b184d9073e256c2b989fb13f214bc2cb85ab023e1be41fd86d917a90e7e26c84d313e6137c44f84cd0ac627ec2e385970b621bd477385df1bda140c72489d6871b16e43b98588870f1654592435b870a3f7a11ec39d1731089e11e822686ab3d9c2f2433f897a04ba19cc37706da2442172c04b14c10b462e1851284f709ec1688998855301c414f8cf10552340a16bc1b318fd0b56013854707b50b461e2865284f70f24329425d84f2331a127c0bb0105091e2c682c508da2ee2121c3831dc617cc1d342398ad208e211ec247049d08e62b589ba844f093c122823b17650896013828f052a0ba46664221851a0b1210fcb0f162108761e6853a83c3009408641c380de11ac05441c18382325c0a28b86838304e409f8b7a836f16a4738417b95f2142c585414b862a322209dc13b19da04fc5d1413b829204f45c5412387ca158208fc5650a5e218a08dc0cb1e1904660a585a081af138c24f40cf877a104472d40b7877a3732055c3771ba50246146858c80a710842c6404381321cdc0648b4d0899005e224844f017e3eba007c3891179002e2cf85a708da1632004c4450109001e0038d43016e001e60980cf000e303c231804b00162d9c00b80d7180a09046e580ab012218246038f03181a00c400486951f863f1c02980430cc900260038c0f08c63c9c1d4800f1822306c02580ab01221824603857b0012105421990528157005c06b8c05059a372c0078c1100ce002c5b3803d0012001c60782411e0632e408f8c0d182a00c425f8f6d17fa04cc09d8fbd180102466058463037e070c5fe906b182d003e0038715181d00262298220800f003c003809101560024252812b1a7204c2003c00b16ce003c2018c15036e001c196811917fa04c409484bd02ae05ec60b4119800e035c3064043865a003c09981191ded001e0db8c1300162d9c00b80d7180a0b3412080cf18360ffc606800700863884608803f88c200fa021c133001e129408d8122800f035c6028c130086002c5b3801704820b341128f8b0bea195434881b71b96100c60a800f00a6001c65283ed180212940f08bfd038208720f0c157025506de06b8c051826010c00b82cd00162d9c1208dcb001e02ac00484a5026204ac19681330c51010e2ad81b68013002422a845b1822010c60b40099826005c06b8c05059a372c00481b7819e306a021cc1308ca002c0218b668157005c06b8c05001602aa091c12b17f9035e06b82eb18160e6c00b40d78092304c7cf8c110246035c60741239826012423180a90042123206bcc131ebe304c00b800b16ce003c20284031832033c60a8c1b01ae048c0db81c118022ff40ab812881af0b446e5800b16ce00f406b85f50c56300c5c481331f7a315200bcc1318123bfc00b4043807e0ffc606403f888211e200bcc1308fa303c0f08017007e029c184403f814e02940508c1900162d9c11b826504be300c602802f044e306c5e686551f161a442fa8cd31802304c81d8461182e304402183ad007e2ff20f0c1e1180a087c607855b1836089e0678c12843f304c16a8f030e2a113a0f5c6490bf907960258edb0151078600b8c1904be0b7c12b8657058a0c1200bc00b16ce005c205800b070e2d9a00bcb7500162d9c0538405002e303a090c1eb0136016a005cc131dfa0e3460480c318263bfc1c68c091f4e30645ba81211802002c6dc82e1080d002e6078237071a30241318c0304ba30147d38c1916ea011460980111836154c5e686550d22003c23084651822305c1d68043094a2ff4005812a82f706dc60041238382070c19f411f880610241aa40cf812a341405bc60f195102ae59f8b66812b119c020c0cb08f900fe00784a5095604ac0ab8c14802f1c1c609401181963eca007c00f01c62ffa004c55b0472002400883ec801f005c0078c1b016e30140708bfd0372010400e82e3024600fc6dc876516cd00fe00787a71835005e0708bfd016e30141998c09007e02dc602827b181e03845fe8017003a025422987c50152183c5b386fd180102566048dcb001e306c0708bfd0372018c13d8c0f0082033c7e084a50962305c028c4730a4500fe6e5800f183602dc60280e117fa06e413d8c0f0082033c17782e91816301c19c835b043e0e7c0bd845b09d63f4460b400f816e30140708bfd0372018c13d8c0f0082156c22e8051001e30246e58243007e2d9c19c823d1815003e02880a704f6303c05b8c050ab603845fe81b9019e0b741708c07181607947d2835b0672003c25282d7182e19347c3851d02f5014613d8c0f016e30142ad80e117fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30564e58c138626203a4e0c37506ee2702608c025107d303e2818a0c981b0f4c16c4be387a60c44081471398921c4c5f14c0b89c6162c604ca0901ad301e62884fe980b291c2f049e586da0ddc4f24c03858e04dc1394c01813a0c1a5fec65717f92ffe2b1854506323cf476089ed062a296a5fec22f05be0b025fdc3eb130d25de1178a0712ed23d606e816690fb21f40e381cd11e92f9e73a839b1d412f960b38c6b02c9234e04e81da914f21ec4698073114d2f7e1b68375146528d61b68375061a28d24e7c375139d2f767fd8b1a81e30df407881e691f723ec4778c6511a52f567dc8bd516133b645844bd595ee3ee2499c37912652f3e0e68906945b0db45164bcd8aaa1a6a5dcc21905810ce61bc83388717036c0c44103820600a209ac50b056503d609a80f486bf0dcc1c58da302e20d7c3934ba5884e161a5c6c07f03552e062848fb885af00bc16b4b4d83ea0a5238fc5c10e3d2cfe77c810c95d30bf417f80a894cf026c0ed47ff8ffe04fc5f38bde942725341ec4a0d9d7e13e2136c07f13dd02f616082c5017a0c2202bc26f00ae09b2402cae91009006e00d8a668d03006c34047a780361e9a37ec01b0df9282600d8e169377006c4dd43ad80360eb20e1c01b038527de00d8f9e8023006c00849f58036314a3f2c01b0fc911ee00d847a93db006c5a64861803627d241fc01b141920a600d8a088fdf006c6d842d980360b623f5c01b2051034e00d80d28163006c05844fd80363bca054c01b015100a600d8028800b001427e47df8c161f761d284888fa31bb413a85888f6b01fc16247b1870227423c8c36d171d1dfe5828771817a0c1a3a7c71509f11ce600d89ed00511c161a685988d63076c6ad461389f62ba4596458b879e12722aec01b1425152600d8ad3051a00442c54533804610361448f62880b031c16e83088257038409543318a661572180cb8d029233ba168c13f027a2e92113c48103cd02961098546814709341228dc88133172c1c582b280970f2429785491aa101262cb86ea808f2cfc68940458d56159429787048037309c05183930602103411380a50b4e15d41c4833106860d240248047008a10143a787d1003609ac10687b105f2341c1998df0803721842ba80a30132012c00d8265060e272c5368771192203941bc83db10520f2473d840305a110160248404881b0c040518393044e02942b985a7071201241a38791080b165c41f86128603028c11380a50132012402284050ae61dfc18487ef0b4e0c02202c405081a029404c804b008a006c35883db08fa1822206c4e5081a1f7a358c047008a139c5f2816702121ac2202c7dd0e710c062cb82fb179e37e2113c0a30726012c0248047044e0c044fb8331080a1e2e3c58d0c866301240238045176e0ccc5c1430180960124023804517720cc41978b81080a33e2113c0a307262f3402480450fd62f543bf834b044e094c3da821306012f560518099009201141378271041e0c1a5e6c0a50146012c02285a70ad62f345dc87ef0b2e3b0c5fd83ff023d2f3605280990ad611f474e4ba9847e2ea25dcc049008e0cc41978cfe93ef012402389f71c092ece2c985aa8497092c5de4b9d967e34425ccc52f0aca14ea1b5c28d06d60c547d481a6971f17046d3474797e61d1c75d4b8b9a820ccc6704a5b8b0e16341748ee093f70b9c78749499daa186c75d451386fa144a4a1c4e5122d1da67538e950af638ca0c7c18f0ed106564a485111285063e6228195031e30aa12ccc4113f6296a090c25902411abe1fe8eb68a27144c07886ae8327064c3304b8980c2019c61c4b7b9cba0e746c847778b2a1dda5b3c30f072106de76881b71da5116e031845a967f2cfc25884ad1d152cfe74684af1d412cc61ce83a51a0d1ffe3ff8d20964b054406c812a964709346694b119b7e36ac2ad8d7e961f05bc05380408eaf0f743968e0e8d73024423681a6837f246c71f8091123601bc3ab82d9084e38fc48d837906ea0c5448c81a70b22024414681bf1f520daa0dfc37906ea247c208816d1bda1c9c35c827f124106ee1e384368373185413541b3851616220d8c1b1037206cc0df8d3283632c3c0d881bb19c92c3e7558cde961704fc09c8b7695f3324c0a28b8295a70a341614a6d841a0caa0c9c39d07020e6c0c98cac94cf01b46874a6195860f245694a37954e0f9454a49fb8a22294a4fbc3331a29275e187830d071d26ee16c838e93270e7c4fb497380ca0184630421d879a1b7410e495b8402127a4a7c4ab095a34323d2c07f0f4924462b3852f195523de2e385090bc522f645e84df09ba292245ec8b509b222ba44fc4e11e750d7e33a835e8c8b3d1413f41ff8c8a07fa431c46d08511f1601281128f5f0e1481b47a7840600a23b9cf3902251a2605686888ecb1c2c7df860c887f313436485c3078a1364168852d032a10fa391c5c30b8a25aa38cc09b142e34aa2f7c5ef06c51c1e2b98f3c857f097c66d82be8dfb0bf417f8c528bfb17f44a781c711ed1abe35783268d9b1b344b9834d11251b361a8834b116d1a4625e805909f51996062826a86df0e141b743dd89a20f7232ac5c91cc9194e20e8f9c8ca3139478b464d8046299a324c1511e5d18c605a8d8a8c5f05441a2462d80c23a1a315c5731b1d18a605f8f528c0b170c790445b88b61812307c3b91ad1) (ReplayFast.packedGroup 6 0x333c559813d0b1e21b447687611c6104f61c781d9001e274c487829f027a165c5bd8d83053635d23a3c8ed1d351886689813d1b390b46188831305a21fba292c691097e1a9c1dd42d186560b4424d831103b21494135823509c2026c053847d07ee233a292c2d1093607641f988cf09c20fdc0538c0087e711d43a388a300810b462708d1684bf0e3c1688be300af015c0a4813d1705015e672813f172d00d601a830f14da20fc5f0820d17160e3c18981d900ae0fcc096851f0232175400788ed18c2188468e825f0a4a1fe44624b8b9f1a04dc06182c687e70fb41dc83ef0889015e01a820d0ba6015c601831105fa08d201ac035021f0c3c056c83f044a2e2a01ac035015a0fcc087883e97c7243c2b38912927731244898d988a7b170429e48cf871e327c49d800e821f009408789d7061e022410882051a462f8c453c47503b2312c0078e7f18ea233c453428f8b821c2a056c035107e02b41878211040a0a3c5f1cf8d16a3026c584428f97c2009409681d906521a3c62580890be502b601a820504220c3c41f802503b20ca4347808916a22f842f98c4b1f1a026c04e828f0a4202b25f0c427180d17ce0078339071e07640c4886d0cc221ec17c856b0be52d4641f8025025100d61958035075d21e65ec83ff1d15188628f88ed1d4100d6195803517c6152a01ac311006a026c1878b088b1f366409e8b3085af345409e8d9e815b132c1dc85a70b1d00d619580dd061e0c440818be103120ce41c781d9046e3e347d78c9b001e350468b851f11da2d446ac8c7917b637946898d9d006a06440568621066e0b5c5c088789a830cac06e84e1101e0b945054c9b86560c440818c9b1f1a0cac187831102062f840ec8d170a3e046409d88a50ba60b42686c3f715c2348264dc30f19360ee452d4c9b89c2304a5f0c4271e7d2e2e57b883e962f194c345802896130a3c00545a18b8e168257bc41f0b192ace7bd84fa9507326c5768da315cd2296452817b0aca2bda452c17b0aca2c22451c4170775227620b84230d4d21b644d886d113a22941af88a293e32acc5418ad5105627c23e1caa5157a2c5c3e18a0e95c72bac1e28ace919f0f1c1e481c1119d27ae1e383c913d52b0657983c515a92afe1e383c9158124ee55f8be082e32a2c571893b02e22e2a5d6cbad049a09146e24cd18c8e32ce1a284c4996332c42654bbb96d209144344bad975a08ec5dd4cb182a6130a22bcbc9047e115a5e4ce6f1792102473046a78d4e00942174c9f9cfe30d65eb83ff1d111e1e3c38b6907fe30d40038cb10322327a5d5cbab088910d621a8cd0996332c41ff8cb28f7f1efc6864d399eaa0f7a69ac475004a107426084171ec637a2690c3f11a41186e1f8861b0b0d1dde0c887769a6301bc20f883e9a5f11f405084671a57333441f4d2387be0f6c1db8ccd0b1a0ba4187828e9a43186c2c74d1d88ea025466644579776102470541eb83d6115a5dfc23b177d2fde174828e8017002c2c4424b84962fdc5d782411bb5092e6fa824b1b8d2ef65dd84031c1915362a6823f048a2f2a2a6cbbd04a237d2180c30106660cbc68843018a9a3802168c2d10601343e1fa85448aa70dcc2a9474788c60102105c9ed076e082c1ed425584aa091470e402d84a209341228dc0805700b401580068e271c4c3a34abf827e346c1ff8d1e942b15a42b58af1155628544158abe881716542054d0d879e20fa683c4750c1134162b488f884f32adc13c89f896870f2436e8b429a07029c1ca4b019e6216ca577caef09b22c02577cd2315dd0a0e1e482831aa131665f4849b18b133fe2e187090db60f2429d85bd07d508e62b6823899f30c54329882899e714d43da82dd1e1d33c60bf802899df2c0c1ad8abe92530e6c2d6460d925229bc54481710c1933860848ce099d71b5c33988598a7616f424b47a184261e8442c883e89c7138c24e424f849e0b1a671d02300260b1a670c3d50941316642c8c59107d337e1e8883e89fb2cbc27e85469953331c6544c2d985a05d266dc54316d5334e29a84050f69331e55787bf07a620fa656c2c51c120b1a655cb6b13da2782654c21702e932961bc83751231326e5458a8f11ee2a2264bc37506ee26fa644cc7d1635320e63e8af498ff2bd44888ac498cb0b7c11a492786f20db449349219c8e2482630c2c1058e18546d24c2b8a5e3dca302c0a70c092e266158e3e964700bc591464d804a19324fdc06317110d961b289fa848f091c2c44c55807a3db2021c07b00852f1e0128bc68fcb095479b460581421f9206ac3c50c09013e06a804e84870db4121482f902e20ba629c81705b10cc62e68330989338d443d81cf1295248668e892092670db449949e386ee0db44f149e986ee0db44f44abb86da2aea49ac37906da24d203ec07d1e8d31161e38ac498730b1c61c82c498831ed429a8c3985fa0a5a558c3c9078e2ac2616c0b7155d2d9e04f8b668fdf040c3f7832a95930dd45644c2b802a2702613c37514a9193e1ba864e983b0dd453146558b2a1952185c2bd0615306e68b849e8aa7121c2888552924b0dd449240d982d603640b445a588ce1692154caf7161109c62bd82a881df03bc13849e786ee0db44f34869993630b44348d2e98332adc5468af3190627e20bdc17b0a12357248ac37906ee24521bfc90306fe256260bcb131e59)) (q (ReplayFast.packedGroup 6 0x13ba102ccb11df6148419780a7046a2ef20c4c92705222aa20b8c91302760f245a18935171d00ee07d8189002d004e00b80fb0376198c41f8a6d062208341c1838b192201f4072838f1a622bdc6978ccd050e164401d84450c2a0ef47f688d308e632c41d882050baa05a40098045045a34f40b885c309a22bfc1378afc82e305c455a4045922604ec48780450b821344137c9331b4d081607284cd02be04fc135856305e201141c78e9b055217042d686f713222f32022c9130276243c0228498837703ec10683110376006609e82970136029c04180188377005c07d820d027a3244331883f050e0f7c23a81890baa00ec2c383b90c12336413482c68077161401d85a683130c44536820d031105366d083a51cb904f67bc82c082770e141c48a6e81f70534315813b04de244c00b81bb027a167c19c838f01f6081457d838304f21f0c2eb867d183213647518f6f0a12087a07dc91306720e3c19580e501f60c4458b8b4d0baa09e43e185630e06175c38486a90cfa17c42d58c19043e13643a1426f802e05340dd813b067217043858ee70e061b4409e826f03ee081468c8383121e2a0c1e4892f1e3909be19c85c10e163b9c2eb867d0e061aa4368832b01ca03ec18885d5162e158c13783c910b104f60a6862b027604f448980170376167c27284cd06720e3c14f820515f60e0c14d429f829a18ac09d813d1226005c0dd859f09ca133419c838f065603ec1888b17169a0a6e3e1827304f3170c5a0827915e509ce1548f6e827b005c0dd84e50c5609cc0fb820507060ce42e087030da23464487813c84e704ec19c85c10e163b9c2eb867d002e05340dd84cd065603ec0af8311162e04fc2b18cff04df183476e8c82837718ac09d814d06720e3c1ef81bb03ee2bec13784750b3e135c1398b4f0f86175c33e8c190e2227c2139c5c10e061b4416b8d190a62255458c8c7f087e2b5a137c01709ca133409d81bb15f607dc315814d06720e3c23a82730b3e09bc3e18b4f0e163b9c6a38cee84df0ce41374273922609be16b85310ad63c7467f8c44837718ac0a683df02760ce41c78089169a11d40dd85d50b3e158c0f3826f0f86378474c8c751c5a0a8c1cf426f8ac611d42e0826f04e61c0c38489930da217c463f863d17662ae2139c26f09b22afc73f426f9bc631dc717829f1d01079e489890f0b82126a0ddc3110656005c0c4c15f0ba604fe1398c6504dd04ee0f3821d071e14940448025004e04ec09f862b08ea05341ef83390596296c2ea8b090a3e0624208856314ce08b40dd8ae30536252a0ddc5c10e061c5c36886a103762afc61b8ad0827f04fc10ecf95107d04fe013802516120b2c52d80a707723eb209dc5250c5605341ef801709ca04fc1e78089107e007405083f90d1604ea09fc01709ca1494315814d07be009c0128089043a343409d8427077504ee0fb8475071e062409f8c9f02be05840ac82670242198409d878b125904fe19c813d827a16e409f421d8a4a053400b84e50656057c31583df075d05060a085c10e163b9c38186d10a76351c541821d14c10ebe23a838f075e327a292c14d0c560ce426bc9130b822f8c487849b9e36040a1e7c32b01f60c447ca8028875f0fc452d4383962e194c00e883e85a316345fb858685973e6c0378427107d097e4f68a5a83cf34c452d414d802e04260848a4e827f04fc2e08fb9027a14bc0bd41418b8216f4297869b03ce1c9c541413f90ae245209ec5c10a7a1a6c45287271f723d5c2e485c7153104ee64c812d87fa39fa081c52f0a7624441e48ab1070629ea01ac0351a2204fc5ec4035828205345c14017802e025c1878b671f1a1a2c32d80a103b2148401a805702760e1432c87fa806b1cf43a5873f0e660d7c3a24017802e29b41d78017041a0c3c1888a6d006a040c096858b18c20bf47bb8297058904b600b8a6d0622040c106830f17160e3c18981d909361384096813d119e0ee479f851f05a23164270830f03b20c4c09685d304bd04f610683f318c1005e187813d006a0b2c1d7832b079e20fc189838f03b2175413284d7134a101c60982e507723e6c0c280170112163a26bc1d9025204621e7c2670ba90b2e09e80350c560b2c19581f709ae3e3409b80c5079e013419c81d90b821c2436d838f05ae3464298890f0cc2255226bc83f062608140fb862b099a0ce41c781d909ae314458b85f31f5e3fa404d80bf0252312c077800f0ac6149467f864111c117ce0ec858f0252312a2c7c38f03b2003c436866110ea21fc439882b10e114966248d9889af18ac274838f07be022429288a6879f0e3c0ec893a85af15ac29e42cb827a0eba14fc2a313d50a6e3138c70827b0c3c09e829b04ce175414d8f8d009a04f441f8035018a04841338211004a04a4165809d071e07642708ccf07ee2acc14f82d1801e1d1a14fc38f053e243c5f1839d16210a7e16b88a50c410a6e09e829b0652127a14dc13d040a20fc012821103b20a6c14f868f189602242f984a113da3e6a14fc32902790a6e41f802509c204b209ec38f006a0764195831306221fbc5a6813d05360a7c7c68137018a030c094849d076a203c2c789d3168e135c4da429f868a046214dc00f071e12744f683cf076a3cfc23a880f0a3e1d1a09ec03506260b447c68129026e2d3402680c3018a0e3c0ec82cb09c2) (ReplayFast.packedGroup 6 0x56e73d8bd108063a020a6c40907f62f4a0a0cd95074a394a081c8d31b8503ee71b844e817333941998d76815b2c2c57c4013861e004a04ac3f70c1100ee05383928027004c01d8188810b02e46a6403b804e02541c78013010a33340a0822500762cbc05683bd0f7e0ed4081815b029a06ec34d872701f615ac108414d871e07947534103921e244c2b38102815b02540428013007605341c78b2f004e33340a08aaf044a056c0b889e50f8602b434d84d90dee1c9c30580fb074a16ba0b8caaf199a0e3c0b88175079215ac7414171871e15ac753414d80262abc04a8085199a009c0a0803b165e244c2e0813b121e0f245f18eb5186e06ec78d403b810a004c0138095199a0504112838f0ac605c401d87bf07a2056c0a68095010a33340098027028200ec1da87bf077a05c42b1838f0422079c10e820d1395087627484071d4508460dd81751e3a33fc0fb84cd0439079e1de856303ce08360fb879b0a81079e1da85d3182900ee0098aaf02e2158c0428027012a33340a08225071e18ac0ad803b029b2794384869b0be21c9c2d580fb8b2a322455640ad956e2bcc2ec89f8807700ec00980fb012a0214666802702822abc0b88563044a10cc1d4838f015a3a147148e7d037605d42bd8459082a1a5434b8fc3201e05345778cfe829b08dc1f7814d04ca099c1948e5117a2332405a8b20829b377413e8e51008239fa056c03b002603ec04a8085199a18ac5578171004e0504112814d0c0213e41e4838f02b605d4056414d82e200ec04a808500260fbc6668aaf071e0f240ba8e9f07e6370c0a641758b2a35ca01dc3bb002602145578171071e107469a803b02ea327a01dc38f00262abc64f8267139613a4203803a82eb00940098267042230520b8c5630026009c0428095199a05043158171077a040a0b8c013012a0214666862b1226158c0138141155e04ec1e481028283083462041039226243c4e98c370db61704384829d13d1021604283b5028238640098aaf01f6009c04a8175020609e41c7829502e207962b58569142a2c6a0b8ce831d4e1da456083c91ae5040e5f1817114da3e84072810282eb021407d80950b0d05060098095010a03ec1da8aaf0ac60e3c01385870c5605d45368fa101ca040c0a080fb1f4208345c58a6d0c5611d4557826f1872068c27f8e9f1d32087c0f281e709ba23ea137c475099a12ec27484f9097e039474f821f03ca1d0c35585f103ce23ec02b81a50ffe2ecc56a41e797ba2c6c3118b1483cb165c5784141802602141da8aaf0ac6025407d85870c5605d47d08a6d01ca040c106814118c20bf417f8475071e3a6420383ef03c9050608184cd097613e423a838f1d3e05040f383c91cfd079e2ca8aba820704ec00784dd020505d604a808501f60ed42c38027052a174c00980950c562abc2b18171071e2abc0ad847502ea27943e185d70cfa3a6426c8c1882eb05d473f41bb93d2164c4f3417587922ac41e389eb0c7a2b120b8c9d306ee079a042c62b002605c414b826f004a0f7c085817514da3a947ac8bf9037606bc05c80850616026c0774297802618ac13785d31a7109be1dd81718c56004c1db8aaf004e05c41378279841a3e845c5813e84df11d413c417188ea004c1db8aaf02e209bc1068a6d1f422e2c14b84e90c110a5e23a83b70d4e227460b83450dfa09ac15f81a5119d09be23a8013076e2abc0b88027071e0a542e9826f193e099c4e5821d007509be0098aaf13a618241348267017208745a34171812a161c23a826f00260edc557871302e208347d08b8a82e311d40b88279871e09e4096ce9d025a3a2213cc9d306ee135a137c3b7004e004c2e98d0704ce272c7c68b8b16a1087619589cb07da101a081c9130276243c1e486dd02050846009826713963e342748f2b1e59062641f875b1015025604a859f01f611c422241718422152a07dc06f077220fa04ac17101f6004c04a859e815b278c34d8727132a179204ac62b015a1efc1ed8027004a0b441068cab012a14d2056cd8d1cb602b20b8c0fb00de20fc20f859e81f718ac07d801302e204145fc83df077619dc41f41718c5603ec009859f031208340b8817507bd0626102862b01f6004c0c483df1cf202140858f591d4a06ec0d7418981f60622102c09b013a169a0ddc6e91ec6148c27c41898b3e05c61dd821c81f703ec0098fa1020a01bc41f802508da169c2cf809b084e02144f7415b8b8209e207dc01300de20fc07d8c13076e2abc1c7840708ea00ee304803b2082081207dc0fb00de20fc2cf84271fa103ee009806f107e0edc55784e900de20fc0128f2c808b2fd42018ebc8077011476f803a808b01147664013861e004a01dc03b1d6501163578eae80770fec75d401781960c1a009c62b002e03ec1068c91062206ec03e83830cc620fc009803b0baa29b43318563008a167c106838f02e206240ad815104d2065c577859502990626358804501ca0c441c7826f1962140c77d8c350a42029c14b823505822ef41788189053613641aa8b1485372adc575893d15ca0d7c546418983120cd414d8ceb0e4e178a14dc5c10aaa0a446d38af48313249c0c4829109b22a420b8c17102b6081613489a482e31ac41378cb11df63a62022c0e50622244c09d890f079201140b884d9031209bc2638151040909be172871507de))) (q (q (ReplayFast.packedGroup 6 0x1bdc16b858e89df17dc24343a98102004c2a884e9125e13bc1d445518662020400985c10ad619dc3028b99077a127426687df0aa11a561d2860a8cef23f424388e90a16172445043318662020400986770c421a54353c4dd04f91a562e0834d1092292233bc3310102004c310862b0545194e1e4811e8547121c2b582a311bd1886270849d076620a45e383b503ce130a2c7c34d18de295a277c4ef07921832277c5cd090d0cc619883c78026020427783c68aa3163c47244ef8aa213ba2fbc567069a163c5294551869a096477544ef91da3baa1e3c48702f60f1c26f81cf1c4d0f1e2e088e909a63dba1d4c081002610dc1e3834d14920ea4522443791be0d3452643c791b617dc46b43318102004c2f983310aa21704277834d147e28ec63d8c6e8663170424383310e121a6c34f86c9078e10dc20884f90a06149c26984df11d113be2b3858f11a1121e49f8a648663290c1a688d4841b0834198441f883e396a040c48700260204253c3151236349427783c90c41121e04080a1013e025c24384e513ea3922243c081012e028423e806f00d2008429b865307b6112c24384a71046012c41944a7894e17361e48694894f14bc5ba881f0b9a129a243c82d10b6121c34a4653810214dc273869d1dd2127230ec6e71e3116ae1e78ade816f149c58685aa810302dc040865307921872329c081016e194c1e484e5125e196c0ba85c10e49194e04080b7079216022dcc7090e16159432945818ad616045768adb0b1f30ac37086d90e561be416b45818b8215ac3138676892f133c63743a98b8216021cfc4811de102061d480b70026020424b84e50baa163c30e865b0b722e6436a8ee7073e01fc18a825b0f62351a24bc081016e125a040c0810d4e1394497865b05222e3c1518b188d4f020434a856b171e2bfc2688cfe8d2f142c7358fde8d2b15ac2e087030d521c2436d853b0b7a3a42040c3a9016e15ac040860d15d902062b582910b821a5408f8af50e2e122404086cf074a3c5457346958b82047c33bc81b15bd19ae70786639f6e2e6232dc4e50cb33924794871503cd18f673689e08a57108452d44a78b821c5c24486cf074a14ac77884a70c150ea605b8013075218f41e483c706ea28e2329c5f11dce0b5a31ec4870c5715942e086278b2e1c921d4c0b70752188630e811f0b711876009831509dd125e2b58013092e16e4306cb990c0b1b5c1d8c6f7076116e6009850706ea2992283cb1d09b21b2420a449789262e6436a8ee706ea0d7a249c37514990ea605b80130b82141c272892f05223c743848703171e1b6c34f85f10d5214ec24985bd0752125c19284d914c90ea61d48af48a0f3844009856b0b821c0c35487090be21a7c36d8b8f052214ec2de849315de0ea424b83250b710ea61d48ac2892714ec2de84930a0e0ea457a43e387c61bdc1d085b28bef142c77545b993fe2992102c2050e39121e29b83c714c102de2f2831517f2121c52785b90026170448d84e71be6158c38486db0bee009c00c80b7093917de07e8a090f4e17d60fa813c8b7303f4414864b062a009c009891b17c2139c6f98563093a0ef44f685870b2217043848f4d0db605ec29d85b91f3117ce17b8b7300a6333c00d4487890e179627385e38b1620a2243c53717f2004c71f84e71be6158c0f2849d0b8214dc1de903305220c5410f85991e9a121c50c41e5862a07922ecc2911e3a3d342cc81fd143117462b18df28b4f0bdc21081e68b1f047c4e7448783fa315c33585c1090d157e1d580148aab16542cc45418c0a370a20bc417058611345668467199914f602d8cbc8a4b408c02d80c508a1141e29d8c370b7a124c56144f384d2099c29a44ef86ea28b226bc07f19fa16fa25fc28b0f69079e0f3858687cf107c014428780fe334c3da85350b7e06ac143828b02de036c18483e7089912ee58982be8937162c430448789e61c0a224c41b08ce1122241ce131ec511c62308dc2802300446d989e088b3044400481ae847f08fc28341bb837637b2227c421012111162858940887f0de41ba8922886716447cc4415874614b213ac275132d102629786d10db2379c29c437d92960df453143f9802601721f9c0251ae10fbe1b68764842f085c7be404b8ad6012a15fc8130e71096e12d82be879f17242fa43bb967e127a1dcc0910d7210a21d8c5970b550ebe4f684f8817b02f45fe43a98b5608ac21b439f862a246a1c5c11302d50e0e1e98828831f03740894093831e19845b4809310d1065e092819686e7127c0f08d7102190d7e5228e0f14910c2e6288ab2800b10845b98091088a11cc0024247851a091a17fc9b507ca243a17ec3b70b0d0b5e2cb89290c3908ae20882d6817b195c11580bc85af16442c3425d912e220444a825d110d0b460348097188d085e00982168597004c65442a389b233fa14fc90b06e6263a14dc29b126e121c49c429d89061f4a14dc4830902250214bcf631d4909f62b58cfe84f3107427f84f9034641bc226426f8ba21c0a0e4c4df039108962e485c71605087e58480a7175508762c4806d174a00a2009c30d002508460908166841b1b0c38541ff8a5e157a0f3c4730889079675f8f40810302042108444837716445b9417186ee2d2a09fcec1027d050e0a18b77029232ba0a1c14502862e5a0adc1ff0bed05360ad814d10f1) (ReplayFast.packedGroup 6 0x2c7c5ab840316a5070602581c109a629545818a030b8a01220e0c08509ce012c0e0864f04e5070628f85c504b22d7a075c64f139a280c2e28c6e810b012c04286cd01d604541988493086e112c0e48b89038215c42b483228393012c366844b062a296c4e084931ede14241aa85a70872158c0e0c2f50c4e0c8a08ac383141503ae042844b066203ac08a84e9092617542b181c9171200540e041c989d2186c18c8317062a296c584809b014e3e240ee847d08b218220e0c43505ea0f1a08ac08500961b341c183190a963d94340408581d604542b985d51d82133432481c904be2e2400a859f09361514088868f010a11d414b83af0a0612f40e084870b2e12120e0c47503823dba242c5691da907060e084848937009441441c98d56045602585530c9e04540e4849a8b1f15a4313449b8b5a1c5c3678553093622f4296449b8b5a04ac10fc4df0c15045608a804b01d6188400a86a9069a04aa08ac04b0c9e045410f43bb94aa0d34473421f8b5a154c0e483ba822b0c5c0258553022a07260e481cf116d07260e7812b8b8a23e4682867e822b03ac02585530c9e045400a86a90b8a182c7a784cd0a060aa424d8a0c822b012c32780eb022a0fdc690831515c104560258553022a17cc7bf86a90b8a182c7a784cd181d045628f82a91e9e17140e48b5481d704ac10f8331090e15cc2ea85970b1e138408a856904be167c5b28cdd02e203aa12fc31504bd163e10f8331025615cc2ea84e90c920cc210fc21f0506163c1b9851989262f0421bc8bd09b20d2c21b44938b861464391444b8896124a2c7c21f0b1e0c54185458f886a0a0c71f81d9039a0d5428f8509166e1f6221ac58f0869087e18a812b0ae617543578e3f0d6219dc34d8727043e1a44596850304be17f4734887c84bf15cc760831904be151210fc21f0bfa1a6c393887d0b8e166c1ce85e08d6304ac2b985d50d5e13842668e3f03b21ae43488b2d0a0614a4367871716722ffc35846b9825615cc2ea86af09c2133471f81d9043e182c358c59f0b8605d459d421f8ae63b042a2868f043d1abe09586ab8ae6175432484e88cef171449045558a3e167c33b8e630d5617142aa8b628d5731bc43b46778a3e076430585c504b22cda324c57307061512095c04b0d9a04ac2a9ca63069a23ca095c3150255072653483e514a904ae0258c491c7e04ac1b985ad0c16136449e8ab7039223721b9c4e106e504ae0258c491c7e04ac02585ad0777101c305412b8096312471f86a90b8a182c266812b07023d741dd86768257012c71f8c490d52171430584cd0baa04ac13083410c92127a095c04b1c7e312435485c50c1613340ec804b0256046418585528d5329a451986a7870a08ee2b485a0814708ec0518bbe8aa722dc43d88e7119a23bc2e285528d27170c2e289868d1f0f444144677844a2f522d6c5c30b8a292a2c0cb25068115f6582800a8adf109c0f384ba89df0284037806b09ca4174724449391020d344ab4455933a24144cd855313110d562498354819f1154067857c89270d2c249440988120d2c2774291852214661a5867689df0d44456449386a222ca204c889069a25a21aac88f069a25ba148c43712d50a0e148886b069a2402025c30d009502de1cc839d0a310206249899e809702dc04085370752012a11cc34b148907ee28583cf072e3dba025c409010208e41aa8493050607ec529804b14c9124e1a58a4886ab14dc0408575081208e42b785d5099a103c040840904720d5411f849286ab10242c042398472267c4db804b134d08e611c896b13460dd4315423984720d542e6440989de02de18680b6847f15b42e3859708121be42d68249047d19fe1ba8626886f0d3444540b7816e020419884370ade19fc1a588bc8cff0d2c207867786a222ba21bc331086e19dc4b585078792141c2b585bc8cef0dd41a6827d111516f61f585bd0e3d103e1e48b1d0d261f9420740b7861a02da2fbc351117116e62dc896c86ab0dd44b6897507420e5c28583548b730d34446458f869631ea2a8c351116114e61b6837512cd0f1e1e3896d12ce0db463743c786ea0d341e340b7810214dc2ba85d5099a13841988239016e0d441a582fb0e362c0205bc23906620c8c05b8538864722541a68974816f17041d885970d360c8c1cb80b6892f26dc4d5849713450ea627283a8850715442b7834b14a60a0c5244551933e269c2b582828a73181429c44ef810214dc253c4e70751112e1a8834b113110de45e834d09b2222a21acc7b069a134c44643c798de22321d4c5750ba90cc61988351069622d2198c891069a25c2148c351069621ba11cc537047103ee07d84748477028c5d8402d847600b45d48ba68477092411d824d1769020614880810026129a040c08105220074009809703ba19fc086853716ea028403780690042007c5e1847d07520f6c398844b086a0cc43a043a98522028434583c70a423c9205bcc7b0546295c2b5850b016d0a4618a8291146a0a442b583970b410a8e2b285a083c3078434742918102004c15182910ad60cc62e086a70c4e10da148c01306620a8c1d484e1125e12741de82910e090a8e1d483310102004c2e084ef0b720a8a277c5c109c224bc50583bd0522189c47e420d869a16641068a52875302041d4801309de15441a68c7a8aa317042b5869b0e4e)) (q (ReplayFast.packedGroup 6 0xe0c4fe40498092034c02583a90d99012602c80d30066012c04686cd0092129c078819301d20f143b641938902023426986cd00fe142c3b68527077a1b245b5867301f612540e980e5184103a64cc834b1481024e0908a1713a1016618b825f01d2034c13280590632044c041c12509ca2f9202cc31504be034c0748195063209940898be501d2034c12f826504ce065404185d50632044c23a80590452408c789854b1e123c2c6678a171566064c0498618845305ac4698094832b020c79a80e881270a9c0ca408384ce00cc06980e904be09943b980830baa150c671816b0e1e093a041c31501a603a412f826504ce1dcc154808302c61c6402d40838616016412f815901a60aa448d84cd01d209941338773077a11d45f880930d2608a4141829b1eee020c04d822f175a150c129429b867a2eea141c29b06962fea114c3bd0505024e41483b701d2016401980d304be09941338773077a25dc5d58587067602746fe8083012607dc2a1825304520204485851312e108a60c98228812711d45d680928507115414e83ea812704cc1968bab0676029c04e83090126242c141861881272da431880928553299c0ab822f11b1099e06980e904be099c2e98272854f0a0c1a5891d0a0a247a141c9070a0a2422139cb2f1051099e347826510521f14292816b03b6032405d8450845308a430c426589ce293c24e83d31411097e06983310506097c28c41278066034c191811d0a0614241aa8b2d09f2049c38a841d0986174c10d4261866210dc15a83ac84bf034c191833106e60eb421a82b484b73a5c0f242298a12111210dcd0100510796104854a81d3034c02580e9087e0234366864b0b5a03c426c804b0d9a13942ea85630fbe02320e0c1ef0be903a602580d30d9a012404685750baa139c1f040d583ca0fa2069c0330e0e034c01980d501d213942ea81c10436074c32c8f291c921c5423789f50dfa417411481a113a20d94161421b997a09a413382610582274432c83648383192c27283f304be076c02a81130ca103a606a84750096154c0e080e90b5a17ac26c8a790b2e171c08e85030a1213c41408bdf0c160e7437940e98096138450583d9076a24bc53c80e909850706025855303b2312421f8b350c1613641b985ea81a700cc06a81c104360c5c27285d507e6196c069807f062a13cc61c825b197a09943d3804313a232ac20b847c81a70fcc18b825f14ce234c6e180d3089a27b4228425f824a044c0b2421b8096086c03f84d70dd2370c31e84508437154c2f584d90b5a312421f860a83cb3d443a141c189c2178a06ac0330e0e012c0e081e50b5a086c57e8add1596309c26c827301aa3dbc208850309f1086e02581c103ca16b410d8c1d159e0f1c575421b86fa07960e083bb1be6139c2b18bf9009607941538475043503ae26980ea8437086c12f82a91d25097e2698b148437147c1548eca8247120409141c183820eec0258bf90b5a097c52a821b1605097e0e083bb17f204cc11b804b065a0f2c5318aeb162a1344240825f02470f942cb85690b92270c1c287270e5219d435986d906de2b6425b854f02450f2e0e083bb17f20df602585ad044a07ea0e0c3cb009607041f082a794aa0a9c58141c186fa070458a43e18a16089408e8af112a2330453443cb8bca0eee01987070096154c1dd84d3009629e402583bb056a154a1e3c7170d5a3b121d6c5b906961542191c323069617da1cfc60107e213e21afcf930e190d6e3e48ed085eb0f74396835a81d712cc35a80ea854f171410dc5690cfd07a65ad8724810b13647334033806602140f480810b861b1c34d821b0ae20d2c1d88a64843707044db41e9809600cc0f4808d8436298a042c08d0066021415384e5024a0eb42a58829076a131a153c39f00660a9c11cc4d909a608e44cd42a7854e0ddc17a85710ad21c8c24b42f586ee3b9437a86ff1dce1b3c296839d0fbe170c2e2835f0b550a9e15382f50ae20efe17d850b16010e7e04681e9810a139c0f442f592c60ad6285811c854f271c1a5895c83d30e0c24e40f19a7e292a024ca55069626a2019c08502660cb402489430ae637cc07886c703d206645768aff10aa299450885c3006507a636381c18ad207042e18626838329242e2867e823b149c1f08d8881e301242b985d5099a02146f9894301e2170c2e28a45138a293428582f90ad22c02078c0850092250c2b98df30baa1334078811d0fbe15a47608f6f0a06142c5028bc10dd625142c8859516260874583411d93823dfc71f40f18a3e03c42e185c504b229342b48b6081e304742b489cf01e1047608e89cf054e3a4a08ec62701e305ec7b74049810a012c02484e5125e192c2d6808d14c619fc58a40e98a063a4a046c04b010a012427285d50c9616b4327864b125e122434a807789b20be44c940498096193c0428133065a07042d6804914c6213c4288a0f15fa2bac019c4d1090203c42e482f90fc20fac38b87090bae0e7c11383cb077e1ad431f868501d20c9437682b503d217a42f3861f0bfe01dc019808d074e1bac244811d0bba0ff425c42978b2e40fa075c72d0d661b2c34b40498096089432780eb044a16b47b7850b00922c0a112c4d91a6d0706042804b1be6158c0e08b15141e08942cb861d070a097e18a8abc8383021427381c117f233e40f241c98912) (ReplayFast.packedGroup 6 0x8c20adc95706862562017c02f1c5e078c72c8a2b02b6335210dccfb043609441268cf51bb5086e10d805b18d620244d2421b979609245d78f6907362f62074cf8501d108360038a8b06860d1c5248013133d07fe2cb8595137907e61b38acc83db161477741e989d610c20e9c5cb0bc207e42c88587112d033e29880ce8387070c05889e0835b06041b540f987b63d8206ec34312d5004606e82e30021037629a81ed10cd034e06e85bf171a036c06987b510ce08241078b0f1955034e06e85bf171a036c035807f01f2034c24683690c0d03e606e85bf171a036c03580f90a960f44206802881f314d416e80dd171a16fc06d81d303023c3a06ec0f9035a03740e9c1d31f2a034c25f802883a70f4420f41ad841a01fc0d680f91f2a038c11440f980fe07a40e9821b16d6113441c83d101f206b41178209041e034c0be817f03fe381c053804b10cd08be03f81ad089a1ed429a87eb19a610642998c3902fa32aa07cc1e904362dac1e8883901f208a210dc1e90d3a08bc123821b0472334a10dc22f0d3a086c0f4807f01f2038c0d6424780fe083c2b9885f1a02086c65680f91c4908e603f854301a632d43d2422f965e0f4472d8461045d083603f8027004a0f44655873701f507a637481e9045e2cbc10641e993c203240f4420d8d3a08a4374820d086108be2b98dc319b6334a114c21b01a615cc669420d80fe05fc06e81ac83ff120c2468cf083d311f44f041e5851a002a0ebc893000e0d244c141b793ae02b20cfc00711820d1c446403f888200fc8198e791721065e2cf82ed0c2a002a0cace990297052c5eb4047808e2e720bdcd1f1a520ff468d41578b8216b20a9c56b0ad229a20a5c4031d11049e275851e824b165c2e58ee70d86351c19781fe82471d3c2614053828e0a342a5824700a63e4208ac4e101e3282c24f83d301d733441f640e991520d1c44140d3841200a2063c1ef08b902f64b6834312f9028e481834312010286099805c812b005414940938cc63622046c2750719020e2b885b2810303741948110808f253c023406d85f60be44ae4069978a38f41ff8e3880b300e40d7404b818e0c22019c5c10bb1001e1868007009613bc019404b80663254019800700963e5404b809f00b601b41688068809701640258033004215cc34e83d70a89012e019805916ea012c3e7883710a6209c2d68375099e1f7a02cc0590ae637ca02cc0330d16012c41b8853108603ac4324007861a00cc7ca80a1013e025c2d1800706460c240ee847d003a164c3a98599069e1e5a00ece73074a36ea003c03300b23e5404f80a10b46025c00e8573101617540ee868b0d3a0c54086891b000e133420986df076615542e2820d0e9501a604b80a108fa027c2d18b4500da007c10a8069060a1e5c3ca877b0b36393a034c305042a00b2003cb75012e01a403581d70e6232ec0038cdd0eee329a02cc03300961d341a683510f9e004c3c7404f83aa01267fe82c280670c340194045839a14b2019c0d3009e01142ea84e506620164024803300ba13346808323010215a408e859708ea140c2848ed517e60d540f48a0704aa0a0429c404f808a012402c80d3009e13940928083062a20a42638715076a152c0cb84ff033e32f4049853c809f0124022811501a6013c19882910102102423a85d30e2102060698331008a012408a8437024d013e0248059008a045401980d30a8601742498323017a013c23a8bad062a14e42c7404f99a6135a022c049008a15140698081009e0b841848315142d013e040804f0066034c02480451a02023413985d509ce3ce423a84cd1a1e0c5450b8f5d00b60ebc12980f112620d6a040c04f0066034c02480451a02023413985d509ce3ce4266805904ee0d0418a8547031605640ab8153075e06bc28182bd04a61c8c29c8f6f01e1013e01980d300920114680808d04e617542738f39026601640c68657045e29c450380bd04ae029c18a833d0a460ebc7b18475009e15a40bd81b6809f34a47268d6d009e3a72022c0450066012406985d301d20204170830902de339c04e80948103034c0228033009201642e980e90102408c635805b058634b40d5408181a60234019804900b2020419d81688103079453881c50146251c4338315010103a62a180e905c22faa074c2c101470b9c5f54045811a00cc024805901a601142a588290146174c114816b032a0af409181ab08ea03a40a54229a04604842c081ae832b034c046803300b220a44a3816b024611d40ca8315010207261d28bc8832b023419e8168824701fc13c814b0355028e012854b128e071463585d301460d0418a8b79024611d404082bd13de03a61cf8608810311d40748457010103a62a680e88247009403f848d04d9028e0f2822f014e0fdc6e18608808b01242b1808d00660164069854307ea02f46718341062a2fe43478475008a174c0518bad0101028e23a80bd062a26941788bad0a720722022c47517f202f40e98157024602040168dfd061210140538b05058a148c57781a109f6028c0bd85930089020611c8081032713444d3412383a607145fc80bd01d215341848405014e0b1429181a109f6028c1a5825881d314e407480f182660cb404089b7131e269c091897081d31c8c305408d81a60cc41d68323011a175426682b4811b034c191804904c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d720e3ca4d0026268a08ac349069a001c0e78919022a259409980730ae6071c6528a270b82087c12641cf822a001c4b2813300e6158c2b98a29144e14bc0038605054609246c4853b070a140c1de83c91436287c1408a0b03d5045611b80070266073a080ca0b1e960ecc00384e107da0ed40808f5910160a0c16c868103ea1ed408a8a1281f7032c07d419d82020674141829ba0120b1a14bc02705270a2c148406f80de0f9a148c58910c61632141c0291016043213cc09b201909de75b8ecf0ab6386a13ac4d3079d09ce0038a8684db24340e689b8848b2e7c1228d7a84cf0e1437142658a1617241c281cd09a60aca130c34300e5097e17d85b284bb05bc00981d284ab137c26e820c83a7094c0ddc89104aa020444981bb03a622347ac825c83a70954040889303a6225c6e987270ca9074e0e9889084bb173444541d384aa02044498dd30e4e1cd441f830d110a0d8c1c481d30a12109c44741bb8376222c12a80811126173444841bb800e21ac4428081112615ac12a85c10712172c4488bc117020a3c7dc840b099a223c7738503112e06ec506425584aa0db4187888684ab0dd40b740818102174c130408184c2133412f888b04ca099c069888104ba225c2a38545077a02041bb8e67111e0954295425d84ca099c069888104be222c2e18577002a221c1b887090dca0972133c86b11220984266825f1116170c5e042659112097c44588911d5a223c1328503087213e2132c89104c2133408e889484c30984446889504be222c3ab889084c3224412f888b09b2225408e85030a12048c447425f8e6a097c08a888c84bf22447b88894822b282c1c1811484af144477542558786157a0e4cf950391094e00388ba84a3056402e41cb86ee072a127c00712a502361c2808c849b29942b48007144a31f4124c59708fd091e2e785970712187211cc22f000e26041a18970845f001c1a3834b144908a62e2837b0e2d07260e4805284370bec0414209800e082210cc013131e001c0f04209841207844c74209802628c41a18a7483c30d1c53a416f841205bc0f042098ad222e20f0c5a11171075e0038394839f0d4445d41898b1600a209ccc0b03c1033e2ca80ce80e7001c104807312a628941a88013130101ce10480730272086c009835103ad04e610485c1039e1754266856b0c1614b41d082ae81db0e5c34d40a5800e0d444bd40878b86171450f4073800e01cc104808701a62cbc0c48c971abe073c1a6822f143d021e104813901da17142e18073000e073c1a880a5143e0864114850b010e1ba4799852316b1029600380a48273001c1a68351143a004c4bc40ed8412073c039820901da0d341a882290baa133409c42319442004c4be41398a5a1b2433981388453001c10c8cc7144104e6104800708ea04e450f801312f504e600383c5093203940a28139100a349c5c38f1119d103b610484d50a16172415983971c8502960098cc712f501ce104800703b203b410c81cf069a01cc6528a2118f6142c3058087966a41bc59b407384120d440e780ed043208a40ec800700260294481897906fe25644be80731036021c59a40ed8452082400383510462004c052897b120625e41bf89590b8603b403982ac846308241a68007143e24642e184db178108a610480071abe073c1a68229143e3294117c5c309b6182a114c20906a2001c0098783062613f210dc007069a289a104c0070412086446085c9118a142c14b88c8843313842ea4215899e170c6374209800e082446388bf118a13642e182150e122f0430587df1ede17c443883a50ae2140c28485af110a230c2ca8ec10976232a10ac00706ea0ddc45480a51135082600388bf118a136428341ff8b823c7438b871f03ee1ab43d941eb94421444511419f833e004c45840e9800e03a20e4c09104120c742138028833b036c0d1810c82df0e241c288a9062a22aa0a4c007151900e618781c9005e05bc5238e0103d62f640a48f8303fe00d472c803903390526187816f148e07240f58bd9005e366c0a4819d020a22141a2830083d705bc0e4802f0c5e0c040508885020a06760e4802f061e05bc523819d17b23e3c3178d9b0602240c0e68980833b0724017830f02de291c700819d1cb207fc4d2419d861e05bc52380e5039200bc17881eb038a3e0c00683011a22355c49389030cbe0e9c79186830bf618d4344819c83d70724017830f02de291c70083211b3607ac63b830304020a64346807483d73fa47808de3053207ac59141ff816a0b347c1800d1a2229ac6ab4039820a00e20b7c1c9005e07fc7f98351061e07240178215001e04141ce82190436299c0b7421b9c3609145f742199afa09145d042159c0209145ec41ff8a9a3e3c4d241c9871e0c3c0e441e392ea0d0c4c241c98392202402d41c98392078c1c982e105ce0854160821903fe034c53341ff87260b8417381c905de1624017854d00763ccc0ff8ece839300bc1c982e10a9a22ec0f182e7101200ec6ad84a9042a0b045dc854308fa07246da4215872600bc170854d05ce0bbc2c481e3071e202410a801502b63ebc5a341e3804e007c4dd402f85d633ec10d81f119ea078c190830f148e378c51582c112b20d244d28881005e272c5ec88ff1f9e3e3c02686ba83c733d467d821b03e2078c51582c102b5078e10d8a470636) (ReplayFast.packedGroup 6 0x1eb4012c357002319e4005c63f0395000600580110002009430389fa804b00440058025014e11b41c88058804b013c008800b0002023c024862d01520184032805f01ee317c025802510cd012e03280610c5a062c60f8c671e0a0a844b984b101c500967b18ae9004a036c02585bf085102a617182c28093000400880490002013c054408f8022002c6eb81d500b3181c027800100c6018471d404f801600042fc852100c2019c0328c6308e611bc04781988023002c0008011009e17e4000800b0022013c031806100ca01646178c3f050a2df46218007072617746194059863605f4000800b002232ac027844101f60da4433404f80be019c0308065089a318c4fd854905120a140fc85a518e6322c77d804e8023001c008806700c200040328c6305120a344fd81f918e6002c0d183890fcd0046005800100c6018402c828d1cee3604217860f002230ea02cc00b000218b402c8e77085e183c00840a980c201946348c670bba317a02cc05f04422b4c0a381a7061e11b41dc8ae920c1013e2ee8c868023002c15581170259002e000805f00c60184032800b030206b44fd81ab185e0a24142804f0c9a02a4374801100be06044fd806300ca01846178289050a013c14081ab0782016429140a988f6108c78f4059830213ec763851b061e11ec6ff404f830206ac1e080d30832107423d855d0022013c05880f913e9013e1e08b13022100460808ab28017000402f800b002204047cb8ab317f205fc014829b00b2042c1518007022a0d0c39d40118016000407a804f0022004c033806100ca10841868287089a318c63981f1056e3bf45238c5d18da09045b6401180be004402780a9083a20fa054c06700c231cc0548c8a81eb002c069800102ae03d4033806100ca10845b9844d18c60ba411140f58016000402f806700c200440bc80f50b2a322a07ac00b02f2000420e80f482f3018c032880102f2166207ac05f01a603d40bf806700ca0d64372870917be033c679856d0f4e14e207ac06300c201944fd8c2f08422df40ea8c43186602a62ee85db0b2a018c0328a011001002e000806300c2019400581ab185e0754619829313f6018c030817b084a3ccc61d400b801603d405482a881eb018c0328209041a0db41ab85c32079038e1c287f48153017c00080a8811f023c1488c5c815305fc054802905360a2c2be40a9804e15ba005c00100be04045fc8ab301c603d427c8427084a002c0ee8deb0151002e08080f5156605fc04d82bf0516002a054c1dd015206bc582819c81eb2acc0bf852308e606cc10e40e381c60aaa03fcef502ed01e6031806700ca20f4104820d1bbe0d5a000c07f00c6019c0328079000203d441e820906ae0fbc33d85b7030d03d6031806700c2019407a4001800201e403f8257062a0c3c14bc7e704cf0d0c126425780c601940d18091051a13046a541a380ce095c4038623103101e600081a300fe018c032807904ce352c0ea8d5485270e143f9426780c601946a582b90736353a0d1c4c109fd01e60d682810a060c54033806500f220643ed85cb0712352203cc17703d61a6461287f080d3018c032820906ae006e33e872f13860662000c06300ce019403480010302006c03c885d04120d64390835680f3006c0c0807f0551006e03c85870b1a0a2c00d84ba800301a40d081a300fe0634031806700c20194133818b000203d6045869908761fcc403864506ad022e03180651f7e022c1ab87f681171adc031806704fd0006045800100c6019c10483ef0b862ccc59580f5164d099e034809100c6019c032826710ba20f41ac85950dde185c35f883101e60404106426780fe04b412bc25703d6212a12bc06300ce09fc35e869f02ed01a603f84f700d20aac09680e3085e00947b1860f022f019c030843b03d61a6435b8d0881c70604154406980d213dc071829300d20aec08b81f709ee068c03f829709ee0a8403182570ffa210413388348543062c78284ca84af06640fb82571d62128212bc5c700c6019415382570a1628043f9429780fe0a5c0d1805f02fa27b401481990942183c187831502ae0a8412b87bd06ea09ba150c0630fda2094150884084af019c030852f0a7e0f3440e825710410a4e03482bb022e13dc03f805f00c621442e080e3107a0a5c1f7820902fa00a40cc860f04ae20c2071c1ef097501a603480e3051a15f46654291800e1852071c06901c600942138f6281c7017c03484f700fe038c160829309760a42149c07f052606cc2128f0681c70a2c07180288557018c033806510ba0d6437886e50cfa1cac1ab8edd04120c543f34069898201fc0348b7d06d20754154885d041216541c28e9e855304b40bdc06300ce0184032843b0d323efc0f5813786ae2002096c06300ce019440c83590c461bc4403867d03020d5c3f9406980fe13dc26082c100d210bc215818108da3ff40328e4f1c9617747164069858201fc23484c10342068c02f83b70942152c034842315d2408c2ba871280d30edc012802708d213dc2608065085a029c2368f630c1e0c540cc8603007608d403481650ba6155c452812d02f633146ea846b1bdd01a6203813709d201a2153c8350fea200c40e83cd0f210a8e08a816e853b1e74141c5cb140109263eb83470f09087e390835883d7019c030806508760aac1ac41cf800e)) (q (ReplayFast.packedGroup 6 0x83412f82fb0dfe2c04367850b0a5a2a1c1d184e516ae1222030c34b0ae2011423a8059046e001c0308a8105f601a41de8be9060627541bb88e280d3001c034876d14f901861a58571008a11d402c8237000e0f1403482fb00c2020c54a8dd10ded01a600384e5095200e475785430655018e1a58571000e08bc50f84d900c3097c37b86ff189a1b3c20a40598ae2001c030806900b22a94106899105f61bdc0414059869601a402c80610ae2018c272807680d301641a580070212289c11f8a2880b3018403283510ae208dc00380e9118e0bec2e080590ea222fc37b86d7178230b44384061846e01842ba807280cf136445f4065800e0d444624061869601840328109049901961a58571000e134c0328109144d019600385c1021228847a582fb194a1222030c34b0ae2001c032806109b22a342e082fb09120db41878a6e80cb0d2c2b88007049a2a9410683c900ca07fa022c007008a019c272806900ee0934552820d04fa0c3c1b6821880ef08dc0038061061e275c03b891305f63a645878e5880ef001c2e0805914de0db43ef4069800e04247a5824d144e24642e08bc080cf01140038067021209341df8a2080cf001c031824d154a083413e806586da0c3c0f0406380c2001c0318a97151a0bd41878a7680c7001c2e0805903f62a1a030c007143e01645134045800e0114670889f049a28847b88a28808b08dc003806109ca00bc34e80450f420c0c2a68cdf0a49011612680871452165c17d81710b6226fc37f80d30d9e011448c4061800e01845108a8715321e842e1859702e22762030c00700c208347b88a8e80c301840038a29154e1e841ee89df0dfe3b92030c5c3000e3dc412687a10b2e05c44ee405f8a12144454a405380a60d1c003834b14460c3c3538a7280b315c426c840e80a7001c1a38aa0809f001c4bf404b800e288a024c0071cbd009617c8a84803b167c7b582ef03ca340a00dc5cb196d00462a58547077a158c790822b0e4900261078052800b106c2248586800300140008009000e1e72004c001000a00243cc8013068e1de2004c0050002001c1a1879c80030004031806100ca002400980110396199c33486390e0205cc12681bd041a06642cb85d11e31004600480130002018403281cb0cce18e40b98024801300040048011039a1e32008c2f9000e00243c0806506861df4121830f0f090026003800106f2018403282f305620004333863902e60d1c3f34001800201240008008800b0044002801b003a083400387e7068609341a481090e91007641e806300ce018424580f300f21b0431d81bd061e093200dc0010ed60046002800100221d9c00e81ce80230014008806300ce05cc31986b704fe1f1c1a180070fc5004600281730c660c3c04540098686073a002c06300ca004400d81730c663efc1ab86370d3e18ec1bc80090002019c030843b009600143f981c91021012e2e085d680370024000806700c2006c22781c90ec61dbc2e0843b0d3e1c2418781be80931d640098755000e0d1c3ae401b80021d7c00d8048802300240008069089e072440688510ed60de42e0806300ce018438485d70d3e18ec21e819b077a0f3407284a104190026004800100ce0194008804b0eea087c024404b80c6019c03281730c6e18cc3728fbf06b204da008c00900222172024c00100c601941ab875e8023019c03283590de219f4031835704110026000800900222174033806506b21bbc35081771019004602481eb00221d8a024c775103205cc07381768023019c032837902e618dc31d86e50095002602780090a060004033806500920e1c1ac4009800213e4008804f001201263ba885d02e618cc773836300910046008804f8b8e0662024c0070fe1004627c800100121dd442e81cd02e6142c31d883b0da614b4266800b8e2a130a004c41d00ce01946a4838118a50006003800900160124003800900020a5c00e806300ce1e7400887b6803b0e2400e40498fc60d0c3e34025849e093200ec06300ce09fc7f28da280130c3c004400b80120c3c0048001002a0eac00587990f4617141ba807e80170ddc033806100ca002c0e586670d4210ec23b87bc80170184032800a802308a435f827e8013001c004800100ce0184032838f00221e7c3eb83891c5631cc17c8e5505ba1dc2008c00100120e3c031806700c201941ab83850cf2354c639863f0342365c00881cb00910046281806300ca0d5c33d86bf0cf218fc03380110f5a09fc27c87a880230db40308065074a0ac2004c0070012140c000806300c201940248011002600941244011800e0024281800100c601944e080110f760a0c3db40118002002428180070092018c0308065068600743eb801106c101260318065053a1e7a004c009009201840328007071e317c2608e2c8097160c2da85d680930e24003801d870a1f5a004c001169a00242cb8198801300040f6800900920684260877f0039012600081ed00c2323c004800108c207b423e847501362dcc62740098002012c0f680010096002404a8295014e009c312400980960004004804905ba005a024c06300c211c42608c31074a30a2004c00100c6018461d8d6f00921dfc6a785a91ada0e9469d80bb034a00242e984a300ee35aa024c0010091012e03180650c5a00042218d4a8093018c03080650412) (ReplayFast.packedGroup 6 0x17542b18a0b077a00cc0308a1301fa07044f680911fe232c428180e500f23c74049892480f3167c03f843f00f2175c34d866d0e4e0c9c7768a2680d706e409e403397f2018401484e1000e01ac2ea85631efa282c1de808901323fc475884c702a209ac0cb85871c7e00cc03f80790e49026604484e100c200a40358f7d01fa2fe4010869d1aca06240a881f304d5022650583bd09c217542b18bf900c203f40148007108e3c043e68205011200840c48fa303ea32c42c48c530236026471f80328133244c03f8e9e8113138410282f114160ef42ea856317f2018471f80291d62161c019807f00f21bea035c4e10baa00a42ba406189c2001c08483b307da282c1da80ea805300a4270800701e100a65fc889f09c2282c06b83d301fa17542a1802909c201ac0038a0b07a604245fc80d71aca1754030801f13760c6c4a187cb0a8605440a7889f08ea0c0c04480a3005a043c5238099013f08b411c406181ae03f40038c09063e027c030410f803e0c6c4dd8a4702961a32035ca0b07a62fe4270806b18120c6c4ad40a392862fe40848007008a028a014c85f038200a2080cdb71b5a13b469d40fb88062e4a06cc0d90011010e1448285102e022c5c6831d0086070c03740f989a2089a07bc809007611f207ac34314d103ce275852081d313ac7b1400989fe0022073c5010011038e210800881b3109c00440cf83060022045c181001100e6009803880230454008402f800e00ba010c021011501261a18048817701141a940b18aca0492055c97b042a2602054c9b505fe04ec64e891281332534323408f8a120262045c0270271020e140800881030e241e7407f8b2e01fa03bc2f7001101c627c800880df13ec004405d9496004c4d0404f9ca20e946c9404b808a074c1a48980804b07bc41f82d9063e031c47a4019808a291a008c26102dd00260088013000e012c0048045009e26bc3c483890692331c0dd899d13960c3c00c85c304260e3c0128077021e020a008c01100ba294452f8f7104990176008804b14ba01744a180a880bb0044151404b80ba02ec02e801100950176008806f00e20114196830f071e01bc0098025060601741c4853700120b2c045405d80de1704008800900ba005404089c90b321e4c51740818b8201bc02e8009002a004c022807792be26343c989b280bb3e5403b805d0b2234aa02ec01300de020402e895e810337b4055872680ef00440378071939201dc52f406f8102004c008806f145e0db4073406f8022020400983890b9601bc51e808f051a069c0488591082237b43d5872705e21a1c16180710875023e0408013002201bc51e85990a6216545ca406f86360c7400480110102004c2b580cf0b3201bc0484081808a15ac058808f133a0f241878081131902c6004810107120cb4008856b01620d8c39386d7185a093413a8a508163040412c810902160fe409781b711d9023e00880a880bb01746f6408186da07fa024c04506920972008c343000e0044544804906ea2a742e2848e8023001c024801100123d2c4a38a93077a2a743358aa0809300440048bf90686001c54f8a8900220dd42e2869b0dee2a7410a8a931286086c4bf401186420454024400980220024040808f000e011408a80b1068624ac539897f11860994549894301c502c60408115008a001c0088009011e247c5178a2312de05bc13280e8802302041268343000e2a72004c0810012099c008800906860362008c0090102023c0088389016205bc13a80e994a2250c52e80e794be036e2e086c480230d0c004c0db000e2a74022897f00122a8c04780811446171434d8727022a230c00880e3953e18ac5504011928619545494009811e0204511804512fe171408a88c301c62a7c00485731286276c2a28a930022085453f83d51511038e2e287170c72038c1378aa081c707dc19281fd1b5e276c038822081b7001c040891f068624aa06cc081015102c608a80818026020405884d9008a26b2058c0e301b50206071801301b2023c13e8081002602c2071c109000e004c022897f069206ea06dc01301b301144ce4081800e004c047804512fe0d240408109133a170c36289b08177004c027c045009d02c602289ae811f0114047801306f22422047c379011d02a6022896e811f0dd448f408b87be09ec728408388ea395a03fc595163501e623a8b5c80ef1594123406981b20e2a033c8f111ed0196022825280c705041cd839d1b0d01861c9882e80bb1cac2f8857e80b30174009805914ad017602289aa80b3001c1a18a9880a72704069891a8003000462a401186ee1bac38480110b2218fc0fb87d080330c0c40a8dfd107e006417e8be88033042410987a1061e272c12d8018808b0d1c02c8571000e0d2c022805309ce04243dc8a290b2e0bec2d886f5093a3b9c60689c31435014e1a8806500b201141a58237000e03a44648cc703b221c47b881cd033e227c02e84750f960912022c34b000e0114032806106a2232408e8f710a0614240cf861300a5018612a8066808b01642b88237000e018c02284cd00c2170c26c84d10fd22a9c54a8597095205c44ee82130f422fa41878ce305ca11d41c78ca30329018602284cd0ae2001c1068a8f09a60bec2cb8a870b621bd47738d891a8e140c28481231c810116031834b0ae2001c022847500c2))) (q (q (ReplayFast.packedGroup 6 0x1c4bd403d809600f40a48013128601362b98010809700f41a18349000201744b58a45128605ba01ec00106f2001c08a87c1007a22fc1478dd309523b9c37b856305ae2a3a01ec343051e02c452640398b8e172402c402b846a00aa01bc0e901be132a01ac2d50a3900c62b58d0480570454039806b0ff1006e0e88474801b11840f44009822a00060038013008a0004001830f0012074c2548563001a083410485c306da189c4db401987461f72006c00d038a000400980450012074c2728003007a05ac01c810509b2025a006c0450026000400481d30952158c0018019001a13642d089a2801b011400980010012074c272830f071e00646cd85411d310026187838f0002000c0228019002604cc004804b09b6003465081d91b3600f45cb814300ae051470f833f01aa01ba006c0130266012c00080030012136c187838f003200f400d80e501fe00ac02b81c5001a035403785030a520acc36485bb16e100ae0998128803700f4099830f071e00640568313025100261a480a48003016c0008313026100060228013006a074c004802b005e00040ae8cf5065500060098045006a074c004803d061e006c00c8163172e04140488ce5014e0b247ad82df05da08046ce8d851b4206c469980b508be116c0008d9500620b3c6c9402b8026011401a81d3001207c4187801b00321334048809b1eb60b7c01581db1b3a36146728169095a0484160806c8057041410889ca8037071400980450212006401e816301ca041404c89a7041a0a7c07c40098026011401a81d3021200640048b2900360714015803d02c6039403c85cb011900ae00d81c50026011401a809f03a5006e0098045006a074c08480190056006c03e8092803700ac0098019006a01140e98109001233dc026830f19260c4c1888ce5066a00dc4cd898b06da014404782b30a06143c286801a80a3004c2668c6b02cd00de00c8037005501360158009003233940098045006a074c082815d11a600e42918d130212004c28584d9133500ae004801919ca004c022803503a604244d38981041a00ac0ae84d1007100ae00989a703a6042410684810b9600645948cf7061e324c104831106260db4015850300a219c44228559136d00ae104801303a6042410689a71a26013428b8515003701bc038816d030a06844f6801b1846342c16d847909222e0c0b08d10801300240098045006a074c0848019064207140158333066e2cf4046809f899a00f40b4408d838a004c022803503a6042400c830f007a058c07281050132269c104820d053e120424a86a51dce3efc2f68c0506ba02342bc826c8133004c04b8399179d025e0e68904805701144be8981017625ec337835f0731002600980450032025c01580970012004c022803503a6042400c8301066602e40b08bb702ba234c187832b0a460c4c3fc8185009a039c10583f11bf60ffc3c540978012004c022803503a6042400c807d0172004c022803503a6042403e88d30a461fe4256899b09b2269a03ec97d1302133c4bd40098026011401a81d3020a00242668be48013004c0228019001200ae0498980801300640098045006a074c082807d01a206341908301066602e40b08bb7005606840048127009a380a015c02b0d46316a049c4f512f901f6084807d197d00d600980a1003204cc01a80ad00ae076408584e88123004c119406b8a2201aa044c0590a162a9a02dc30f071d013600985110a12269a004c0091c8a01ba01ec0131dfa0fe40099023007a2d2402d403d8026016c08480132046001c060808909ca0134049803d012218bc2624093861e013406180c10026408c04e809b012e001c281905d01e61c54263862f107e036478782c306720244049813b0f5e136432e4093800e0c3c1c780130cc2011448189050b862962048c007061e0e3c0098ca30cc201144854089999e022406081090026001c048803d041a01140c98038807b001c187838f002600f2048c0c10112025c0038165182204c2044c0c10136333c044815f000e004c128810920460c3c1c7804d0466006433080910ff21e2c0228907120a242c25884b48123001c009804512050066187800700260062044c09d07ed01f61998079808a001c00983210462260405b897a80eb2bf406d8a9480d71424472406180c60fec4d24021871e008201ec019045900de2e484d3026900ce07181e700ed00a626c8cc280070ecc01484e1000e000c1f68a0b1fe213840038003196613842c580070006191c1f640218032027a001c033053203f45fc806100521384003806b0042138c6b2869d029e05440c483a903be080c0fa807d058a0b040f98c850c522ba43e6845318a6080400480750c22335c0018b93007a04046a28d4b1ac635bc0da80b305a609c2001c079007a0404059800309da3b4c74d8e4b0af600da001c0030b2a3b2203cc079000616545f6407989da2e8c1ce8bda80eb13840038cb10b3a01d404c8da9073a3a2203ace9904ee243a035c029075211d4019829901fa2fe409980610052138400382370382282c4f68ff114260244263814f02a201e40fb813d00d60da41b280af00ea3234640840316dd01d6044809300ea02662018b9f073a2f5a03ac07517a60e745cd407580ea06446d4409397de01d40c88db4811335ac07d8d6080f3001c0148bf909c2) (ReplayFast.packedGroup 6 0x8e401784d900a1001601085d50ac6000c0098001004e00a400580050036001c02280f70e462b24044814c800b002c0098001005a0034231847d017e00146bc400d805a002c23a80130002001c022806501ee0534523803310ce14d472d8043051a41840064033800600040818068805b002c23a8003002600040698103000e011411c80f7007a13644d24029802600a2013c013004e00a677e800a804f004c00180010baa015c0108563005a1c8c00c800b088e0b1c5648ac7000e056a010c013003f2c3c005401b9e06006a009c0070025005608a80208027007c0058015122e00040098003004e00fc78190430faa131c09484c31e1a119408d80f320ba026c062823502d609ac0c7808b018d009e009800b0036009c23284c2804f002c00a804108fa26940308063018a013c201823c8037118c38a801a8027002c01480c51e1a002c00a8cb9004e018c4d2840100c2245c0098033095e12ac5988cec806700040124013922e00042b08013004900a600a8d5b002a009c4d280291836101a014c015134a002c65c80630806018448b8119005212bc5988b7e8053016408f88e6804f009c13485d4804f005400080271ab60042013c0150002158c6ad8c3d023205bc12780490042142c460402180923a4c4644015800e008405380150446002a00ac027077a0084469803b0066245c005846108c611d472d803500da0054014805b07f63a3a01ac4610b0d00a6036801500b63a8a013c035004200cc0e289170002002c321846708c2009c29686c90ce601c428480290b0e05d476b4035804200cc48b800102ae17542b181c5004e002c26c864308c2023c0388067072e0222019c021093e1ba408388d2804f09341ba8343154a2e3c553402580b21834011ca9706862952010cdc30015007e07b800a803311d4005401389a2134c1064005800a009c00f82d8800b17540038035003215cc00280031ab601e400c8573013a00da002c09d004e3c9c01187d50c12001404e80271e4e182405f809b072a053400980350046061408987870f5d0066000809d006a00640128523004100962ba809d004e3c9c00c86090002008c01a8003098e3a5c094806901a601ec18180cc803315d4000809d0136007c0118233004e0e542b18f27006a032c05f847500a6017400184c702520a6c03481ab01d200cc04a80250986011c0168503170a1c8c4b080191e9d01760008023006a04c40b48064808f291c651813b09b2092a01ac0c90015001601a8005006f11f405f80410536085c0f9805c806b15cc1038034800b11d4232846108c6009c00f88290faa001472d80150026055c5c487170d5a029c0eb8047026204a4038803700be06a40aa814d0276328c02d808480bf03940a8814d0276328c02d88ea808f029c3ea8e5b000a00540eb809d060e004c264804701520714030804e808f13240ab87d51cb6001400a8b8901521c5c02386cf00b201d42968aef044a27fc26c85670c8207f44f9405d88fa0104332405b82760f2448940578a863dd201ec03d1209002e02b800b00b60e2411d808e80af016c1a1800100060e2402b805904ea093202bc05b06860004126805b071200041a18079000e139c02b8e9900763dac2cb8ece80af000c269805680b7002c02d808f000e002c000805b143e0dd4043858e80b7023404885730ac6001c03c80030072139c000805d1e92127465283bd1d62016c2e2809700e201cc02f84330b0d025e2818fb901130e6c244405d811a02442b9807909ce001c02e8003000201cc019812700be2d647658eb907f628dc02d84d306ea0262039c08d012215cc2b18079000e000c000859f012e01cc04485970b420ec45ae80ec80e701e42cf84e7000e01740018ecb1d723b4c51b84d300e5025e001803909ce140c7a4849d194a0ef402d85c51f321654039881b155102466f98078811b000411c800100160144001801d00f22fe427384d3079e0e6c1ce8e6f0e1e36d200ec045000e02f2005c08d000200741c485cb00f20244272823909b237dc2ef8503001601c2048c08d008a00041a1801d071225b426883cf0471007600e808d068600041c48153049a136404885a114d1007603c808d0686001c24580010712250c2b9824d13fe0f3c02c85970ad2091c76a8e9d003a271a048c3c90ad60f8c2de408d8002001c03c808d008a25940488943144e0f2402d4091811a00041268007008a08c426882b514510236048808d06ea122c02280070155024e13e8aa4811b024400384d106ea170c000808d0ae6025c25283e50b2e15a44a4408d89a2001c049808d056a2a9204bcc6f154d02461ba80790122025c2e180998b1e016204bc37500f2000425489430ac6170c00380930c4e0232049c3c9023e173455340918b860114003800112fa12a411c84d90ac61f7a028c045000e0142047c045000e012a046c00701ea2aaa03fc001047101e6000800902de001c03c812b06862324046800300fe2302046c0070ca622fa03fc3e500fe017460d8eb71a3e12b4775407f8ba601f6000801080f30004026806480e7165454d406d80fe0f240ba405d80060fd424e405b944e047c5144057944201641c4823a807b00f4003820d00ae142c26985ef0002287a02bc20d039a0de42e2884c80a303744bd404b951e0d0c0e3403d808a012c139804b007a)) (q (ReplayFast.packedGroup 4 0x9e40068573001e005a004c00901c204c2008c013001200140ac807c801f083c2b9813e8013002413c800a80130034008800900aa001400c8f1104c6003c252800b01ee41bc4fb80710a221862004c00b001a002400c820f0ae609e400b4019801200342b98546802f005c077400f800a003c02c84e500230004006804d0011003e00680090ae60014000800f09ca0042007c00f001a00242b985970ad2002c13c822316ca163a007c00900020dd41bc8d67123a034c00c4009800a0024272800f00360004011805900020f242b380248037003c0028001099a007412683750035007600284cd056a0014266801d01022aaa00ec005099a0f24152400f801e0834002800909ca00040068237099a1f0415a804a80130004004816f000a133400780158686231c45f837504f9003e00284e7001200040b7824f000613340188019001641bc00e800f003e00540378071019e00fc08684a0802b01ac00a401f800a139c00484cd000205bc12780310032002c001906f003a003c07b82790636020c2e9802a803b000c01c85a10816177c03b88fc80370d0c04940138ba60012006c005099a00040328239001a139415a801c800b001c002400d808a078a002c013003e00140098001003a01fc28584d3001603dc8378be6800b004c00280030002) (ReplayFast.packedGroup 0 0x70002001400484e5022a05bc0058003099a0052005c0110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29015 : (runProg 6 (evenMask 217) (s29015,get4 s29015 0) p29015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h40 h46 h54 h56 h63 h64 h66 h79 h89 h94 h100 h115 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4407,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z888,(R Z5278 u112 112),Z888,Z888⟩,⟨(R u36 Z1826 36),Z6886,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R Z294 u66 66),Z4751,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1048,(R Z5457 u112 112),Z1048,Z1048⟩,⟨(R u57 Z2086 57),(R Z7017 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3614,Z7772,Z3614,Z3614⟩⟩,⟨⟨Z473,Z4905,Z473,Z473⟩,⟨(R Z1229 u96 96),(R Z5798 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7226,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3832⟩,⟨⟨Z635,(R Z5095 u112 112),Z635,Z635⟩,⟨Z1553,Z6751,Z1553,Z1553⟩,⟨(R (R Z2743 u54 54) u61 61),Z7428,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4559,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5318,Z940,Z940⟩,⟨Z1905,Z6906,Z1905,Z1905⟩,⟨Z3425,Z7631,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),Z4775,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1081,(R Z5483 u115 115),Z1081,Z1081⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7061,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3677,Z7791,Z3677,Z3677⟩⟩,⟨⟨Z517,(R Z4945 u112 112),Z517,Z517⟩,⟨Z1288,Z6037,Z1288,Z1288⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z7278 u40 40),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3879⟩,⟨⟨Z680,Z5151,Z680,Z680⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6789,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z7460,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z5367,Z976,Z976⟩,⟨Z1951,Z6930,Z1951,Z1951⟩,⟨Z3471,Z7674,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z365 71),Z4804,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5710 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2233,Z7101,Z2233,Z2233⟩,⟨Z3741,Z7831,Z3741,Z3741⟩⟩,⟨⟨(R u28 Z556 28),Z5021,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6457,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2586 u54 54),Z7323,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z4008⟩,⟨⟨(R u7 Z723 7),Z5194,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1715 36),Z6816,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7490,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4674 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1006,Z5393,Z1006,Z1006⟩,⟨(R u71 Z2007 71),Z6975,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3528,(R Z7707 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4864,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u71 Z1163 71),Z5757,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u124 Z2271 124),Z7179,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3784⟩,⟨⟨Z590,(R Z5066 u112 112),Z590,Z590⟩,⟨(R Z1471 u61 61),Z6701,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2638,(R Z7378 u40 40),Z2638,Z2638⟩,Z4068⟩,⟨⟨(R u1 Z814 1),Z5218,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1768 36),Z6863,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7534 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨(R u36 Z1833 36),Z6890,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z3382,Z7606,Z3382,Z3382⟩⟩,⟨⟨(R Z298 u66 66),Z4757,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1054,Z5465,Z1054,Z1054⟩,⟨(R u57 Z2100 57),Z7025,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3627,(R Z7777 u40 40),Z3627,Z3627⟩⟩,⟨⟨Z482,Z4913,Z482,Z482⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5817 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u63 Z2404 63),Z7242,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3839⟩,⟨⟨Z650,Z5105,Z650,Z650⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6760,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7438,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,Z4160⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4570 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z948,(R Z5322 u115 115),Z948,Z948⟩,⟨Z1919,Z6917,Z1919,Z1919⟩,⟨Z3441,Z7652,Z3441,Z3441⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4784,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1088,(R Z5490 u112 112),Z1088,Z1088⟩,⟨Z2193,Z7068,Z2193,Z2193⟩,⟨Z3710,(R Z7798 u40 40),Z3710,Z3710⟩⟩,⟨⟨(R Z540 u79 79),Z4956,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u89 Z1322 89),Z6197,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7285 u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3883⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5159,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1659,Z6795,Z1659,Z1659⟩,⟨(R u56 Z2885 56),(R Z7469 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4634,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),(R Z5375 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6935,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3495,(R Z7678 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z369 71),(R Z4808 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z5718 u112 112),Z1129,Z1129⟩,⟨(R Z2240 u123 123),Z7137,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3759,(R Z7836 u40 40),Z3759,Z3759⟩⟩,⟨⟨(R u28 Z563 28),(R Z5029 u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6521,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7337,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,(R Z4023 u112 112)⟩,⟨⟨Z771,Z5200,Z771,Z771⟩,⟨(R u36 Z1726 36),(R Z6834 u40 40),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7498,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4284⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4696 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1015,(R Z5403 u115 115),Z1015,Z1015⟩,⟨(R u71 Z2016 71),Z6981,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3534,Z7720,Z3534,Z3534⟩⟩,⟨⟨Z450,(R Z4871 u115 115),Z450,Z450⟩,⟨(R u71 Z1171 71),Z5764,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z7197 u40 40),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3803⟩,⟨⟨(R Z597 u92 92),Z5077,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u89 Z1490 89),Z6715,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u56 (R u36 Z2672 36) 56),Z7387,(R u56 (R u36 Z2672 36) 56),(R u56 (R u36 Z2672 36) 56)⟩,Z4092⟩,⟨⟨(R u1 Z830 1),Z5231,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1777,Z6870,Z1777,Z1777⟩,⟨Z3319,Z7546,Z3319,Z3319⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4531,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,(R (R Z5293 u112 112) u115 115),Z905,Z905⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,⟨Z3388,(R Z7618 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z315 7),(R Z4761 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,Z5469,Z1072,Z1072⟩,⟨Z2151,Z7038,Z2151,Z2151⟩,⟨Z3651,(R Z7782 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R Z490 u66 66),Z4923,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5824,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u63 Z2413 63),Z7261,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3866⟩,⟨⟨Z654,Z5111,Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6773,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2825,Z7443,Z2825,Z2825⟩,(R Z4170 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4595 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u115 115),(R Z5333 u112 112),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1923,Z6921,Z1923,Z1923⟩,⟨Z3447,Z7657,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z337 7),Z4790,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1100 u54 54),Z5532,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2207,Z7074,Z2207,Z2207⟩,⟨Z3716,(R Z7809 u40 40),Z3716,Z3716⟩⟩,⟨⟨(R Z545 u79 79),Z4969,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1347 28),Z6289,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u57 Z2512 57),Z7296,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3955 u115 115)⟩,⟨⟨(R u7 Z707 7),(R Z5167 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1675 1),Z6803,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7476,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4651 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u28 Z987 28),Z5382,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6940,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3503,Z7697,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),Z4850,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5733 u112 112) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2244 36),(R Z7147 u40 40),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3763,(R Z7846 u40 40),Z3763,Z3763⟩⟩,⟨⟨Z574,(R Z5042 u115 115),Z574,Z574⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6589,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2619,Z7362,Z2619,Z2619⟩,(R Z4031 u115 115)⟩,⟨⟨Z780,Z5204,Z780,Z780⟩,⟨Z1744,Z6848,Z1744,Z1744⟩,⟨(R u57 Z3034 57),Z7508,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R Z1021 u92 92),Z5422,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2022 71),Z7001,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3585,(R Z7724 u40 40),Z3585,Z3585⟩⟩,⟨⟨Z459,Z4879,Z459,Z459⟩,⟨Z1182,(R Z5774 u115 115),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z7203,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3809⟩,⟨⟨Z609,(R Z5081 u112 112),Z609,Z609⟩,⟨(R u62 Z1509 62),Z6731,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u56 (R u36 Z2685 36) 56),Z7396,(R u56 (R u36 Z2685 36) 56),(R u56 (R u36 Z2685 36) 56)⟩,(R Z4102 u115 115)⟩,⟨⟨(R u65 Z849 65),Z5262,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u100 100),(R Z6875 u40 40),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3335,Z7579,Z3335,Z3335⟩,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z914 u66 66),(R Z5303 u115 115),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1899,Z6899,Z1899,Z1899⟩,⟨Z3417,Z7622,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z319 71),Z4768,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5476 u115 115),Z1076,Z1076⟩,⟨(R Z2162 u46 46),Z7054,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3671,(R Z7787 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z499,Z4937,Z499,Z499⟩,⟨(R u121 (R u89 Z1277 89) 121),(R (R Z5843 u112 112) u115 115),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2423,Z7266,Z2423,Z2423⟩,Z3875⟩,⟨⟨(R Z676 u46 46),Z5142,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 Z1609 32),Z6785,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u56 Z2831 56),(R Z7456 u40 40),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4603 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z5363,Z971,Z971⟩,⟨(R (R Z1946 u40 40) u46 46),Z6926,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3456,Z7663,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z361 71),(R Z4794 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R Z5546 u115 115),Z1105,Z1105⟩,⟨Z2214,Z7078,Z2214,Z2214⟩,⟨Z3735,(R Z7824 u40 40),Z3735,Z3735⟩⟩,⟨⟨(R u28 Z549 28),Z5013,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,Z6341,Z1358,Z1358⟩,⟨Z2576,Z7301,Z2576,Z2576⟩,Z3990⟩,⟨⟨(R u7 Z716 7),(R Z5174 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6812,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2939 57),(R Z7481 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4256⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4655 u112 112) u115 115),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z999,Z5386,Z999,Z999⟩,⟨(R u7 Z1993 7),Z6955,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3519,Z7701,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z415 65),Z4860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5753,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2253 36),(R Z7163 u40 40),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3778,Z7852,Z3778,Z3778⟩⟩,⟨⟨Z581,Z5058,Z581,Z581⟩,⟨Z1455,(R Z6677 u40 40),Z1455,Z1455⟩,⟨Z2626,Z7367,Z2626,Z2626⟩,Z4059⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),Z5213,(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6852,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u63 Z3228 63),Z7516,(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4316⟩⟩,⟨⟨⟨Z287,Z4743,Z287,Z287⟩,⟨Z1032,(R Z5426 u115 115),Z1032,Z1032⟩,⟨(R (R Z2079 u100 100) u120 120),Z7006,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3594,Z7731,Z3594,Z3594⟩⟩,⟨⟨Z467,(R Z4889 u115 115),Z467,Z467⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z5791 u115 115),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7220,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3828⟩,⟨⟨Z623,Z5091,Z623,Z623⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6742,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2732,Z7417,Z2732,Z2732⟩,Z4123⟩,⟨⟨Z875,Z5271,Z875,Z875⟩,⟨(R Z1817 u115 115),Z6882,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3353,Z7587,Z3353,Z3353⟩,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z891,Z5279,Z891,Z891⟩,⟨(R u36 Z1827 36),Z6887,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R Z295 u66 66),Z4752,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1049,Z5458,Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z7022 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3615,Z7774,Z3615,Z3615⟩⟩,⟨⟨Z476,Z4906,Z476,Z476⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5802 u115 115),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2401,Z7227,Z2401,Z2401⟩,Z3833⟩,⟨⟨Z644,Z5096,Z644,Z644⟩,⟨(R u32 Z1554 32),Z6755,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7433,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4564 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5319,Z941,Z941⟩,⟨Z1908,Z6908,Z1908,Z1908⟩,⟨Z3427,Z7634,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z328 71),Z4776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z5484,Z1082,Z1082⟩,⟨(R (R Z2188 u110 110) u122 122),Z7062,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3679,Z7793,Z3679,Z3679⟩⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨(R u28 Z1299 28),Z6041,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7279,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3880⟩,⟨⟨Z683,(R Z5152 u115 115),Z683,Z683⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6790,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R Z2874 u115 115) u120 120),Z7462,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4628,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z5368 u115 115),Z977,Z977⟩,⟨Z1954,Z6931,Z1954,Z1954⟩,⟨Z3472,Z7675,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z366 71),Z4805,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5712 u115 115),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7112,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3756,Z7832,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z558 28),(R Z5022 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6469,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2602,Z7326,Z2602,Z2602⟩,Z4012⟩,⟨⟨(R u7 Z725 7),Z5197,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z6823,Z1717,Z1717⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7495,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4276⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4675 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1008,(R Z5397 u112 112),Z1008,Z1008⟩,⟨(R u71 Z2010 71),Z6976,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3530,Z7712,Z3530,Z3530⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4868,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u71 Z1165 71),(R Z5761 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2272,Z7182,Z2272,Z2272⟩,Z3787⟩,⟨⟨(R Z593 u92 92),(R Z5068 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6705,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2666,(R Z7383 u40 40),Z2666,Z2666⟩,Z4079⟩,⟨⟨(R u1 Z817 1),Z5225,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1771 36),(R Z6864 u40 40),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7535,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4526 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5287 u115 115),Z899,Z899⟩,⟨(R u36 Z1834 36),Z6892,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3384,(R Z7607 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z302 7),Z4758,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z5466 u112 112),Z1056,Z1056⟩,⟨Z2136,Z7026,Z2136,Z2136⟩,⟨Z3645,Z7778,Z3645,Z3645⟩⟩,⟨⟨Z485,(R Z4914 u112 112),Z485,Z485⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5818 u112 112) u115 115),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u63 Z2407 63),Z7257,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3841⟩,⟨⟨(R Z651 u79 79),Z5106,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u63 Z1566 63),Z6761,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7439 u40 40),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4571 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z5323,Z954,Z954⟩,⟨Z1920,Z6918,Z1920,Z1920⟩,⟨Z3443,Z7654,Z3443,Z3443⟩⟩,⟨⟨Z334,Z4785,Z334,Z334⟩,⟨Z1090,(R Z5494 u115 115),Z1090,Z1090⟩,⟨Z2194,Z7069,Z2194,Z2194⟩,⟨Z3712,Z7799,Z3712,Z3712⟩⟩,⟨⟨(R Z541 u79 79),Z4958,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6209,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7291,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3884⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5160 u115 115),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7472,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z5376,Z982,Z982⟩,⟨(R Z1973 u118 118),Z6937,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3498,(R Z7679 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z370 71),Z4809,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5719,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7139,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3760,(R Z7843 u40 40),Z3760,Z3760⟩⟩,⟨⟨(R u28 Z565 28),(R Z5036 u112 112),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6529,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7338 u40 40),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,(R Z4024 u112 112)⟩,⟨⟨(R u32 Z772 32),(R Z5201 u112 112),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u36 Z1727 36),Z6835,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7499,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4733,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1017 u92 92),Z5404,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2018 71),Z6983,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩,⟨⟨Z452,Z4872,Z452,Z452⟩,⟨(R u71 Z1172 71),(R Z5768 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z7198,Z2295,Z2295⟩,Z3805⟩,⟨⟨(R Z598 u92 92),Z5078,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6716,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u56 (R u36 Z2678 36) 56),(R Z7388 u40 40),(R u56 (R u36 Z2678 36) 56),(R u56 (R u36 Z2678 36) 56)⟩,(R Z4095 u112 112)⟩,⟨⟨(R u65 Z840 65),Z5258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z6871,Z1782,Z1782⟩,⟨Z3321,Z7563,Z3321,Z3321⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4535 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5294 u112 112),Z908,Z908⟩,⟨Z1879,(R Z6896 u40 40),Z1879,Z1879⟩,⟨Z3412,Z7619,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z316 7),Z4762,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,Z5473,Z1073,Z1073⟩,⟨(R Z2157 u46 46),Z7044,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3653,Z7784,Z3653,Z3653⟩⟩,⟨⟨(R Z491 u66 66),Z4927,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 (R u89 Z1271 89) 121),(R Z5828 u115 115),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u63 Z2415 63),Z7262,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3868⟩,⟨⟨Z657,Z5138,Z657,Z657⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6774 u40 40),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u56 Z2826 56),Z7453,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4171 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4596 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u115 115),Z5334,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,⟨Z3451,Z7658,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z339 7),Z4791,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u54 54),Z5536,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2210,Z7075,Z2210,Z2210⟩,⟨Z3719,(R Z7810 u40 40),Z3719,Z3719⟩⟩,⟨⟨Z546,Z4970,Z546,Z546⟩,⟨(R u28 Z1349 28),Z6325,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u57 Z2518 57),Z7298,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3976⟩,⟨⟨(R u7 Z710 7),Z5168,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1680,Z6804,Z1680,Z1680⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z7478,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,(R Z4235 u115 115)⟩⟩,⟨⟨⟨Z162,(R Z4652 u112 112),Z162,Z162⟩,⟨(R u28 Z988 28),(R Z5383 u112 112),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1977,Z6942,Z1977,Z1977⟩,⟨Z3505,Z7698,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z392 1),Z4853,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5738 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2247 36),Z7152,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3764,(R Z7847 u40 40),Z3764,Z3764⟩⟩,⟨⟨Z576,Z5043,Z576,Z576⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z6633 u40 40),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2620,Z7364,Z2620,Z2620⟩,Z4036⟩,⟨⟨Z795,Z5208,Z795,Z795⟩,⟨Z1746,Z6849,Z1746,Z1746⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7509,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨Z267,Z4737,Z267,Z267⟩,⟨(R Z1022 u92 92),Z5423,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2023 71),Z7003,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3589,(R Z7726 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z461,(R Z4883 u112 112),Z461,Z461⟩,⟨(R u32 Z1193 32),Z5775,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7204,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3823⟩,⟨⟨Z611,Z5082,Z611,Z611⟩,⟨(R u62 Z1510 62),Z6732,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u124 Z2707 124),Z7405,(R u124 Z2707 124),(R u124 Z2707 124)⟩,(R Z4103 u115 115)⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5268,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6876 u40 40),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z3341,Z7582,Z3341,Z3341⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u66 66),Z5313,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1900,Z6900,Z1900,Z1900⟩,⟨Z3418,(R Z7623 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z321 71),Z4769,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5477,Z1077,Z1077⟩,⟨Z2177,Z7055,Z2177,Z2177⟩,⟨Z3672,(R Z7788 u40 40),Z3672,Z3672⟩⟩,⟨⟨Z500,Z4938,Z500,Z500⟩,⟨(R u121 (R u89 Z1279 89) 121),(R Z5853 u115 115),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2438,(R Z7267 u40 40),Z2438,Z2438⟩,Z3876⟩,⟨⟨(R Z677 u46 46),Z5148,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6786,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2836 63),Z7457,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4607,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z972 28),Z5364,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6927 u40 40),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3458,Z7667,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z362 71),Z4795,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z5547,Z1108,Z1108⟩,⟨Z2220,Z7080,Z2220,Z2220⟩,⟨Z3737,(R Z7825 u40 40),Z3737,Z3737⟩⟩,⟨⟨Z551,(R Z5014 u112 112),Z551,Z551⟩,⟨(R u89 Z1379 89),Z6345,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨(R Z2581 u54 54),(R Z7302 u40 40),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3991⟩,⟨⟨(R u7 Z719 7),(R Z5178 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z6813 u40 40),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u57 Z2940 57),(R Z7482 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4259⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4656 u112 112) u115 115),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1000,(R Z5390 u112 112),Z1000,Z1000⟩,⟨(R u7 Z1995 7),Z6962,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3521,Z7702,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z418 65),(R Z4861 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5754 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,(R Z7164 u40 40),Z2255,Z2255⟩,Z3780⟩,⟨⟨Z583,Z5063,Z583,Z583⟩,⟨Z1461,(R Z6681 u40 40),Z1461,Z1461⟩,⟨Z2632,Z7369,Z2632,Z2632⟩,Z4060⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5214,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6853,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u63 Z3229 63),Z7518,(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z4327⟩⟩,⟨⟨⟨Z288,Z4745,Z288,Z288⟩,⟨Z1044,Z5454,Z1044,Z1044⟩,⟨(R (R Z2080 u112 112) u120 120),Z7010,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3595,Z7769,Z3595,Z3595⟩⟩,⟨⟨Z469,Z4890,Z469,Z469⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5792,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7221,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3829⟩,⟨⟨Z625,Z5092,Z625,Z625⟩,⟨(R u62 Z1518 62),(R Z6743 u40 40),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2735,(R Z7418 u40 40),Z2735,Z2735⟩,Z4124⟩,⟨⟨Z879,(R Z5272 u115 115),Z879,Z879⟩,⟨(R u36 Z1820 36),Z6883,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z3355,Z7597,Z3355,Z3355⟩,(R Z4396 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4522,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,(R Z5280 u115 115),Z892,Z892⟩,⟨(R u36 Z1828 36),Z6888,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3376,Z7603,Z3376,Z3376⟩⟩,⟨⟨(R Z296 u66 66),Z4753,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1051,(R Z5459 u115 115),Z1051,Z1051⟩,⟨(R u57 Z2091 57),Z7023,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3619,Z7775,Z3619,Z3619⟩⟩,⟨⟨Z478,Z4911,Z478,Z478⟩,⟨(R Z1231 u120 120),Z5803,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2402,Z7232,Z2402,Z2402⟩,Z3835⟩,⟨⟨(R Z646 u79 79),(R Z5097 u115 115),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6758,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2761,Z7435,Z2761,Z2761⟩,Z4135⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5320 u112 112),Z942,Z942⟩,⟨Z1911,Z6911,Z1911,Z1911⟩,⟨Z3428,Z7637,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),(R Z4777 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1084,(R Z5488 u112 112),Z1084,Z1084⟩,⟨Z2189,Z7064,Z2189,Z2189⟩,⟨Z3707,Z7795,Z3707,Z3707⟩⟩,⟨⟨Z529,(R Z4947 u115 115),Z529,Z529⟩,⟨(R u28 Z1302 28),Z6077,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2461,Z7281,Z2461,Z2461⟩,Z3881⟩,⟨⟨Z689,Z5157,Z689,Z689⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6791,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7463 u40 40),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4631 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z978 28),Z5373,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1957,Z6932,Z1957,Z1957⟩,⟨Z3489,Z7676,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z367 71),(R Z4806 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5713,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2238 u105 105) u123 123),Z7116,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3757,(R Z7833 u40 40),Z3757,Z3757⟩⟩,⟨⟨(R u28 Z560 28),(R Z5024 u115 115),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1396 28),Z6509,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z7327 u40 40),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z4020⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨(R u36 Z1723 36),Z6825,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7496 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4676 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1009,(R (R Z5398 u112 112) u115 115),Z1009,Z1009⟩,⟨(R u71 Z2012 71),Z6978,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3531,(R Z7718 u40 40),Z3531,Z3531⟩⟩,⟨⟨Z440,(R Z4869 u112 112),Z440,Z440⟩,⟨(R u71 Z1167 71),Z5762,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u124 Z2278 124),Z7193,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3789⟩,⟨⟨(R Z595 u92 92),Z5073,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u89 Z1484 89),Z6709,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R u56 Z2667 56),Z7385,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4084⟩,⟨⟨(R u1 Z823 1),Z5229,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1773 36),Z6866,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7536,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4527 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,Z5288,Z901,Z901⟩,⟨(R u36 Z1838 36),Z6893,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z3385,(R Z7613 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z304 7),Z4759,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5467,Z1058,Z1058⟩,⟨Z2140,(R Z7027 u40 40),Z2140,Z2140⟩,⟨Z3647,Z7779,Z3647,Z3647⟩⟩,⟨⟨(R Z487 u66 66),Z4917,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z5819 u112 112),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u63 Z2409 63),Z7258,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3854⟩,⟨⟨Z652,Z5107,Z652,Z652⟩,⟨(R (R Z1600 u79 79) u96 96),Z6762,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7440,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R Z4163 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4572 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,Z5330,Z964,Z964⟩,⟨Z1921,Z6919,Z1921,Z1921⟩,⟨Z3445,(R Z7655 u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),Z4788,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1098 u54 54),Z5495,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2196,Z7071,Z2196,Z2196⟩,⟨Z3713,Z7804,Z3713,Z3713⟩⟩,⟨⟨Z543,Z4960,Z543,Z543⟩,⟨Z1341,Z6269,Z1341,Z1341⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7293,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3885⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5165 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z6801 u40 40),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7474 u40 40),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨Z141,Z4636,Z141,Z141⟩,⟨(R u28 Z984 28),(R Z5377 u115 115),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6938,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3500,(R Z7680 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z386,Z4820,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5721,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z7141,Z2242,Z2242⟩,⟨Z3761,(R Z7844 u40 40),Z3761,Z3761⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z5037 u112 112) u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6577,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7347,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z4028⟩,⟨⟨(R u32 Z774 32),Z5202,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1729,Z6837,Z1729,Z1729⟩,⟨(R u57 Z3032 57),Z7503,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4734,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1018 u92 92),(R Z5408 u115 115),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2019 71),Z6986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3570,Z7722,Z3570,Z3570⟩⟩,⟨⟨Z453,(R Z4876 u112 112),Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5769 u112 112) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z7199,Z2310,Z2310⟩,Z3806⟩,⟨⟨Z599,Z5079,Z599,Z599⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6725,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u56 Z2679 56),(R Z7390 u40 40),(R u56 Z2679 56),(R u56 Z2679 56)⟩,(R Z4096 u112 112)⟩,⟨⟨(R u65 Z843 65),Z5259,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z6873,Z1791,Z1791⟩,⟨Z3325,Z7572,Z3325,Z3325⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4536 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z911 u66 66),(R Z5298 u115 115),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1894,Z6897,Z1894,Z1894⟩,⟨Z3413,Z7620,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z317 7),(R Z4763 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,(R Z5474 u112 112),Z1074,Z1074⟩,⟨(R Z2159 u46 46),Z7047,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3665,Z7785,Z3665,Z3665⟩⟩,⟨⟨(R Z492 u66 66),(R Z4932 u115 115),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u121 (R u89 Z1274 89) 121),(R (R Z5838 u112 112) u115 115),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R u63 Z2418 63),Z7263,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3873⟩,⟨⟨Z663,Z5139,Z663,Z663⟩,⟨(R (R Z1605 u79 79) u127 127),Z6780,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7454,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4172 u115 115)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4599,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),(R Z5335 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1931,Z6924,Z1931,Z1931⟩,⟨Z3452,Z7659,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z340 7),(R Z4792 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u54 54),(R Z5544 u112 112),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2212,Z7076,Z2212,Z2212⟩,⟨Z3722,Z7817,Z3722,Z3722⟩⟩,⟨⟨Z547,Z4975,Z547,Z547⟩,⟨(R u28 Z1350 28),(R Z6329 u40 40),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u57 Z2521 57),Z7299,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3980⟩,⟨⟨(R u7 Z713 7),(R Z5172 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2935 57),(R Z7479 u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4254⟩⟩,⟨⟨⟨Z184,(R (R Z4653 u112 112) u115 115),Z184,Z184⟩,⟨(R u28 Z990 28),Z5384,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1990 7),Z6950,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3506,Z7699,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z398 1),(R Z4854 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z5739,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,(R Z7158 u40 40),Z2249,Z2249⟩,⟨Z3775,(R Z7848 u40 40),Z3775,Z3775⟩⟩,⟨⟨Z577,(R Z5047 u115 115),Z577,Z577⟩,⟨Z1447,Z6641,Z1447,Z1447⟩,⟨Z2622,(R Z7365 u40 40),Z2622,Z2622⟩,Z4051⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5211,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1755,Z6850,Z1755,Z1755⟩,⟨(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124),Z7510,(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124),(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124)⟩,Z4300⟩⟩,⟨⟨⟨Z268,Z4741,Z268,Z268⟩,⟨Z1023,(R Z5424 u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7004 u40 40),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3591,Z7727,Z3591,Z3591⟩⟩,⟨⟨Z462,(R (R Z4884 u112 112) u115 115),Z462,Z462⟩,⟨(R u56 Z1195 56),(R Z5779 u115 115),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7209,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3826⟩,⟨⟨Z620,(R Z5083 u115 115),Z620,Z620⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6733,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R (R Z2715 u100 100) u115 115) u120 120),Z7410,(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R (R Z2715 u100 100) u115 115) u120 120)⟩,Z4107⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5269,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6877 u40 40),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z3351,Z7584,Z3351,Z3351⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5316,Z917,Z917⟩,⟨Z1902,Z6903,Z1902,Z1902⟩,⟨Z3422,(R Z7625 u40 40),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z322 71),Z4770,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R Z5481 u112 112),Z1078,Z1078⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7059,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3674,(R Z7789 u40 40),Z3674,Z3674⟩⟩,⟨⟨Z514,Z4943,Z514,Z514⟩,⟨(R u121 (R u89 Z1280 89) 121),Z6005,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7272,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3877⟩,⟨⟨(R Z678 u46 46),Z5149,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6787,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u63 Z2842 63),Z7458,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4623 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z5365,Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),Z6928,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3469,Z7669,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z363 71),Z4799,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z5566 u112 112),Z1114,Z1114⟩,⟨Z2222,Z7089,Z2222,Z2222⟩,⟨Z3738,(R Z7826 u40 40),Z3738,Z3738⟩⟩,⟨⟨(R u28 Z552 28),Z5015,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u89 Z1381 89),Z6413,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R Z2582 u54 54),Z7303,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3992⟩,⟨⟨(R u7 Z720 7),(R Z5183 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6814,Z1712,Z1712⟩,⟨(R u57 Z2945 57),Z7487,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4271⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4659 u112 112),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1002,Z5391,Z1002,Z1002⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3522,Z7704,Z3522,Z3522⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4862,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u71 Z1158 71),Z5755,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2257 36),Z7172,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3782⟩,⟨⟨Z585,Z5064,Z585,Z585⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z6685 u40 40),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2634,Z7371,Z2634,Z2634⟩,Z4063⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5215 u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R Z1763 u66 66),Z6857,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u63 Z3231 63),Z7531,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4330⟩⟩,⟨⟨⟨Z289,(R Z4746 u115 115),Z289,Z289⟩,⟨Z1046,Z5455,Z1046,Z1046⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7012,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3596,Z7770,Z3596,Z3596⟩⟩,⟨⟨Z470,(R Z4894 u115 115),Z470,Z470⟩,⟨Z1209,(R Z5796 u112 112),Z1209,Z1209⟩,⟨(R (R Z2345 u110 110) u125 125),Z7223,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3830⟩,⟨⟨Z631,Z5093,Z631,Z631⟩,⟨(R u62 Z1519 62),Z6744,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7419,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4127⟩,⟨⟨Z882,Z5273,Z882,Z882⟩,⟨(R u36 Z1821 36),Z6884,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3357,Z7598,Z3357,Z3357⟩,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4523,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z894,(R Z5285 u112 112),Z894,Z894⟩,⟨(R u36 Z1832 36),Z6889,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z3378,Z7604,Z3378,Z3378⟩⟩,⟨⟨Z297,Z4754,Z297,Z297⟩,⟨Z1053,Z5464,Z1053,Z1053⟩,⟨(R u57 Z2095 57),Z7024,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3620,Z7776,Z3620,Z3620⟩⟩,⟨⟨Z479,Z4912,Z479,Z479⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5807 u115 115),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2403,Z7239,Z2403,Z2403⟩,Z3837⟩,⟨⟨(R Z649 u79 79),Z5098,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u32 Z1559 32),(R Z6759 u40 40),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7437,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5321,Z943,Z943⟩,⟨Z1914,(R Z6912 u40 40),Z1914,Z1914⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z332 71),Z4778,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1087,(R (R Z5489 u112 112) u115 115),Z1087,Z1087⟩,⟨Z2190,Z7066,Z2190,Z2190⟩,⟨Z3708,Z7796,Z3708,Z3708⟩⟩,⟨⟨Z535,Z4952,Z535,Z535⟩,⟨(R Z1313 u25 25),Z6145,(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7283 u40 40),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3882⟩,⟨⟨(R Z699 u94 94),(R Z5158 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6793,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z7468,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4632 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z979 28),Z5374,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1963,Z6933,Z1963,Z1963⟩,⟨Z3491,Z7677,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z368 71),Z4807,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5717,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7122,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3758,(R Z7834 u40 40),Z3758,Z3758⟩⟩,⟨⟨(R u28 Z562 28),Z5025,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6513 u40 40),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7334,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,(R Z4022 u112 112)⟩,⟨⟨(R u32 Z770 32),Z5199,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u36 Z1724 36),Z6833,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7497,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4695 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1012,(R Z5399 u112 112),Z1012,Z1012⟩,⟨(R u71 Z2013 71),Z6979,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3533,Z7719,Z3533,Z3533⟩⟩,⟨⟨Z441,Z4870,Z441,Z441⟩,⟨(R u71 Z1169 71),(R Z5763 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u124 Z2284 124),Z7196,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3801⟩,⟨⟨(R Z596 u92 92),Z5074,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1487,Z6713,Z1487,Z1487⟩,⟨(R u36 Z2669 36),Z7386,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4091⟩,⟨⟨(R u1 Z827 1),(R Z5230 u115 115),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1776,(R Z6869 u40 40),Z1776,Z1776⟩,⟨Z3317,Z7540,Z3317,Z3317⟩,(R Z4343 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4528 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,(R Z5292 u112 112),Z903,Z903⟩,⟨(R (R u36 Z1844 36) u40 40),Z6894,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z3386,Z7615,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z305 7),Z4760,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R Z5468 u115 115),Z1070,Z1070⟩,⟨Z2145,(R Z7030 u40 40),Z2145,Z2145⟩,⟨Z3649,Z7781,Z3649,Z3649⟩⟩,⟨⟨(R Z488 u66 66),Z4921,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 (R u89 Z1268 89) 121),(R Z5823 u115 115),(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R u63 Z2411 63),Z7259,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3861⟩,⟨⟨Z653,(R Z5108 u112 112),Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6764,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7441,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4594 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u115 115),Z5332,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1922,Z6920,Z1922,Z1922⟩,⟨Z3446,Z7656,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),Z4789,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1099 u54 54),(R Z5499 u115 115),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2198,Z7073,Z2198,Z2198⟩,⟨Z3715,(R Z7808 u40 40),Z3715,Z3715⟩⟩,⟨⟨(R Z544 u79 79),Z4962,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u28 Z1346 28),(R Z6273 u40 40),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u57 Z2509 57),Z7294,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3886⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5166,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),Z6802,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7475,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4649 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u28 Z985 28),Z5378,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6939,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3501,(R Z7681 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z387,Z4849,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5732 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,Z7146,Z2243,Z2243⟩,⟨Z3762,(R Z7845 u40 40),Z3762,Z3762⟩⟩,⟨⟨Z573,(R Z5038 u112 112),Z573,Z573⟩,⟨(R u28 Z1408 28),(R Z6581 u40 40),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2617,(R Z7348 u40 40),Z2617,Z2617⟩,(R Z4030 u115 115)⟩,⟨⟨(R u32 Z777 32),(R Z5203 u115 115),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1743,Z6838,Z1743,Z1743⟩,⟨(R u57 Z3033 57),Z7506,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4735,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1020 u92 92),Z5421,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2021 71),Z6988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3581,(R Z7723 u40 40),Z3581,Z3581⟩⟩,⟨⟨Z456,Z4877,Z456,Z456⟩,⟨(R u71 Z1175 71),(R Z5770 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7200,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3808⟩,⟨⟨Z602,Z5080,Z602,Z602⟩,⟨(R u62 Z1507 62),(R Z6726 u40 40),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u36 Z2682 36),(R Z7391 u40 40),(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4099⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R Z5261 u112 112),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1802,(R Z6874 u40 40),Z1802,Z1802⟩,⟨Z3326,Z7576,Z3326,Z3326⟩,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u66 66),Z5299,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1898,Z6898,Z1898,Z1898⟩,⟨Z3415,Z7621,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z318 71),Z4764,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,Z5475,Z1075,Z1075⟩,⟨(R Z2161 u46 46),(R Z7048 u40 40),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3668,Z7786,Z3668,Z3668⟩⟩,⟨⟨Z493,Z4933,Z493,Z493⟩,⟨(R u121 (R u89 Z1276 89) 121),(R Z5839 u112 112),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R u63 Z2420 63),Z7264,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3874⟩,⟨⟨(R Z675 u46 46),Z5140,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6784,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7455,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4600,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z5336,Z970,Z970⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6925,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z342 7),Z4793,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5545,Z1103,Z1103⟩,⟨Z2213,(R Z7077 u40 40),Z2213,Z2213⟩,⟨Z3733,(R Z7823 u40 40),Z3733,Z3733⟩⟩,⟨⟨Z548,Z5012,Z548,Z548⟩,⟨(R u28 Z1351 28),Z6337,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2560,Z7300,Z2560,Z2560⟩,Z3988⟩,⟨⟨(R u7 Z714 7),(R (R Z5173 u112 112) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2936 57),(R Z7480 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4255⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4654 u112 112) u115 115),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z997,(R Z5385 u115 115),Z997,Z997⟩,⟨(R u7 Z1992 7),Z6953,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3517,(R Z7700 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z405 1),Z4859,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),(R Z5743 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2251 36),Z7159,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3776,Z7850,Z3776,Z3776⟩⟩,⟨⟨Z579,Z5057,Z579,Z579⟩,⟨Z1450,(R Z6673 u40 40),Z1450,Z1450⟩,⟨Z2623,Z7366,Z2623,Z2623⟩,Z4058⟩,⟨⟨(R (R Z806 u79 79) u112 112),Z5212,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6851 u40 40),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7513,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4315⟩⟩,⟨⟨⟨Z269,Z4742,Z269,Z269⟩,⟨Z1025,Z5425,Z1025,Z1025⟩,⟨(R (R Z2078 u100 100) u112 112),Z7005,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3593,Z7729,Z3593,Z3593⟩⟩,⟨⟨Z463,(R Z4885 u112 112),Z463,Z463⟩,⟨(R u32 Z1196 32),Z5790,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2336,Z7218,Z2336,Z2336⟩,Z3827⟩,⟨⟨Z621,Z5088,Z621,Z621⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6739,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2719,Z7414,Z2719,Z2719⟩,Z4108⟩,⟨⟨Z864,(R Z5270 u112 112),Z864,Z864⟩,⟨(R (R Z1816 u100 100) u115 115),Z6878,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z3352,Z7586,Z3352,Z3352⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5317,Z938,Z938⟩,⟨Z1903,Z6905,Z1903,Z1903⟩,⟨Z3424,Z7630,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z325 71),Z4774,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z5482,Z1079,Z1079⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z7060,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3675,(R Z7790 u40 40),Z3675,Z3675⟩⟩,⟨⟨Z515,Z4944,Z515,Z515⟩,⟨(R u89 Z1282 89),(R Z6009 u40 40),(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z7273 u40 40),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3878⟩,⟨⟨Z679,(R Z5150 u112 112),Z679,Z679⟩,⟨(R u32 Z1614 32),(R Z6788 u40 40),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z7459,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4624 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z975 28),(R Z5366 u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6929,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3470,(R Z7673 u40 40),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z364 71),Z4803,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),(R Z5572 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2224,Z7098,Z2224,Z2224⟩,⟨Z3739,Z7830,Z3739,Z3739⟩⟩,⟨⟨(R u28 Z554 28),Z5017,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1384,Z6425,Z1384,Z1384⟩,⟨(R Z2585 u54 54),Z7314,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3996⟩,⟨⟨(R u7 Z722 7),Z5193,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1714 36),Z6815,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u61 61),Z7488,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩,Z4272⟩⟩,⟨⟨⟨Z194,(R Z4660 u112 112),Z194,Z194⟩,⟨Z1003,(R Z5392 u115 115),Z1003,Z1003⟩,⟨(R u7 Z1997 7),Z6973,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3524,Z7706,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),(R Z4863 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5756 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2260 36),Z7173,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3783⟩,⟨⟨Z587,Z5065,Z587,Z587⟩,⟨(R (R Z1470 u25 25) u61 61),Z6689,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2635,Z7377,Z2635,Z2635⟩,Z4067⟩,⟨⟨Z811,(R Z5217 u115 115),Z811,Z811⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z6858 u40 40),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7533,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4334⟩⟩,⟨⟨⟨Z293,Z4747,Z293,Z293⟩,⟨Z1047,Z5456,Z1047,Z1047⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7016,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3613,(R Z7771 u40 40),Z3613,Z3613⟩⟩,⟨⟨Z472,Z4904,Z472,Z472⟩,⟨Z1220,(R (R Z5797 u112 112) u115 115),Z1220,Z1220⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7225,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3831⟩,⟨⟨Z632,Z5094,Z632,Z632⟩,⟨(R u62 Z1520 62),Z6749,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7421,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4130⟩,⟨⟨Z885,Z5277,Z885,Z885⟩,⟨(R u36 Z1822 36),Z6885,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z3372,Z7599,Z3372,Z3372⟩,(R Z4403 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29015 ok29015)
