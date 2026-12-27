import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080981567373705302) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 131953878499386) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510190665) (lf 6789149491433807593480) (lf 6510190665) (lf 6510190665)) (lf 3260675)) (node (node (lf 221195) (lf 8486421093999130017820) (lf 221195) (lf 221195)) (node (lf 3691405347) (lf 15033172058) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332425) (lf 882782497342226444) (lf 53332287332425) (lf 53332287332425)) (lf 3473717)) (node (node (lf 10403111059) (lf 123151745499176) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 1130488178931875862) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876069) (lf 7453340372176197894166) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 711654513434574986) (lf 8412679166894570913844) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 1130525565012131902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1076488969238724782) (lf 972868784883286054) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116987274648551468))) (node (node (node (lf 1335429) (lf 1035953267681312868) (lf 1335429) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 15033172040) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107586579) (lf 7969822176946659196936) (lf 6107586579) (lf 6107586579)) (lf 3260685)) (node (node (lf 95118293049477) (lf 131951865233436) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566751380) (lf 128658296356966) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558295504352788506) (lf 675621312663830548) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887)) (node (node (lf 10537312389) (lf 16643981352) (lf 10537312389) (lf 10537312389)) (node (lf 174826577117230) (lf 1130507970409906202) (lf 174826577117230) (lf 174826577117230)) (node (lf 16711999717) (lf 747682205236772890) (lf 16711999717) (lf 16711999717)) (lf 3187075)) (node (node (lf 120956816408716) (lf 7527109351664846848054) (lf 120956816408716) (lf 120956816408716)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 8191237175415384080440) (lf 2056439) (lf 2056439)) (lf 12080734260))) (node (node (node (lf 73733) (lf 16644104312) (lf 73733) (lf 73733)) (node (lf 15906218155) (lf 126457528238156) (lf 15906218155) (lf 15906218155)) (node (lf 121510599237829) (lf 8191264170624869285896) (lf 121510599237829) (lf 121510599237829)) (lf 3326231)) (node (node (lf 1187975) (lf 100061598367784) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 1130507969201946632) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269340878) (lf 81368558338068) (lf 123160269340878) (lf 123160269340878)) (lf 3178833)) (node (node (lf 12282224791) (lf 8412670155297269645356) (lf 12282224791) (lf 12282224791)) (node (lf 14161633475) (lf 1130496976098770982) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498250) (lf 828753594659684384) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 85771235688476)) (node (node (lf 352291) (lf 117659958689846) (lf 352291) (lf 352291)) (node (lf 5167947789) (lf 7231790284410349322248) (lf 5167947789) (lf 5167947789)) (node (lf 8121147479) (lf 1071967769371164742) (lf 8121147479) (lf 8121147479)) (lf 12483387450))) (node (node (node (lf 188423) (lf 9150359765465805717532) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 8855473099850629562452) (lf 16040452267) (lf 16040452267)) (node (lf 135804653084887) (lf 8781316788803793485836) (lf 135804653084887) (lf 135804653084887)) (lf 3260709)) (node (node (lf 2214731789) (lf 589864) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 1130496974353940492) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101313240) (lf 999880487445512212) (lf 15101313240) (lf 15101313240)) (lf 3178841)) (node (node (lf 118759605059732) (lf 8412535051706494795828) (lf 118759605059732) (lf 118759605059732)) (node (lf 125908377182403) (lf 1103492970789290026) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929839) (lf 7010528451209908797478) (lf 62129856929839) (lf 62129856929839)) (lf 117656804573224)) (node (node (lf 10773348927599102148612) (lf 1080966172667084858) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 647243) (lf 6125012661583527231496) (lf 647243) (lf 647243)) (lf 1121531563521802424) (lf 1026932874287022156)))) (node (node (node (node (lf 548869) (lf 136348770959450) (lf 548869) (lf 548869)) (node (lf 2751782921) (lf 963886874261880904) (lf 2751782921) (lf 2751782921)) (node (lf 6510157841) (lf 8191102041038283653128) (lf 6510157841) (lf 6510157841)) (lf 3326211)) (node (node (lf 1269899) (lf 9150539909450900865052) (lf 1269899) (lf 1269899)) (node (lf 12148170899) (lf 15704342618) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438565960) (lf 6272640659568023879692) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3424567)) (node (node (lf 14161240211) (lf 1053965465221333032) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1130504671606538262) (lf 105015911276715) (lf 105015911276715)) (node (lf 1099008066820260036) (lf 999881586957139990) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309935)) (node (node (lf 1286173) (lf 8412724202890844700724) (lf 1286173) (lf 1286173)) (node (lf 5973286983) (lf 1130534361507938372) (lf 5973286983) (lf 5973286983)) (node (lf 1974509) (lf 7453313361573549899818) (lf 1974509) (lf 1974509)) (lf 11543863340))) (node (node (node (lf 1335431) (lf 1117018061242564708) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 1117021358502264904) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430134467) (lf 855758700689211400) (lf 14430134467) (lf 14430134467)) (lf 3211535)) (node (node (lf 6346382602072256233604) (lf 1116987273641295912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638441930775) (lf 136355548954736) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832804045) (lf 6272586620770541846548) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 14295408773) (lf 8855247897879028072492) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 1130514567479771162) (lf 12819292335) (lf 12819292335)) (node (lf 16108011748) (lf 7231952423892539605018) (lf 16108011748) (lf 16108011748)) (lf 9060024331)) (node (node (lf 14966579355) (lf 1116992771199664182) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 6789032397843495747592) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 1071957873766481976) (lf 2056419) (lf 2056419)) (lf 1053942377691824182))) (node (node (node (lf 4630618117) (lf 810733698323644444) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8855401042256591503444) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 5534689831825006821388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083)) (node (node (lf 1302667) (lf 102259413696552) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 137997836664840) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 747678906701889556) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293521)) (node (node (lf 10134659209) (lf 8855401020266358947884) (lf 10134659209) (lf 10134659209)) (node (lf 42336097181763) (lf 1130511269750145062) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175177963) (lf 972870983906312224) (lf 16175177963) (lf 16175177963)) (lf 85771235835932)) (node (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 8191020976244990836744) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575) (lf 9328869448))) (node (node (node (lf 1237127) (lf 9150395794262824747036) (lf 1237127) (lf 1237127)) (node (lf 1433773) (lf 131955623329876) (lf 1433773) (lf 1433773)) (node (lf 999917878962176150) (lf 6125012663782550487052) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260711)) (node (node (lf 270353) (lf 963886874261880872) (lf 270353) (lf 270353)) (node (lf 1405189058262908968) (lf 1130525561656688652) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7181475939) (lf 7453178242589612261398) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 1130534359763107882) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13503521126143666798638) (lf 7010591501604692099110) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 125353654517800)) (node (node (lf 56627600613411) (lf 112162668904506) (lf 56627600613411) (lf 56627600613411)) (node (lf 5302214727) (lf 693629114103578632) (lf 5302214727) (lf 5302214727)) (lf 2056413) (lf 963886874261880843)))) (node (node (node (node (lf 548875) (lf 1026943869671735392) (lf 548875) (lf 548875)) (node (lf 32438747504683) (lf 14227767368) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473472877428752) (lf 7231889363602151653384) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3211529)) (node (node (lf 42333143965709) (lf 1035913683048022044) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 7453250294686092181516) (lf 15101272277) (lf 15101272277)) (lf 3359035)) (node (node (lf 10182836931262867980292) (lf 1117018059967332392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126004372998078634) (lf 1130514567211335702) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13208400238163494748198) (lf 828746997589868570) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424627)) (node (node (lf 18143888187405) (lf 9150611980239078457396) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899512329) (lf 138004682096710) (lf 4899512329) (lf 4899512329)) (node (lf 811091) (lf 1071950177185087530) (lf 811091) (lf 811091)) (lf 98965375369268))) (node (node (node (lf 1597579) (lf 1117021359777448042) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 9150539935839179931724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 7453367386077380771848) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 7527046286980775231620) (lf 963869282075574312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 1103464381204840456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 693635711173345300) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 1556664) (lf 138000118136864) (lf 1556664) (lf 1556664)) (node (lf 1925227) (lf 7969849208440028119066) (lf 1925227) (lf 1925227)) (lf 131950455947275)) (node (node (lf 999903581552459926) (lf 112162400469046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8634004080183119200394) (lf 8190984947447971807240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859763) (lf 8781623057767711047736) (lf 1859763) (lf 1859763)) (lf 102259413696523))) (node (node (node (lf 10000343173) (lf 85767947091996) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1117009263874228308) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 6272559594774731063308) (lf 1761367) (lf 1761367)) (lf 3178785)) (node (node (lf 1433735) (lf 1053944574500093992) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 1130534357481406472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 7969759133148945661972) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)) (node (node (lf 14563860617) (lf 9150611975841031946284) (lf 14563860617) (lf 14563860617)) (node (lf 55530505183301) (lf 1130514568285077542) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 909831583300042784) (lf 16175177957) (lf 16175177957)) (lf 1053928084040663068)) (node (node (lf 1017911383730471075) (lf 126456051843126) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 130305886822541) (lf 6789077433839769534472) (lf 130305886822541) (lf 130305886822541)) (lf 16577781975) (lf 128652189450312))) (node (node (node (lf 9740061023700435124228) (lf 100066027552796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1974445) (lf 14362034262) (lf 1974445) (lf 1974445)) (node (lf 1108007568553951382) (lf 7231817308207136849932) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244331)) (node (node (lf 1204243) (lf 1035944469373550632) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 1130488178797658132) (lf 1515703) (lf 1515703)) (node (lf 15772459235) (lf 6789149499130388987926) (lf 15772459235) (lf 15772459235)) (lf 3277151)) (node (node (lf 50031738707987) (lf 8412634130898297126964) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172895966150788) (lf 1130514569493037112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192090799) (lf 7969822193439333613606) (lf 132507192090799) (lf 132507192090799)) (lf 136348770959400)) (node (node (lf 88858040197222780681601030) (lf 117660227125306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 828737101985218568) (lf 7449862223) (lf 7449862223)) (lf 991329) (lf 1035944471588290644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015861950873696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831861283) (lf 136347495645256) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933443) (lf 8781415865796572561416) (lf 5704933443) (lf 5704933443)) (lf 3326217)) (node (node (lf 81000833945388945089052676) (lf 8634112140179386712092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825639445) (lf 136354475212896) (lf 3825639445) (lf 3825639445)) (node (lf 52232909840411) (lf 7969876222341210996748) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 12147925139) (lf 15435874344) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 137999044313114) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 909811792090497050) (lf 16577847527) (lf 16577847527)) (lf 3408249)) (node (node (lf 121506572230797) (lf 128654940913716) (lf 121506572230797) (lf 121506572230797)) (node (lf 50032947060803) (lf 1130534362850115672) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 855785088968278072) (lf 2056437) (lf 2056437)) (lf 1116991672695062580))) (node (node (node (lf 7158066364012550996100) (lf 16107233392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1008918473160212556) (lf 1417261) (lf 1417261)) (node (lf 1531270608053633044) (lf 909801896486158344) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211543)) (node (node (lf 385031) (lf 1116991671687872552) (lf 385031) (lf 385031)) (node (lf 105015777091763) (lf 1130494775062216712) (lf 105015777091763) (lf 105015777091763)) (node (lf 1576312652513886286) (lf 765693303332274196) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3162443)) (node (node (lf 1252047979033059334) (lf 963864884029227052) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 5033746499) (lf 16844898336) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 999883785980395546) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810733704162213916)) (node (node (lf 1297089471455658000) (lf 963870381855916086) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1679437) (lf 666607513789169672) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 972885277557702724) (lf 2007269) (lf 2007269)) (lf 1008908580441292858))) (node (node (node (lf 13221666949) (lf 1116978477548240924) (lf 13221666949) (lf 13221666949)) (node (lf 1564847) (lf 9150593983432754987092) (lf 1564847) (lf 1564847)) (node (lf 52232641372183) (lf 666609715362562060) (lf 52232641372183) (lf 52232641372183)) (lf 3293473)) (node (node (lf 1695919) (lf 117653516124200) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 1103466580496564236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794657) (lf 7453340371076686266388) (lf 794657) (lf 794657)) (lf 3359063)) (node (node (lf 14564139157) (lf 136350985551916) (lf 14564139157) (lf 14564139157)) (node (lf 97926090784102505085681668) (lf 1130504672948715562) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676909) (lf 118753161953312) (lf 15906676909) (lf 15906676909)) (lf 9060286504)) (node (node (lf 6778429481) (lf 136351656640566) (lf 6778429481) (lf 6778429481)) (node (lf 1062970472097464460) (lf 7969669054559328321544) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2039929) (lf 954875280248963148))) (node (node (node (lf 9740205152083120300038) (lf 1116978477548503068) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 747674506507845644) (lf 66526426882133) (lf 66526426882133)) (lf 3522861)) (node (node (lf 10134659219) (lf 117653784674344) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 1130507970007253012) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 828744799506333718) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 10404369013426299748362) (lf 8412670159695316156468) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 56630687899719) (lf 1130511271360757822) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317913796782) (lf 7969849215037097885734) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 837764098019508268)) (node (node (lf 88859811120685952352403462) (lf 123157785346106) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130856783569098) (lf 972852292208558088) (lf 130856783569098) (lf 130856783569098)) (lf 3195139) (lf 1008923973335646294))))) (node (node (node (node (node (lf 90117) (lf 123154362794074) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 136351925076026) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583932489) (lf 7231871349203642138632) (lf 7583932489) (lf 7583932489)) (lf 3285391)) (node (node (lf 352267) (lf 8633995046589074866204) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 15301640282) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 76970511826956) (lf 66526963769429) (lf 66526963769429)) (lf 3506485)) (node (node (lf 12013723795) (lf 128649974726696) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 137998775877654) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848542276) (lf 882787995034877974) (lf 195719848542276) (lf 195719848542276)) (lf 3457387)) (node (node (lf 837756402579759242) (lf 8855401024664405458996) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4899528773) (lf 1130534361105285182) (lf 4899528773) (lf 4899528773)) (node (lf 1974385) (lf 999890383050162214) (lf 1974385) (lf 1974385)) (lf 1116987274916986924))) (node (node (node (lf 1597573) (lf 1080989263955099748) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1035953265466703944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 8191183105831576469512) (lf 14430150867) (lf 14430150867)) (lf 3293453)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152768102548) (lf 136354877866086) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101305045) (lf 7453160227091591118868) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 12147990677) (lf 6862999537914772619308) (lf 12147990677) (lf 12147990677)) (node (lf 12819325111) (lf 1130511268944838682) (lf 12819325111) (lf 12819325111)) (node (lf 16712081639) (lf 7453232287984164061210) (lf 16712081639) (lf 16712081639)) (lf 3219847)) (node (node (lf 120956816359564) (lf 837769592289312822) (lf 120956816359564) (lf 120956816359564)) (node (lf 99740291179273090748661770) (lf 630578716770140168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 909828284765225016) (lf 2023651) (lf 2023651)) (lf 954863185889493046))) (node (node (node (lf 4630585349) (lf 16643981323) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 131955086458956) (lf 15906218125) (lf 15906218125)) (node (lf 121510599237781) (lf 8781559980984648679432) (lf 121510599237781) (lf 121510599237781)) (lf 3162395)) (node (node (lf 1302673) (lf 1008906378532012072) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 1103489669972656136) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926440472734) (lf 909808493555613716) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211601)) (node (node (lf 14429708439) (lf 8855392013067104190508) (lf 14429708439) (lf 14429708439)) (node (lf 15235375299) (lf 1103483074916057126) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234498218) (lf 91264163037216) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 954848891969896476)) (node (node (lf 2886000675) (lf 1035927976699183158) (lf 2886000675) (lf 2886000675)) (node (lf 1495237412451287052) (lf 666607516339306504) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 999917870841004102) (lf 8121147447) (lf 8121147447)) (lf 112159246352456))) (node (node (node (lf 319495) (lf 94568469331996) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 5682272791614206427148) (lf 122610110881943) (lf 122610110881943)) (lf 3309861)) (node (node (lf 139277) (lf 1008918473160097832) (lf 139277) (lf 139277)) (node (lf 66524279136297) (lf 1130507969470382092) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101296856) (lf 8191264177221939052564) (lf 15101296856) (lf 15101296856)) (lf 3227993)) (node (node (lf 972878684649324680) (lf 8486322028001467220020) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377247941) (lf 1130514568553513002) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856897071) (lf 7453250308979743342630) (lf 62129856897071) (lf 62129856897071)) (lf 9328869416)) (node (node (lf 10773348927599370633220) (lf 1116994970222919738) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 647239) (lf 6272586614173472079880) (lf 647239) (lf 647239)) (lf 2056427) (lf 1026932871938015243)))) (node (node (node (node (lf 155655) (lf 737291) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 1008922871206674504) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583899665) (lf 8781397851398063046664) (lf 7583899665) (lf 7583899665)) (lf 3350935)) (node (node (lf 1400971) (lf 116558702215196) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 16107044954) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 6789149493632830849036) (lf 14564384981) (lf 14564384981)) (lf 3178809)) (node (node (lf 7748434236364146507923) (lf 1080987063388209192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1130507970141470742) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 8191264178321450680342) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 18143888236565) (lf 123157382692916) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899528713) (lf 138002265882694) (lf 4899528713) (lf 4899528713)) (node (lf 974947) (lf 7453340383171314171946) (lf 974947) (lf 974947)) (lf 98960878764043))) (node (node (node (lf 1597575) (lf 15301640203) (lf 1597575) (lf 1597575)) (node (lf 129205167055019) (lf 15704342600) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134419) (lf 7453340364479616499720) (lf 14430134419) (lf 14430134419)) (lf 3244303)) (node (node (lf 7526974222789667537028) (lf 11543085096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772698647) (lf 1130480481410842632) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803997) (lf 6789095454835348815892) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 14295670933) (lf 9150395803058917769260) (lf 14295670933) (lf 14295670933)) (node (lf 12819292319) (lf 1130525562596212762) (lf 12819292319) (lf 12819292319)) (node (lf 16644882660) (lf 828746998529589274) (lf 16644882660) (lf 16644882660)) (lf 112159246352395)) (node (node (lf 12819095703) (lf 12214403126) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 7231754255613330292744) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056403) (lf 7969903268128231079992) (lf 2056403) (lf 2056403)) (lf 1116992772206690358))) (node (node (node (lf 172037) (lf 837755296490520604) (lf 172037) (lf 172037)) (node (lf 4228243499) (lf 9150548947436481200212) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 5682263784414951669772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326235)) (node (node (lf 1433739) (lf 918836583665713192) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 1130514566271811592) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609909481630) (lf 7453232284685629177876) (lf 122609909481630) (lf 122609909481630)) (lf 3342673)) (node (node (lf 12416376981) (lf 117659287601196) (lf 12416376981) (lf 12416376981)) (node (lf 46734143692867) (lf 134701315047462) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906726117) (lf 101159767834656) (lf 15906726117) (lf 15906726117)) (lf 1008892087498440732)) (node (node (lf 15235080355) (lf 8855464076158700388406) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849485) (lf 675614713043927048) (lf 121509793849485) (lf 121509793849485)) (lf 16712130791) (lf 123154362794056))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (node (lf 16174669997) (lf 136353669906516) (lf 16174669997) (lf 16174669997)) (node (lf 9076798002144061571222) (lf 6272586616372495335436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309863)) (node (node (lf 9731940489) (lf 116554273030184) (lf 9731940489) (lf 9731940489)) (node (lf 1405189058262892584) (lf 1130534357749841932) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 7181492323) (lf 82468069965846) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 32437539397651) (lf 1035926877187407924) (lf 32437539397651) (lf 32437539397651)) (node (lf 954875284410613892) (lf 1130507972423172152) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503521126143398363182) (lf 7231952430489609371686) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 126452897726504)) (node (node (lf 30239724216359) (lf 8855392020763685584954) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 7453178234893030866952) (lf 7449731147) (lf 7449731147)) (lf 1941725) (lf 1008922873824018516)))) (node (node (node (node (lf 286739) (lf 1035951068658057312) (lf 286739) (lf 286739)) (node (lf 58827026571307) (lf 1008923970718318664) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396716473472877395984) (lf 765686708141637640) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3227913)) (node (node (lf 42333143932933) (lf 10469720092) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 7231952416195958210572) (lf 16711885013) (lf 16711885013)) (lf 3391803)) (node (node (lf 10182981046450943836164) (lf 15301640232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998078618) (lf 1130525562327777302) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13208400242012120989734) (lf 855768595756744730) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506547)) (node (node (lf 1279038238836817932) (lf 125356405981236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166948361) (lf 1130522267282505802) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 7969903260431649685546) (lf 679987) (lf 679987)) (lf 1008905281906409524))) (node (node (node (lf 1335443) (lf 15704342539) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810634) (lf 116561923440716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531272257522516036) (lf 7969876220142187741192) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195157)) (node (node (lf 385041) (lf 98962086723624) (lf 385041) (lf 385041)) (node (lf 93696104730989123407855654) (lf 1130485978969063432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690034775) (lf 7453178241490100633620) (lf 53332690034775) (lf 53332690034775)) (lf 3260743)) (node (node (lf 1252030384766599174) (lf 8412553061706957799468) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1597507) (lf 138001057775648) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 882790194058133530) (lf 61030076604459) (lf 61030076604459)) (lf 136348502523915)) (node (node (lf 158331889221648) (lf 8634031089679745056822) (lf 158331889221648) (lf 158331889221648)) (node (lf 1053955576194228362) (lf 8781280757807751200776) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1728691) (lf 909831583300108350) (lf 1728691) (lf 1728691)) (lf 102263910105146))) (node (node (node (lf 13221568645) (lf 1008892084880736284) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 14227816532) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 6789068428839538032652) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 1695879) (lf 12482723880) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 1103463281961631756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 828743699994705940) (lf 794719) (lf 794719)) (lf 3473749)) (node (node (lf 14564139159) (lf 125355869110316) (lf 14564139159) (lf 14564139159)) (node (lf 55531042054213) (lf 1130522264866586662) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177933) (lf 972881979022753824) (lf 16175177933) (lf 16175177933)) (lf 1116978478555529244)) (node (node (lf 3557138473) (lf 9150639002936354357302) (lf 3557138473) (lf 3557138473)) (node (lf 1062970472097464516) (lf 7231799291609604079624) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577781943) (lf 131950455947336))) (node (node (node (lf 9740205138888510980100) (lf 837755298638151708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174653585) (lf 9150593984532266614870) (lf 16174653585) (lf 16174653585)) (node (lf 1777753) (lf 693631313126834188) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 1543675923) (lf 1053958868151468072) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 137998641659924) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 747680006213517334) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 10404224881745549475850) (lf 9150503893848021368884) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1026937276964839556) (lf 1130522266074546232) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407411994831) (lf 8191183122324250886182) (lf 131407411994831) (lf 131407411994831)) (lf 1105960)) (node (node (lf 88859811084653856798556166) (lf 1008908577555562554) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 882780298318970888) (lf 14966972619) (lf 14966972619)) (lf 925793) (lf 1080980467862077524)))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 737352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 7231952413996934955016) (lf 5704933395) (lf 5704933395)) (lf 3178765)) (node (node (lf 81000834017446539126980612) (lf 8855473069064303984668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869908) (lf 128658162139236) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558297154224275530) (lf 909804095509413900) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162431)) (node (node (lf 14295408787) (lf 1117021358502264872) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148527) (lf 1130494776270176282) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911015) (lf 972862187813208090) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 121506572181645) (lf 131953475846196) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829040083011) (lf 1130534363252768862) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007267) (lf 7453340390867895566392) (lf 2007267) (lf 2007267)) (lf 1116991672963498036))) (node (node (node (lf 1089541) (lf 16107044875) (lf 1089541) (lf 1089541)) (node (lf 3020251149) (lf 13690945612) (lf 3020251149) (lf 3020251149)) (node (lf 1531272257522401300) (lf 972852292208869384) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227927)) (node (node (lf 647215) (lf 12080021544) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 1130496974085505032) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576312652513853518) (lf 828743699054985236) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3195211)) (node (node (lf 10256777044238822162438) (lf 11543314476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624713411) (lf 138002265882656) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 7969903251635556663322) (lf 131407411962027) (lf 131407411962027)) (lf 819740903416971292)) (node (node (lf 158336117121040) (lf 8265105215404137693238) (lf 158336117121040) (lf 158336117121040)) (node (lf 5167996997) (lf 6124985639985762959368) (lf 5167996997) (lf 5167996997)) (node (lf 2007253) (lf 999906875724578884) (lf 2007253) (lf 2007253)) (lf 1026922976333217803))) (node (node (node (lf 882786900221427845) (lf 10469310492) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1958063) (lf 123159530176596) (lf 1958063) (lf 1958063)) (node (lf 103367511432038939215151174) (lf 7453151215494289850380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326241)) (node (node (lf 7600842271574581133446) (lf 126450682888232) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 1130488178260787212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025212121) (lf 7969849205141493235732) (lf 123710025212121) (lf 123710025212121)) (lf 3408215)) (node (node (lf 14564139145) (lf 819754093060210740) (lf 14564139145) (lf 14564139145)) (node (lf 97926681079912863791333380) (lf 1130507971483648042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906480301) (lf 122052099489824) (lf 15906480301) (lf 15906480301)) (lf 112159246352424)) (node (node (lf 6778429485) (lf 918836583665827898) (lf 6778429485) (lf 6778429485)) (node (lf 8707854107422429315212) (lf 8191029983444245594120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264353848) (lf 963882479503720524))) (node (node (node (lf 79174032212100) (lf 10469572636) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 128657222615126) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 765688905285763084) (lf 53332287348809) (lf 53332287348809)) (lf 3375413)) (node (node (lf 10403094675) (lf 1053959967663112232) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 137998641971220) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 7453313350578433622038) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 102815008792731) (lf 8486457135990288580660) (lf 102815008792731) (lf 102815008792731)) (node (lf 98530627489893313900199942) (lf 138001460543550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855513644349823500462) (lf 882796791127900198) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 94567060275244)) (node (node (lf 127005875298467) (lf 8634112156672061128762) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302231113) (lf 999873890375434248) (lf 5302231113) (lf 5302231113)) (lf 3219847) (lf 1008923970718318603))))) (node (node (node (node (node (lf 155653) (lf 123154631229530) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 1117004865827602504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096333) (lf 747672309632122888) (lf 7584096333) (lf 7584096333)) (lf 3293443)) (node (node (lf 614411) (lf 9150503880653881835548) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 1053968763756265562) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 909804095509102604) (lf 66526426865737) (lf 66526426865737)) (lf 3522869)) (node (node (lf 14161207443) (lf 136347495645224) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 1130494776001740822) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789637) (lf 909809593067552790) (lf 15369789637) (lf 15369789637)) (lf 3539307)) (node (node (lf 837755303000948874) (lf 117659824472116) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 48933166964805) (lf 138001863196740) (lf 48933166964805) (lf 48933166964805)) (node (lf 925807) (lf 1071947978161831974) (lf 925807) (lf 925807)) (lf 11543830572))) (node (node (node (lf 1138823) (lf 1080989264223535204) (lf 1138823) (lf 1138823)) (node (lf 102815948431523) (lf 15301640264) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 8781478916191355863048) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 112711552835717) (lf 837764092583575592) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 693635708623208468) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 14295474325) (lf 7896017206044386557996) (lf 14295474325) (lf 14295474325)) (node (lf 12819325103) (lf 134700509741082) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 7453250302382673575962) (lf 16712081637) (lf 16712081637)) (lf 3416479)) (node (node (lf 10671579287) (lf 8486340043499488362550) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385855918090) (lf 6124949611188743929864) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 972878680487936056) (lf 2023635) (lf 2023635)) (lf 963870384875814966))) (node (node (node (lf 1409392645) (lf 16644137080) (lf 1409392645) (lf 1409392645)) (node (lf 129753983303820) (lf 136353133035596) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311307415701) (lf 8191327221019652587528) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 1433745) (lf 1026920777309929512) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 1130511267736879112) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269340830) (lf 972858889278324756) (lf 123160269340830) (lf 123160269340830)) (lf 3244369)) (node (node (lf 14429905047) (lf 116559775957036) (lf 14429905047) (lf 14429905047)) (node (lf 1017928978064244931) (lf 1130504672680280102) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9224444023324234301610) (lf 909818389160312864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 963856091224653852)) (node (node (lf 6644097059) (lf 1053942375477100598) (lf 6644097059) (lf 6644097059)) (node (lf 121509793849541) (lf 7453151213295266594824) (lf 121509793849541) (lf 121509793849541)) (lf 7986798679) (lf 112155286896651))) (node (node (node (lf 581639) (lf 7527082315773431414812) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 9150639019429028773972) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068439) (lf 675616912067182604) (lf 135804653068439) (lf 135804653068439)) (lf 3162407)) (node (node (lf 2214731785) (lf 1080976068271767592) (lf 2214731785) (lf 2214731785)) (node (lf 66524279119913) (lf 137998105100300) (lf 66524279119913) (lf 66524279119913)) (node (lf 1859683) (lf 693636808134836246) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 118759605059720) (lf 8633895980591412068404) (lf 118759605059720) (lf 118759605059720)) (node (lf 125907840311429) (lf 1130522265135022122) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 7969759143044550311974) (lf 61030076833871) (lf 61030076833871)) (lf 123154362794024)) (node (node (lf 1368103) (lf 12482838586) (lf 1368103) (lf 1368103)) (node (lf 778319) (lf 6789095448238279049224) (lf 778319) (lf 778319)) (lf 2056379) (lf 1035940073541779532)))) (node (node (node (node (lf 155659) (lf 1138778) (lf 155659) (lf 155659)) (node (lf 3825541129) (lf 1080980466318344264) (lf 3825541129) (lf 3825541129)) (node (lf 12396644405983100600336) (lf 6789167505832317108232) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3514795)) (node (node (lf 1663115) (lf 963856088204754972) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 16643981402) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 7453232280287582666764) (lf 15101272279) (lf 15101272279)) (lf 3211577)) (node (node (lf 1220629) (lf 1117015860944044072) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1130511268676403222) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 747682203089240090) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 138003205521478) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7453367404769078444074) (lf 974931) (lf 974931)) (lf 954862082686615563))) (node (node (node (lf 1204363) (lf 1080990363466727526) (lf 1204363) (lf 1204363)) (node (lf 129205167022243) (lf 16107044936) (lf 129205167022243) (lf 129205167022243)) (node (lf 963886882651390098) (lf 7969849198544423469064) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260687)) (node (node (lf 7527046280383705464964) (lf 98960878764072) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 1103463281693196296) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 7010456383720266088468) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 860289795624386718) (lf 1130534358689366042) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16644964582) (lf 7453313352777456877594) (lf 16644964582) (lf 16644964582)) (lf 116557292929035)) (node (node (lf 14966579351) (lf 7896125297933001785398) (lf 14966579351) (lf 14966579351)) (node (lf 129206375243971) (lf 630578719320277000) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056371) (lf 8191264197013148352568) (lf 2056371) (lf 2056371)) (lf 1116992772475125814))) (node (node (node (lf 4630683653) (lf 918820090991149084) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 666609712812425228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 1695883) (lf 963872580610506792) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 1130522262853320712) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 765693305211404308) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 14563860629) (lf 11543461932) (lf 14563860629) (lf 14563860629)) (node (lf 55531042021443) (lf 137999849930790) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906726093) (lf 909828284765110304) (lf 15906726093) (lf 15906726093)) (lf 1008892087766876188)) (node (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871693) (lf 6124994647185017716744) (lf 130305886871693) (lf 130305886871693)) (lf 16712130775) (lf 125353386082376))) (node (node (node (lf 1122313) (lf 7527091322972686172188) (lf 1122313) (lf 1122313)) (node (lf 1974447) (lf 1008923970718351446) (lf 1974447) (lf 1974447)) (node (lf 1108004270019068054) (lf 6789095450437302304780) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162411)) (node (node (lf 1187981) (lf 1008922871206674472) (lf 1187981) (lf 1187981)) (node (lf 12416639157) (lf 1130485979774369812) (lf 12416639157) (lf 12416639157)) (node (lf 6913024035) (lf 909809593067241494) (lf 6913024035) (lf 6913024035)) (lf 3490139)) (node (node (lf 50029725442067) (lf 1116991671688036404) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026932878448541828) (lf 134702523007032) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503516619794991923246) (lf 828753595599355942) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136348502523944)) (node (node (lf 56628003282983) (lf 8265105217603160948794) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 747672307484590088) (lf 6375989319) (lf 6375989319)) (lf 137455329968348) (lf 1008922874092453972)))) (node (node (node (node (lf 548883) (lf 1053965467436007520) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 1117010363385823304) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 7453250292487068925960) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 9150666047623862812768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711950553) (lf 7453313345080875483148) (lf 16711950553) (lf 16711950553)) (lf 3440955)) (node (node (lf 10182981059645083369476) (lf 1053968763756265512) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004372998013082) (lf 1130534358420930582) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911075) (lf 882790193923620890) (lf 16040911075) (lf 16040911075)) (lf 3252619)) (node (node (lf 86322065875085) (lf 8855473082258443518004) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286921) (lf 1130525565817438282) (lf 5973286921) (lf 5973286921)) (node (lf 1666396739890462770) (lf 8191264189316566958122) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026919677798285323))) (node (node (node (lf 1597587) (lf 15704612970) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 963882476483821644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531272257522515988) (lf 8191237149027105013768) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925)) (node (node (lf 647185) (lf 1008905279020367912) (lf 647185) (lf 647185)) (node (lf 93696104730989123407855638) (lf 1130488177992351752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690034767) (lf 7969687075554907602964) (lf 53332690034767) (lf 53332690034767)) (lf 3293511)) (node (node (lf 1252047976952643590) (lf 102266124582956) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4765294659) (lf 138001460477984) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 909811792090808346) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235426332)) (node (node (lf 1297089471455658000) (lf 8855392018564662329398) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1053954476615417994) (lf 5534689829625983565832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224480056518695862450) (lf 972881979022819390) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954865381221548043))) (node (node (node (lf 10000375941) (lf 1026906483658653724) (lf 10000375941) (lf 10000375941)) (node (lf 1433771) (lf 8412724220483030745172) (lf 1433771) (lf 1433771)) (node (lf 52232775720983) (lf 7010429357724455305228) (lf 52232775720983) (lf 52232775720983)) (lf 3244321)) (node (node (lf 1433759) (lf 112155286896680) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 1130484879725854732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 7453313349478921994260) (lf 6510338081) (lf 6510338081)) (lf 3490133)) (node (node (lf 12416360585) (lf 128654404042796) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 1130525563401519142) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 107756837699616) (lf 16175177901) (lf 16175177901)) (lf 10470121500)) (node (node (lf 3020234757) (lf 128655075131446) (lf 3020234757) (lf 3020234757)) (node (lf 990904631520952460) (lf 675614715594063880) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577650871) (lf 1105992))) (node (node (node (lf 79791760605864921497911300) (lf 954848888547246108) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1974417) (lf 123159664394326) (lf 1974417) (lf 1974417)) (node (lf 53332287348821) (lf 7453178237092054122508) (lf 53332287348821) (lf 53332287348821)) (lf 3309867)) (node (node (lf 1812111379) (lf 1080980466318344232) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1130494775867523092) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 7453232285785140805654) (lf 15369789603) (lf 15369789603)) (lf 3342687)) (node (node (lf 10404368996933625331722) (lf 112162266251316) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 43435608825923) (lf 1130525564609478712) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411994799) (lf 8781478932684030279718) (lf 131407411994799) (lf 131407411994799)) (lf 327691)) (node (node (lf 88859811120682653817520134) (lf 1053944574500356154) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 74771488571400) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 1117009265149542484)))) (node (node (node (node (lf 1138821) (lf 15033171979) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1080987063388209224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 828737102924939272) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 81000834017453136398098442) (lf 126454307012636) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152768102578) (lf 131956697071716) (lf 134152768102578) (lf 134152768102578)) (node (lf 1558297154224275482) (lf 8781559983183671934988) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244351)) (node (node (lf 117108525670547) (lf 15704342568) (lf 117108525670547) (lf 117108525670547)) (node (lf 1432179320012849198) (lf 1130496975293464602) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1108016365720846502) (lf 6272640667264605274138) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 86321998758028) (lf 136351522422836) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 882806686732550200) (lf 2007251) (lf 2007251)) (lf 12080701492))) (node (node (node (lf 872488965) (lf 16107266160) (lf 872488965) (lf 872488965)) (node (lf 164929764409356) (lf 123158993305676) (lf 164929764409356) (lf 164929764409356)) (node (lf 121510330785989) (lf 999873890375745544) (lf 121510330785989) (lf 121510330785989)) (lf 3277079)) (node (node (lf 9961593105863934033926) (lf 954863182198259752) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 105015777091735) (lf 1103483072902791176) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025162959) (lf 855765297221861396) (lf 123710025162959) (lf 123710025162959)) (lf 3342667)) (node (node (lf 12282159251) (lf 7896161321232462676012) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 138003608223776) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 8191264180520473935898) (lf 131407411765419) (lf 131407411765419)) (lf 837755301926486044)) (node (node (lf 1335331) (lf 8412679167994082541622) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 6789068426640514777096) (lf 5167996941) (lf 5167996941)) (node (lf 2007221) (lf 7969903274725300846660) (lf 2007221) (lf 2007221)) (lf 1053944574500093959))) (node (node (node (lf 1105927) (lf 6641602571436743295004) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 7969660049559096819724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195173)) (node (node (lf 1187857) (lf 128649974579240) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 137998104789004) (lf 1515577) (lf 1515577)) (node (lf 123709958095064) (lf 882786895523250196) (lf 123709958095064) (lf 123709958095064)) (lf 3424599)) (node (node (lf 101165137297544) (lf 7822239241346715402292) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681115943860034904068) (lf 1130511270018580522) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1957999) (lf 999910174259494944) (lf 1957999) (lf 1957999)) (lf 112159514787880)) (node (node (lf 10773132750418941853700) (lf 102260621770810) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 1062970472097415308) (lf 8781325793804024987656) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16712130777) (lf 963882476215304203))) (node (node (node (lf 1138699) (lf 918820091930968092) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 828739301008474124) (lf 66526963769431) (lf 66526963769431)) (lf 3391797)) (node (node (lf 12013707411) (lf 1117010363385823272) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 1130514567077117972) (lf 2039993) (lf 2039993)) (node (lf 15772442819) (lf 8191183113528157863958) (lf 15772442819) (lf 15772442819)) (lf 3457381)) (node (node (lf 102814874558611) (lf 9150539922645040398388) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217785703672605851654) (lf 1130514569895690302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317913600174) (lf 7453367402570055188518) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 94567328710700)) (node (node (lf 819750800901554310) (lf 126456320278586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510207053) (lf 1071931485487104008) (lf 6510207053) (lf 6510207053)) (lf 3227907) (lf 1026938371845161046))))) (node (node (node (node (node (lf 286725) (lf 128652189450330) (lf 286725) (lf 286725)) (node (lf 3825541159) (lf 13690830920) (lf 3825541159) (lf 3825541159)) (node (lf 7584096329) (lf 7453232278088559411208) (lf 7584096329) (lf 7584096329)) (lf 3318163)) (node (node (lf 1155211) (lf 112160655638556) (lf 1155211) (lf 1155211)) (node (lf 12148170915) (lf 15435874394) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 972854491231813644) (lf 66526963769417) (lf 66526963769417)) (lf 3359031)) (node (node (lf 12013756563) (lf 737320) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 1130496975025029142) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906676933) (lf 972859988790263830) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 837756402512576650) (lf 12080332852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 40136939708425) (lf 1130525565414785092) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974511) (lf 8191327237512327004198) (lf 1974511) (lf 1974511)) (lf 11543085067))) (node (node (node (lf 1204359) (lf 1117018060974129252) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 15435874376) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 7231979435594699227144) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 112711552966797) (lf 1053936877918584872) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638441930791) (lf 136355146301546) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101304989) (lf 6125012668180596998164) (lf 15101304989) (lf 15101304989)) (lf 3178821)) (node (node (lf 12147925125) (lf 8264952087519248678956) (lf 12147925125) (lf 12147925125)) (node (lf 12819325087) (lf 137999044624410) (lf 12819325087) (lf 12819325087)) (node (lf 136355549855972) (lf 7969759136447480545306) (lf 136355549855972) (lf 136355549855972)) (lf 3383707)) (node (node (lf 12819095707) (lf 8633913996089433210934) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 6272523563778688778248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 999900278654812216) (lf 2023603) (lf 2023603)) (lf 1008906381418037302))) (node (node (node (lf 106501) (lf 774704900767809564) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 8265105231896812109908) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 8781650052977196253192) (lf 121510330671253) (lf 121510330671253)) (lf 3244315)) (node (node (lf 1695889) (lf 12214255656) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 134699301781512) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 6789149498030877360148) (lf 123160269275294) (lf 123160269275294)) (lf 3260753)) (node (node (lf 7896026205551422750854) (lf 8412679162496524402732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 1130507971215212582) (lf 1613893) (lf 1613893)) (node (lf 9224435015574619766954) (lf 909820588183601184) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 963856087935844363)) (node (node (lf 11476983971) (lf 12214550582) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871749) (lf 7969660047360073564168) (lf 130305886871749) (lf 130305886871749)) (lf 7986798647) (lf 112159514787912))) (node (node (node (lf 1122439) (lf 8412526031313100505116) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 9150666041026793046100) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568621101266) (lf 7453160222693544607756) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3227943)) (node (node (lf 139273) (lf 1117004865827602472) (lf 139273) (lf 139273)) (node (lf 1405154423445291048) (lf 1130514566540247052) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6913040483) (lf 693636810684973078) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 118759605043336) (lf 8855256909476329340980) (lf 118759605043336) (lf 118759605043336)) (node (lf 125908377182341) (lf 1130525563669954602) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076833839) (lf 8781415882289246978086) (lf 61030076833839) (lf 61030076833839)) (lf 123154631229480)) (node (node (lf 30239321546787) (lf 8855355991966666555450) (lf 30239321546787) (lf 30239321546787)) (node (lf 909391) (lf 7231817306008113594376) (lf 909391) (lf 909391)) (lf 2056429) (lf 1117004867103031372)))) (node (node (node (node (lf 286731) (lf 1026943869403299936) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1117009263874179144) (lf 1400875) (lf 1400875)) (node (lf 12396716463577138528272) (lf 7010528434717234380808) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3178761)) (node (node (lf 1155085) (lf 9150548916650155622428) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 7969741114352389636108) (lf 16711885015) (lf 16711885015)) (lf 3277113)) (node (node (lf 46732801187861) (lf 15033172008) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 137998776188950) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400242012121219110) (lf 765696601867157530) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859)) (node (node (lf 15944730714125) (lf 8855464075059188760628) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 138003608223814) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 972870983906541610) (lf 974899) (lf 974899)) (lf 963869282075574283))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 16643981384) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 882780298453483528) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 7527046286980976582794) (lf 918833285130780712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 1130484879457419272) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008927826794610844) (lf 7231817312605183361044) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211591)) (node (node (lf 7822230220957683957892) (lf 8412535047308448284716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 137999849668640) (lf 1564857) (lf 1564857)) (node (lf 16644964580) (lf 7453340374375221149722) (lf 16644964580) (lf 16644964580)) (lf 123154362793995)) (node (node (lf 14966841503) (lf 8486421108292781178934) (lf 14966841503) (lf 14966841503)) (node (lf 927853687049044106) (lf 7453115184498247565320) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 8191327247407931654200) (lf 1859795) (lf 1859795)) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 963856087935942684) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1080980466318393428) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 6124985642184786214924) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522845)) (node (node (lf 1302663) (lf 1008908577555300392) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 1130525561388253192) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338137) (lf 7453250299084138692628) (lf 6510338137) (lf 6510338137)) (lf 3391829)) (node (node (lf 12416376969) (lf 123156845821996) (lf 12416376969) (lf 12416376969)) (node (lf 46734412161093) (lf 1103492970520854566) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726061) (lf 104458302767136) (lf 15906726061) (lf 15906726061)) (lf 1026906483658555403)) (node (node (lf 15235113123) (lf 8634112154473037873206) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 6272568599774962565128) (lf 121509793800333) (lf 121509793800333)) (lf 16712130743) (lf 125353654517832))) (node (node (node (lf 40134926016521) (lf 8633895967397272535068) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417361) (lf 1080981565830021206) (lf 1417361) (lf 1417361)) (node (lf 1108007568621101206) (lf 7010456379322219577356) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3195179)) (node (node (lf 1187977) (lf 1026937269984591912) (lf 1187977) (lf 1187977)) (node (lf 136901614297269) (lf 1103466581033435156) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504023779) (lf 6272640665065582018582) (lf 15504023779) (lf 15504023779)) (lf 3539291)) (node (node (lf 50031738724379) (lf 12080185396) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276495052932) (lf 138001057890360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192090831) (lf 7453313359374526644262) (lf 132507192090831) (lf 132507192090831)) (lf 136347495235595)) (node (node (lf 56628540153895) (lf 8855401027962940342330) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 765686706262507528) (lf 7449731143) (lf 7449731143)) (lf 991345) (lf 1026937272333533268)))) (node (node (node (node (lf 548899) (lf 1080987064931844192) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 14362001480) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 7969759126551875895304) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 80999653353768227677749252) (lf 125354795368476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 7453340366678639755276) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3506491)) (node (node (lf 10537312403) (lf 1117019159478976552) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 134700509429786) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007335) (lf 84667093221402) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 121506572230805) (lf 126455917625396) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 1130534361910591562) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 8781559999676346351658) (lf 2023669) (lf 2023669)) (lf 1026919680415924276))) (node (node (node (lf 1597603) (lf 1117024658043895920) (lf 1597603) (lf 1597603)) (node (lf 8633913991695749628042) (lf 117661435084876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544182333624451366932) (lf 8781532959386884407304) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162391)) (node (node (lf 385035) (lf 1026919677798285352) (lf 385035) (lf 385035)) (node (lf 93696104703966975552176150) (lf 137997836353544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12913153249393756520526) (lf 747678904554356756) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342663)) (node (node (lf 10256777044238822162438) (lf 954857684640268332) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033730115) (lf 16442245152) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 972862187813519386) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 774704907143184412)) (node (node (lf 158336117121052) (lf 9150539923744552026166) (lf 158336117121052) (lf 158336117121052)) (node (lf 1053955576127045770) (lf 5682263782215928414216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2040053) (lf 909834881834991684) (lf 2040053) (lf 2040053)) (lf 963872580610506763))) (node (node (node (lf 13221601413) (lf 1080949679992406044) (lf 13221601413) (lf 13221601413)) (node (lf 1433767) (lf 8855446078252865290324) (lf 1433767) (lf 1433767)) (node (lf 48934106488855) (lf 7231790286609372577804) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 1695903) (lf 116553870278696) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1130485979237498892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288929) (lf 855765297758978068) (lf 6510288929) (lf 6510288929)) (lf 3539285)) (node (node (lf 14563844233) (lf 131952938975276) (lf 14563844233) (lf 14563844233)) (node (lf 46734412128261) (lf 1130534359494672422) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676941) (lf 111055641034784) (lf 15906676941) (lf 15906676941)) (lf 98965375057960)) (node (node (lf 6778363945) (lf 131953610063926) (lf 6778363945) (lf 6778363945)) (node (lf 1062962225558880396) (lf 7453160220494521352200) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1117028512710705334) (lf 589835))) (node (node (node (lf 9740205152082650513412) (lf 1053928081825792028) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131953073684624) (lf 125358687682646) (lf 131953073684624) (lf 131953073684624)) (node (lf 48934106603593) (lf 7969687071156861091852) (lf 48934106603593) (lf 48934106603593)) (lf 3457325)) (node (node (lf 1812127763) (lf 14227767336) (lf 1812127763) (lf 1812127763)) (node (lf 1515701) (lf 1130496974890811412) (lf 1515701) (lf 1515701)) (node (lf 15772475619) (lf 7453250300183650320406) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 10404369013426366930954) (lf 8265096207105371308084) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 56630151028807) (lf 1130534360702631992) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080995317913796814) (lf 7453340380972290916390) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1138728)) (node (node (lf 88859811120685952419553286) (lf 12482986042) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 909801896485847048) (lf 16040845519) (lf 16040845519)) (lf 3187075) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1117015860944044104) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 7453313342881852227592) (lf 6107586627) (lf 6107586627)) (lf 3244301)) (node (node (lf 112710479126669) (lf 128653330300956) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296319124) (lf 136354743648356) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558297154224209946) (lf 5682272796012252938260) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277119)) (node (node (lf 117110136283283) (lf 16107044904) (lf 117110136283283) (lf 117110136283283)) (node (lf 174826577149998) (lf 1130504671874973722) (lf 174826577149998) (lf 174826577149998)) (node (lf 16175128805) (lf 6789149501329412243482) (lf 16175128805) (lf 16175128805)) (lf 3539321)) (node (node (lf 120956816408724) (lf 837769591081353270) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979607107) (lf 5534653800828964536328) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 7453367412465659838520) (lf 2007219) (lf 2007219)) (lf 12080021515))) (node (node (node (lf 1409359877) (lf 16643981319) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 125358016593996) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 1071931485487415304) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 1187979) (lf 963870381587218472) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 1130504670667014152) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162911) (lf 882786895388737556) (lf 123710025162911) (lf 123710025162911)) (lf 3490125)) (node (node (lf 14429642899) (lf 8265096202707324796972) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 138004682096672) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 765703198936973344) (lf 129207851638955) (lf 129207851638955)) (lf 85766739034123)) (node (node (lf 319523) (lf 8855401025763917086774) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 7010429355525432049672) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 999910174259494982) (lf 8121147495) (lf 8121147495)) (lf 1053944576715079738))) (node (node (node (lf 73735) (lf 8412490002516081475612) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 8634112170965712289876) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 8191020978444014092300) (lf 122610110882003) (lf 122610110882003)) (lf 3227941)) (node (node (lf 1140957193) (lf 136347495497768) (lf 1140957193) (lf 1140957193)) (node (lf 31339772813353) (lf 1130494775330652172) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101313244) (lf 909808493555925012) (lf 15101313244) (lf 15101313244)) (lf 3473751)) (node (node (lf 118757323341960) (lf 7896026217641687826484) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907840311491) (lf 138000118366250) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 6789167522324991524902) (lf 62129856929895) (lf 62129856929895)) (lf 116557292929064)) (node (node (lf 10773348923201055637508) (lf 1053944574500208698) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1695823) (lf 693629111553441800) (lf 1695823) (lf 1695823)) (lf 16711884985) (lf 1008918475777507404))) (node (node (node (lf 106507) (lf 8265060165114212745244) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 855760899175350284) (lf 66526426882121) (lf 66526426882121)) (lf 3424565)) (node (node (lf 14161191059) (lf 14362001448) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1130534358286712852) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 855766397270605846) (lf 15772442787) (lf 15772442787)) (lf 3506533)) (node (node (lf 6862900449933387776138) (lf 116560312827956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768226848774) (lf 1130522266477199422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080995317645164718) (lf 909818389160575014) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 954857688062918700)) (node (node (lf 1035923583015338118) (lf 128655343566906) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510207049) (lf 6272640657369000624136) (lf 6510207049) (lf 6510207049)) (lf 3252619) (lf 1035945571099918422))))))
set_option maxRecDepth 524288 in
private def p30316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad275ac06300ca2d32759c5f70c4e02f2758c1bd046d3abe0e181f29d5b0ce41be4eab867211641c04ea98a1a0df2753ce2304be3a9601982369d4714cc19c8499074d38e60448e389d43018473d4e9f81e203dc72b8b1c9d3b01c474dc00502653a6607b8e7a9d2f17fc31d81329d2b01840994e939d1e02f273dce7b01793a4638a863a9d1f18ec746c7150c5539ee73d862c9d1700241be4e898a662c42742c08101062c72741c06105320b9c099868b1ccb1c8431b4e5b80c2396a71bc061008203945ccc071171302f45bbce370c1d2bfe22c813a8c071c1c32440018422098c0358001010e17942f18b770c060cb406b81af034e07f45cd8b2d006e0edc5cb8499120d180e1088263167e0cbc1648b15054a018474281330c6e17dc32880e91d122cb40008e6500d62ddc7418b8900ae18f430186b30b5a166414e81bb0366133426b84d50312062c5cc8b9b15fe11140d784c709820fcc09783df08a22e445cb8033067207fc28583809d13069c7318e87831206ca742c0f101ee395c5964e839c562b441c888e096ef08441978b7700d60004732820d1c562b42740ce610ca108460008e6516ae08441048ad11cff019c715c04f00f508465ab81bf00c600040438e650422179412c823f16d2020c1248e7d1c560cb4152832f03e2199c38a8e5d0c56036c1ef80bc9c570844000823f16d209240418063035e06ac5cd8b151c5e02f431585ff0cce38641558e2a9cfb03a459f4e7b8c0618f40994e7983fa0a940994e4f9c9e199273ac14915fd17ee3908664800339d40648211167e096457582390bca0cb41528001031206347318b2c8003038403f81b30ca2194c2fb85fb0c6e187404b8001000a011401e813315fe2b440a48b149ceb179c1088e75048939de39186449ceb09642f285e3046e00cc72b821104722bac0238b3f01c201fc596818d012e39ce30e85fb1cd3194c0d94e6584de08426ecc3b907922e445c4806507c60cd41c18e5917360fcc26384cb099a11446ec4e618e421ab272cc3e300ca02f4313862b0bee17fc36086b1081a12cc1bd4e278c8a1e16391862884231e147228b69167e389c06181af0356069c5cd8b15165a38bc71980e900c2020c2f285e31cb202f4108821313fd396607b80611cb1389e59f8e651c4d390e721862e9c4f39145b4832f1cc2389c1648b570492070c03182a5167e2ddc73480dd036603bc3288ad10bee082c33281f09cd339145b487850e7a0cbc7308e2705922d5c1248063167e39740418e6904b239c239ec5e90bca178c043808903421d4410a873c9ce3036c1ef8e6f836639b605e8e6b9c6e1942734ce27167e17a407080e515d62b44043804f1c7202a4733c149033d389e73082a5167e2c540308e27026618dc2fb86511cca03a40d94e658312398c5968e33031a03b45754e638bca060e04481829c6738cc0c6808715d539862f28e5f84b20cb272ec5ad0b4201a403582d71c59396e07b80bd1cb3189c314862b0bee17ec2ff86510c8a18ec0da8175096604d272bc1a71c45395631e87070cd1394e09980711ca318dc727c7210c1d39360d981111c97194c723c7230c651e1672388ab0f0a254c2f285ad0b3209641968e4905da0a72724c1d91259391e2d585a1035e06ac5cd8b15172211c422c894a9c8b17942f18e3d811638f2713c0f101ee389a6f6c08d1bd9390e0f88e418c0e19aa71fc66b017a181c3174e398bca38e271ec25f046538ee0448e389c33070c0f847858f0a38b470c4e398202061a71bc7210c4d38d607480bc9c6706240c5818d15fe2bac718c055015138be1f68b909c5b179406780d1065938663c28e291c322b44455820d1c570cbc5bb4e199c3201ea714c5e5126b030c062832c8f0b1e1456880671c511e163c289350bbe2ddc10688aa8f0b1e144ac4e299c3237723c2c7850bde255c4558e2915a20bc41068b769c53386413a807a9c33179c2d4859900a6142249ac9350b42166470c4935926a2562713ce231659389607782769c47179470ac089030d24d649d894d0bca24d43c48b990bd216ac2cc847f090a252c4a2844b1c2e046c0c2886302de2cb238ece150d2107260e481cb0b691836306871c9c43051416b467d8e4a19f270ec5bd1c39387e2e2837908b53876141829e9c37173c2db8e1985e6178217dc12305f51a1e393868685f716dc14282fb053d385e2dd8423091612ac092844a9c2b1c9c33d4e13882e10d2388c7110b291b4638d86d09c23129c24a84e28ddb127418286978dda1bdc34b4e0f8d9a1b9639386e49c1b1654374871b0e21382e22d8e098d9a1b6639386d89c0f17941898315052208c233fc71b0cfd381617e83309c0709d413680da9c0312b404f81a09bff16a42cd8dce9bfb097c1174dfb84ba08c26fcc4771bef10542194df5803e00d41b543178bca0c5a34dc7210d3537ce3598df18e0e18f26f7c285053937b61f983b69bd70fdc06d4de9894a0f626f3c4a507b937962f28a029bc7156c2f64de18bc617944ff4ddf80ce3776077807a9bb7019c03d4dd986f6375e2068dd58d5a374e39086c09ba3096c2bf446f88de169423444c59596126456744c1898a035c260459d8b5616746e7c4ad0bd9373613082328df71c9437d4dcb894a17b26e4c39d0941109e0848180884b109421380389b8f12cc6e2c41d0935) (ReplayFast.packedGroup 6 0x2da27bfcf770d621c54315805f0106092c7bec0e701793dde7bb8f7b9ea60a940d380d701aa033c064805f0bc617940fe8033006e06141db818916762df45b180e50106092c7374f798ca206ca7bbcf53054a3db40b48f3901aa033c02f8f770a66080c2858eab16bd3dde1528f6d01aa033c02f82030a163aac77b8b909edb07940b48f390352069c71c805f160a2c0c5858b131ea603947b58b070106092c05e862b0e2a1ac47b682a51eee2c442998ef716293dde06b80d5019e032402f85e3076e2c3c01b833306760814586850b1eeb0e1c1be4f738a1607fa7b8c4d508253db671c81a916263dac0d38b0b03ca2c147a98b0704962c0c072805f01063db277bc0d701aa178c77b4eb181aa03242f185e51c3207c47588b309ca7017c74e86f30cd607c400980071ca53a7602f86170c7e3a720f3c3f11c5d079610481e71c72069c2d685a103ca0b6c46341f79d1a07da7b7c18903693db605e83210c5a3da6383869e9ecf1c1c34f83209cd7032402f85e5026606cc0788f6683cf079c1048f6895db13541cdc0bd1cd606ea0f3ce391ede2b5c01e81a916263dac0d38b0b049e2c0c072805f01aa3db405e86290e4617e431387210ca2183c30d81691e7203242f2807103ce0e6c7438184873738e458180d70192178c01a80f101f60edc00c8aed16220e6c0c880989edf38e40d48b131ed6069c585824f1606039402f80d51eda02f431387210c1e3c14576803f041201c27b6c08300fe2c1c7ae8ad69ed70fb45874f69834e0354064805f0bc617941578f07166a0394038860f0c221c8439186270c6e18747b280b704922d6c7858f5d046e08e45718033012e3d9e0c481849ecb069c0d48b8100be3d9457c80f3026a11645bd4f65834e2cd407281a91702017c7828ae300fe0f9405e4f258bca3c927b1c0f701060c0c15781731e8e3a443234785803202f43c285f88ceb1bcc33a4f618b0e15e27afcb2d06062da2355c7150d551ade35186b69ebb021c2f185e5047e08ca7adc5870af93b2676480bc9eb318a405e4e27860602f471381729ba702f42098dd30c4d18ce01f805f01ca062c039863302213d5e0728b2e9eab03d40798b1b1c722c127a9c08b1e113d4677281b29e9b017c5978adf01ca06cc01e8f4d0cad3d3e18181729e97017c06f8f4a9e9b01cc38386149e97025c0398f499dc6187a7a3c0f702653d16181821a9e8717c45104f41883a12cc24e4f3f8106086a79ece2301f6068a79dc255046d3c262f185e51e113ce61598af100da0bc479bce390b5a16840ae8ef905a91a4e39286929e67017c07281b302663ca674886549e3b1c1c3394af19e522bc478e8ddd80ce01446ee4f2f8bd23cba78ecf1d156a3ccc197820d163d3cd622884c116553cce15985ad0b423ccc17882d49e673ca44ea8af08c4b1b2c35186249e6319d437986229e5f138c2604f2d829e2ad2794c2b305e23ca414c8b1e9e573bd444f4f29821a16b42cc829f0bc62662305c60b0d953c260e3825d046d0ace78e8f090565181633a80190de61812784c3191e120cc2793c25703f93c262f182f705fa266455381d312aa09c47874de19e122a9a5bbc0bd16ee01ca550ce6d037129ee0aa833093ab052c198460d8c1a1b52159cde10bc60acc4ea46e78e4a1b9a159c27f1e3a178c53d8aa70b860b8c7938999060a1a5438d8689056607640f78a9b154217bc28f8aa49e4f0bdc2cc85ad1e5129ee2f1883515123c742cc85ad0b42179479382dd05be17844cc848f092a0a7c53d84c11526046409184b3030a2caa794cb6b163e3be414f4f278bca0bf45b58b1f1e4b069c72f4f239d2219c2790c62f01793c7e5908e3916153c762f1891c9e372c2471c8b1e8d9f1c943674f1984fa0a6a78bc27d06093c561db8b7c9e2708dc5ad4f1180c6178c2f28e1903e23ac458e4f0f8bde2a92785c0890bc617947854f0d834e0cb2785c235046600cc06a8e229e1317c45494e39834a38e2782c0890bca3c12783c0890bca00f401f8ae315f23c1607d8195030918ce31987230c213c0e58e8533165113162628ab49d3f03dc76f4aff80c22d9c5af8e9f15fd3c0619c80189dff0fb45a64efd8bca06ac15e832c9df703ac7624ef981f6395a77bc51b0b0138c606180c91c613bd677a8ef715aa062c56d4ef7832206345784ef595e62c640c78adc9de71794178832c9de30874777c0bd0f0a19ba336c7210cd93bb60e1850d03f13bae0318e1903ee14345af4ee9817a3a3470c4ee78e2a199a772c6551dc71c543094ea78bca178c03e808101062c6c5a081a71d4d3b7676e8061026a11440dd84cd09822d5422c8b4c9dc314cc5a84edf80c202f4747813a9dbb03c407b8edc8d231c9c3484edd9cae2c6a76dc0d706593b665a8850d17153b5e391861c9dab2c6c769c50d164d3b462af8a889d9f1c8c3374e8d9d1a199a766c0631d5d3b2e0c680bd01323b2631387210c353b1e02b80ac9d8b021c02780a89d8717944fe4ebb8bd2399a2fbc03d1d1601d40f9860f002e17dc356837c9d5b0fac1f78b8a8c0f3aec757866b1d16181c56586b51d593aee5a883391d753b0635b860b817a182c3184e8b8cca19ac2fb86070c1e1ad474545ff8bfe3afe31580bc9d7b02f4313862b0bee17fc30786b11d173a2c03a4ebb817a0df43158eb98e2a1ac275bc66b0de6)) (q (ReplayFast.packedGroup 6 0x2e5410483eb1c7e14345c747fb87e2039c0f280d70192017c2f187fb1e722c6c5a48e851e0602f41db862b1daa2c9c199833b0e2a2c8c3588f749693079406a80c900be178c2f282371eba06f456d807f04123b4c71f47fb87e2039c02f8081017a189c390860f0ff63d5c59747fb87e2039c02f8081017a18ac38a86b116923aa431687070de2189c390861b01aa03242f185e51eaa12645b182331eba08e43fd8ae69eab135425c4ea981ae0354064805f0bc617941db803706660cec11b8b5d16823aa45af4b4981ce2d22754c50d1ee92d2606480d70bc621440d583f100be020405e862d0e0e1a7c5a483b7066618ac38a86b11eaa2cbc59c838b1d513d5631188510bd2137c2f180c901ae06ac1f8805f010202f431687070d3e2d241d983b90c4e1c8436085e51eaa0c0c7b5c4d513f13d565bd84d5071610325a4c5e31d623d545be485190a2079458086231626032406b85e30bca03545a48b07046e00dc1db8b1109322c1410485e91606137c26a89009c7f38fc0f94b4990a22d247c78b149693214458282490c462c4c7b581e51602178c5a48b111eab12642998a8896930794580808101ae032402f85e3076e2c3c199833b0a1a2c341c3837d0d621c5431580bd01ca2c0a311c851035a2c1410486228d3b16a42d085e30bca14744fd462390a206b4582869d035e2c2c12780d701aa017c2f1862303e6142c2c08b150a1a2c3a34ec0d50192178c2f281bd038608dc5834623835a21440f28b01160a06bc585824f0cd61bcc33387150d3a188c5a48b071d630c0c18f4b4983ca06b458080811606039406a80c90bc617941198f5d04721fec56b485181aa017c4288b491eaa093c15782091f223e0c06f8eb115ba199c7ae871516621a747bb4f83855e3e0a7c8c1e516313d564288b3501aa21445a480d70bc63e4c7aa824904a22cc459f8e4504e215f27aac1e516323d541558f909f27082c7c8c32f16651c960d78b348e1f1c9438785949eab017c758866b0de618fc7a34eff83860c0c76ec23904353a9e38a863b1e8d2d26597885183ca035c06a80c900be17a42f185e501ca3d540d78b4916362d5477f832f168a3e3c5ab8ea7168208dc7ae803715be06841db818d041a2d4424c88509d4f3a9c12680bd0c4e18ac39087150ca218ec76e4f8f81ae03547c6c5e31eb52d265a482ab035e03941978b751eae184c38a86551f1713540dd4b499692039402f8f471f1318dc7c3c7211edb183c7abc05f041201040384f5581ca079402f8f571eda2c847a386370e423d543078f85808201ca7b6cf571eda03947c1c24f0412394a7b6cf57026207940d880d500be2c6c5a38f471eda18ec56f87150d3a3d745a08f7b84963dde181831c9eaf04c40f281b101ca035402f8f5716362d1c04080f705522d147b68adf1eee06240c58af51c6208e47ae8b4104960c0c0ac804103822d4c10d86710cde1c5439186130c76194c039813508f606ea7bbcf6d15be079458d80e501aa017c7b283031eba2d027b6c1e51636020407280d50192017c2f185e5031a06cc7b2865706061c1c5a08621046608e401e80969ecb03dc0408e9d02e53d5e1578f131eaa01040f28b2101ee020407280d70192017c2f180730c1e1c842fa801906660edc5be833916f53c4e06a80c90bc617940de81c31e253d561c58b7a9d3b191c32287150e4618ec3298135036a39ae22884cd09811fee01e87fa969303940f280d701aa017c2f18209037e394c74e82510de62cb433581f515e7142c2c047fb831a025a0f2c0d701aa03242f185e5035207947b68f650ff62d545978b4916823c2c11b8239006600dc0c283b703122d440428f771eae06cc79986571eaa1c1c57a86211e0a025c56f47fb9eda06a471c8f531ef61fec1f28af28ff717a42d085ab01062cc45af845908e2137c26a87fa95e73dec7b681a91c722bcc7a98b310bd216842d584df08e22d7c26a845914e92bce0738f651eda069c02f8af3000a3c1c099824b1d252bce0738f7b1eca3db40d380d701aa033c064805f0bc617945798185006600d407883b7026618f4383862d0d6602f412581ff16fa142c7558b7a95e73dec7b681691e7206a40d38e3900be17a42d085e50b563e0c0738af3017a092c10b8b3509be11c45bd89ed89aa11644f64af39eca3db402f86270c561c8438a86510c7604cc0798e6b15ba3c145794f83831208ec06f8f7b1eca3db40d3805f012e187c30e87150e4618ec3148139017a11647bfc24b16f53dee7a98f651eda06a40d3805f17022cf45b380e50106092c7bd80bd0c4e18ac39087150ca218ec7354f7b83520f8c5c74f659eca06a415281e516aa3d4c5b381691e72035c06a80cf0192178c0fe80371dee0edc5cd853317293d960f280d701aa03242f185e51eca3d5c5978f7716922d047858237047200cc01b8185076e06245a880851cd21c8c30e80971eba2b7a5a4c1e51dfe3db40d38b471eae05a479c80d701aa017c2f18083049602f431587150d622d245a8853316ae16042858eab16993dde01e803f15be3c1457a4b4983ca3bfc7b680d70192017c2f183b7169a0ccc19d845906f60e1c5a44f6587ca3d4c7b681a71eee1ac435987150e0e18ac31e8f7b16b63d941268ef717053dee7bb86b10e2a18ac7a9805f1efe2cc40728f7b010a3bdc05e8f8184a6) (ReplayFast.packedGroup 6 0x2341fa83b3076e0ee41998877048e3b4a43bc5e70bc6020424c83ed1f7e02341fa83b30bd20edc19d83dd06660ee403481b101b6027c0b7838b1da6085c43b4fbf8362017c2f28b7d04ce3bf4073832d16e20a941648b5104923eee0e1820b1c87390c05e485780d206c42f485e70bc6215c04683f507663e9c1db8b5b0676099c58683dc90af05a42f485e70bc617945b18b7d0116097c78482331dfa2d445b8820b1eba09c40d083d910ae137c429840510993d5624c83031eaa2d7c5c58fa78bca022c2f18261046e00dc1fa83b69eab0c0c74ec3ed093202040d885e90bce178c4ee808d07ea0ecc1db83b906660cec1ee8e9d1da7020472cc0e70716396274ec247161b03b406d49dd80be2cec5b180e501163c241c58b510e4b093c05e8209008218ac77180748c0b16ac2d084711f7d06c607381b083cb017c02081c10c0a088a0d8c1e50e4a06c45934623860605e20d8c1b11d3a3b4c3928f65161a188c39281b1035e3dfc0f28f531d0a017c05e86290e4619bc4ee4e31801201ca4eecb7b060638c20d8c6231ea606c476987251efe00041268b5e8363188c3928af913ba07947a98e8500be02f40d8832f03561c940f286231ea63a1459c8b0f1f762dba0d8c6290e46191474281b11f4e05dc7aa830316f53d5631687070de22cc47aa8b669f4f3e9c5bd8fb98bca3ed618189f69f4f27547db4f9d8c6202f27a7c3030bc617947c84ea39626126458849dd93ba3a8c74ec1ad035e1c940f286231ea63a1402f8b39161e3d3c07b8e9c9eff3dfc7a98b5e9e9f2c3c5af8b7b01ee3d3a751cea31da61c947b2c3e717213a8e4ee81af0c463d4c7698ea31dbb3e047e24ea382de1c940f286231ea63a1402f80bd0c521c8c3378b0d1c63062459c818b031a2bec5728edd1c612c363118f530e4a2d7a4eec72503ca188c7a98e8500be2d7c57c89dd03623b4c000824d017a189c3908651161a3a8c0d98b3c9d472c343118f530e4a2d7c0f289dd03623b4c000824d15f21c940f286231ea63a1459c8e5b161d2c363928b8f03ca188c7a98e850e4a2be402f8b5f13ba06c47698001049a02f431587150c7605b40b785e90bca2c3c7d784b309be27e24eec6230e4a2be47a989dc9613017c05e862d0e0e1a7c18f4af987ca2e3a4eecb5f03562dec12581e51d0a017c05e862d0e0e1a7c5bd824b1d611c960f286231ea63a1402f8ed307c61c945968b1d1f4e093405e47259f821794392838b13b91c967e08ea31f6a017c57c8b09035e1c947b28b0a96133a8c1f18ed303ca188c7a98e8500be06c40008b09017a09347dc80f7160d2c2657c8f9d01ee2c3257ccea307c63b4c0b68af9035e3ee45844fc19f863a8c7da83e31da607943118f531d0a017c7e48fcb017a3f1c2d085ab08e206c47e080009f973a8c7da81e50c463d4c74286270c521c8439186510c8a05d407b8b0b160606bc58984d503693f267e18ea31f6a0f8c76981e50c463d4c742805f02e23e7405e8fb91f8f06bc7e2cb5b049a2e0a7dcc6231ea6079406b80c900be178c0d88001049a2c1c5b3845909323ebc5b1863d076e1c1c199833b0d660dec1c38b5c9f3b18ac38a863b0c4e1c843288ea31f6a06cc7dc4b0d9d460f8c31180d701aa033c06485e31626126458883b71f3a0cec5864ea39f6a0f8c76981e50c463d4c742805f026206ac77b8b5b1706093405e86290e461aec7e28ea316f93f160f286231ea63a141f1805f1f6a3b4c5c18b5b049a02f406b80d5019e03242f18b79876e3e7419d8b789f8705bc0b58af9035e3b4c57c80010356188c7a985a10b5611c45848fc1849a3efe5838b671f7b11645384b0995f206ac311832f1f6a0f8c0f28f531d0a017c05e86270c561c8438a860f0c763ee45848faf08b22dd47ddc20d1c6d2c2602f8b09008208340384fb980be3e5c5818f1588b204d257cc1891f6a0f8c76981e50c463d4c742805f16b62e0c59a824d0316063405e8af915c618a47188723047217e43378f149f4f0f8c769862303ca035c06a80cf0192178c7d383b71f3a0cec5914fb79662062c57b4fb5808207943118f531d0a0f8c02f8ed31f023ece05e86270e42183c1c580729f630ee42064edd83823b727d7c05f02693eb62858203054a0c727d5c02103fd3ea62d584b10b4211c42f289f713e2126422c8b109f4f188c7a981e51f4b3ce47d1cf0316593e8629983a69f3f06340d94f8184963e027cec62b0e2a1ac4199803700be0e1c7b9837c9f37092c5984f99876e2d8a6e9c4d51ba53e5e3928b3c9f2b3b8c3624f9380be116409a8df306fd3e4629989fe9f07092c1818015002e05e41cf82229d7b017c75e4f7588b23b7a78ac6231ea62d6c0f28e8501ae032402f85e30082070400c821d066614cc78a4ead9d5a2e441f48b969def2e040d68b0a9da73bdc311cf8f0c453aa61c584129c5f0c0c4f94851831a1354429462390a206ac31187fb8ff609441298b468ff72d5c1278b828c47039c31181e500be1fec5ab8b2d173638bc0408b49817a3e1c31347fb81ce21440d5862303ca1fec5aa8b8116562d245b383031d520fbc5c74ea996922d9c0e181e51656020406b80c900be178c05e86290c561c8c38a866f0d62088c2998b95076e2e3c199833b0a1a3dd45c34b4983ca2cac04080d701aa032402f85e30bca08dc01b81bd076e))) (q (q (ReplayFast.packedGroup 6 0x17c05e86270e421b0431587150d6202342f1838b0b0a2c36209840f09660ee41bd833307692bfe040830301ce2bfa584cf5506fe0ccc2598fb107692bfe0f3824b16112b9e59c84df1ed506e60dc84d5167127f60d98b2e93e30a9419641b983722ce2428cb0d076d17fe0d885a10bca16ac4fe85ff1ea62d7c5ad8263065a0a941648b0708e22cc407b84591e6605bc4f845ff8bfe09542ff802513fa212c0b881690bd2039c57387fb04a20cbc7ae8b4515be137c0d08b2f041a2142573c5e3011a179411b8037076a0ee4119823903ce020402f80bd0c4e1c8430d8eb0909700045c145ff93fa00940f3808100be2da45a08b5b04a2212c07385ff15cd212e0128b69168209445af8171011a178c06c884a95cf199c31d82510362179419682a51dd62bfc1058b071dfa2d624fec9fd04aa05c404685e313fa03641db833307660ee41238ed316bd27f601280e70c5e27f218fcf531f020c7a317cf5303ce020402f8f81017a18bc37987090c5a1c1c34f8b6915ce142c0358dd984060a9419049fd804a0c643fd85e302e202340f3808100be179405e86270e42186c4fe8dd9046608dc11c8037076a0ee4758cf5d1d623dce01e809a9d632b7c572838b1cb314341048ebc9bb300940f3808106321fec02f80bd0c5e1bcc3848b5f16821434573c5850ad527f604680810362178c2f28b69046608dc11c8037076a0ee46ec804101362baa42bcb970b5216842f289fc82e3009424c81e70102017c0738171048e02f431687070d3e09545b1885704b22df24fec51d1db227f20b8c49901ce00945cb81e7010206c402f85e51cb22d8c12680bd0c5618b438a87070c76199c34f81711baa2df419682a515cd375618185e90bca137c7b58b3a82e309340d885e516a205c45be832d054a375272cc05f0bc617940458f09046e2d440de825104123b6471f4dd580be38645c3c20b065e2dc242bc499172e05c61268eb0804b178c0b88025011a0fd41d983b7171e0ee4199833b170e0e1c12d83e301ce178c2be85810b06142c2078dd51ea9009612d8171004a215c5b385e30b02142c0b88b95036217947b98b81065a39645c78ee987c2017c19c8ee89ee7178c2c0850b07c2039c040805f049602f4314862b0e461c54322866f0d623e0c5c78f5580be3ba61c5837c90af178c2be81b10bca022c1198237005209ce13980da804b05c45ca80cd171e0ce41c580251702215c5b385e503620cb41c58171172a0ce41f0805f0bc639641be8ec78a163d8272cc2a5172a0f84073808100be1ac435987150e0e18ac31e80bd04922d54573c2c91e8e3a8a42bc1b10bca0cb415280e70102017c2f18f09046e2d540de8209008201d430787210bea00640b68ee8804b05c45c7838b0672031c06683e101ce0094040805f0bc61c945b3824b017a189c314862b0e421c8c38a86c10cde1ac41be850b0af2160c20783b9073a0eec1de821f170e2ba411c8ec68e4b017c784872516a9212e1d983b707720ccc769417184b605c23dcc6c1081d05c60d885e90bce178c4258171011a215a0b8c5e3109615f40128171093206c42f485e516fa21dc26f8b3b09aa1ee243bce03065e3972425c02502e2212c24c808107ea2e2c7df8fa8909712640d885e3109615f443b808d076e00ac70148778bc617945b1808b04e208ca425c1690bd2179406683f516c63c245a882091eba2b9c59d81a1031a212a0b8c1b10bd2179c2f18171011a0fd442bc3b3076e00ac7e1417182e2092c7aa8499004a020402f85e31d4603dc07383e5017a189c314862b0e421c8c38a86c10c8a19bc35881731ee60f9406680d3018e2e2c1c58e5910ee086a0b8c4990102178c0b88857011a0fd401583b69eab01a401281b10bd2179c2f1885704963d5404683f507660edc7e1c0db1f330cec07683dc9eab1264040805f0bc6039c1f280bd0c4e18ac39087150d821ac47aa8f738afa16042c1850b17160f94073805f0716104c259837e9eab020424c80e700be0f9405e862b0e2a1ac431487230cde191431387210c1e01a406680c717160e2c72c821b10ee05cc74ec00500e5396602f81bd002e070c1be8f7316a121de0c485e90bce08e443b80a9015e015c1e948778bd2179c2f283d915ce02544f44857893202040b88fa71d3a2d7a0b8c3e513ba2e2a012c16f02e2215c0128e5904ce21dc5c04e59962606c42f2887717020cb41528f3316792c3601580da804b009404085e31eaa02341fa83b3076e0ee41998b0d048e099c72c8b7a961b179c2f18f55011a0fd41d985e9076e0cec1ee802b03622c327c9cb5f160e0fb41c58f929eab009424c885702e205bc0d885e51d462df4133832d054a3ccc59d40258932178c2f283031eaa00a4012802b01a2034c11b8f9890af05c40b781b10bca01a442b88771702099c77e832d05922d54780cb75041606c413385e5065a0a9402f85e301ce3ba47e18b949dd302041f08f0116ce09247744f01872e05a42f485e71eba2ba41ec81a1077a213243bc0810bc617941818b6701163c241308fa7046e2d545ca81bd049e010402f80e707c202f431487230bf23c045c7485780d23d5443b8b7b04ce06c424c80810bc6215c7df8fc3811a0fd47e0c0db04ea15f27dfc3e51f7d215e0348f55093205bc42b487782de12640348f5507da215c04085e31f7e) (ReplayFast.packedGroup 6 0x6e604683b682db06c406c85e5043e00940dc8b7b065a0a941fb884b07be020402f816d1ea60b24303cb5f0c0e2c3a0b6c0250372087c5bd85e501b206c41978b6f065a0a941fb884b07e60f7c040805f169a0944105816d017a3a347754607849a3a620dcc21f004a0fdc42581b9049a0fcc1ef80d9010206c402f85e50c0e18745be832d05920a9474c8b108c3b0f7c040821f004a0fdc42581b9049a017c05e862b0e2a1ac431387210d820e2c19c837b08a2130426685850825181e10f802507ee212c0dc824d07160fcc1ef808100be01b430e89df16a23b645be8b870c0d277e01283f7043e212c2f185e50a66277a30ec21f004a0fdc42581b9049a0fcc1ef80d9010206c402f85e502de02f4313862b0e421c5432886b10cce27f40e1850d1dd207e44f88b7c837300941f983df018e0364066821f0362017c2f281b91ea62d8c5ad8339065a0a941648b31160e03dc7998133031206347db86370c7a2b8402a87210e0e02ac36086b30772375a0dcc21f004a0fdc42583f307be020402f85a90b42147430e8e6b1f8e3f145738b4104a206e27e3c5e90bce023c1de83d90bca27a230ec21f004a0fdc42583df018e036406980cd010206c402f816f1f8e18747e28ae7168209447388b309f8b087c01283f710960fcc1ef8ae11f8a2b7a7e3c21f004a0fdc42583f307be2d8c5a88fc584a205b230ec03d06720ef404c861f0c3a1c5439186b10d86375a7e1c2af1f7f14cc4d3421f81ce087a7ddc06b04ae036a5aecb6915ce2baa10fc21f16ba3eec01283f31ecb3bf47b24fbb87c62d7601281b1043e0fcc26384cd011a178c1db833b06660ecc1dc8b5d0496020402f80bd0c4e18ac39087150d821ac46eb8b851f630e442064f83811a178c1db833b00560ecc2f3825701b603b46f3421f843e0f8c5c583e1043d3c2677281ba843f2d7410f8f091e9e2e2a784c21f1e113dae12b8f8c9e1300945c8825b1e11079e04081e69e133aa47c68b909d530fdc5c8421f96ba092c040805f017a18ac38a86b10c521c8c33786270e421b0418180250362087c75484cb098e1144266838b06f60dfc00b82230abe104a754cb5d04963aa4181838b01b201ac040805f017a18b4383869f0c561c5435886270e42183c7588e3180be38c2769c4cd08253aa610f855d16ba0c0c2d485a10a3a3d3c735ced91d85087e5ae824b0102017c05e86270e421b0401281b10bc639ac12b821f172e0fdc2be84c70b061334754421f80d62d74125808100be02f431587150d6218a4391866f0c8a189c39086c1060600940d885e30bca3e0c1c58ee91bae0dec28583b9073a0ef42288fab0f7e087c2658239018e0fdc0568aea9cd700942f18e6b172e0fdc7694e6b96ba092c040805f017a18ac38a86b10c521c8c33786450c4e1c843608303004a3e0c0d8805f0716375c1bd839d08a2088c26581c307ee2d5a6ebc05f07160dec735840c96bb00947848b5d1bae3e9c1f18f649e933d2404d4dd787c62d7a5aec3f3011a178c1db80370bca3cec0d883f3098e133404685e3076e0cec19983b307722d7c5ae8f6b070e375a784cf0907ce3c24129808100be02f4315862d0e2a1c1c358869f1f623d4c5b18dd916bd3dae0d8805f1ed5376612b806b04a63ba42858dd89f633c24129816d1f753dae26584511ed506e605e862b0e2a1ac47d8416d8116020402f80bd0bc6179412a8ae7046608dc11c81bd02da2e2c31487230bf2189c390861b0102017c0dc8ae482db020402f80bd0c521c8c2fc86270e42186c0208fbf16a22b7c19c816c9f7f017c28682091c7d05b60b680969f77094c040805f017a18ac38a86b116c62d045af8fb18a1a3ba2784c0251eba2e5c1f08b6901163c2418c87fb0102017c05e8fad8c4e1c843078b6901163c247ab8b569f530abc7294f7387c60f845c54f6b87160dea7aec3f71dfb178c769c25b1eb5079e07b8171855e3b7a012c02502e22e3c0f380e7063e2e045c1cb9b049a0fbc04081b100be179405e862b0e2a18ec5c18b5504c60cb415282c91c873d1c5894b83849a0fbc4ff431f81ce02041818b8317362e3c1f7824d00be02f431387210c1e18ac38a86b11c8618b4383869f063d3ac67d68f549c872e6c5c783ef00be2d5428687259c620df20f3c02502e22e6c0f38b8f07de02045b380e70bfe1c945c04b8387162e3a392cb8f011a0e2c39241e781ce079a57fc50d13f52b9e12a8f5c83cf00940b88b9b172a0fac04081b100be17940f38b810bfe2d9c1268ae716aa098c19682a505923a647514ae7804a05c45cd85ff16ce09344ffc0810362017c2f28259065a0a941978fbb16e917fe04081b100be178c2f2808b1e12097c5aa8237065a09440de82a50412390a0f3c02502e22e6c0f38f531e9e2d9a1ccc223002605ca0f3c02502e22e6c1f5808100be094c05e86290e4619bc5aa81e716ce14cc18181c30445079e0b8802517360fac040805f04a602f404586290e4617e431387210c3605c4040805f0bc6179412a8f5d046608dc5748239037a06e601e8f73012e0e640b6c16d003105c6073802503ce02042ff817115fe212c126805f017a18ac38a86b10c4e1c8436081b90bc617a42f289ff15ce2c36046805f0bc60e2c584855f16192c261c5808d00be178c58441b9810209340b7805f017a189c39086510372)) (q (ReplayFast.packedGroup 6 0x79c0d882570bca0cb4164805f0c561c5431d8a6d162203dc78a4a6d8c561c5435886290e461aec1c581f703ce06c412b85e5065a0b2406380cd00d60094040805f0bc60ce4774837b0742142c22c83b9077a15e47d58ad7120309c4056462f8b56168423885e909be2cc458384d508b229b20fbc1f716f6079c7a981f7004a179448041f783ce3d4c0fb8edd004a020402f80bd0c5e18a439186bb16662e0442583f316fa0ce47e64b3383ce3d4c0fb8edd0102017c05e862d0e0e1a7c31587150d6218a439186450c5e095c035802516660c0c0bc80151d612cce7a98b6707e627fe31687070d3e18ac38a86b11ea63eb46ec8b628c5f0e2c0fb81e7004a02040d8805f017a189c31587210e2a183c358862f166627fc5b58b538082083403a4b33896216842d584711f7a2c2a317c08100be02f431487230c8a189c390860f0716009474e81e704ae18ba4ffc25700d60afc79382030066142c0a3845106fd07de0f38f53004a17940fb8b7b12033ed45af41f787ee079c7a9808100be07dc05e89010102017c0fb80bd07ee079c7a9802515da27fa57ac05f00f12bb62f484d51fa107de1fa81e704ae178c76381f693ff3e6c59a49019702092c5b341f78c561c5435886290e4619147748f551d3e2df20f3c1b103ce07dc2ffc3df07c62e1c57c41f783ee079c0d880250bd22e1c26f85ff12022cba2ffc2590632178c2ff8f5b1095184e313862b0e421c54307866700be27fa0fbc1f703ce184c0008b4d0bca09640d8832f065a0a94040805f04a202f4313862b0e421c54307866716de27fe1058071000e07c22ffc2510102017c05e862b0e2a199c57a8aed13fe17fc5b34af5836209642f2832d054a0cbc02f8b33041606fc0f84aed8102017c1288aec83ef184c1c581e7000200940fb8b2f15ea0fcc5a8833916a609345a08ae715be06347a64b5383ce2cbc12c81b1065e184c00080c7019a3974012808100be02f47388629031a1c8c56f86bb15ce3e845a04af5965e17a426f890196aa1ab626a8a8083ef06c40f382590bca0cb4152808100be0944286820903ee02f2309c1e707ee17a426f832f004a184c5c78b4d167224045b746138716079c2f483f709be16842d685e504b206c4197832d05ae009402f86ad16aa2cbc26a81bb028a1954536871508a6184c5a98073029a00fc57a46ad87160fdc0f385e504b206c41978e5d065a0a9402f86ad16ea2cf4780820b031a01e4574860f15ce1c845b3866516e3092470c46ad83ce17a41fb84df07ea09641978025074a1ab459d8b711203135410589008d5b3ba47c386ac9baf3e2c59849dd909639645a343a58bc63b1a0f3c3a503ce2d1c4ee80251bae3bf44258b7b1cb316a42d08fca9baf009404083f707e62dec4258b7d0a1a0ce47748fcd0d5e2e3639186ba83cf079c1d2c3df07c63d920f3c9dd074a3bf43fd81b10996114477e808100be02f431587150d622e1431487230d76189c39086c10c1e131c26685e3169a2e440f38b0f08c62e341ca840d0772375c5c58e2f811a0eca6ebc025010238bc1de8fa115ca2b9c5af4b8580be0e2c7e343a593ba0094040805f07ee0fcc3fd80bd0c4e18a431587210e461c5436086bb0d620e945a68b5116ae0ce47688dd6874b020402f80bd0c521c8c35d866f0c4e1c8430d83f301b2033401285e30bca39641c58ea917162e141d283a10a66002477f4e598102017c05e86290e461aec33786270e42183c1fb83f3004a39645c58b851c5e0e8272cc08100be02f431487230c8a189c390860f004a3a74040805f017a39647d64e9d86063a740bc4fd38bc61794045827304653f367d083a116b60ef45738ae293bb27747e64fd189be2a027e7c4d309713f360128b4d0412241a77fcb5f15ce08cc572823901352e1612780c7019a02041dc83bb077a2e145728ae700ae2d7c77f80ac9c5f017c004820900e9277601285a90b42277477e851d1c5e2d1c7e4884a9c5f277477e87fb07c6020402f8e2f01793b467d083bd1c632d045738ade9c5f0f8c1c58efd0c561c5435886290e461aec31387210d82183c01285e31c5e38c404683b3076e0ee4199840f1da23d52718c38b07c600940408e311eaa3b6428683a716aa2cbc2af8f709c5f17a426f80250bca2e6c59f8fad09aa38ba7e3c37b06fe0ccc19c821f1db22e5a4eec0250b5216844ee8b471f8e212c7e5c51d1f9314345434fc781b20f8c012808100be178c1fa8b7d06723f147638ee89f8b1abc35887230e2a1aec31583a1017a0ef41248f8595c62b9c5ad49dd87160f8c040805f13ba1fec05e86270e42183c51cc05f1f0905b602f816c93bb0fd41f180250102017c2f485e709be3f1405e824b049e27745aa8b41165e2b9c26a83d915be0ef451c4fc587ea03641f185e30c5218ac39187150c8a1ac474f8ec71ea93bae06985ad0b423bac0a3815305a53bae06c80cd0102178c2f2803301e203e411b817902ea0c0c7db4e9f804a020400a833902f20c0c4ee402581ce009274ccb5f161e093474f4e8f836216842f285ab04ca2dec19682c91cd712342364b87898e132c2f485ad0b42179412c832d09c60cbc23182d693fb02f4747813493bf02f4313862b0e421c5430786b102db01cc004837a804b00940d8816d098e277c26549f185920cb24efc5e90c3b1234271421f8bc6) (ReplayFast.packedGroup 6 0x7de7c080e707be009479c805f150e29b404180bd0c561c5431d81f700be143458a8af9855e04ca543c5a10b52147407383df0c6e2d443dcc7b9162105c671c85ad0b420b6c2d4851d0bca03642f180cd0362061c01982371f0203c401a838b01ce0f7c0128f3900be0fe41da83b90d7605c43028083017a189c39086c1081e103426a8a870abe2cfa35dc5a10b5214745cd8b55162614343dc41719f020e2c07380251e72017c35d8a6d010602f4313862b0e421c5436086b1081a2c342598b1502e22d5a536cb690a1a2d0235dc5a10b5214747c080e700be240404186ba92032d0458387b9855e27422fbc0e707be009479c805f165a094c2fb8f531d0a3c0c1f98b2b017a189c315862d0e421c5438386c10d621bc45868fce8bef009459682530716039c1ef8f390b52168428e8b1b0a1a17dc78183f30f722a1a2fbc02500be2b9c56d82090bed1ee60128b2d163614342d085a90a3a094c07383df00be0fe4595882f0d7702f4313862b0e421c5436086b116110e7e01281b10bd2179412d80e7073e2c840448e63030e009c07d87b9004a3c7c5908f0700be0f7c1fa83f716fa2e045bd833915f10e7e77e839f004a0f7c06980cd01ce096c0d8805f0bca29b45938083049638e40c380bd161e03c431587150c7604cc57d82af16990e7e01283f707ea0e7c2d085ab0d762ca45ca8e39162211c47de46bb96a63d4c1fb83df01a60334073825b0362017c2f286bb1c72061c01980f103fe142c77486370d66092c3838b67160e18f478a46bb96a63d4c01283df018e0334073825b0bc62c7412586bb0c6e0ee41dd83bd0a162c8c56d857900ae24025a9c02507ee0fd41ef80cd01ce096c0d885e516a62d444fb8b29172a093c0418b7896a70f7c066825b0362178c2f28b6f030e00cc11b8b5304962e0e1278b4096a7039c12d85e316a52dbe01283df01ce096c2f18b1b049e2d4e7638636873f039c12d8025036217a42f2839f164202247318187004e03ec3dc80251e3e2c847838f3900be0f7c1fa83f716fa2e045a98b7a93ff02247318187004e03ec3dccb6f01b50e7e0738efd07ee0fd41ef80d3019a27fc125808304b6017c05e862b0e2a18ec1cf87b915f700940d8805f0bca2c9c71c8187161e00cc0788133054a3c9a3dcc0250362017c2f287b916522e5471c8187162203c478a439f93fe020c12583df00be02f431487230bf20fd4066825b1706020c0128f390362017c2f28b27169a2e2c0c381c3073e03c407d8019007e2bea5c1c02507ee0fd41ef80cd036217943dc8b29172a2d445bcce39030e2c440788af7855e3dd24ffc25b004a06c42f485e501ce27fc7a98b1d02760224731818701f62bdc7dd8b6f81da068a57bc025163a38e458385e5011206c40c380fb15ee00fc79c805f07ea0fdc4fb8b6714da2d4e1cf8af987161164039837b150b39843074805804a06c42f185e516422d6c044880493ff3bf4073825b019a0fd44ff8a6d13ee093c1ef825b0f7129b601281b10bc61794593880516bd27fe01281b10bc6179458d8805168127de01281b10bc617945948b63100b3a940c347b9804a3ce41ce86bb810a0e2c02f85e30c6e02f428586270af21c842c187b88c6f017c0428ec11dd10c7e5a3884b0b5216842f1851d16f61434542402581ce00920fbcee116ad079e7758b64804b06c40f3802502770f7c1f183e115f2131c7c18b8a804b04ec0f382571ea602040d885e503ee0c6419682a505920c7c012863700021aec26584511d311aee040805f16ce2d4c1268e928c6f06c45c784cb1d1e131a012c31f03ee079c0d882570bca0cb416482a5063204ec7a980250bd2178c2588a6d09be212c2be8b3910ee188e26a8804863f00941c58a1a83ef04ec0f381f7063e3dac5bd8f53004a06c42f185e5171e131c5c88f8316be0c0c4fa86078a662e2a18fc08100be079c0fb8f7f017a181c5bd41f78276079c7a98025010206c402f838b03ee18dc76e80bd0c521c8c35d831f16b6212c5c08b83098e3e0c5be431f8c561c5435886290e4619140f38f53004a02040d8805f063e132c26384511f060dec4ff80150c450c7e18f8b668c6f3dac0f341f78276079c12b8f5300d60094040805f0bc607dc76e80bd0c521c8c35d860716b6212c5c18b7d011a2de2303c62d0e0e1bc40f38f53004a17944fb84b90606135459841f783ce095c7c6813b83ce095c7a980810362017c2f281f7065a0a94164813b0c6e181c0004b5380be390a536c08100be29b412680bd0c4e18ac39087150ca218ec7a38b5294db017c6eb8b071d4e195231bc05f07ee2e3c5878b3909aa3d1c317cf29037504ee0fb81e70362095c2f2832d05920a947a980250102017c1c58a6d000218bc5b783f30c6e093405e86270c5218ac39087230e2a194435d86b10c7604ec22884c1099a2e0c0dd8b3a97070ce47d0413b86f6005419c813b162118de0f381b104ae179419682c9054a0cbc7a9805f16b218dc5834b6f97062d9a317c0250102017c2d085ab096218bc238824d017a189c390865114e211645a9cf8b160529b61c581f703ce06c412b85e5065a0b24152832f00be0fdc5368b75162618de7a386370e42183c5a94a6d83ee079c0d882570bca0cb416483f71ea60094040805f0bc618bc53680bd1666085c5444b338bca27da536c3f503ee)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac75a8efd1eba0f7c238821316fa2d1c5bd8b8116160ce422c8499137223e40f7838103623f12109cf5d1dfa0c0c1ef8eb516663a8c10980f716a22e2c5ca81e715ed084e1ef84991d462d5459e80f7055e03a473d413b8b5a168416d8b5b16c62d0458382af160e16842d58f5d16be11c45b38459093226e2036c13b00da0ecc10d85a10b52147410985e90bc6179425b8b7d168e2dec42589dd0a1a14cc4fd816f1cce226225bc5a10b52147418184b716a22e2c5cb850d1d8512de2f483b7098e132c23184e2876f0c0c2f185e51f22061c5cd43b39f462bc210dc13b00da086c5be830310ad086e2d0806d0b523a1409d82130a3a01e42f185e504362d1c5bd884b0a1a14cc18f89fb02de3aec44c421b86063ad47a783df018e2d5c59f81c301d202f431487230c8a19bc10d82391c6605cc07a8e74842700942d485a10bc6179455c8ac115962b4418185330a3a2bfc564406d80f2084c58c80e900da3bf2109cefd027601e41fb806d0362079c0c380e91679079e0748b3a836303a459a418789323ee20b8c02501d22ada09dc13b1d0a2cc45b18b6907d62d0403180791c6a2da41f58b4100c6009455d862b0e2a1ac45af833914da0df41c4815116c904ee12d8025157603bc58e8b6300d201e42f48b3101d201b47ae80db09be2d9c24c862280f301e41258249168d01e65c18b5a80db3ad41fb83df1d0a02f403683f7004a0cc4796802500f20094181814f098a2cca03cc14f158101b631687070de218a4391864507be2d6c5b18b1d16be2d9c598849909aa12dc228845303cd00960b8806d01ce01e40d885e504c60cb416482a51ea602340128e63030e0ecc4fb818901e20fd4360824d000100960d8806d02e2039c03c82630bca0cb416482a51ea601ac2f1808d004a3ce402f8b271d0a2c74580813b0716084c05e824d042e2cb43028fc08427017c313862b0e421c54307863b1d3601ca03cc06d011a05c401281b100be16b42d085e504b20cb419782a505ae04c471c8f1b16362c9c105838b00f2183c39086651e2209241288b1d1f4e2cb2036c0e702e20edc0d885e504c60cb416482bb1ea617fc2f28213036205c4196806d1e6d084e2f281710362009479c85e312022c7410b82130c0a15f443b82710ef1181658c8b010bd216842f285ab07ee2cac23884df13da2c9a2ffc3b70bfe0ece2f280890362061c07880331cc606240b88263065a0b241528f5300d6017c4fb86c1018e0f7c0418e71017a0ecc58145ff82e20edc0d885e504c60cb41648f53004a2ca47428b01036205c42f2832d054a009402f8b1907c202f4313862b0e421c54328863b037604e426684d51e690ede07383b68bef17fc79243b782e206c42d685a10bca0edc123832d0bee38e42ffc32f05ad17de0b880b7004a2ca458d8249163a2b9c7228adb047201047ab83bd1e910ede0b880250362017c2d685a10bca0964196832f054a0b5c0988e391e362ca458d80850c2617fc05e43b380be18ac38a863b1cf10e7e5438b1483ef132c73584c682e3009479c81b100be178c2f2839f02e22c844258089030e3c1c01a81f7010609342998b7d076e2dec1ef80e71f6507de0b8880504aa2d6a0b8c39f036217a42f385e302e207dc7a9825713ee240404683b3076e3e647dd41f782e200940d885e30bca17dc0fb808d076e2c9c01a818683ef17dc1cf87fb02e2009479c81b103ee27dc12a8b910c0e2d8c2f280890362061c0788e39004a3ce402f808507d614cc5a08b07055e04cc31e87070c5a02f40728b308bef0e7c3fd8171004a06c402f85e30bca17dc26584510c0a02341db8037006a0ccc7118b2d16363b541f783810d6a1bcc3358f3b004a017c58e82091d5d18160b881b10bee132c22884c7073e1fec2d085ab0c0a38e473546059d5a009402f8b2d16362ca4286833907021ad40df82090de619ac0f945f78b420e7c2d4851d0ff605c401281b100be178c2fb808d076e00d4199833b1c462c8c5968ed5070e0fbc1be882f0d621c543158f7c8bef0e7c75680250ff605c479c81b100be16b42d085e501ce27fc0448e39030e27dc16d80f104aa181435d8083017a18ac38a86b10c762e142fb84591d1127fe0738ead004a2cb458d8b290a1a18da4fbc5e90bca27fa480c0251f491c960418ede8d832c1c7998b308c0b16842d4851d14da24020b8c3df01a603341cf81b100be179407381710c0a3d4c7c081f71c72061c01980f116be2c3c04180bd1e4e18ac1528e968c0b05c41cf87fb01ce0f7c06c80cd0362017c2f185e503ee38e40c3803301e208dc5af8b4d161e020c1578e7a8bef017c58a8af916ad07de0128b2682e3036406980cd073e06c42f185e50bee061c01980fb046e3e040b881ff0a1607dc1f9838b01ce0f7c06c80cd00be18dc4fb8afd010600fc5bb41f7873e17dc71c817101a6179406681b1030e00cc06c81ff1e4e0a9428585e3046e3e041c580e707be017c0fb8605010602f4313862b0e421c5430786b10e4907de1fc85e501b2178c06681b10bee061c01982371f0203c471c80e707be017c0fb8083017a189c31587210e2a1b04358863b161204cc58941f78bca03642f180cd036217dc0c38033046e38e40788f9316cd05c62f280d90bc603340d88187006608dc0788e390b5a168416d817107e607da543c533160d) (ReplayFast.packedGroup 6 0x38e42d5816905660edc0ad846b0bca02240c285e909be0e9459d8b1117262e54268845514e90e960c48f531c72079c76e839f00c20e941f0808501d239ba1dbc0791ea600945658abb03ce14cc56843a5966214cc59f42db8bfe2d9a0d8c5e30bca3cea03cc06d074a2df40128ac1011217a42f185e50c5a021459a81691e3e2d1c71c86290b5a168416d82b300f22d6c299884b04b606c41f080bd0c4e18ac39087150ca218ec333869f16d60aac1db469f804a2b040ad8b7f0d3b135c0dd466f81e63a0a316cae704aa08dc019818514f6068a1d2c06d1c7216b42d082db06620e94332862c8cd7161c13b466581de39fa316c5e9074a05540778067011217940d18185003e01ea314c06100c62c121dbc13300c6178c07880131c4607e406b8af2874b05a41598e390112009455c8acb156e2acc031824f010a0abc0c38ad107d614cc55d8f0b15ce08e455580e1008e04ec1ce89c6830f021403180250bc6179412d817107c202f431587150cce061c0fc81bd038608dc55d418784b60e92036c18700da3d4c1d981e784ae178c28d8f60830f079c5be806d1ea62d6c0c3884b0a66009456080ef166a01ac1db41e78c5219940128acb00da061c5cb8f5316c63b7474281e707ce18b405e466580ca2e2a314c18700da18a43328f4f1cf919967a980e9166118a60368f531d0a061c3148edd0cca0c0c31685e30bca3ab405e80650f7a14cc5c8462d8c5a1c1c34f80ef00d63ddc152807b00423c9a332cf531dba2da41f58f530cca0cc432b87070c5a02f40a78061160d19967a98b3114f63edc0d946299ea600945688f4f1575061e0c3806d04ae178c1fb8f5a842703a40718adc830f061c5be8b8109322e045768b34830f01b47a98187172a37545b1418780da084c7a98e85030e2cf407483e11f02178c2f2818717362d9c181853303821ef4311ceef0445061e2f484df0932061c3568b30842701b47a982130b0e03bc12b8f5300d6179c13b8e2b0489084e0128abb0606084a302c08b1b9917fe2998b9a83ef18b405e406d8bc6179403680c901aa07dc5908b2916360214031824f1f1e0ecc5968ae704660fac56d8239008e0ef409d80e116310ede7158b7d0bd2179c2f18ae307b206841de818d11050c7e0318f62842717a426f80250bca13145678ab709aa27ca0fbc08100da035c75a8efd1d5a1fec0fb8b7d168e212c5bd8f13067214341098b0b01ee0c7c2998f85008e00642fc87230c521abc05e8eab01c23e5a18fc213161616b42d082db168e035c77e884b16f614340128ac10b5214742f485e30bca0c7c4fd89cf02de0aac44c8b6b02aa067a109cb4701ae3bf44258b7b0a1a16842d4851d0bd204c477b8b3509320c7c2998b5b1f0a2b9c0c681a1112107de2d0806d01ae3bf42d4851d0b5a07dc5a88b971db2084c16d87b8842717a40d68b3b09be2e5426a8a9083ef01b406b8efd0ff616842d4851d0b5a0edc16d81f7011e2b9c30282130bfe3d3c71845ff855e17fc1818b068427178c2f2821306063efa302c5a10b52147475680810bca2d5c58a8b91167e3d7c15780f701d2269476f8379133d07de2d085a90a3a3ab475a85e90bce0f640d081f70c0a2b7c59783bd031a221a302c5e70bd20f6433586650c4507de2f28b57162a2bac0fb82af077a0c0c4d043b780da035c77e81ad0c0a0eda10dc3bd01c63b2a0fbc08116ba2cfc1de80e3008e3b2a036c0250bc61794036808b04aa08dc0fb866f156907de2f2806d0bc6022c12a8237004a07dc3378ac083ef020410d85e500da178c0458255046e08cc11c8ae703ee19be07784b683ef0094565802515a20fac55c806303ed19ae2f385e907b20abc56b8b0f077a143452046238bc6188c4e146658a1a2b941de89b08c47273c1ce89ae8c2717bc5454605829e0cc21dbc5a10b5214740128ab915a22b242628fc88437179403685e30116095411b8ae7004a17a42d685a10bce16ac1ec860507ee0edc5958b2716422ca455a8b1b15b6086c1de82db160211c4157845913590ede036860507ee179c2f48ae707b217942f1808b04aa08dc10780250b4216ac1db8ac116fa3e145c08b7b04360ef424c8b0b08e2181e22c8a348c0b17942f1808b04aa08dc0148fd30af90ede04085e300da022c12a85e5046608e45738eb51ee60edc77e80c70bca178c0458255046e12de014802100f50ede01281f71595086e01980290b5a16842d5814f05a6051c0a8846683ef009455c8aab049e011c1de80e302773b2404d406d843604ec1d985ad0b4201b416d80250b52178c2d5851d03ee2b045be8b4716f6212c585850d0a660c7c4e7849905562e045b5815b08da3cba0fbc5a1027616a428e821b076616b403682db0bca0c0c0fb8b5116222e5c76c82af134907de10d813b076616b42d0806d05b60edc25b85a10b5607da2ffc5e30bca0abc5878b15073e2bfa25bc3030bc6179425b89f5134614cc3028b56896f0c0c25b85ff0c0a3d3c5ab4605855e2c3c58a839f0a1a1a722ffc0c701a617a42f385e30bca269c1ce89a11c560f6225bc0250bc6179455c8ab31f862b4210dc13b0b5a168403682db16b62d0458382af042716a42d08b5f0a3a29b44e8413b8b5a168403682db02762c8458d8b01055e16842d58f5d164e11c45958459138104ee036813b0b5a168416d80791d0a)) (q (ReplayFast.packedGroup 6 0x4d60308134826f018409b413980c204e21d0c0850741026603f8098813b01fc04e42238106088a1d3c085074d1b8e38d87108dbb1c6c36e46898e361a222fec7150bf91ae638a86e28cbf1c5432f46358e2a18d22fac7210be91a9639086b88d331a9434c46858d4a1a1233cc6a50cf1193e352864e8dab1bdc36a46bf8dee1afa326c6f70c991c0638587028dfb1c2c38046f58e161bf2304c7270c111a8e35186f48d971a8c36546f38de61c22331c6f30cc51bc638386f08d1f1c1c34746578e0e195a2fcc7230bf11aa639186a88cbb1c8c32e45958e261652304c70d0b29006630480188c03180400c45fd8bfa00622fcc5f9003117d62fa80188c8b039402f864490cb018c5b8485781ee3a52426c06b1e4d20160458dfa8ff7022c6fe43af811a0eba058c087016102b604380ac854316f415041fd80d607f21d8c08d07610ed604683b48a87178c2a1420580d60812100c06b040107fe03581fe840701ac1014237811608da117c08b045d08c604582308467022c1194235811608d2189c5e50625112e2dd844a8a8f178c2a3414780d2051a055c087015502a604380a8815f021c05745098b721422227c5bb089d11262dd8448889b16ec22645458bc615122a0c5e30a810a7e2de829e854716f4151429d8b7a0a722f0c5b70bc10c562f283148623179418844278112109a0c0c089030105fe044817e830b02240c2407b872e01ea0d8c08b03611ef62de8dee8f7300945684779804a2b3a3a4c02515991cf60128aca8e6f009456446c1804a2b1235ec025157d1aee0128aba8d63009455c46ad804a2ada350c025156519de0128aae8ccf00945554649804a2ad2322cf5100e1190e04080f5031605ca27ec4fd007118f62a685ec8c771c2c33b46318aae17b2316c62d031a062c62d462d990a063c661446b8cce1c54235462b9a9a062c66a421381060c0c10981728c5306cc1ccc0830cae194c38387230ce619141cc45ff9e5206ca2fbc6710e2a18ec1d945998ab60f4a235c08301d6195433881b3043a062411c8ec48767018c1578f46873f0ffc0da42db81ea328a159c18d1a89084e11182119e3a19220c3c6f30d4104ce1558e52817b02f467a82a91add02f615782a719f501ee03685ad0b4201ec71c85f680f701b405e8e291c5a09642f2832d0266391406481b1004202140d581af15ce08e403d80250bfe2aca099c0bd0266061c108806d065e09642f2832d0356178c4e28213009e38b4714807a842700945598abf05562ae2108c13315e201b412c85e5017a0cb40d58629035e0cbc01285e90b3216842f184c51d4612645aa8b7516ce09241558f47134e18f40b7870710de19a40cf81231c32055c4b285e105ca274a0c3c13315e201b412c80bd065e17a42f181a1151201b42f2832d035e06ac2f18ea309322d545ba82b3055621ba099c06d04b2179405e832d035e04cc108862b076504ce03680bd065e09642f2832d019206ac0998187035e17a42d085ab0426067c0ab846b0c5600041cf82db0a662d045ac8b65055611544dc462b80da09642f28f8f0659084e19782590bca0cb406481ab0266035c71485e31d8a09c42be8001073e14cc5a08b590556081c460421189323e3c16d418780da09642f280bd065a061c7c783b2830f02f42f4806d0342061c12c85e5065a035c2f1862b0a6608442be8271042518ae3218b3085672cf40c68ae884272ccc10a894c830f01b412c85e5065a06bc0d5832f0bd2179c1ce8ea309322cf45aa8b7515d20aac0c683d910d904ce0128ab3157e2ae415582b2817b17a42cc85ad0b42178c31382d7030e02f457381a1029204cc77a8151028a1784797889f0b5a166414e8893073a084c4328885109a0b9458f421389320e745aa8b75040e213205ec1870b4216b431382d7042602f42f481a10bc60524795421380da39740778e2a817b01b42d085e90b52179c0d080bd1eba147400083b30a662d045988ae116be06342868891073a0f6444040bd8bd206840c385a10b5a189c16b85e7017a2c645958adb07b2137c26a83bd0c5621fa05ec5e900da06840c382590b4216b431382d7017a084c3168b3c842717a40d082130c5b12643a4862b82923bd2109c0cd0bc62d9c16d862b15d102f6036818701de16842d6862705ae06ac72e8259010a036c1ef862d165e2cf45988add00c6092424c8213167202f41de83390c620e8434fc6a30d7918b603681870b4216b431382d703563974316806d0b4216b431382d70356096472e818701de17a40d080850bca190c1098eb502923bd443982171ce1190e2f485e715c206341ec83bd10f918b612c80ef010a12645aa8b6715d2018c124818d01c239c20c3c627004a17a455a8abf156e2ae40c38ae703422aac103818d10b5061e0128ab900c601b412c85a10b5a189c16b81ab1cba0a940428abb049218b4321808701da061c06d800107be05c456480bd1d1a3bb2321c025156e2ad42f485e70bc60684555818d07b20ef4441462d804a2aec55a8ab70bd2178c1598533010e033456881a1155618ae2be818d04e21cf439b4627865e01b22ffc025156a2adc2628aab01ee011c0c680e1012e05d41dbc61b074b1c8432142b3804a2ae455d82490a66061c56841338bd2179c1ec407981e604ca036c33100da01e403582f11e4e00cc71181a90b42) (ReplayFast.packedGroup 6 0x7dc0c4888286eb019c0d58259010e036c1ef804f0492070c041806304423c840c486750c52087411c80ad095a23040cf432186420cbc64a820711f10c86197837506420e6432c808700ce096412480830bfe06bc23582071b5919661038d4c8bff0924041806301b60f7c75f8e9113ee39c46a64321865e096412481c300c606241598221047206bc10e86711d220c841ccc20719f50c8607b89f706410dd6043806704b20924041806306ea17fc67686291cde06bc1cc45ff865e021c03382590bfd18a6124808300c639c22ffc2490106018c44c8d4d1ce206bc6d6846b87ca396a1bac32f04b209240e1808300c606241598221047206bc10e86711d9e3a447ac837507330f94685437581ee2264190c1351a9a36b422a818b1b56055c66a422180ce020c0438efb01b6084611c83df1de105de0b582490386020c031817701de03b45f58c2b17ee2ebc181818d073208441118221036a0014767861b1eb20ff404c417782d609240bb8d2f17d634641ba8c7508d633a41908191029232ca2fbc68f0cc111ae1ba8c751a32018c157846b196606442ff807888d73464124808300c6055c69d8d3509ae0f8c1cd42e990ca19a46f886570d1e04e40dd847d05d10dd668c824906ea06242358ce90643053c69682a7036619640c3832088d734641578375031209240e185f719660554696820708d517de12481c300c601e402580f30c7218fc7238ecf1c82044410e81d310c90dd612481c31df608e410e86711d223b9c1ba8ce9029e34b4153862886eb018c157807910ca32cc10381551a5905de0b5817706ea092443e44b59c8e39a21bac08f0492070c0c6862d17ee354418182230ce23a441d9814919d9079612d866a82ef05ac12481c30106018c0f2837518562ebc5fb8303063e021c1cc822317ae06d43398ecf00d2180c7ac817707be12d462081ad01b630e412d83ef18850dd60b581c31cfe325c109831f01ea319c0a48c5a83cb05ac12481c30106018c0f2837518562ebc1818087044619c47678e911eb20ecc1ef8bd700d2036c0d683e518810dd612481c306ea062412481c30106018c77d8239043a19c47678e911eb217dc033808707be036c0e1824903123bec11c821d0ce23a441d98881035a05241f28ce303163572440c3e31a0917de6a8818b19b205240aa85f68c53081c43245f79a0227dc6cd41e582d609240e1825b03ca30ac5d78bf706060acc0c5822304862f1433883150a8a3a4446883b3040e2f5c0a58c1e86eb0dd464b41e584b609240e180631cfe07921bac62d0606052411185f718cd0ace0c48efb01522fdc02a818b178907960418c97193a0c0c1f3862282d7348c55d8c0702d632346a282b301be00f40d986551dc607921a6c24d1d7d0796440807282d72aec603816b03ca08341978d6e83cb348c6b18d451aee079455d8c0701ca18a20f2c16b1576301c1068d6f065e03b40c48d231a8a062c6658055015208e455d8c0701ca05ac1068d6f0082358c0e0805f010235dc12583030e1219c47678ee31eb201cc0f280f7069907966b181e506ea35fa1a6c14b19e905ae55d8c071a46358c6a2816b00821912110c30304960e9433681730026088a0b5c0e501da017c04081890316332c02a81c1008202a405580710472183c308866d0cba08840ef816f02d617d41218b51169e17b425483cf11d60d346be4173860605ca55dcd631a4619946468d45031a038455b462984960c0c3144ab9864e036a55bc047047639cc04b4ab584ee02b42a98dce956706bc4f94aaf89ee151a555c4d7081902f633981491ed202f47bd4a87866a0dea53dc56f01b529b62a78244948303e40a34a35836a0264329ced70ca527fe01e818d0c8927ee0a68d9293ef0aac42b49a387ee268a4fac2cd058a16d24f9c2671bd527b6278854680770204031803b00aa015c0388ccf1b1a184407a81bf0532391c32e85f9022a0d340f049dd8c6a187a4e9c5490a8d273e0a4862c938b0e5426b8af513873b940da49019202219243ec23b10f927061e08098937300f403849af826a39540fc46019be218024d6c5b70bd904de22c8136934f10c408949a5831204ba4d1c2670afd268615282ff065908460b982110445267e25485ec92cb0cd41be49018cd21a3c17348f9992a226463348c182aa052444fcd4d19da226615582d891233d4403948838cae06ca440c38b1afd1c860e080410e4121fe0c5803f0c8921f602381c1012e3cc410e487784723bec05684ad033d21ce328886f89ae06d2436c33f067a16d2393c0711ca2215a1e8c3d10bd91c8e343867a8e43087439086708cbf070414c821d03ba197c33847219dc601c238dcee710c91c563388e9110ad11ae23588648e2703d410942d990ca19a46f8885685a30b442d382d88e233adc1be413b80fe04ea386c0631c7d079604181e48c6f0fa431b470b80ca3a2a109c24b04251c260418f448e0f039c7d8470387ca3dc2319c0f50c651bde03f8f4a898b0f8c7aa4025804a131203ac05f00e901c602f807080ef017c03b407380be01ca0b9c08102e507c603181f0813701fc04d42218106088210ec083043905d6040817482f302040bc437d80ca0df204bc07f012d0e8e04283a286f701941bd438180ca0e021bfc06506fd05de040817683eb018c0fa41f980c607e20f9c06303e5))) (q (q (ReplayFast.packedGroup 6 0x140c2c8843291d70bdc15148d18baa0b52460c4230895227e1b185088e3b1c7478c489984520c5a441c4f10a81220637486d1086909ce27a84f3007109ae135827290fb124426e4877821e064a439c2290a851c860ac819e8e3708a4188471384fa0c1a29cc4e90a7119ce20b84a08cdf097c1868f0c8cd7018c35a8eb91c823afc00781f28cc302141f58eb28cbf12b470080db010e068232cc0570155194e71781b90676379a316c37d150a01d2315c4f70a81061e0c3831c8c53129c0d1462380860e1c1be85ff950a01ca27ecc9d0a1a326a235c46b17ee037c642446b81ca03845d743b3894a060400f80aa873f013c0554375834a04040bf4097812e194c0da431f81de014e0298dda85d30abc74a42db8a9627b2159c4ff09f9084e1f283e31b7d06ce25585ec82ef020c1258e2682e7020c12583030c4502f625283d2807702f401d80e91a8d05ae436836a817b00ec073803b017a03a468c40bd807605ac05e81b302ee0554109814902aa05ca0d9c1b301d2038c64241b382ee0cbc0d9821381d219620d9c0dd01660cbc074804f1986353402588770cbd05ce074889e817b05cc0b581c3007602cc05e8c2b0606088c3398f6903660b6c60f41b382960ba205ec1550566070c0598303017a088a0bbc0e917ed05ce0b581c3007602cc06e817302ee06cc15981c30606084c11180f50ce633547b482db854e3dea0d9c14f03660ace0748d508367070c18f82db042505de6158713178905ce0e182b302e60c0c11186711d220ecc0bb81b3029e0dd40c5865886eb081c66a42e9838630ac5eb830307663c8c11142b38566070c0b98303044619c47738865054e18aa159c1c30c5a0acc11c821d0ce23a440b983b302ee053c0d9cbc503162fda0bbcced0316328a0b9ccd90316354201dc17302d605dc0d982e9199e34941978d8904160dd4648803d00e2183c73289f719ee00ec6a389c513f50dd601d832f1b120964692808701da351c7ab808100c6183c30a8ee31cca195c4fb81b519ee01a40d5821107be3afc1288d9713e613546ca403b9a4a062401d8375192100ee1748ccf065e36241058d2516c62d84076803b015202ac11c8243037e01047ab860f0c22399432e89f703ba33dc14b80f9133e04ba174cd25065e362410582e8836705dc0b9816b1b16093c0d98d8904160a9c1bb41b382e605ac0bb82091b16093c6928fa919ee0ba40d94377837e3d5c72781f085d321fc6a341b38296333a0bbc17302d605dc174832f03650dd60c68d4685d330541978d891a4a0ba40a48ccf1a8e03d4025829903163932174cd8919ee0aac4fb8e650ca230543378d47199e06ec0ab84d71b250a0e141829c8367081c6c4417782e605ac60a8d8b066234940aa8ccf029e33dc0ad8d470766364c0c58e6510e505ce0b5817702e606cc1748c7506ea00f412c8249038601c430785fb0cda219411182a505fe0cbc69682ab06ee33a2174c1b305d20dd6105832f1a590ba60d9832f1a5a03b404382591eda092404180630bf63acc43283df0556084467441b38492018c1ba82e904160cbc64a8083036607dc32b8f9f1a9906ce01e8d4d031a06cc32a8ee300e60ffc1fd8a3485d30dd4174432187ca3aca174c32f03860924174822305fe09647ab860f0bf62194152832106ef06ac1964321849223e44ff832086eb082412c808701da092403180831eae183c75983df0422070c336821d0472185432b8e65065e0c841bb887f06e90dde07680551d0e02a2190cced02663532108c0690356036a0b9c17702e605ac124808300c63d5c3078eb307c634d20b9c17702d608440768173192e35441248063031a020c7bc8eb307c636ca0b9c2490386020c0318303044619c43398ecf05d23b8c74886030cae3d6410583b306ee05cc00280f500e60c84235814b073e3532235c39f19d90dde316837718ce063467643fd8c321b2c209421182ee05ac104821086ef052c64a818d1a990c861cf8cc2842305ac0bb82490386020c031821105d2088c1818c97007a01c430786110c2a3acc76b86571aa2063404c83fd03690ba6124808300c619c47678ee31dce3d640388af51d9a00f41bb8c9a842305ac0bb82e9049208446a8887f19b2015405481890492020c03181b30caa19447718ee71d662bd476683771b650ba612481c30606088c33882219dc63d5a108c2390e4105de0b5817704222fac1748ce9029e34b410382e919d206ac077806704b209240e180631a32052465983210c5206240c8822118e90c866598d19010e31d40ce81910e690ba6174832f040e34b2174c2e9065e346469681b305561c6c32a42e983120c8463a832f1a3234b40c882ab19660ba40ab8d3a864303bc12c82490386020c03182211df606bc11c8d3d043a3b3c1f28f588423084407780ed175e2fdc0c680ef17ee092404180630366194475983e3187108461908bf7049211ac5eb81ab00d209641088baf031a21f2108c2490386020c03180870c52036c10882b288d7096412481c30106018c1978c1f13ee18e46f88ecf03ee087411c82770b0e0f9c62143218642092443e808f0c5a0e660288dda86eb328c4fb8cd486430c841ba8399065e081c64a439986ea32140d5806704b2273c3148149033a1cd21bac1ab00ce096412481c30106018c043814f01b60f7c1ba86590442) (ReplayFast.packedGroup 6 0x1fac407848f06a61fe420a84370da61b3437a86d90a06162c1c5876b183520b640b882d10022cc620a8e1f1c122afa597c0d3019e1322595c38b07223672591c06900ce05723b5c0d301a2033c03580670056006c2648c3d181230d41b785210a4a15fc62382070ed52c8606980cf00ce0e0c58fc4c918792c6658c838b0722337258cc06717860e0c5e0476b8a1a1daa58bc02b0036141c1b74b15881a17cc2074b0b8ab217b23b0c067188a0e2c6e1435796220d5c0358067188a361c6e1838b04121d621abc35705ba172e034806702c90d5e03580691c360d5c17e8b0b1ae617846d38cfd0b96115c3b04623866a188a589c06b00ce0e241ca8c049623034c06784c6961f01a4211846c961b1aa41ac47a58b9e17823b0c7ff0f4a07bc3b04b0b81a6033c2e684c896130de45ea4b07895612b41b54b059c1210ca581c5591603271414e4aff80ce082460e416d8c2a1acc1c5816c83e71c2c0f948f985160c4a1dbc0e3031e12644e083b711f12bf619a838506f52bbe12881f28feb09740e382410fea20124f8c26313e12b661e48aaf86760eba47cc0f5031e05d241ec047049a070411d85fd0ce2087241ac1c903f905e624c817890630d0c2da480d818202fc19d805900711fb612481f88f8301a4033815e8f5301ac0ff802f01b51e9e2f285ec8f47108c2ea85b48f270d4c2c7c4e90a0516362c6858f10191e4625384de8f130d44281476386a623e208fc289023e0a823aec08d01162aba3abcd5f1ade14cc6ba4751810e022c39dc55904891ce624985e08e6b129439a4689892a1782300c60100f101f603e80cb01921a2239ac08d010e15341ec472386aa16562ca86f78daa10ca1f5c6d50b290ad62a885ec843712b41ec4155997632ac0c68c5280fb0bf4422807d02a907563d3868282ab1fb43c4413184f60a6a03ec7c105fa211409880870116022441a86f7056a01f439a8791106212a43b1875d02de0254635407d819600bc0fe8239017e0234043807d011607540e9872302aa1ce46778d63191201840f2832f1ace358469f83eb04a6086a39cc087011608245e78ba7065e303c5f782af031a1cea0aac15505ee1e4439c4723817e007404580891a3a08246ed8be2856b1bdc2f5813105fa211441a80cb005e07f411c80bf011a022c10a832f056a07942a242b58f521d443d182b51062128c39142b5810e02243c982b48def0bf44228835107a032c11c80bf04ee1bdc2a882f70eae074c0ed87688eaf1d5c0eb87968feb152413b479181161fd43c8818d031e32e23c8c7f5010e022c628818b18f51bde2f685bd0dee2bbc56c879103a61d8a577c5bd0e72074c39a4ad9810e02240b78ad915de064458b483d81960324046832d00d91e8e3d18750906b1eb42f8881e906300b400e82f7025d205610a839d1b1633dc1578d62901b10d414d88078d0a1b5a3c9c793055e327c672819118c5145628a85b48f27021c0448d0d194e06446344131826200b406481470f26123c4224793819200b40a38131108a0d5e17e85cc82631fb43f387ed0f820d5c09887930eaa0c642f5808d0116275440387890fea085441a85870a89201e0b7880c8feb021c045808918d6343c0c88ca88fdb09c42f7883c8f270d5c3aa80c901960cb43c947e7819602fc13b47a382de201a3c9c9d505691d9e17b83308e4717c440a4131819204c40a980cb0d130cb419841318262203215ac087056a2bf465e818f18fd0ad60438089056904c62718130856b2bfc6894131819200b40a387e711820d5c3e081310e761e8c0b78688826303240168147118204c40438089056a053c17b872302de1a242f887ed0f2612140878c4b176e329401e80df0e9b3c240394689810e02243fa8cb4856b0ad418c8330856b170c13f85f10e9a05bc18286950d120ad41718766901316f42f647f59a36064463b47e78192032c19689d48f4f1b5421a47238be21d3237bc02d003a16f42dd812e86af1bdc19883570f8204c4043808906321eb40ce810d02461c8c2f887a68e471c8c2f887928e47170c13f82e105361c8c15a47a38f46120c3d347ad810e022425381a08def021c044814b03390d5e3e0802d01922c040a38e170312021c044819d03420434091814b029212b42e687e710121eb43fa879b06ae0b7c3b84357882e0234043808b1e321a0c36a8439069e0d541ab882905b620c41ce8c95183e362410a86f68b9b17342f04b01810e02240a6819c95ff32b40c88c6e95fb062c0c68c5495f7063c6434af98b9a123c2f04af784ba071c0ff4af39ca23a52578c0570159162e2c5859108b5073e0e681cf0b692bb603181bf0be92bae1f583390a1a0e02574c50d06fd2b9e07b89fc83bb08240df81dc95cb03b411f80ac95c717bc51647e180d211ba3e1cae30f860d4c3f04ae386aa0d3c3e64ae1877a0eec62b45ff8bfe0dea56fc38b06fd269e02689a695bb03cc07b8c4a95b72f742998bd693fb01844fe4ad7818e03142be40b18a12155c2ac80b095a303640638acf896e07fa566ce9302712b2e18687fa85df173c17785e095930c8c1458310958b12b405381a295830fdc6e84abf882a11d421a4abb82460a7a4ffc4a30bd927ee07d817e93e715242f6437385fa17821b4c36900460dca4f6c0570792273e19d836a938b16c4284499f850a0c5a47cc6cf0df6)) (q (ReplayFast.packedGroup 6 0x39c0358cc900ba26945a449dd80d63324127832f19ad2696069807f010a316456c8cde906f1f840ac877a8fc31dec03387e1088a2ef41c58cd28fc31f8403386bd162e200e40785ec8d471a8c25d47eb8bde20e23f0c0670d7a203c3bd82b90056006c2f5844106d612941e287d30fc20e2c6d18d2b0932200c26a8d4a8fc3019c35e85eb0056006c220836b101e1f4c1e284a5183e2f9424c880309aa2fc2306c60d08651dee15c84b109c21f843f58461072a356426a877a8fc312c42708389071612c43f0806900ce2fe45ec882d89aa11643fc47eb89621f84034806717ea30ec26b8bd508aa1fe215cc83707160ae23e6c1c30e190ae615c87eb0f9a20dc1ca8391105a36e21bbc20906ed20de3e687eb0572019c41b8c3b071e20b4617483780ce0e241c18c33105b138c015801b088e208e252836a8aab15542f6480f8056006c2dd85b906dd1f363e682b900ce203c0ac8c22901f0ae43f587cd101e019c26d838302b2124435e8abd0fe6306a3f7c0d300d6019c015821f00f701ec39e47c38f861f641a887ee901f1f3440782b88f9b1fac15c87cd104605642488b2b0056006c1b7850101ca01ac013838b1ada2bfc02081bf1eae184430a865d0cae07840da82971349208e0ac88218716352a407c06702b230723f5c7cd103511860358b131b010ae615c80671786039c0358cc90f9a1184660477b84121d9215cc38b057111867848f5688bf195c0dd42b98f9a019c5e487eb101e1cbc228806b177601a45da8aad177a19dc06880cf00ba00ac00d87fd16320f8c1c482b9178e0dbc22f8461177214142da80e90ef62b345738bbf054a2edc185832c901f01a4033848d02bd1ff6033806b1776093c1978bbe8fd7019c5e48069155a19dc0af87eb09b6124458c87f3962e17b23f5c067165e2f223e6c4cd02211dfe3598eb91be23afc00681348e6316bc2d1846c8c5b14bc29684ef0a11102606880c10b1214bc2ac827682231dfc1ab806b00d2019c0158027003600a4204862d02222db460e8d6d19f2369c1ca8b2b1b4a1cc46698445092e0dbc228846108be140428285b515fe01047ab81bf0c1e1844732865d1f5e04e40f080f7054a0abc14b8d2b052a0c2c6cc4731822212d60348067021a05720f5c4410bd90446316806902221f346844111822218b40f580d3019e12d42618ce0896b04441ab84090c5a1cc40f587c1092e10bc067802701e61f346ad84b50312062c0c08d38896b00fc25a81128b1706442c547cd82222cba3b0c7611a2e063c64147618322062c63941eb8e620e54316815903d51ca67328e9483d713646ac411188a21cc41c8862d07fe102403580690056006c3b082b902220dbc0f542b980d2019c245815e82230ae4015801b02220daa15cc451072201ac03481eb9632340c6bd80f31f123eba088c5570b7211443bf806b00d214143e081eb19e6360c6a18cc908c2117c01f80f30b6a3ebc31c8e771c8e0bc4034806b19e603cc067802700520ae414a8297022206240c5817f1a410ae603582ff0c861f4c69041eb8a0a16e42808069004e00a40f58ca119d6342401f846108be06fc1048f570b6a183c30883a50cba078414b872919fe0ae414a82ff0616190c673472980ba093c3948eb283d7140422887cd04723d5c02e860f0c22399432e81350272003400280131d6607ac0ef47cd9eda01740148e65026a04e400680f301ee0abc7598cb119ae09245658ccc8ec31cc41c883950c5a0ffc20483570ec11dee157824f15991d86228802b003605646dc8d590ef60dbc3b0836c8ef701a4683806b1b0200a4280820900823d5c0df860f0c22399432e8faf0272077c00680f7055e08e471b8d371b6a09245658d8e8ec32c3c1b185d10a551cc631680670e62135c5fa47318efe101c200862d00ce30f439883ff0812034c0678c3b02b22f0c3b0845109911d86033806917aa03cc0358c0513fa093c1978c288e63019c56380810e561cc45f485530fa518b620383570c5a0e0c1c580670ec22c4461a476187161004204877b0f9a1d823e9c0cf004e373c0c047cd86ae125c228802b00360dbc2dc836b0dea1dfc03480671622308c5ed81591792012c07981350c723b5c2f680cf00ce009c25683cf03022ec43ac80988f9704bc0ae476187121d823bdc3890efe1dec3b0cb110ec11dfe06980cf00ce131c3bc477b8dea11042dd85ec8ed71d645dc8b9d031a2eda3acc7591746063c5ef47598322062c5d046f58056006c2a9850706d918b62f888368b1702644ee81128a072cac60e443786a610545828e1e800f005c003862c86af0bf41ab84930faa140c2928521164604341ab848f0b1610dc3f584070fe510de1ab8473105a101c21b458b86ae123c1c88b208a070d5c3b5802b00360dbc06980cf00ce123c28185230fa61fcc4118353098630d41c58dba8a070d5c2478b23021a1dac3e584730a061f3441087fd16621fba281c76b0a061f4c138875903ae1dea281cb2306ae123c086876b0056006c1b785030fe609c43af81d70efd140e1ab847306a610ec36986cd0dea1b642c584e70a051ffe20a8e1e8b171ffc1ab847306a6034c06780670a06162c1c584c318691f2e1ab84730f961fac4078817091e0d4c29184378ff2204c20a8e1f1c1210da3b5c02b00360d5c591836f021a11cc03385f30f96) (ReplayFast.packedGroup 6 0x17fa2efc2ab096915e600381f48aef16cc16b45559482059a27dc3f504c214f42bd41f3800e07ca25ac1bf040e07c2230c3f7035e131a208c1c30fd90d261a48afb1a35102e251844a881317142e08aa287ff289c2af8a2a873f03ac1cf413b81c60f9c09d43fb89f600e21e3c33707760e821dbc0b3031a2ada1d9c31706590d2e0e3880485d3042470a42b981ca01c20e2c51b0405061e0c381c510ba076442f41c583a6075c4334187908e21540ed88488223129c2aa40d38aee03642bc40cf8b46166c2d485af0392023e12b81fe80f3015c054405d810203dc3c2401b8a1a2bba00cc0790032006c1c5806900ce0e245ec401b80d2019c00c807900360e2c5e5401b80f20e2c02e801900f20ae4086806900ce00ac00d80cf173e0644069808f06d60edc22081a281a70ae400c806900ce033c5cf819100ba04341db80d1895a068a067c067003201a455886a1076601e4067808e80bb006403c808f038a203c03480670d420172047c38b0d4501ae20b843280330ba415c80f3076601e403580670056006c1fd83ff101e0f1c204801900fe023c02280e301a217ac0e2844106d61f4c1dc84ad0eb20edc04c8bed17ee186c19c8aec81a30ba41d983c707fe102440784b480330ecc17483fb07fe0f1c204880f00d6019c00c8ba5019f061c25a405d89221fca00cc3ff05d200642488b17038a0ecc1ff83c70812200a025c5ef1081006603c82b905d20fec1ff83c707c603cc015801b019e1144245848f06d60ee400c80e9069604d440c86410d9617bc20840198056006c1b583b907c603cc06980d100ce01745fb80850672012c0df80190d6e1a7c575838107462ff428585310b01033e03c83b305d20fec1ff83c70812203c03384611746061c0678111080e116440086f50bd9033e1fd807900ce034c06787f908b2102a230c34b1035102e2648bfa878f0ffc174802b00360f1c1b5836d0922122c03c840b0fbe1f6c22c81108817100420187f9102e0de428f8812878f0ffc01580d3043e203c1e283c70bd9102606880cf1de601b21ffc2e90766177c204862d00f2019c1fd82b907660ba42c385f907de11842ef840b0fde03cc00d8601158603a41a583ff0c1a020c03f872f18222eac2528ae48c1b0944033805d1cf60abc1978c268c030e0c03c45f9870630da230c06b00ce0e0c60143fb871601e21e8c42d0b690d260c8818b18ed0ba615c810d0f81061e015801b079e0fea060c459026901e603c82b900d60f446a58d43030e0d2412182e90412030400d80ab166e019c39b85ed0eb6129c200876485d30d241218b3700ce1cdc2f683cf05d10d2659b80670e6e0344060801b156a02a2110c5ed0b1209da0c3c06919d603cc0358d43007e0174015801b190601fc06f81870442187c04c83b91eae06fc30885f91c8e0d240898d55085e0daa110cc8301be01ac1108d4285d30e446aa418780d233ac079806b1a86033c01381890ec205fc17f832f1a9e093c15782e9030e18fa1e8c3d107650d2e266834a87a3180403c839108c20ae41e8860c88c3019c39b806b0056006c2308b4b1af6177c58383fe8c1b00fc10486448c030f4415c810d00d2019c0af847300f20e441db8491091a12543a187450ea610542e0860d0bb512d62ef83fe87a30ae40678189004e01e41c8818107a10ffe20485ec87f711041b543d18316062403387370182006c59287611a6602ac1e783d0876f0d2c3a543b3896a0ae2158c2510492364203cc067057201e45fa82b1099a019c0348bd501e604d47488655158e1cdc06780c1003603a40da81890322062c5d68be9015602a41d98de28563019c0348bd5057201e45fa80f3026a3a4432a80e9069606d40c4819105622eb21a5c4d502210ac603380c1003602a411c834b0562304a1a5c0e900ce01a45ea80f3026a3a4432a86391d9e01ac60280cf004e020c12481c313fa3cfc1ff82ff036a05fc0c58be88563030400d823f01510ab60c880e1013107a625588c080f3019c3bd807918760e3c61784e3038b00ac00d84a3104501e623980670ef60ae406980cf018200ac013801b0922125403c84db094a129c61e818106d60ebc0558be9185e30e45d6804d076d01e615c80670ef62fd40f48ac70e6e030400d84df0bda12c458b8c2f00f206240c88bad0156156c05440798572013403380e900d22f543bd84cd01e601ac602805d036a195431a8e91022601e420a834b055a0ac422d86db0e1e07143f587330bf907a60338bf500ce2b1c39b81e903db154c6e541e980ce03a40348bd501e601ac602805d0056006c1b58c2f009a1f0c28f81ed0e561f943ec875b03d20d2c0f7860083db01741fd834f0e5a1fc43af81ed03de39ea2c5c04501c2162a3fec5af08991dee0338bf50ef6135440d477b80ce114406980cf163d102e0338bf307062fd215cc40b0572019c3bd8c1d0fc30e0c60d477b8ef60ae40ac8b188d4701a4033838317a5102e1c8838b05721dec6ce815919b90ae63bd802b0036102c1b58445106e0ae403480670922122c1c58bb5105a2ee2205c7e10ef6056415c883707da1f84034806707162ed422c89a500ce27743fe83b900ba102c30580e91771182e30584108817102c35149dd80fe02145ce83c917891a8e3fe805d0d463e724d2c4d5177120de3f082b9106e019c5e189dd07ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x299451884e90b2e05a45288717073a372437486eb0e0214e41078ac9136e1b8c55d897c8b2f0bec2538b17062e06840108ae481470bec2538a1d1466154c26f875b099603641f983f707a60f642a984750b2e37fc051836f0a5600dc58f8aec8eb705ec3ad4a338fb229fc535841515f628ba50ece1105f526c637e86de934b031c2654373892a0dca38bc417083a292a17dc2fb16361c5c54742fb9362269414282fb156113e61ce8a4487f717442da84f907f528261788330934b26944d8c717156918262e18608934b1c5c55d898a8ff32af44ce47178be20bec58d8a9f05f625645a982fb03b62ac2312c6250819182613d82e10c121c5c2ed44758aa62b2a17dc2fb16362a3c17d8b1b0bca17cc54e8b5b147d10e6403843885f711d417d8ab5131511d65ae84748b2b076c50e44758cf2282458d85e505f62d945ad8a3b15861fe44d8827b09d228cc23a8a370802285a23ac41709d2172423a8b5f0b2a0e744d24a3b9476261c53889c71512294c1aa827b0b9211d420a84e90b2928ce5268a33073a2d7a5b2c5f30eca076c4ab4b5f8b9210745af4b6381460342428c08d10a12d762558b5c8dc709ec2e486e296c305a40cf4b5f9c1a371a5aec72b0b4a2d7250eca1d12592d6e2568b5a96bb0494249844a96b7154c4d6450f83de143a5acc3f309852d5e1fa834103712d5601b842c94830e741aa806b0fda1b4c0b4870114820c5a59fc48115f52c6e59f8b1b16a70a1455d4b3f967e2d4c2928aa50ec92d4e14282f905392d461a78dbd077a3262523c037148d2d3e292882c967f2cfc5918b4f163526c64d8840113552d3e2928a438be6290c2008a2c967f2c8c17d8b3e969b031c2644abb85ee2aea5a5c3f31c5d2d2672386ae968f0fcc1d84b41869e37e258dcab116462c6c59fc5f1164d2c6e58d8b2316522a6454084171bc227245108a59104609ec2e1848500d61b3430484eb1523147c5484b1b963620e2594c2f1164b0c8c1984a73804200dc1b54a59947a0d3c5104a0f86be14223e0c4ad0aae028c3e04a0b94b6121c508475b81922c9223eca0b0eb611f45074a47806610b45944a1f85220c42505ca0b14e6287a505ca4714b211fc5054a7388f212145094a1f943e11dc5394a0f949611ec5074b3d8b8616fc4e84b3b930e2ce62598984966f095459ac0ed04ed2cce189831501160a42598c08901160c52597c0ed15e10a46148829300712cb606c80c704ed044e0898e4b03690ad62dc82b4965316e42f2829109ea16d258dc4ab0b7217942f685510a0e2c6c4114b27948a10045174b1b89562c6a592c0d5035e381a591c5b90aae2b2a58dc49316352c8619d83b488b7116c36e86e8963f08c45644b1d80aa02a258dc125089d2c6607680a8962f0c5c189825f0461231617082e5118921f6251887c962716c418843438aa20d0a588cae904612c3e2a88b0786860ed2193c231064e0c42582c1db128923be0e988ee8def1bdc2c74aff882a2bee1a987930def1bdc37f4af9894e060418b4aef83320912576c1fd0a392bae54f85f1151d2ba627a8508959b12041a98432959717946e74a3f944a100451f4ac793162b0e4ba840112dd2af60ed8958956f2a3c55ac1db129d2ac6441899c90bf217c4cc4aad83a62562552c94f03a6243a54dc1d312252a4e49681d71175299e29289929483083c29c483d907a1bfa50ec1d9115528261458ac90646173c179834b05a527c6010884c83ab10540ea49df84f6171c30449dd83aa04c24e0c867114520c644a840110f50d061a08830934b0d4c50349558b6e1e9a441c5f11315219e2f8889490bf076c4aa485d89a6317a424c28b06460c4a1a1c34306761422423c36b0a1120f636a843a9073296c2f88a6a8fbf19f43ef46979c2a0682183c697060d20de41b85f30bde296241bca570be2299a419ca690bde29aa416ca690be6296a411c823152e17bc54c48238be617c45544819952617cc55247658eca262a40bc0331c29204e25284de901f0fd41308237006e06e2402c48d08cd200e24184851439164e0d2810103010a6e38c867d0d9e0a6c2c9843490030fd42be47f9923a076454d447d88fa121c50447f380720a4c3f8c42b0b691fb620b86731c1e10ca3f5c5970bd915562aa81648fcb043c55f47df85c204c23edc3650a111f667878aa68097012c41c47d38bde266a3e1c99b0bde26723e0c36507b91e8e0308acc8f0f0bc4168477b838e097411b47658be6266a3afc0fb025d1d6e240848308ea28523acc2610af91d4e2e189688e9701fc41e409781c2025a08ac04d022905b6073816c8267082c099463781ce18da3a2c5bb0f45077602081dc8e870fbc574473381c62702384c24b0e111c0e0748702878f0f841e3472f84ae0712396c1a903010ab602282ac8e570bf439c4705835627c230dc081010a2ca45938083163a3d4c58d8fa7165a16a42d0861a8deb17940c280350bc6060c06b81b9034e01b236dc54b11051a8e0d482e8819f145c067467985fa2be2322c50d03e518fe04080830e2514de29b8589107518e61fb826101b5187e12a82308c37143428e882e8c1b148441745378f3e183429b88328c1b152c2a7879f0f0e076c41545378a6e1e1c2ac882b03b21dd229bc08500fe020c2c285370e0a19e411e460184ae080a08ac431022917e64ef80030022) (ReplayFast.packedGroup 6 0x13ee2c384fa889b12ac2264bc783222ec25e2c191031631a2169c5a505a52f0e13181fc8c8b0fbc3224bc181d23e725dfc261046d113e254844e977b2ef40c7818b19012ef663881911a292ede5db8c58976b2ed46274bbb98ba32d40c68cc4977332bc0c68cbe976f33040c68cb0976b329c0c68cb68bff315c6278c5907de06fc19a83850bfd2ec663e818b18d922e648888b903b622a25d7c1d303ae26425d1c2670af90b0610181ff058207225cdc5ef11412e5e0e7822e972b0fcc5574b938a3607fa5c8c5d90a5d2e3e37a8648971700f4039430584fe0c125c3c083010231aa14ac037006a0a544364b858c5e3a525c1c4a3143921be074886e8e1b071c12e81fc802f19ac1be8011002e1c325c0c0cf0a112aae1c48aaa968f0cec5a34b678a962d9a5bfc10f02612df60a2816496f70f842074119941600e408c829e825b04b470e4b7987e60eba5bbc2ed05052dd60348b33020200e204ec33907d201940428f9d1eb21a7c7678ed707423cfc0b7809c96e307241004b6f88aa11d257ec3ed15f92db61f4833906f52dae080872c96d30cd41c2843106b11d6629e875896cf13c42a1451383de144a3eac7d51e312d9609887d5900e2afa00cc0190fa92d7e1558726826b1acc6f8813496bb05bc7a0489181ca2242420c8410be2206a5a9c5b10b460b5a55cc4590009227e4398229162521ce2a788728ca738bc2a986528fb7156c3ed480f8a7a203a3bfc557113d1c462f28ab88d13173c17a868887af01843bf43d587ae17ac1ea45ff8a1a1c4400d416d8722010c039400582da0e2c6f88faf002a00142ff47f984de1fe2597c5590f4d2c9e0878f18963f01641b5440b8922102a58dc24504d208da576c0d501ae15f21edc087011a0f6a573c13d05ad03ae07580ac954b0ed40364a8989ea189a428c03902fa2cca204c40910a129be1bc8a7e8fe30d8c1ee45d18ba21fc2313c5510c4d205e40b822e902b023440a4a41835e0c4a119c255046528fe2f68f3d034121fe12a825b0a85057e12a822e827f04fc2a8815f094e21fa399c0490e6521fe2dc887e9273069c70a415f827e15442dc815f10ff1e9c2f685a90a12217e3f781a10346022455c80fb1df201640368815867600e20afc15f0e930bdc49c415f895a09c40af85f1154a262a313c021006e211a23ac0f302690ece1a183ae827f16e409f847504e22cbc537415f964e2a6209fc13f0b72154425585ed0b52142402b889f151104fe332855102be0b7409f84a7095a066c0cc8271066203b41368af1015a142401085b109e2033c11a83b3147d04fe2a8815f0cca160c2dc85ed0bc616a4284805713da01b439e80ed010a04fc2668271015a38f42c3807b02e20ee435d87b907c21c1412686a100c2182a09fc9ed00da16842d582dd0cca04fc3a4847d00f61c14236413f93da1cf4042806d0b5a178c2d58497027e114472b82710c92067c71e8587029a05c435d87b907c21a841268ae682bf189c25384ad033606640af8271165d057e2a8851f0cca14242d884f309ea13c4138823502be0cc413680cf02ce0ece24b893d02ba050c1d9430184be08da0afc3b50cca08d419784e5019e0bc4180815f08e6217c40a895890bf2cf42ed87190d9e17c4520430185e2054c2408aed060234c46168d791aa621fc66d43019466217c59e85db06021c6438785f11072105c5404aed9a4e305c6b28d4919a221fe104887e8c4f154433285b90bda16a435e850913da189a55dc53304392ae601b80331c2a395c06b8ab5843e01b2544c0ed04e202b2537c5e50aa216e439182fb14cb13c428449a58186269252cc145127a2344528c26303fd06560ca8166946728cc4ac4a4b88b22b9a520ca8114b62964035482190422fc251fc19b02cd243646f890d0802239a40ac9d914062a9c5228815151928ee2e989b70b69120e01f8072827f125c09f81170906042a518c551046a28c436d4a3785ae04142da4a33954e08545014a318a8e15c41174a1d8922138a505c287051200e24dbc28d136d27a60d68164936f0a3c01c411f823e0a84143803892fb28f41ce8a80890704040ae444b8956109401c811d0895120624084831415217e42f89f8929b055c0ce493d8baa388210dc0a7043524e609182a285a716cc1694481945e29ac2408a98890712142418a208bf301942fc40ff8bae16d207ec0fd01fe16d249bc54f0bc617b2498c4ab0345217e4f2840113d105ce0e1817290a316fc53c47f984d2036a192c32515711d6e2a785e30e47129c2f643a99bd2194c1d48dec8e2f1c5c242847912711c5e49e847f126d187617d84a70146182623984e28b2f17bc4eb44dd8b8229f2145c5c313ad0a1625384dc84f30fd442840a381460bec25384e309220bea051cb5310be028c304875b04f2167c142828b08ea1c5c3fc8723082e165c30e475b81462ca455d87170eb61fe649881db12d11d6e39184170b2e1bdc1a9896e8e4725340ed89868e2f2c144bf46eb8e32176a304c0a30bde182459489d68c13028c2ec88330bde1bac14286088dd7028c2ec88330bde2aec304c99b0c122a2a30ec41709d225a430e89748dc7105c20a8a6e8c3b170c3914609882e165e27486088147028c1428a1d0ff1028e05182fb094e187229cc4a709c5028e0518a1d0a722a9c5468a41148914e60518a1d1496)) (q (ReplayFast.packedGroup 6 0x312456e80c118bd07162b581c5173a050425b41c5808215ac62680e500be06b462f81ab18aa07140388ee30af61c3462883e50ac115ee0a0856b8ad612dc2bd8c611892030c06a8c590f46142c567457b98fa030c0108ddb0ad73134624856b0af631822b5cb9d07ce01040e28c7701ca15ac038800d15e515ae02f81c501ca31dc3938b991896094c0d38c54896f030c06a84b703f907160618a6d189206b462f8c4d0ad6054462e81c509a231841f8805318ae31ec62c4a6d98fe29b42b54c7f81aa07f401080c31bb615aa536ca6d0a16146c6308c590f47030c0298c57054a31341f7833501d20e0c3d1837d18aa1acc0d381af1be22b7409b8c5e94db030c06a8ace8ad703545ce856b0406117c1068c4918a60aec536456b973a017c06180d50a16146c6308c5907de31fc62481ab034a31546258c4d04a602040728f591e423b3c379856b0b06117c0fe870d037a3144384823904ed31fe5ce820d18a60cbc536ca6d189931f606a8b92838b03540a081c498f7114c57e84bb89761bc43594c77854a1c34628824d010603540fe80210186376c5ce8e3718eb0fbc62c4a6d973a039462a80d500be29b4152870d0406314428d8c5918c20fbc2b08ee318e70e2c51c4a6d973a039462a857b18c21e8c62c457b81ae030c06a85870a3607942bd8af714d91e8e12983ef0f46116462f81a918962b74638c0811d411e8e1eb87a3010631be0088c510702142c57b402f854a07f2014cc4918de098c22c8c5f035e114428589a51892116462f802f0052008406d83f318b618dc6ed8b9c98df071c628802f005209346308c6d1566317c22c8c5898db0934630851b134531ae0d5814685b30c7c62b82c918aa0a9416c8c6b0706316216cc25705b131ae285851b18b231841f1833504a60df47b386b298d3039c7c543a387c20cdc1d14c679d0206ea174c1f118aa07d462782630a160b660778ace83eb313403381f50a16143463083d518b603bc1fa808d04ce036c0d38c4b05b213ec62841f5837e07d46338668858707c462a8207189e098c07789f11bb600840ff850b0553033c1658ad515a60b0c2da831f18ae0cd41f1838306fa1acc6f882e883e3313403282a907c603a40f88c4f063e03bc12b8ddb18ae008419a838303fe142c28d837d18c21acc35b82531be226bc5e04c67989a03a432b84d9037507c615481bf040e093c0f886691dce37c475f89af801a3a520fcc6f30ad5004e03082af001e3afc76f8ee7002607e2007c00d001e26ba631cc49059231524d1c46118b203bc5ce808300be037406380c30716001422c8a3908a2317c30786191dc63acc3658561049a315463089a30b063b4c2644c4797fa314a622c3e51ba5310e0d784ca988304cc61bc32f18a530ae29882368d3b02140fb86570d392e3600e80bf1bb52dee2858b578b0e15fa18ec06701de036a001c081016e000c625831d11220bfc0c4817e950b037451c48d581ba3164774838b0d6e186451c42cf950a2bd2163c2c918aa099416382cf08c204f40a08069054a2b54569808d07ea036c06e8c4d15c223546284ae18106092c0fb8e6f1ed206247bd831d18960bfc0bf48d58a7a2d5a2b0c08304963afa230c3e318b1117e106820918a60afc62743d5985a30ac62f831f15c2315c074833900ca0f8404283d506fa1abc75c8b8d0d8a3afc1d18aab081a2dec62e84cd0ac2056c630846106610f561cb831f07aa2b84077850b08be31740ad8ddb11aa314c0108207011e313a22fc0e907c2135c555845f0d8d30ae18f8ae101d20f8426a840d0d8a3ae46154c33818a031c2bf4c2d87060c7c62b4c2b96da11642298c491853054462e472f838e313411c8c5105fe06f41f180e90e5e31841268c288e5f07ec3974c2980ca020c7778f3e984f3eec627871d0bfd27c64f88dda85d30a94195832305d22b7474a47cd81061f32322c38b0c89305e3868c50982b2bdc6284c0f8ca203a40a8869d18b9302e1c58b9d02a20e2462e4153829e054c5ce838d18b92ff61978c548e3b053c1038c528a331c7478b45158a3214525d8c383071630ca04bc18d008e135404b415597620552468c9590c4f17c44a74371936e23420e5c0370396189c1b8413988ae04e25fdc055025d2fe602c812e96f70eec5bd4bf781ce0e542098f9500e5220657b82448937105c440849a97e7041c0bf46ed82de1bb25e7c495091e13025ddc3c517290f6e2ab83da8f7f085404680870116022404a8c9118d60e740b787be86930d245dd43db89520d8c1ed4bb78ab6373a0c7c18f18f11d863b08bb695b72b6c5e74bf197fe14cc605499f811602244cf47fd89520d8c3fe877e97df022c04682da97d715641b3850897c708a45eec24517b703b40554b2f8b722cba4c4caf7019e150a493c5b90b6e14ba45ac8b51312075c4934bd981ca01ca5ebca8516d92da676b82ac8d4f3984353416d81ce05b2429c10f10a5171e0268b688a1f171c28741b38b7606ca41ac51d106a0b0c2da483584c620d25eac225062d1126254836308912f4e1fb83f30c5529060d48a40956b017c030806517a924ce2f581a088db108c2ea814508d9044e07981129247129c0c040eb809e03aa452c9331246076445248c1956a0cec036414b829623025e4cdf7082a382a0b1c14502c52f1e1fb8ba297632f1c5d8818f1a21) (ReplayFast.packedGroup 6 0x142c3bd82050a7e0b2c2da40b998aa31640788017189202e409b86410d6e3a440078c4f08b2018405b81c51dbe158463740b9801e02e4627400f802e312400782af02a63152007cc590286318428680171892116405b80f1038a003c76f4153802e31241558c368287005c6248c5908b202dc07881c513fa00d4041808518a2316c1fa853d037104ce1f68a4a8217054c6308173189e005c624808118b202dc078802d0272096c0e2810b063a2e7409983e318a6050c750410b82a6318400b8c490102316403080b707be0fd41fb8f9d18b6317c35b833908b2042c1bd4153838a005c6248173189e1abc0a941799dd2316a0a9c15318b105ce019808f038a146c05c8c5918c2054e1f780171892020407880b71d41050e1578bfc8173095c019802e802f005c05c825b18c102e600b8257189e018c0808c4b010202dc05c8c75038a3d6205cc1011896005c12c8c5504aa31441818257189e070c06c80b7006a3b3c11185310a6606e462d401798b205cc6308143005a009c09c80b901b603741358c4f016e14341f78c0b002d050e01681390172050c62a826b189e0c740a941738206041405c8ad515a614545ab40b9828631541358c4f01721c740a9cb9d041630da05ccc5904d6313c0e280b918a20f7c0a18c5500c604046258081016e03c409c815318c20fdc1fa8c5f18b607dc79086031c8205e44d0886482a70f7c05b850d0f9902e61ef826b189e018c0808c4b010202dc0fb8ebf1f3a180c75c869f017231840b983f318b2317c2868153066a315c18f85271739054e1ef815282e704046258081016e0f7c1358c4f00c607dc3018f9d0d3e02e46308ebf1d72316c62c850d0672054e605837c81730f7c078803307ee0fd462c8c5f18b612640bc83390171050e1358c4f00c604046258081020602dc07880330632050c0e282a70c0605cc1ef83f707ea3e7462c8c5f18b61a7c24c817906720c0c0a983a682e7050c082810315aa2b4c28a814305fe07140808c4b04d6313c081810508c21604031813915aa2b4c29884650b6a14ec0b9446588ca132a17fc143038a04046258081016e09ac6278063006a040c2308f9d0d3e0a9c301831901e200cc62f84b518b612640bc830318a20bfc29885fc896b312c0dc80630a6214f40b9c17318a10a9e0e28101189609ac6278063010202dc23081f6828707140a141538a620bfc6284143828631820a7c50d18b1050e1358c4f00c604046258081016e31d47908e4118b2050c62982a70969050e1358c4f0a1a018c0808c4b010202dc75f8ee31d72053c0a9814317390bfe189823684d704f413540b9874e0bfc61540b7816e02e463040b7816e091c01981fd04a6315462c80b70166091c0788033054a0b2462481ff0a1615f41548b9c8afb3a546f8861518e509ae01981fc82170e2c6168b9c817302dc1238033172502de1238027005a00cc09c8c4f04a209246308c51016e02e4118826b0af902e6627824918a2093c62a80b9061a00d40168027003e0a4405b825118c200cc56a8ad30a76191c62f8c4308561fcc232810a8c8f313c1248c5104a2318429e8c5b0a62093c62a80b9061a312c17f80bb01e212640bc864b0d3e17f61d3833918b102e66278139005a091c05b824f18aa009c06d824918a200cc13787fa816f313c1248c51049e31541288c610166091c078803302722b5456983f718be02dc1968237054a0a3c626832f0a76135451b82cd170a312205bc25118c20fd462d8c5906720fdc62f824918a2093c62a80b9016e03c417f830d189612640bc86470c961a7c1e38c57037e17f4020831f17391abe15582af188d13167718061038a1584628860f001a3acc1278c4f0a362bda00ac061038a0104338860f1dc639847328e95002a31641f184c50ac2142c60a4671838a01cc1c58c588cd30f9c1298ebe8bff313c62c81bf003619a46f88ee707de094403181c50bfe31740ad815118a6312475f82ab135d17fe18f85fe8adb0fbc032824d0106149e0e28c4d1cda31a20e3c25704ee0f8c1f9807518b63ba435a86f3038e314412685330ad9071e12b823907e6316c77486af1d9e149c38681c704822f4c58d832318aa094c31b452795ee07fc62881bd043b093455d4075838a04e42858a6d173a0e2c5608c4f04ae2bdc30087a903fe09dc62883f707e606f411c804118c2316c440824d0a66156410e85270ce20bcc7718c53041a01d2560c50b0a1a2b046304a6d827231345c683d518b60fcc7dd831d189e096c2868c6087af0f5c1bd47a38272091c18e456b8d9610320e2c0e9189904e609c8c58828701cc004837c827307146278139189206ac62a824f189a03a40a18b9d07160f8c3d1850d0ad631823d1c20903e515ae09c8c49189a03a40d28c4b0102071462780630356315412781ad18be050c5ce838b188a160c06b80d50a1615fa0a1c139189205440a141f587062a1a0a1c139189231340d68c5f09aa3174270838908a6050c509413987c607146278c4d01d204e422c8c5f035e06a462a8c4b15ba093c1578c70827315ac62a8c4d07c603a40028b9d027231740e28c4f02b6314c10382ab03e915ae62683e301d200145ce813918ba07c40ad8c528273313407484d70c5e04e225bc655037504e60e28c4f027212dc2b5457b839e08da2b5c2af18a912de0d581a7035e))) (q (q (ReplayFast.packedGroup 6 0x374062802f173a07f41018c590052001202ec01100ba001c06e802f173a017c0208b9880bb003c09c808301023144016cc4b002f0c3470a40158022000c624800701ba00bc6208b9c8023000c624800701ba00bc5ce8c550022313c15783768023004462a8013805e2e74020800701ba017c3868c510ac23b8c33840118022313c001802f173a00540ae4011854a001c06e802f06ee2e72001c0030026313a001cc5900223984003800308a203740178b9d07160f8c3a18b6d06fe318462d850b09f6314412485f8802700447308007000611440178b9d002e142c62c846115bd00460038c4d0006004462e846318be135432880dd037500460178b9d0c1e0e54009400398b2003c09c814708c20a9400380dd005e2e741c5800318aa0b2415e8c4f18a6082c57a860f0bf615e400380c7018a00b2001c00f0272051c15280030022313a016c50d16f63182008c00701ba00bc5ce824f06ed000e0038c4d18b200bc5ce838b001e04e40a382a501ba017c00b850b11aa316c54282c70c1e3b8c630869b000619a2003c00718b2017409c802d18b60044628808b1f76313c0178b9d1dd21adc30c838b038a18dc1278c55065e314c1058af48023316402e802f173a00b462d8011189e092431b401198b201740178b9d005a316c0038139002231841268636805b00b40038139011a3eec6278c5900ba0424630825b01b601a462480770eb2314203bc3e3005e2e741c581c500be09240f9820b18a60cbc62a82af0ac23b9c208402d800e04e40468fbb189e31640178b9d0b0e02dc630400798b2001c02e802f173a00b46278c4d021231841fb807718be1acc32b8c68821300bc5ce80b784a208240178b9d038a191203bc02f173a0fd40bc402d805a09c42f588810a36318403b802f173a071c62f856d18a21c34013c20d004d01de28d8c61005a09c41ef802f173a07140e38c5f0ada01dc6288c550e1a0b2455c8c4880ef094c02e83df005e2e740e2838b0eea3af2016c05d07be03640178b9d03ca09dc6308583038a0e2c016804100ee183c30c8e610d963ba42098c5b07e62172016c02f173a0e2c0e2858307be017c0168c4f041a314c1978c55002a1c346288a391dc61582016c02f173a0e2c1ef8251189a18dc62d83f318be1c0c0fc86c8800f316406c8ad515a6001c11083df005e2e7402f800f027208e4084824118a2020c0e08209041a313c629832f189a068c62a80e5005a092c7908601109a19d43978709016d042656a8ad30bd9001e02e8c59005e2e740e2838b000e0fd462d82cf1dd1001e1ef8c59005e2e7402e81c507161c2c0038ad515a6318400d8c4f0212316c1f98c5f0ada31443fa85ec82130f7c62c805d005e2e741c581c5000e1c2c630801b189e2b54569839707f2071c2c485ec80ef0e2c03b405d80ba313c08485870215042602e8c4f02120794085c14f18c1042602e8c4f0472142c0178b9d0a52140462c838b041206fc020807703be01d6331861680bb142c57b8c5102720424630824d04ae1ea462c802f173a0f7c06781c5071615b462f807507e6274c62d83390a6600bc5ce804104ae07fc0de860115ee017c56a8ad31592237422f820d1892314c02e82c10d46312a084c58703ca22042a780d2817307240ff402f971a02e40858c610212314c0b08c590172312401782c30bfd042e6268139021604da084c31f18ae2e340ad814318b231741c7845107ce071462680b918920f5419a83d7021211ba0a1c31f18ae02e4624815b18ba050c22b8c58828731741c78c4d09ae0f9c0e280b91892284c2708c5907aa0cd41eb810998b60fcc3d140b9817204e418f80ef171a050c085810918c2317c23183f3184e31720a1cc4d026f316c1ea8c5882130f9418f8c57021202e42288c5907060cd425d837a82170fd412d831c81733134230815118ba31641c4831f18ae0cd405c8c5f08a60dec7308c0e8173003c09c814718b231341ea8c5b05b2313c18f8c5701de02340e2846114da0fcc05c871d063a091c3354109989a135c61440b782fe312a017c15102b63124629802f1d7202da05cc3e30706259205bc3e3063e03bc4f88c57054a0e0c19a82c305d20df2017c15b18a605446248c4d07aa316c0468065027200bc18e80ef13e22b4428581f105523152017c1c504c609741328c5518a231840418668805b0394152805f001e04e42308ae0804f005462940178c02010402f80dd002a314c10680711dc62bdc2308c510ac2268c6314015854a0afc15d8c49002a3152009c04117b23132008c2650a361ea2007cc5907c6003c62f8011038a009c62c8017189202dc078802d027200145ce831d07e6316c04289fc8023009c0088c4f18b2005c62480b7038a00bc630850d0026096462a402f804e00446278017189202dc078826704c2315462882af0e49009e0e280171892004462780270556314c0178bfc804f1144013402f802e31242288011189e0abc013c02f002e312405b80f11d42003c62f8027005a04e40428c5b07e6269406d402f801e317c09c80d90995004612b810b1896042401a801f004e00b40198ad515a607f40ff85171475003e019800f189e02e4131802f001e313c05c8263002e312462c84590216312c0848107016e03c40198ad515a604dc32086b7038a3b7c04180850022314462d8381061a) (ReplayFast.packedGroup 6 0xb42088c5e502210fee0618b4c86db16ec1b6857e85db007c05083d2825b0bb4096428f851e2b9a1aac42907f50c16517827f8bc226ac250807d04fe27941828b831e850c167a18a1110f628942fe847308f2285c12a8369140e0d5418283190ece09c44b781db12750c162fc83050d2a19fc5bf896f0ece0bdc0e18425034e34a22fec87b1422170c2fe83190dd619f45bf876712dd17f643d85c30dd61a4c18285f982de286a13fc27f0bc326ac17188e08a7f0cc472f81af0f2109fe7a18449094226ac2e189e5144a284413f88e10a7e11cc29c453f8a7e07644b7453f894e14fc51584e90bb61c6438785cb882e286a2d2c0a7095a0682250cae3145d0c1e2b9857501b5085610a839d083a05bc18384a082f705ec2bd4599975208ec60645958b2a0ef41dd8c928b2b367c1e08c94889312ac50e4019803211222c0c019166504e600c813887f700641fd41438032050a1b8c01906e115fe00c8a3a84e70064139457d8032287a2bdc0190ff1046600c81188af30064428457780322052192c0190649112e00c844a8ae30064505456d803226da148c0190521158600c865e8abf006455944258032380a06dc01901b500e600c803886db00642124111894e04440a380a284bb0acc43941f384ba07cc1b6454d81da02ba29fc5bd028d14c61268eb28a4f156c4d6451781aa1456061827689a700cc5aa435784522c4c01442b380320aca034c5531bcd019e19a83588097155c25288088057081c60440198056006440d84d306ad00ae420801980320b7428b85270eda012c00c82dd0a2a145c293806700d205743f7802b04e21e0429887ab05be1e642de81ed163e075c4138551160114c600c82dd0a2e09c43c0853103a61e62298c01905ba0a0a293c01905ba1dcc17282e30f3a0a0c3d74517892a172a28ac4910b95144e1f1837a836715640d9430f8b6a0c3c5cb43a1883a1bb2095c12b11d509862a0854704c22e5a12fc25f0741143e06c832c8a1b09c429745078a0e276c20289e08a0f100420389e689ff123427044c5956e22d214cc299098913ee1cf8efb094a1662262cb3b131512ee2a08b1a896b0cac198449d828a0582216c4a30859126e54a880314ad04ce040813289130fdc2654001800201b2236cbf90a110bd617a85cf0e7111961e7865888c300a41fa887288bf0de43b042278a9e13fc11385428893022c31c430b834e0c2c5f944438966285a209c2bf152510460eb8e48881311dc53f43ef83560cc21f6c2cb03390f4e49c819c80f30f6403c83d287af161c5b343d5889216bc3bf43c389d6143a1d5c88b090a21ea1d3c035004604ba1d1cdf517f1093e06f89b88137038404d42058b620812125c24f0496357a1d0c5a70b3e16b42d9857a8207040c635437f9662381a153c1f3054d0176255805c86ef179442f436d8a021872051c50101450d461dd83a2837b178c0de41f587c607d2190c23f166d02f62a980bc8607037c5c542ff891611b217cc3f50eb10ba62298afc85b3176420442cf80fe2e1a165c1a51c750b1e1478a368587154442342c1824a24c215fc2970b290af62a4887e8577015c19d83c906d90abe2d28576816f02dc1c48bb0816f02dc1c78395185d02de05b8db8854f0a9c17d42a98b920de427381ef0a210a9e2ad8aca83a307ec0e8426b8b920de42894267882e384c24e8265821a2d82131c4ef0efd09762ad87a684ab12942714223821e10ea110caa31552157c553421b81063bc2102c2d505ae098c05c42038a0e14a20fec2f903f30a742d385e083e7153456541f18a9629920f2c5ef1241077e2ec8822800b0f8c002413787e604da0e4c2f7053902d624486e10d72398432a837b016a06d20e3cc79047634fa0e2c86f1c96269a0e1c4bd09c106f62a789ac82f303ec0c0415380aa02aa02ec05d0952054c2498a4482a701740a98493145d054e02e84a30802124c54c405d894617646f084a9094601742f8897c80bb054c2518f430952128c02e85f11479017622185f10946100c54b805d151e13a41a887890dfe1afc1e1809502f101762518403152e01740bcc271129d0176251881f1036243c0e9805d131505ce172890e82a712a444384a3106101762f5805d138a0a820a7c54f045209120a3c5e313e5050e2b88a7a8273282c1504137867606e208fc4b314f9042e087849a821306a45ac40c59bea248a05dc5b9161502de5d88391187501de2f385088003178c5e3800080bb0d841b38447023d00be2ac8508805b06bc26440298a9e08a42a340278ab6086a00bc3c9164100561f280e3077a12640ba864b0c061a7c31083a100120262009c4990c0d00460748320801f034c2bf83f50a8d001e1d5854d0c55000e00782a5002a313c0018c490022001c6368c16801f0054627801100063124003800f18da3142007c02918aa004c0018c49005e2e7400380dd001e04e400b8027189500a60038013000631240178b9d002202ec06e825300823184038860f098a1ca200ac011001e04e4127824918aa314401680031892005462982ab000e004c0178b9d01ba009e0208726802b00441278bfc802700440178b9d0026313c127820b188d004e00880bb005e2e7400a8c55004e004a00ac011017600bc0148b9c802311840178b9d00220054627805d005300a415d820d18a500a60018c49000e)) (q (ReplayFast.packedGroup 6 0x161c03e81190b6216cc00d85bd052e125c0ac84db099a07b410585710ca600ec470809d040e0824009cbd1184630745f28ba9183e0ef4009409d956a0b3c099820d013900ee167834506d22ad428080b301a6081c1048821184a2ea401d81be81a7034c48e40b3956a0b3c099809d041a02cc48e409d9a8235d46458d5f07ce093404e423d8fa21f1c3d9877d0e821efc3e4420b85ee0cc40b2820b092d08ee63589d484171bd40d38923101106fe1f3809d81c20e6a01dc24904a2306200dc2f7009616f414b85d903f2148c2928b77053a1ef415181fd0b6616b42d38289050e01f4086812708e605640a68b71007209c412f830b04ea161c054801b14562ad419981bf068e0da419d83b9007602741ed843b0d9a1b64105820704122f446068c2517522f9407b874a841723ec4848915120610542598e1e813b082c6a08d75191630046af8d6d1a3e039411d81c1049a0272105c50f123a083409941bf83c6140c1ed820b0d3e17dc1a982070bbe229a00dc10d0bb2006c49d88e10a1e06fc10382090b3106fe099820d191608ec6af401b956a006c19d81bf047a2084074866b1eae0e2c3078da91b460ac4330423d8d361ae456d823d0556081c45e41bf8d1e1a6c3ab401b83c6140c34d86b9047a081c0df88f111d2006c584404b85ee0fbc02541e38d461ad2025c04b03c60bdc17781388097012c3ec41e385ee1ef45bb82a103920a1c2d885ad05ee1ef42de81e30a5e012c1b1428387ba38ba0f1c02f0ab2078c2f6424f8bde255a110cdf71291078e58d8057079e2f6a025c04b03c30bdc1f741c785ee0a8c093829d050e1ef414183b681a702cc34781bf15b619ac00dc2ab05ce24043458c19182617ec00d40b3816601040df81e10cba184433a40b3808202cc12782b918f102ce30886150cba195c0f180b3038d012e17b829d0546049c3de828301a62e4411085ad0b62012a110c2f70506176411040b3837602cc070846b176614cc5d34221892e04e2069c22105ba034c1f7cddd0545034e11082dd0506034c16e813881a7088416e82a3024e034c296852f053a16b43de828309de125c025c04b0c760a821dbc66906be01f408c413982ca0fbc2aa40d3876e14a4069822105ba0a7414187bd0b6216b4151812702720a8235cc69b0bee0cec34781bf040e0bac346868b0cba39940f080470d2917de34f86b5008e06fc10381e10bee0baa34dc20d0d35082e105869b80821a6a1dbc22105ba0a8c0fe87bd0506056435f86b8826704cc5f08bff174a0edc5f646bf8ae22e8a35cc22105ba0a8c0fe86b902b101c6020820d00e11ae616e829d0b4e16f42d885b30b5a20d2221ca1b0886288235acc0307063012357c8570d41082e10586a387220e2c6bd469f97560e0c5d64133974a038c5e68be1180a04cc60443ff87fe28b2347cbf1180d177e11d8c10816703940dd407185d61a2c34785fb0c2a0ae4038824f016631942ef8c788d370bac34786150ceb0ae412786748d2b2e7c5d289f7174119d61c58c828cc72f2c5f689f717bd145636083830e6d140e331850289770e541c48c1c823f047c54b440991ce0e74482423d86a620f43c942218a2a07e433a84a103f208842048a6a84430bdc0fc84bb16e6088402584ef14d6228c53f82a3021a049c31d823c897720cc20484ba8ceb14540fc84a10a2a11cc0fc852d097613bc451847303f20bdc151810d024e055c35e804b14d618ec11e8a7e8c772f6c17b8b030ab204e453987bd177e091211ec4150f7a10d4369863b148a25645198095047912ee41984bb15f62a7a25dc41514fd04e617b8b030ab204e413780bb06d60cec2328a730f7a12ea0fcc2f7092a07e228ac82303fa2ddc28a88950a2a2284203887a8a2b19d428a852108e6288453a8a8f15fe296a28ac2f70f7a14542f98a2c8cff17cc08fc11f151514562908407153a14541a98a688ceb0bdc3de80d30a520bdc15082a31606156409c826f024e054c282836b14e60cec25d466396561f822b8c0d91db5143e0d7850f005914562c786f90dca14543718b3e8a2b29244f58b5d149d11360ab88208443088433143db936623cc0f78a5e81f30bdc07c876686c7125440c42a18662397c12c85148253200c2268a0c823b0f6c1b1811c82370f6c3fe877f023604a4139413982721d44581829d024e15c209cc55b054204e42d88a0e82731d4415081390b621f6a338c48d04a919ae60f8c250a6630322b8c35f0ae119a62ab862c8cc7034c6d8411381d2044a255c4ab165d09fe2ec827e83e712b40f9463981d218e2002c0e500090dde2f4837684bf0c2412f4103858a040a32fc5e703620912325c5e9009e01440d1464780be2e620e5c021039519162a78be28c730f8c555463796622dd22becb310af918ae2da886d087e2c7a30ec5d9106611e453e444d8bb2113230bc617142e11e4508461788fe121452640d1826e11c204fc09f01a1181e253862901f60682301c259166917fe0d78e5e81f3059407c8c6a82170e7408540f982ce03e40b2418f976a2f140c78d0c823b16bc08e8272853f0c2c0d389fb053d17f61f78331035e11c22fcc1af035611ba2f0c0c3018e1092248c49104a916ee2f8890e82b305641984105820a0b522bfc5d91065126e2f7891e889b121c24d411d823a11322b7c56f155d10a6178832b0282) (ReplayFast.packedGroup 6 0x9860ef81350bb22b2430f8a7309ea0982112c5e5044a0db2175c5d90f86093c16cc1d30935074614681d0856f04fc2964173958e17c40b9429f86460c0207cc4a70c0e1a5a02dc05b007208f407c87548493123424e41df826a09240f8829f06c22fbc1b3856d09e2178c3a281df041f17c47a1847f14e9077e107851f03bd083e2ec829f0a5a0bac0098249026a17640f8829f0a5a13c42f1836117de0d9c2b6874505b20bdc38c86930a9604fc18f858713120be41788b67041e0c2c44182e5056e1c4c483816f10b50c2e2608daf1b4a30841c5844285f3161c5b381f106c20d9c191822d0c6e1e1a17bc5d90bb617c4173c17315610b6e23982db08f9058e239847d07460bc40b142db85e22df2167c167092e05140ae429f8bb20a7c09f81df8492077a14fc54b0bc616e42f68249095d0a1e2ec852c84932e0c09a82490026176414d854b03e2178c2dc872304de13c45f78271050e0e8c296831f0ba60cc419583070a3a1c140ae42498536092409a8b250bb207c4278854b0a5a29cc11d85730aea2abc117854684932a2409a829b164a092214dc2f1026b004c09a829b053d04d609a829b0b2d0ade46788cb0802232209ac29b0936176409a829b056e112441142b7826a0b3c15b85590b722c1c13782e70e460b6a173c5a900da00bc029832f0d790b3e15b813505360b3c141829b03e217bc2e185db0e321b3c1a38a8b00d629a2167c559059d0b862ac84f504e6028458d42db8536077a15bc29b056e074c12742cf8bc616e439142b785ce0a6e2ec813f026b0a6c463829b026a004c167429b826a0b8c00982e1117504d617b8271026a0b6c15b829a85df235c23f88e8856f23dc0e9894485370b6c09a8223802625fa09ac223090a04d44d54223844604d4438827b821e163414d85da8447004c4b48135826a004c4418013026a21ac00981350b8609ec2ed87190d9e0adc45788ad069e088a15bc01305ee04d416d8a8904f6147c10082710b86176c38c86cf0a9a25d4496896f132e2d0404a81ef130a1234647427b802612144b7413585ee0b6c09a827b03e20d1c1d584850b960bba09ac2f705b604d413dc5c30bb61c6433e8b7f10b6074c1388862826b0eac242851f16fe1a0433d86fd14561a1c23c848504f6170c4708a2703de13ac1e189df0a220adc2b28419083604d41bd42f78bde275c16d857f002617bc4cd85ef1142170c5bf86850e3e176c2428ae2853f17bc14f42ef821e10e45bf42e780261f4a158c5ef0bb220cc25087c3090a0ac216dc2db04e20b9a175c5b903e211040a342db9706189c16d81d31706004c44142e79706077a16dcb830b750ae615c82e3059f0b944b442b991760b8446342b1856222844eb8719021e1f7a158c5db053f275c170899a853b28842018a3c851305541ba815c8277094409d42878c8a015c0a7422380d6088c45942838bde04a2130c5090aa214b2124c15f07ad08ee5b386db045e036455742358bc608d20fcc55703f108d62a584f103f1048e2a78122846715440fc8df50a11084e107839705b5084620b84151119082e5378a2e83f307e428441fd81ae060a001cbbd1772000a0fcc86d07a1050e0a1854281ab035419341e1945228141ce8a18838f27a42aa41c38a7a08d204dc5e30c7900b654c8a8d096629fa009c2f707de00b40e382f7002612345be402d813600b413a826d038e0bdc0098331091a05940e182108137071c0f082f7002609a43b3848d0bf2026a0f0c2f70f7a0a820eec5e90bce178c03688c10505071e5bb81c682471d7409141c98b7624820e3c2f700261ef4151829d0b66169c0e383310bfa15c426341c788e2053423341bf8b0e0fe2099c24f12b104ae25f84bd084901f603e876a824f102448d41238bc613dc08c40f98ec21dac1c38bbd000603e40c68cae823317441aa803881f332fc1c38cc0816702cc200840711c902ce485840311c5004e47581230025026e5bb87bd0659004e0958012812f1544574407d8412063a00ac4bb002901d60698c00805b267c03e401b84b209da009c1e105ee006c00981c911d61ef41448287024e1524138858702be012a009cb77002603e200acda507163082009c01b002a14bc2de85e30392169c2d9854b0b620bdc3de828711d6049c14481f10aee098436d81c717b608e424b87671012136c14f84a111d60534296851b0a5e071c17b829700e200b42268075002500b6016809680e3126c490402d80e2083424d401591d6049c0e4828705120bdc3de8b770036178c0fc80150a5201f42a581f1007226b41af84ae802b23ac0fe815904b207241438b7717860bdc3de829f03f2169c2ec8127051216c400d851d0ae600b419682a1019208e42a781bd007202cc2a38321095e0ee400a88e10886026c07bcc23041235ca04dc20d012d00560e4828716ee23ac0ac8bc3029a0bdc14b809b089a01d45f28c1f1752308c00a8bd080eb03940698f5700ea0772069c38b1ad9026e038809705d61a343458ed71cca198c34a80470135025e015820717da2e9404b8be08167153c17c83ad17b9005607b818d0029003e0078542813b0f84109404b8a86151404682b280370bdc1f7801a80773d0c517401b85ee2ddc151829d051208ec0b282f705460a741448b770b5a012c2c488090476049c13a827101521ef41198287109a)))) (q (q (q (ReplayFast.packedGroup 6 0x129440980691df6083403c8b1d07e60504212420d8bc2081a034c8130aa216e40348de906be0fcc10f81ec840f047c296409590b2025447341c3851a047c0dcc99112a2074c488411f8d12003a03bc54b0a81003e03b811f001e0b9a08fc5f100ed033e48982e5132501de0078ab100ee003c55640b98c0a14ec0e18a3080ef003c490402b8b06208a007c00f0a46148415b400f9c36173c2db828d05ba003c29280cf0cf21cac5928a0904ea09b45e7807701720a3c015866502ae0f4a015c02b122502e652880b900421c442f480ad034101de5ad82331bb61ab403b8778819f0b740078525051a173c3958e1b164a0cc41958425112e0a344898bcf0306033c77d815715a203f6103818e819f0a3448982dd00562944164802100661f2a015c0fd005601de26a8a8e801f0b742e785b7001e12d433c872b141214a45968329099209dc18e80ed037214a4143811f14a2033c05c8a7300ed047e07e802b09aa0a7408f41b9895a155c51f410b895a18c207ec207041a2fb2007c2dd1c36173c29486790e56145c5928b2d06620ca413b831d01da13242e785b705ba060c157810b02ba003c1d38287037203f458f85090bce02e4015844303c7081c0f140fd8aae0f6423685e901f90abe0a682c9050e01f4015867f1129003e2db85cf0216178c2a5800f01720abc5cb402b841a00aa05cc1ff09a602e215ec35f06ca15b215bc28d05672a3c2f98a9c851b004c045828d133a0a34158c08b03b2248214dc27d07410a363448013053609c4146890f03b2262a146c28d0be607644cd4287850e247a14dc01308250a362f9891e8513173c2db803303fe0b1a143c5f3121d0a1627b85730a390a0e0b789e28417082c551408b8026022c20941fb851a07ec49e426585de11e424288d881171764280850c811302240458087126609120a0c14102b9001e1838006849f08f43a480a38572028a0b9ce5f0661028e0b985d9014605f20b9c0a302e508de2d087ea846704845b140a3847a058c05180a70ab608cc1d48790846712b405381a10c0e2b1411b823303523852119c28512720562051c0a30466028c3e9423383b6093a051c271057e08f40b1825508e61d4c2ed87190df6204c3d684ad0a02099405189990a7e163c3908347035208cc05e426584aa154c6ff8813095a176404d82bd0b3e0994520867109962f4c29542658f5a178429f87210352205c0a142619e32099478b422d845a15e2124c1a90f2108f600982b9047908b6116857c847b004c11e8261110608f60b18491049208f211bc5e30ab6129439a85ed0b3e166c11b424984e2092211ec23d02e509860ec85ba847b058c248823c849317bc14582b0847b05cc11e81db10c625140e8893a847b058c25287530c1225fc2ed87190ec625ba11bc71b08c209bc192423387e61092114c8b103ae2492112c8c5116e0b8c4b042058eee0b943d041df9e160c3a0e8c48504f505f6138882282f717bc1388a9c82c7058c13881d0829f053c1378087014205ec19284610b620acc0be8898805300a423083ae83a300bc5c841cf84e21f0a0bdc22906ae0c5444f83f502f506c64a98a9b1325058e00981b1005e058a0d8c013005e10444c981d312a505ce2ec82bf1561058e455891303b622ea09ac485106504a6278854b0a8e15bc5b3410b8b5e16a4102405b8bde1872017c02f08e6077c09a85d9025204fc29c81630ab209bc316805305b612ac1b3836100b6021c11f844b0066042a0b1c02f08e604a42ec813f0a7204d40b98282825300bc0b1813502520bfc1074163970604a6009802f08e604d42ec81b108fa051439885ef0252154413a8162836300bc09a861702ff0bc402e417385e2049416080eb02cd058e284805302c5042e170803903a214b202dc5590c5a09bc02981cf0a5900be2ec802f027e208c5c185d9005e04fc0ef8135054a016c2ac826f0c5a014c5398df51046156411c85b9094e1c8c3d383770362005c35d806d0e7a01ec0e08e5703ce1c1432487b90d421c5410e405b8216176415b802f83be04d402d84ef02e609bc017865900a605fc0e7c559048a022c277802f0ba616e45f58361044a2c6c3bd8b0700f6073c21e85ec82ff05cc2ac805b09de00bc1378659048a09a409a851f03be004c5398237164a0b740b241738216016a0b2c5d905ed042e28f801305d5025e2ec87c305ca126a02ec145049212346ee816480b71764085805b170617644118013026a077c02d8b8305e216e42a8827502fe05cc28480970b5216c4067858714b210a42f68b0f09820fe4212801d047a376c02e80b682e70bc40bf82750a9a014c119844502e60a24433423382e63694610838b1e8505fe1918ac910920d2c2c982d080b7176402d810b84e214b202dc05b0bb2208c130805b053608cc2a681350bb21544544826d0a1207fc2d88b5314b20dd424b88670692052405b8f4280b70a1c14d8233002609842a681df026a1544544826d0a1207fc2d885a309e610a414782d702fe0ed4085814d02a2016a085c4e109620be41a48149016e281c5088a1b1456042c4b742f990f6221c5a8888a846708cc2ec8823053608cc00983a3026a176413a8053059d08ce143829b14e6004c1d1827504da014c0ff81df026a2c8403d83310b7209240ae82c5059a141411942f78bde1f0c419827b1141) (ReplayFast.packedGroup 6 0x35ba06cc457029233c206ac3e307822c52068c45108c6033e0028cf0801300245ec40cd81da322a065c0ef1801032607780748163054467840a3831206340bc8d1e80f70004051822480c311dc3ff404780021af200bc5e50bc6005c3bd85ad0b5216842d583b9047202f418f86b100c608fc333807b008e203c09d87b8802f16a43ed85e30bca009c2ac8239048a02c400b831f00da01ec35d873d02e20c6438281e703820f8442586a10a660934030821a804f009c25685b9014e156456285a501f608cc139850906ee17b2013c08d004d02fe593867b0dca1a4433982130e2502f62dc85090bce16d2041c083069902e645c81b9175e2af44954037819202e401180bf006a00dc05e807a819302e401180bf006a00dc5e1806d017b15dc28a40b9804602fc01b80b9109a178c2f280bd0d7e2bb456b806d04b609e205ec5a90b42178c3dc851d07fd02e605e85e501720c1429189ab004602fc01b82010d62032451188db002607644b540c983de238205fc5e50cca376c063893503b902e62f28525143204fc43c8283017102f62f285d904fe2b8c09f80b90bca27942ec85e504fe04fc50d816f10f502e62d480b7171d023e36d899880fb004c4b7807d05be238203ec001135500b61798b24805300040144015802a0d0c1da8b79075e0bc406384f1011a154406b814301b2149409f85e3000216e416982d10b2623e41178b97005e07c454485d500a621f4490802d01ed00a64d488df05be25b200ac2710aa22c1c0f88525027e2abc0638053025213c42f1802f0052147c2dc80bd011e07345448b9500fa10fc3158445088e175c234814b12422674517801513b101f655780c70cb201f421180b880fb102c03e401585be005203ec90d00fa270205ec551160e07c4292813f155e031c32c805306762e542f180290b0201641b383130b66169c01785250a3e0ad42578805017100a6292813f0a3e15442dc86f50b262c1c27881f1155e2e5419d812901b2035c0148181084e37d40ef85d703d611ba014c3b5075e00a40fe40b98172245c46f885908be23f205cc07d10c2074c43440b78aa20c7c28440a5928223bc4bc408f817208ea034cc1f184612645f2400f8b72003a019c4e70a2100c61f083bb0e0d007606a8181162d003e2ab8dca800f2e6c45140018026003c003800104e21494102879b0ee2074c3c1400f8002001c3a887e6800f000406680cb019202fc018801d051a1e5c3b482e51052173c1b982f510220dbc3e78ddb000e148c2f98824800f1ea40f140018026003c0348559006616e416e833106562ca426682a50002062407c87230eb6023c33286ad160e3cdc0db807b0c9219541648e910d5d000616e800f006601a4198832b0ab22ca40c180bd000209bc05b827117061a2431685d30ab229cc18f865907462c6c0ae82c9050900062ac80b707be09bc5948271099a129400380a50176376c26f861b0d5a05c41f98001075206ec39b83210ca2019429886ba817b09c4344852c80d300cc344828d00d102be18c806c806700cc0be800e812b16e4085403385ba003c04a85b90066149425a808f148628f45108403152d023e2ad80a7095a28fa02ec2710a51000e00183830ec100ce00782710066023c05e8095001e0b7429085590c5a0e8c290831f059d00ce02e8032811f00cc16e800f012a01740fd814500ba023c02e85210ab218b2047c4ef0fb6142c2ea84510b720a941af82bd00720dc4091811908560cac0688ddf0e7a2e3c350857b10ae0f7c32087370d6e0ce41c0405d8cf214b2019c033012a148441140338a5a02f40198095001e0b7402e8331004600dc2ac8bdd053e12bc0de405d801e02542ac803309e6283a019c52d017a003c16e80950b9e2c94019805d004202bc2ac808f03e22c6c33280b303c628b414e8405140d02ce05988e0815f156401080570cbe12bc4d6405d8ada0dac057403385ba173c70d8b25001e0254052805d025e05640198a51051d02962ac802106ca0294067405d8b9e0b74007856d00ba02be0578039027a0a3c52882d480bb130416e831f00ba19dc14c877880bb14142e785b903f201741948288819f07c458d40bd85ea208a05bc331065615ea057c55915d1025615b8271001d01a60678a9e800f0cc4137832b000e15ea02ec1050b69003e04a805d005e003c04a80af00ba176409f8069016e204c58c802306ca37b405e40b7801e02bc04a84a50b72051a057c09700b9025602e828d019d01760e1800f05ba047c02e8331096a2c941948791012a04fc59684ca812b12f407c80ed01b501760e1805d023e147c4908aad0f85017600782dd00ba081c16e800f038615440a0826d1706072c2148425023e2c9404a83a3066214240f883190b0e2d4c5878149029a0fe405b84b1142a21e44b689e30536286204ac20705ba003c0e18551041a05041368b83039610a421280af164a047c0c7818302ce014c15781f10b0e2c3c04a81bf01fa223c444847710f106fe1a4888910f22d44442416784da2e0c0e58429066210940b3815d09b604f416682c503fe2c3c0df41ff8b7208d20e5c5511702072c0ff418f89be138c16e8551170610941f9818f055f05440298ad116a614220c7c26d0aa216e454481ff00f617b204ac8a910b2245c48d8095081213f40c741418386081c2a8800f05ba)) (q (ReplayFast.packedGroup 6 0x9f42768e0c806300446b5816d0c2a195c0248d4101d200c426540499a8203a46b984d5037601166b680111ad61954771816d18023ae46b9803b03e900d60088d6b070635b2011c3b915c900460028cc700220334645401180ae00f41e480ab15e20cec5a2836b03660aea006c0cf1916008c02780111ae635c40028cc7007a35b4229800d01560ee41e48d6b03ea1a9c2e3400d802235cc6b88d6d08a60014663800d1a3e03d40678c8b031201246b580670162285a011c0111ae60e5c04c40118022033c6458023014e00146638d71079235ac218838f089e003468f8875000a331c0c58d408047001466380cf191600441e48d6b089e0ee40068d1f01ea00f401180350151008e0028cc71ae210c4026838f009e30040b686110d52391c1ae8b05022900461f9801100460eba008c0111ad6033c645803d015600d60c48d41000a331c6b8800d1a3e03d40e24011819e322c01e8b4315e22eec49b8b46801b033c645808d007a00346b983f30352036c00881890e5a060c00f8035020e02a46f682590e3500466b880cf191600346b983f315b235ac0028cc7086201340088cf11a82135c0894011801a35cc0678c8b16d606540678c8b001a35cc5b58d41059604041f98ad91ad606a401e808d01b635c4027801107720f340228ded045608b42af804a808b0e3c0028cc70862013419983591ada1aac36286388023033c645804f1ae200346b98d4109ae0b2c08083f315b235ac1c78005198e10c40d4808d01d62de471783331ada097405a8451091100360678c8b1ae20e5c0028cc7099e02640648d4101a203a40da86550cb63a443658b6f19e20694080800d1ad60f2405887030186023401e80db01a60ec2006c0e9099e06d432d86cb0caa18d4328808d072e0014663803d071e269c381800b001a030c02280108193033c6458397013235c426783e503120e7c1dc83c91ad60e3c06a840d0d8a3ae406440d581d2350204ccc0101ce0262069c04f01d600e412d822681a313440028cc706660cec6b58d6d08620e1422980b4819f001466380cd80aa3502065c005198e01560c88054813335c46b78005198e300401f8395099e0f940398bf70c1e398406180991ad603261748d6c818735bc1fa85851ae902666b884cf18020e541f28005198e00fc03986190d9610341dc8aae80ab0154029809881630e246b64055980201d46a084d900a9028e2028a2c8133038c6b587330c42195c6a084d90369014e01e805280cf026401e800500cd026624589ec80cf0f2432c81e913d901261748b49134d00ee2298459016235c2018c005198e06a46a08d1f031606d2004c16d1f2a00c2002c0a31a3e350401d8d6b0132019c00284cd007a002407480c3191601240c68a34818709540a940a38146026427080048147019c0d481788087010c5ec403b813200140618d6d014600ec6b78bbb09c1028e6b68099071235c201dc067007a030c2328c8b000a02646b884cd07d20ce401d8c01029233c422b8d4106f60384633403b87d2019c01e80c308ca322c18186190d96001426680e7014600ec20640c38132138c00240a380ce00f40a980991ae2001426680e7072a016204cc00502ae30042668d6d00ea0f8c07380991ad6111405183b9081a1b147718a38814702646b580e700ce0014266803d0cb22c7c645833b060635bc30c83bd0ad502660338005099a00240b68f950e0d019e00284a700ce30040ab84e280cf350400284cd031203a40da86551dc6034c51c405987720f2407b840c80ab037c4e18302808b091c06d403b877a322a004c03d07720f040a98c8a800b3504009800900ce01140a68cf10076123c01e8157180200146b5804300be11cc0868b45018605b450b860f0c223994354805900aa2c740a98bfb0ebe0ee40788d1f1d2a02042e480991ade0f2c29340998d4a0cdc1a883c706b60d642fa84e9082e384c14083ea80b335ac0b686190d96039464580d51ad9011600480051ad6030c0c48157019500ee01d8009000a030c6b54009800a35ac6b880a318020e4c01d80090b9a1302004cd730b9a35c40028d6b001230041c98442801300146b5814919e211541c78a16800b00f402c8d6d001200146b880451ae6114c04c4045800a019c0048d7108fa35b41c48a1701b21e940e3400580ce00246a0814d19e2055c60084971ada001422c8bcf1ae500266b684510012055c600814d019e3502004c4511ada35c40648c01008a0ee46a083e3071a18e43628eb91dc600241bd40459ada0e34033803d163e0cec6b7804516da322c35986590cae35040c4886e8193016401e8dda8133285c1c68098818f2d0c5a285ec814700f41cc40679ada019c6b883891a82135c510406780ce0ee40514067888a35ac061842f02ae3004021816d0c221aa40338d6c81870e440ab8c00814735b42228d6b085e00f41c18335024a055c0a98c011916010c0b683c1161a184204ccddb180101161c68bd7060500f6066803d1ae6350426a83e50192037404c840d0d8e195c0da8045198e350406180a281330f040638d6a808b00f46b98d4109aa0f9406480dd008a06440688d6b018e189404c40c7818e0ee41de8aaf1add03461e086250e65032e6008043112100f64d28d41019603b464580c901ba00f406880fb1ae103460688d6c81f7135c3a640f787c2) (ReplayFast.packedGroup 6 0x1d439f804301461f1203acacd16821d3c15387e280c301bc37486dd0da21e3c3c5878d083a12cc56680610c1a1e52039c06f0dd21b7436887b50f6e1ec420b84b3159a018430687ba80df020404286731b8e1fa200dc67900361f72033c5f103ae243a028c051131500e601c829117a9018e6ef86bc80bf074c0ec8ab7114a1f544a0401185fa0042029c1d900a5017655f8a6880b329e44e88a63144e246420a847705be277202bc89d021e298a006c1ef001900462e68e1b1c0a04e4077801080ab185c5c1820e80a7074c4a340519e3227e2027c5f3139501362f989be809717ac577404980020bcc35e404587aa00ba021c5e503e60254512403f8bc600dc552403b95c6000c7a1403583a2002a018c5830ec900a61ce816f1e321a0433d86830e021b94348864d1b92127c38981930b22107c21082170432024c048853507e21e12002c2df03de0012006c2df001900763bf802e802f000415c40158a4a04fa001c017005e1494001851f006213fc10540038062005c00a800307be38bc04e40038b0e00ec00e851f0a4a005c00a85510b06133401a803f0006010c6bf80e700522c846bd4043808a010c5908d5704120104072876f0c8d010e26680431aaa039c014404584a22c1c6e0404381ca13340148b071b6d000e01f80170aa2000c00a8b07187100fe00b801d0a3e00d401887910006160c2668085007e2fd461f8c0501d2018c128860b077a0eec5d68c2f01da196201fc015002e149401d8127003a147c01a8031007e08246c1403f802e007428f8035002a149401d812700862a8c266803e808708246c2403f8a4a049c0f0806f007e159c553403f80be02142c18f2103ee1bcc37884b909f215a2014c16d07220ff200ec03110f9006e1a78a1680070c7c01884e102ae056c151848d002e2e0c54487910a4a00bc00a8551160e199428485b104e203bc001801f1bb5000e00e81850036165401480031145006e00d8972806300c42928017005e211201ac257039500c6292812b002a004c01d8551133a16e401f872304e209b400b801b006a06a401840358aa216e43d384a304e209b400b8015008600d41bf80c51621010e2a8851f04ea09c413680150b7217b419784a309b60c8c2eb8a47046204e46ed80b7003e16c457c401b8036280a01fc017002a2d2c2f2806d035e1494212813f1406004c13884bd0036267201dc017005d006e13e8a45154e29fc54688a3042a256200bc525027e204c25280150aa216e42f682370b5616a42d68017017a04dc00d403586220c5414989228043005c05d4015802a16e4252809a802b004c01d803509e2178c2a885b904e20d0c292851f0b0e262401f8b670042007c0af8b290f4e10b400a830901fd00fe01d834309e2178c2a885b913fe0b0a01ec16f017d00d601a803b8b0e1b6a01ac3b3097a13fa018c1af06fd008e20981b08037154c1ec80ed00f1006600085f313ad00462e68ddb003e014463581608017002c52a8b4f1071002e28088390016148c416400b8016017449f400d8c020012005c8ed0026074c4bb400980360cc2002cd41003233c40048d6d000a01d41c4800a800b00346b783391dc63ae40748005198e144c00884831801002600484d501d212da00cc00909aa03a43178005198e03cc00480c11ad9004601d8008801705446b84009801a35bc1f0800b1aea00246b480111ae6001401e80e9006a008c1258031003100d60328d6c806306b40b04023802235c4006869d1add002e00580cb1915002e0088031001635ac0048d6904a600446b88d6d00ca00346b78085007a03a426b8bc115421b2c0c480590cb1002e0048d6904a600446b8800d1ade02140028cc7086200d4600803f0016008c1df858a807f00346b78085002235c40048d6904a600d46008005198e199464580e1077e2da47ac403580be0e4c0728b89008500260088d711ae600346b78005198e00f406580e909ae322c043855f1aea00d4600803f00120e545ec8d6b0c1e186402b866d0d9601640568ae50472357c0e0821c806b032c0114031816235c2008c011019601d4011c665191500460028cc71ae600c4600803f01ca01cc30c86cb0c1e0e947328ee3002200346b78d6d07d2019404280cb1916015c01a8cf101e63a547598023035206bc68f8d690636190a01acd730022032c64580571ada00146638031180200fc07280730c1e18643658ee3035a008e043800d1ade0fa419c8e6106fa0194042803d1d66091c06d83f71aea020c2b18d5f0046103a018c053002300442608d6b001a35bc6b683e9000a331c26680e9077600242068c010d861b1c76b8657055a322c7b784fa802335b40068d6f000a331c228846316da00d4678400d800a331c6a0800d00aa322a006c00d079a0f2c063400d9a820014663803d01d2003406b83f31ae6011426a81b50312062c0558d1f003e0602006c0111ad600340028cc7009200c422884631ada33c41f18383150e00d66f98474806335b4024800d168600c460080eb006a136c49b8b4a806b00c4600839f0312013c1f18065009235040748005198e042468f80f5098606bc6b4817715ca357a018c3e3002235ac19a8065006a01242588d4101d20014663804d072e05b4311860f1cc20e940fa85c5006213340848d1f010203d40c5863302ea190c2fa8dc5083a))) (q (q (ReplayFast.packedGroup 6 0x3072014c02903a60792011c0030045006e031801b00e5018e5c1804300c601b40878067106501b6009804300ce1f0a031c0630086001c033c01300060212031c4a709be018c08684a7033e14e401381a9165a12342654063821a1e44253819f03521eb421283f300ce1794711806d003e0cbc2b8800100c5019e253819f0a7211cc0d482750006009c314809b015a007c70a80a3092a0052004c06701da090c0044097802a07640e7802280770e0c01d408f880e00ea045c379007501be03781d90039005600a8a9e80f7005403d4081802a379203ac015107d01be00a892080b700545544035802a2912017c015154d00a600a8958803b00544ce4017814a043c0c3401580b600bc00a811b00b5005600e85d91046004c02d801d002e005401a401d803a05fc014401d8052176400e805b80b6022c44b806f14ba022c01d801300ea264a037cb8300dd01d600b81d080cb00fc04b405b82c601bc0138073011e016c38c86e70d9e129c0328255102611cc25882670116254c52e81d3025a264a037c5d901162baa032c5f10116243c48980030935011e0138822806b00d401d403f84e209a403985e3031201bc053823f007e01d435686bb008e1de40128e2f10021cdc1ef81710f72019426a824d010101d6332806e807f01bc05386651c723c140ae82dd05e200fa037c5e90bce178c2f28b1b0e220682023c5e5169601b419780470bfd009e0138e110a19009e01d8449094e156405d802700ea01bc0508665015e00dc1b58514815f0004178806281572f9c24c8c3080b301641a040a980b21c8a051c0590221027602c89f4813701640f6409980b20a5204bc059176d024e02c816a80eb01643d3406780b217b2022c059054d00a6047802f008a01d404780450052005c009803b005e12b42ab85d90bde1f0c41188331646025411b8dff0b3a0a2c2428a010b5a02f42ed80670e310116047802f0052005c00985d9012601143fe826308e6043459e85db0e3219f42f787c30262275a049c029002e004c01d85d9026a0592014c0170026023c2ec803b000600a409f80358bb217c4558803510cd00a604782710bb204fc13a809309521ff458e8028812700bc04740178026005a047c08f0123004c011408f849e05ea024c0490c96377a046c4030075021e1c8803a810b09c40114083871600ea03ec3530075016649382710b7216f4011405782ae19940aa403b80760164292805714590166009896f11c20764512400d8a16003202bc03b002217cc24a8a20803b007403e403b945e2b8c01d805704e224ea02bc013144a076c4b7403b807628ba01fc6bd065e00fa02ac05700b1007602a801c80cf19f478c810d095a1a4c0078629079202bc130401d805e155c277806700b61c6428483470106009c28f801d0d9e0b642f782211285020e017801d00ce1764041847d04ca074c01087168107019c00e851f010602142f788f503a6250c010c4a5004102162ec851f0106007441b40838aae13bc284834700ce016c38c86cf000209ec1088432803b13bc00e40678026220c00980030fa5016e2ec80671046019c2f78001170605fc26e805b0bb5019e0338083091a019c12a816280cf17c42ec8271129e019c575808508e6011424040858bb217c40008271129e019c57585db0b7e2a42041c5f10002020c53a85c1041e176a041c2710002020c02a85db0b82252c0ed80131309020e0018a770b82176c23f8a248053155c3f8401b803600a2040c01b154101fe28389f880fb14ac001852c80f7248400cc013003101e603e801080c30c341f6404f8926004200cc019002201e200cc073000211cc03c86790926125400c80611392000403f807b03b2013a03fc0010a4601fc259808112ba258c4ad843712c1020600081d9139901fe4de81d912bd018600c8079092a124c33c847300e60b7c03f8061130209c411440618a460b7c4c5896f0b9212cc20e82df0102020c4c681ef06f2018470f8bc9072e1b7c1a786fd12e209ac28885530aba139427585411331020e2e482df06a62f241bc8996810325e44bd82a91362387a03fc07905be01f624a8764803301e424a867908e601cc292807d00320b7c4c5807f0be6260a03fc2df0a4201fc2f9899480ff1724259841d03de0de40308e1f072e1b7c37e826b0a221574275808e803301e42928495003101ee2f989668033000400c89c880f301e416f800105ca276203ccab100f201ec001809680f32ac403c80030f8501e62978271017101ce50d890700fe020403c8a8d00e6004c4c3802f0106224c13d811b14a5020e03c8a8d027e184a040c079151a241c00082e3138d01e6483807900ff2a0c00981d9130d01e603c8525151501e62f98043150101d63e0811d003901ce03a8a8d090a121c23f8a53150229c470b807305fe08f203ac473002101ce54180030c2501be25381a1049203e200dc06f0026006c3cf87750be2207400181d9105501be00d85ef107501862598dc7083a17141bc847b08b5006e00d884300871254008401b903a210c009880b0022124c29b867908e616dc040808500fe01bc377864f0d32018431f807300861fa43f6887700362b2c3a340438022124c3fb84b3083a19e4008849300de1bbc34c863f00e6193c37486dd0da211cc040807f10ee010c4178e1f0fad010e2db85210a46) (ReplayFast.packedGroup 5 0x4f40b9401f805631aa00acdf506d60cfc19e809d18d5003e0018023004a00a41378089007e0cc4009801b0022007c01a810d001e005412089ad00e6065c013836914e60dac4e78b1b0db617742af8099000201a2013c029004600840128027005d005601080250052009c1988319000e091449980b302d2006428c807e801f00a40118021004a009c00d800f0e7600c2007c0030052053c00d802d00220cc40118035029a045c00f8679004a009c044803f0e1a097c3378073007213042ee809300b2019c0078019002900d60d1819d02ba01840254023800600a413783310022055c3328ddb0046068c176830d009500a61988259004238940018021004a010c014801b00630da4017c067003202ca014c0210662180c01480030042145c012833104b209dc290802f003637d43f38043003e09cc4e7803105f630cc03b403180420a82017c003004a006c6fa8a7306ee0cc40108001005a0f4c101880d015201cc33c83fb1c2a01a2014c02900570004033402983e2000c010804305f60a8200fc003003e0cc433c812102ba0f4c0168c6a802b00a405580e7002a020c6818d3300822d7a014c087007630e424c8be8804b000c198825900ca010c0228021165a09dc28b8561013e045c70a402184e20082011c6651299008600185250121001e00180130086262c56180030026001c0218030800f000c0108013000e01245ad899a800f000c01082331c0a019400984ad000e2d6c04a898f1252075c48f400780060bf42f380371bbe001a010c0030042004c53380228043000c009802500fa00442398021005206f44cc8073082e1bda014c0131525008600180130086262c17e802500fa008403984c1005600a459c8da08057000c012801108e601f4039806b0d9a1b94011802100861304009898b05fa14041e2827104523d040b4802900d2015c0c340298026006445d40258036088a011c003002601e2010c6790005007629282868037013c0014007800625544d685710bfe001c039821f0049005604380831af5003e0078c35007630f2007c087010636ea003c1a702e5000e0038b830005001e009801d000e000e0158002800f001c040801b006a003c158801480370234001400780f6000c2c180230006160c41982970006160c4118071000e008404b40078006160c4118029052e01d4003803500de0054039801b007a00ba014c0030b06011c0148002804707940e981328007004c0018ab10006008c02d827103a62342001c0230026016c00180968047004c02d827100460722036c435100e0142034c0690106369c69584991b45019e0338c1b01063672033c03b010e)) (q (ReplayFast.packedGroup 4 0x19e400b8023000a003401289ba801b000c0028023008600344e44005800600a400f80190036010c33c8021000e0044239800514f2003400581d5026100a601180210c01009600186790a4a0132006c5f30006007c00b85250086006c00686830daa2afc416400d8006008c00b85250042180400680210012001c4eb801916fe0092011c003003e005c2928019000e00b4011808f005200ac78c8a008057006c34186d500b900a60018017003e008c0478525003619e4008847300521a0c36a8a49004f009c21a40298006005c00f8023000e149401680190cf23c6404789ee804f105c0394023800600b400c801b008619e400884730026002c02886830daa10d420a8a74803f000c01180430012225400b85f30006149400f4025800a226a011c003002e149400d80430046001a006c02100362984003800d1369008e087882c802f008c01080090a5209c400180070032010c33c80130036074c2628053014a005c5b2805f005a24ba00bc0070026006c00b4021800600842918043050d008e0ec80068043000c2908523000e076402182b2803f0024003801b14d2043c450401580c60024003801b10a6002a007cdf70fca01f442a40098006008c0108025005200fc198801b0cf2003c11f80a1001206640cd815d0356040c18b8015003e) (q (ReplayFast.packedGroup 3 0x23dc00580050012001c00087e510b5000600080050012001c36b8685001a2dfc42d400d80061b3436c86d30dfa105400580010b920a94002801b0cf200840048007002211cc02a808b08ba0aac2f9891f0a4a00cc489400b80060014021890e8003000c002801b008600442398013001a003c00a800b11861054000802d00d9003e0068005118e000c0078005005a00040048007002e216c59388d2802f001400d88f6801f0024002801b0d061b5400b88f70006001c0088473001d005e001800500860072006c003000a006c33c8009000e0044239884f11d222fc0878001005a233478c86830daa009a002c0030086) (ReplayFast.packedGroup 0 0xc17e8003000a19e447f80050036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30316 : (runProg 6 (evenMask 217) (s30316,get4 s30316 0) p30316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h18 h40 h63 h64 h76 h80 h84 h88 h94 h96 h99 h100 h104 h109 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R (R Z5585 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2041 40),Z6808,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3323⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5007,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2253,(R Z6938 u80 80),Z2253,Z2253⟩,Z3568⟩,⟨⟨(R u65 Z424 65),(R (R Z5165 u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,Z6172,Z1458,Z1458⟩,⟨Z2560,Z7259,Z2560,Z2560⟩,Z3789⟩,⟨⟨(R Z647 u109 109),Z5384,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1791,Z6592,Z1791,Z1791⟩,⟨(R Z2877 u127 127),(R Z7614 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1048,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1048,Z1048⟩,⟨(R u57 Z2102 57),Z6844,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3376⟩,⟨⟨Z290,(R (R Z5055 u63 63) u127 127),Z290,Z290⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5865 u63 63) u127 127),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7046 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),Z6260,(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R u116 Z2694 116),(R Z7325 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3866⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5420,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z7745,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4730 u63 63) u127 127),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1106 88),(R (R Z5746 u63 63) u127 127),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2173,Z6871,Z2173,Z2173⟩,Z3430⟩,⟨⟨(R u71 Z319 71),(R (R Z5094 u84 84) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,Z5996,Z1376,Z1376⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z7075 u80 80) u99 99),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R u76 Z525 76),Z5271,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1703 65),Z6404,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2766,(R Z7413 u80 80),Z2766,Z2766⟩,(R Z4076 u100 100)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R Z5480 u63 63) u127 127),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u40 Z1937 40),Z6740,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3021 57),(R Z7822 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4935,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2221,Z6900,Z2221,Z2221⟩,Z3493⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1398,Z6056,Z1398,Z1398⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7155 u99 99),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3725⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5321,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1746,Z6470,Z1746,Z1746⟩,⟨Z2829,Z7569,Z2829,Z2829⟩,(R Z4154 u84 84)⟩,⟨⟨(R u18 Z888 18),(R Z5529 u100 100),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6766,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R Z3120 u128 128),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4644 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z973 18),(R Z5663 u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 Z2048 40),Z6815,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3327⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5019,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u12 12),Z6959,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3575⟩,⟨⟨(R u65 Z431 65),(R Z5174 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z6196,Z1484,Z1484⟩,⟨(R Z2611 u82 82),(R Z7275 u99 99),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3824⟩,⟨⟨Z652,Z5397,Z652,Z652⟩,⟨(R u40 Z1823 40),Z6628,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 (R u88 Z2917 88) 116),Z7646,(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,(R Z5703 u100 100),Z1058,Z1058⟩,⟨(R u121 Z2123 121),(R Z6849 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩,⟨⟨Z294,(R Z5071 u84 84),Z294,Z294⟩,⟨Z1347,(R (R Z5872 u63 63) u127 127),Z1347,Z1347⟩,⟨(R u126 Z2391 126),Z7056,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3633⟩,⟨⟨(R u76 Z481 76),Z5205,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 Z1584 96),Z6272,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7354,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5452 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,Z6721,Z1898,Z1898⟩,⟨(R u121 Z2958 121),(R Z7753 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4905 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5758,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,Z6884,Z2183,Z2183⟩,Z3446⟩,⟨⟨(R u71 Z324 71),(R (R Z5103 u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z6004 u99 99),Z1384,Z1384⟩,⟨(R Z2452 u127 127),(R Z7100 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3694⟩,⟨⟨(R u76 Z574 76),Z5282,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1713,Z6420,Z1713,Z1713⟩,⟨(R u126 Z2800 126),(R Z7430 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R Z5493 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z6745,Z1957,Z1957⟩,(R u57 Z3034 57),(R (R Z4484 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4950,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5787 u63 63) u127 127),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R Z2237 u99 99),Z6919,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3503⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5148 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1419 u12 12) u32 32),Z6092,(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨(R u57 Z2512 57),Z7182,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨Z599,(R (R Z5326 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1759 u100 100),Z6492,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2849 u63 63),Z7588,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4168 u84 84)⟩,⟨⟨Z921,(R (R Z5541 u63 63) u127 127),Z921,Z921⟩,⟨(R u7 Z1990 7),(R Z6772 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4652,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1025,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1025,Z1025⟩,⟨(R u40 Z2054 40),Z6821,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3352⟩,⟨⟨Z262,(R Z5031 u109 109),Z262,Z262⟩,⟨(R u121 Z1279 121),(R (R Z5846 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z6976,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3589⟩,⟨⟨(R Z461 u12 12),(R Z5181 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1495 u94 94),Z6212,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2637 u52 52),(R Z7297 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3837⟩,⟨⟨Z663,Z5406,Z663,Z663⟩,⟨(R u40 Z1831 40),(R Z6652 u99 99),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2945 57),(R Z7672 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5715,Z1072,Z1072⟩,⟨Z2151,Z6857,Z2151,Z2151⟩,Z3390⟩,⟨⟨Z298,(R Z5079 u84 84),Z298,Z298⟩,⟨Z1361,Z5962,Z1361,Z1361⟩,⟨Z2401,(R Z7061 u99 99),Z2401,Z2401⟩,Z3645⟩,⟨⟨Z493,(R (R Z5221 u63 63) u127 127),Z493,Z493⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z6304 u80 80),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2719,Z7366,Z2719,Z2719⟩,Z3963⟩,⟨⟨(R Z754 u80 80),(R (R Z5463 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1920,Z6728,Z1920,Z1920⟩,⟨(R u121 Z2962 121),Z7765,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4913 u84 84) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z5766 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6889,Z2189,Z2189⟩,Z3469⟩,⟨⟨(R u71 Z328 71),(R Z5111 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,Z6028,Z1388,Z1388⟩,⟨Z2461,Z7114,Z2461,Z2461⟩,Z3710⟩,⟨⟨(R u76 Z581 76),Z5301,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1724,Z6428,Z1724,Z1724⟩,⟨(R u126 Z2809 126),(R Z7455 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4108⟩,⟨⟨(R Z859 u82 82),(R (R Z5502 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1969,Z6754,Z1969,Z1969⟩,(R u121 Z3058 121),(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4965 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R Z2241 u99 99),Z6924,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3521⟩,⟨⟨Z387,(R Z5152 u84 84),Z387,Z387⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6108,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u121 Z2538 121),Z7217,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3754⟩,⟨⟨Z618,Z5367,Z618,Z618⟩,⟨Z1763,Z6548,Z1763,Z1763⟩,⟨Z2855,Z7593,Z2855,Z2855⟩,(R Z4184 u84 84)⟩,⟨⟨Z938,(R (R Z5558 u63 63) u127 127),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z6783 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u64 (R u62 Z3276 62) 64),Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,(R (R Z5685 u100 100) u109 109),Z1041,Z1041⟩,⟨(R u57 Z2091 57),Z6828,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3359⟩,⟨⟨Z269,Z5047,Z269,Z269⟩,⟨(R u18 Z1302 18),(R (R Z5852 u63 63) u127 127),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2310,Z7012,Z2310,Z2310⟩,Z3596⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1553,(R Z6236 u80 80),Z1553,Z1553⟩,⟨(R u116 Z2644 116),(R Z7301 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3859⟩,⟨⟨Z687,(R (R Z5414 u63 63) u127 127),Z687,Z687⟩,⟨Z1876,Z6700,Z1876,Z1876⟩,⟨(R u121 Z2950 121),(R Z7734 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4726 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5725 u109 109),Z1076,Z1076⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6863 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z312 7),(R Z5086 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1368,Z5980,Z1368,Z1368⟩,⟨(R (R Z2425 u15 15) u63 63),(R Z7070 u80 80),(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3661⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5249 u100 100),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u1 Z1672 1),(R (R Z6324 u80 80) u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7380 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4060⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5473 u109 109),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1924,(R Z6733 u80 80),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7799 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4919 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5772,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2207,(R Z6894 u99 99),Z2207,Z2207⟩,Z3473⟩,⟨⟨(R u71 Z332 71),(R (R Z5129 u84 84) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,Z6038,Z1392,Z1392⟩,⟨(R u64 (R u40 Z2474 40) 64),Z7139,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3716⟩,⟨⟨(R u76 Z588 76),(R (R Z5312 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1734,Z6456,Z1734,Z1734⟩,⟨(R u126 Z2816 126),(R (R Z7470 u80 80) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u18 Z879 18),(R (R Z5508 u63 63) u127 127),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z1974 u104 104),Z6760,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3071,Z4514⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5000 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1235,(R (R Z5810 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2245,(R Z6933 u80 80),Z2245,Z2245⟩,Z3534⟩,⟨⟨(R u65 Z415 65),(R (R Z5157 u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1433 96),Z6136,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 Z2547 121),(R Z7250 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨(R Z625 u15 15),Z5376,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1773,Z6572,Z1773,Z1773⟩,⟨(R Z2873 u127 127),Z7601,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4200⟩,⟨⟨Z943,(R (R Z5571 u63 63) u127 127),Z943,Z943⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6789 u80 80),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3319,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4622 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R (R Z5586 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z2042 40),Z6810,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3324⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5008,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,(R (R Z6939 u80 80) u99 99),Z2254,Z2254⟩,Z3569⟩,⟨⟨(R u65 Z427 65),(R (R Z5168 u84 84) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z6176 u80 80),Z1461,Z1461⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7265 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R Z649 u109 109),Z5387,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u40 Z1819 40),Z6600,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2878,(R Z7615 u99 99),Z2878,Z2878⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5693 u100 100),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6845,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3378⟩,⟨⟨Z291,(R (R Z5056 u63 63) u127 127),Z291,Z291⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5868 u63 63) u127 127),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u126 Z2386 126),Z7047,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨(R u76 Z478 76),Z5194,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 Z1580 96),Z6264,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u116 Z2697 116),Z7326,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3868⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5423 u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1894,(R Z6716 u80 80),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z7748 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4731 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1118 88),(R (R Z5751 u63 63) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2175,Z6873,Z2175,Z2175⟩,Z3441⟩,⟨⟨(R u71 Z320 71),(R Z5095 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,Z5998,Z1378,Z1378⟩,⟨(R Z2449 u109 109),(R Z7076 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3690⟩,⟨⟨(R u76 Z526 76),Z5274,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1704 65),Z6410,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2767,(R (R Z7416 u80 80) u99 99),Z2767,Z2767⟩,Z4082⟩,⟨⟨(R u1 Z823 1),(R Z5483 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6741 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7827 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4936 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5782 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z6901,Z2222,Z2222⟩,Z3495⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5141 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1403,Z6068,Z1403,Z1403⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7160,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3727⟩,⟨⟨(R u76 Z596 76),Z5322,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1755,Z6472,Z1755,Z1755⟩,⟨Z2832,Z7572,Z2832,Z2832⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u18 Z890 18),(R Z5530 u100 100),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6767,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u126 (R u121 Z3155 121) 126),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R Z5665 u100 100),Z978,Z978⟩,⟨(R u40 Z2049 40),Z6817,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3328⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5020 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2272 76),Z6961,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3581⟩,⟨⟨Z436,(R Z5175 u84 84),Z436,Z436⟩,⟨Z1485,Z6200,Z1485,Z1485⟩,⟨Z2613,Z7280,Z2613,Z2613⟩,Z3830⟩,⟨⟨Z653,(R (R Z5402 u63 63) u127 127),Z653,Z653⟩,⟨(R u40 Z1825 40),(R Z6632 u99 99),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2939 57),Z7654,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4691 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1064,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1064,Z1064⟩,⟨(R u121 Z2125 121),Z6850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩,⟨⟨Z295,(R (R (R Z5072 u63 63) u84 84) u127 127),Z295,Z295⟩,⟨Z1349,Z5956,Z1349,Z1349⟩,⟨(R u126 Z2393 126),Z7058,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3635⟩,⟨⟨(R u76 Z482 76),Z5206,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 Z1585 96),Z6284,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7355 u99 99),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3931⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,Z6723,Z1900,Z1900⟩,⟨(R u121 Z2959 121),Z7755,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4907 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u7 Z1143 7),Z5759,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z6885,Z2185,Z2185⟩,Z3449⟩,⟨⟨(R u71 Z325 71),(R Z5104 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,Z6008,Z1385,Z1385⟩,⟨(R (R Z2453 u109 109) u127 127),Z7101,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3696⟩,⟨⟨(R u76 Z575 76),(R (R Z5284 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1714,(R Z6422 u99 99),Z1714,Z1714⟩,⟨(R u126 Z2803 126),(R (R Z7446 u80 80) u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4094⟩,⟨⟨(R u65 Z853 65),Z5496,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1959,(R Z6749 u80 80),Z1959,Z1959⟩,(R u121 Z3046 121),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4951 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1212 88),(R (R Z5788 u63 63) u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2238,Z6920,Z2238,Z2238⟩,Z3505⟩,⟨⟨(R u71 Z361 71),(R (R Z5149 u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1420 u12 12) u32 32),Z6100,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u57 Z2518 57),(R (R Z7195 u80 80) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨Z605,(R Z5358 u100 100),Z605,Z605⟩,⟨(R Z1760 u100 100),Z6536,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2850 u63 63),Z7589,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4170 u84 84)⟩,⟨⟨Z922,Z5548,Z922,Z922⟩,⟨(R u7 Z1993 7),Z6773,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3207 126),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,(R Z5673 u100 100),Z1027,Z1027⟩,⟨(R u40 Z2055 40),(R Z6822 u99 99),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3353⟩,⟨⟨Z265,(R (R (R Z5035 u63 63) u109 109) u127 127),Z265,Z265⟩,⟨(R u121 Z1280 121),(R (R Z5849 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2284 76),Z6993,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3591⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1496 u94 94),Z6224,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2638 u52 52),(R Z7298 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3840⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5407 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1833,Z6660,Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z7674,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4719 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1073,(R (R Z5716 u63 63) u127 127),Z1073,Z1073⟩,⟨(R (R Z2157 u46 46) u58 58),Z6859,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u7 Z305 7),(R (R Z5080 u84 84) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1363,Z5964,Z1363,Z1363⟩,⟨Z2402,Z7062,Z2402,Z2402⟩,Z3647⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5229,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1659,(R Z6312 u80 80),Z1659,Z1659⟩,⟨Z2735,(R Z7370 u99 99),Z2735,Z2735⟩,Z3967⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z5469,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R Z1921 u109 109),Z6730,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2963 121),(R Z7776 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4914 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6891,Z2194,Z2194⟩,Z3470⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,Z6030,Z1389,Z1389⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z7130 u99 99),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3712⟩,⟨⟨(R u76 Z582 76),(R (R Z5302 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1726,Z6436,Z1726,Z1726⟩,⟨(R u126 Z2812 126),(R Z7457 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4114⟩,⟨⟨(R u18 Z875 18),Z5504,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z1971 u104 104),Z6756,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z3059 121),(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4971 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1224 88),Z5800,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2242,(R Z6925 u99 99),Z2242,Z2242⟩,Z3522⟩,⟨⟨(R u1 Z389 1),(R Z5153 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),(R Z6112 u80 80),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2541 121),(R Z7220 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R Z620 u15 15),Z5371,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1764 u100 100),Z6556,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2863,Z7594,Z2863,Z2863⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z940,(R Z5559 u109 109),Z940,Z940⟩,⟨(R u71 Z2018 71),(R Z6785 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 (R u62 Z3278 62) 64),Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4670 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z1044,Z1044⟩,⟨(R u57 Z2093 57),Z6840,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3372⟩,⟨⟨Z270,Z5048,Z270,Z270⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5859 u63 63) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7016 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3606⟩,⟨⟨(R u76 Z470 76),(R Z5188 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1564,Z6244,Z1564,Z1564⟩,⟨(R u116 Z2646 116),(R Z7303 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3861⟩,⟨⟨Z696,(R (R Z5416 u63 63) u127 127),Z696,Z696⟩,⟨Z1877,Z6708,Z1877,Z1877⟩,⟨(R u121 Z2951 121),Z7735,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4308⟩⟩,⟨⟨⟨Z35,(R (R Z4727 u63 63) u127 127),Z35,Z35⟩,⟨(R u18 Z1082 18),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6865 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,Z5984,Z1372,Z1372⟩,⟨(R (R Z2426 u15 15) u63 63),(R Z7072 u80 80),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3663⟩,⟨⟨(R Z519 u15 15),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1692 65),(R Z6328 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,Z7384,Z2758,Z2758⟩,Z4064⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z5474,(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨(R u40 Z1925 40),Z6735,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7800 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4399⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5773 u63 63) u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2210,Z6895,Z2210,Z2210⟩,Z3475⟩,⟨⟨(R u71 Z333 71),(R (R Z5133 u84 84) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,Z6040,Z1393,Z1393⟩,⟨Z2481,Z7141,Z2481,Z2481⟩,Z3718⟩,⟨⟨(R u76 Z592 76),(R Z5315 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1735,Z6460,Z1735,Z1735⟩,⟨(R u126 Z2818 126),(R (R Z7471 u80 80) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u18 Z882 18),(R Z5521 u100 100),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1975,Z6761,Z1975,Z1975⟩,(R (R Z3095 u52 52) u58 58),Z4518⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 Z1239 57),(R (R Z5813 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,(R Z6934 u80 80),Z2247,Z2247⟩,Z3563⟩,⟨⟨(R u65 Z418 65),(R Z5161 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1436 76),(R Z6144 u99 99),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2548 121),Z7251,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z628,Z5377,Z628,Z628⟩,⟨Z1787,(R Z6576 u99 99),Z1787,Z1787⟩,⟨Z2874,(R Z7605 u99 99),Z2874,Z2874⟩,(R Z4206 u100 100)⟩,⟨⟨Z958,Z5577,Z958,Z958⟩,⟨(R u40 Z2031 40),(R Z6790 u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3320,Z4595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4624 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5661 u100 100),Z969,Z969⟩,⟨(R u40 Z2044 40),(R Z6811 u99 99),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3325⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5828 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,(R Z6940 u80 80),Z2256,Z2256⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R (R Z5170 u84 84) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6184,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2589 116),(R Z7272 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3809⟩,⟨⟨(R Z650 u109 109),(R (R Z5389 u63 63) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1820,(R Z6604 u99 99),Z1820,Z1820⟩,⟨(R u64 (R u40 Z2886 40) 64),(R Z7617 u99 99),(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1054,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z6847,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨Z292,(R Z5059 u84 84),Z292,Z292⟩,⟨Z1341,(R (R Z5870 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z7053 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R u76 Z479 76),Z5199,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 Z1581 96),(R Z6266 u99 99),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u116 Z2703 116),Z7337,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),Z5426,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1895,Z6718,Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z7750 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4732 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5752 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2177,Z6878,Z2177,Z2177⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R Z5096 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z6000,Z1379,Z1379⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7078 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3691⟩,⟨⟨(R u76 Z529 76),(R (R Z5276 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1706 u99 99),Z6412,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2769,(R Z7417 u80 80),Z2769,Z2769⟩,Z4086⟩,⟨⟨(R u1 Z827 1),(R Z5484 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1955,Z6742,Z1955,Z1955⟩,(R u57 Z3032 57),(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4941,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5784,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2234,(R Z6902 u80 80),Z2234,Z2234⟩,Z3498⟩,⟨⟨(R u7 Z339 7),(R Z5145 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1409,(R Z6076 u99 99),Z1409,Z1409⟩,⟨Z2507,(R Z7173 u80 80),Z2507,Z2507⟩,Z3733⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5323,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1757,Z6480,Z1757,Z1757⟩,⟨Z2837,Z7574,Z2837,Z2837⟩,(R Z4162 u84 84)⟩,⟨⟨Z917,(R (R (R Z5531 u63 63) u100 100) u127 127),Z917,Z917⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6769,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u126 (R u121 Z3157 121) 126),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z984 18),(R Z5669 u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u40 Z2052 40),Z6819,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3337⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5021 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2275 76),Z6965,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3582⟩,⟨⟨Z440,(R Z5176 u84 84),Z440,Z440⟩,⟨Z1487,Z6204,Z1487,Z1487⟩,⟨Z2632,(R Z7294 u80 80),Z2632,Z2632⟩,Z3833⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨Z1827,(R Z6640 u99 99),Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z7661,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4698,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1067,Z1067⟩,⟨(R Z2131 u109 109),Z6852,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3386⟩,⟨⟨Z296,(R (R Z5076 u84 84) u100 100),Z296,Z296⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨(R u126 Z2394 126),Z7059,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨Z485,(R (R Z5207 u63 63) u127 127),Z485,Z485⟩,⟨(R Z1605 u127 127),Z6292,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7356,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3935⟩,⟨⟨(R u71 Z749 71),Z5455,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1903,(R Z6724 u99 99),Z1903,Z1903⟩,⟨(R u121 Z2960 121),Z7756,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4910 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R (R Z5760 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z6886 u80 80),Z2187,Z2187⟩,Z3456⟩,⟨⟨(R u71 Z326 71),(R Z5106 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,Z6016,Z1386,Z1386⟩,⟨Z2454,(R Z7111 u99 99),Z2454,Z2454⟩,Z3707⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1720,(R Z6424 u99 99),Z1720,Z1720⟩,⟨(R u126 Z2806 126),(R Z7447 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4096⟩,⟨⟨(R u65 Z854 65),(R (R Z5498 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1960,Z6751,Z1960,Z1960⟩,(R u121 Z3047 121),(R Z4490 u100 100)⟩⟩,⟨⟨⟨Z141,Z4955,Z141,Z141⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5789 u109 109),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2239 u99 99),Z6922,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3517⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5150 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u96 Z1421 96),Z6104,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u57 Z2522 57),(R Z7196 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩,⟨⟨Z606,(R Z5361 u100 100),Z606,Z606⟩,⟨(R Z1761 u100 100),(R Z6542 u99 99),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2851 u63 63),(R Z7590 u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4182 u84 84)⟩,⟨⟨Z924,Z5552,Z924,Z924⟩,⟨(R u7 Z1995 7),(R Z6780 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z5678 u100 100),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z6823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨Z267,(R (R Z5041 u63 63) u127 127),Z267,Z267⟩,⟨Z1282,Z5850,Z1282,Z1282⟩,⟨(R u76 Z2287 76),Z6995,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3593⟩,⟨⟨(R Z464 u12 12),(R Z5183 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1497 u94 94),Z6232,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 Z2640 116),(R Z7299 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3854⟩,⟨⟨Z683,Z5409,Z683,Z683⟩,⟨(R u40 Z1836 40),Z6664,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7675,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4720 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,(R Z5717 u109 109),Z1074,Z1074⟩,⟨(R (R Z2159 u46 46) u58 58),Z6860,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R u7 Z306 7),(R Z5081 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1364,Z5968,Z1364,Z1364⟩,⟨Z2403,Z7064,Z2403,Z2403⟩,Z3649⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5234 u63 63) u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u1 Z1663 1),(R Z6316 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7377 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5470,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R Z1922 u109 109),Z6731,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2964 121),(R Z7778 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4915 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5768,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2196,Z6892,Z2196,Z2196⟩,Z3471⟩,⟨⟨(R u71 Z330 71),(R (R Z5127 u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,Z6032,Z1390,Z1390⟩,⟨(R u40 Z2463 40),Z7131,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3713⟩,⟨⟨(R u76 Z586 76),(R (R Z5309 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1729,Z6440,Z1729,Z1729⟩,⟨(R u126 Z2813 126),(R (R Z7461 u80 80) u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u18 Z876 18),(R (R Z5505 u63 63) u127 127),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R Z1972 u104 104),(R Z6757 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z3060 121),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4992 u100 100),Z164,Z164⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5801 u63 63) u127 127),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2243,Z6926,Z2243,Z2243⟩,Z3524⟩,⟨⟨(R u1 Z392 1),(R Z5154 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),Z6120,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),Z7221,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩,⟨⟨(R Z621 u15 15),(R (R Z5372 u63 63) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1766,Z6560,Z1766,Z1766⟩,⟨Z2864,Z7596,Z2864,Z2864⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z941,(R Z5562 u109 109),Z941,Z941⟩,⟨(R u71 Z2019 71),(R (R Z6786 u80 80) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4671 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z5690 u100 100),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z6841 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨Z271,(R (R Z5050 u63 63) u127 127),Z271,Z271⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5861 u63 63) u127 127),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7026,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z473,(R (R (R Z5189 u63 63) u84 84) u127 127),Z473,Z473⟩,⟨(R (R Z1574 u15 15) u32 32),Z6248,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2665 u99 99),Z7320,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3863⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5417 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R Z7741 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4728 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5737 u63 63) u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2167,(R Z6866 u99 99),Z2167,Z2167⟩,Z3427⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5092 u84 84),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1373,Z5990,Z1373,Z1373⟩,⟨Z2432,(R Z7073 u80 80),Z2432,Z2432⟩,Z3670⟩,⟨⟨(R u76 Z522 76),Z5268,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),(R Z6340 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,Z7385,Z2761,Z2761⟩,Z4068⟩,⟨⟨Z811,Z5475,Z811,Z811⟩,⟨(R u40 Z1928 40),Z6738,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7804,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4405⟩⟩,⟨⟨⟨Z88,Z4921,Z88,Z88⟩,⟨(R u71 Z1167 71),(R (R Z5778 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z6897,Z2213,Z2213⟩,Z3489⟩,⟨⟨Z334,(R (R Z5134 u84 84) u100 100),Z334,Z334⟩,⟨Z1394,(R Z6044 u80 80),Z1394,Z1394⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7145 u99 99),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3719⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5317,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1738,Z6464,Z1738,Z1738⟩,⟨Z2825,(R Z7476 u80 80),Z2825,Z2825⟩,(R Z4148 u84 84)⟩,⟨⟨(R u18 Z885 18),(R (R Z5524 u100 100) u109 109),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R Z1976 u104 104),Z6763,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u116 Z3105 116),Z4519⟩⟩,⟨⟨⟨Z194,(R Z5004 u109 109),Z194,Z194⟩,⟨(R u57 Z1242 57),(R (R Z5815 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z6936 u80 80),Z2248,Z2248⟩,Z3564⟩,⟨⟨(R u65 Z421 65),(R Z5163 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6148,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u121 Z2550 121),Z7254,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩,⟨⟨Z631,Z5380,Z631,Z631⟩,⟨Z1788,Z6580,Z1788,Z1788⟩,⟨(R Z2875 u127 127),Z7606,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4208 u100 100)⟩,⟨⟨(R Z964 u84 84),(R (R Z5580 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2032 40),(R Z6792 u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z3321,Z4598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4636 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 Z972 18),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u40 Z2047 40),Z6812,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R Z6942 u80 80),Z2259,Z2259⟩,Z3572⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6188,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2598 116),(R Z7274 u99 99),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3823⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1822,Z6620,Z1822,Z1822⟩,⟨(R u116 (R u88 Z2911 88) 116),Z7627,(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1056,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1056,Z1056⟩,⟨(R u121 Z2119 121),Z6848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨Z293,(R Z5069 u84 84),Z293,Z293⟩,⟨Z1346,(R (R Z5871 u63 63) u127 127),Z1346,Z1346⟩,⟨(R u126 Z2390 126),Z7055,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3632⟩,⟨⟨(R u76 Z480 76),Z5201,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 Z1582 96),(R Z6268 u99 99),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7339,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3881⟩,⟨⟨(R u71 Z745 71),Z5427,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,Z6719,Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z7751 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4904 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1129,Z5754,Z1129,Z1129⟩,⟨Z2180,Z6882,Z2180,Z2180⟩,Z3445⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R Z6002 u99 99),Z1381,Z1381⟩,⟨(R (R Z2451 u109 109) u127 127),Z7097,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3692⟩,⟨⟨Z545,Z5279,Z545,Z545⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨Z2770,(R Z7428 u80 80),Z2770,Z2770⟩,Z4087⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1956,Z6744,Z1956,Z1956⟩,(R u57 Z3033 57),(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5786,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2236 u99 99),Z6911,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3501⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5146 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1415 u12 12) u32 32),Z6080,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u57 Z2509 57),(R Z7181 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5324,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1758,Z6484,Z1758,Z1758⟩,⟨Z2838,Z7577,Z2838,Z2838⟩,(R Z4164 u84 84)⟩,⟨⟨Z919,Z5539,Z919,Z919⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6771,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u126 Z3197 126),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4650,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5670 u100 100),Z1023,Z1023⟩,⟨(R u40 Z2053 40),Z6820,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3351⟩,⟨⟨Z247,Z5027,Z247,Z247⟩,⟨(R u121 Z1277 121),(R (R Z5842 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2278 76),Z6967,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3585⟩,⟨⟨Z459,(R (R (R Z5177 u63 63) u84 84) u127 127),Z459,Z459⟩,⟨Z1490,(R Z6208 u99 99),Z1490,Z1490⟩,⟨(R Z2635 u52 52),(R Z7295 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩,⟨⟨Z657,Z5405,Z657,Z657⟩,⟨(R u40 Z1829 40),(R Z6644 u99 99),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2941 57),(R Z7669 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4279⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4707 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1070,Z1070⟩,⟨Z2136,(R Z6856 u99 99),Z2136,Z2136⟩,Z3388⟩,⟨⟨Z297,(R Z5077 u84 84),Z297,Z297⟩,⟨Z1358,Z5960,Z1358,Z1358⟩,⟨(R Z2396 u109 109),Z7060,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3644⟩,⟨⟨Z491,Z5216,Z491,Z491⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6300 u80 80),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7364,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3947⟩,⟨⟨(R u71 Z751 71),Z5459,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1919 u109 109),Z6725,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2961 121),Z7763,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4912 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5765 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z6888,Z2188,Z2188⟩,Z3458⟩,⟨⟨(R u71 Z327 71),(R Z5108 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,Z6020,Z1387,Z1387⟩,⟨(R u40 Z2459 40),Z7112,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3708⟩,⟨⟨(R u76 Z580 76),(R (R Z5297 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1723,Z6426,Z1723,Z1723⟩,⟨(R u126 Z2807 126),(R (R Z7454 u80 80) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4099⟩,⟨⟨(R u65 Z856 65),Z5499,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,Z6752,Z1968,Z1968⟩,(R u121 Z3048 121),(R Z4492 u100 100)⟩⟩,⟨⟨⟨Z160,Z4962,Z160,Z160⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5793 u109 109),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2240 u99 99),Z6923,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3519⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5151 u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1424,Z6106,Z1424,Z1424⟩,⟨(R u121 Z2535 121),Z7215,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3741⟩,⟨⟨Z609,(R (R (R Z5362 u63 63) u100 100) u127 127),Z609,Z609⟩,⟨(R Z1762 u100 100),(R Z6544 u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2854,Z7591,Z2854,Z2854⟩,(R Z4183 u84 84)⟩,⟨⟨Z926,Z5556,Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z6781 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 (R u62 Z3275 62) 64),Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4662,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1038,Z1038⟩,⟨(R u57 Z2089 57),Z6825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨Z268,(R (R Z5046 u63 63) u127 127),Z268,Z268⟩,⟨Z1288,(R (R Z5851 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2289 u100 100),Z7003,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3595⟩,⟨⟨(R u76 Z467 76),(R Z5185 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1498 u94 94),(R Z6234 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 Z2643 116),(R (R Z7300 u80 80) u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3858⟩,⟨⟨Z685,(R (R Z5411 u63 63) u127 127),Z685,Z685⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z7677,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1075,(R (R Z5724 u63 63) u127 127),Z1075,Z1075⟩,⟨(R Z2160 u58 58),Z6862,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z309 7),(R Z5082 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1365,(R Z5972 u80 80),Z1365,Z1365⟩,⟨(R Z2423 u15 15),(R Z7069 u80 80),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3651⟩,⟨⟨(R Z517 u12 12),(R Z5248 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z6322 u80 80) u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7379 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4056⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),Z5471,(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨(R Z1923 u109 109),Z6732,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7797 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4387⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4918 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5771,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2198,Z6893,Z2198,Z2198⟩,Z3472⟩,⟨⟨(R u71 Z331 71),(R (R Z5128 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z6036,Z1391,Z1391⟩,⟨(R u40 Z2472 40),(R Z7138 u99 99),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3715⟩,⟨⟨(R u76 Z587 76),(R (R Z5311 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1730,Z6448,Z1730,Z1730⟩,⟨(R u126 Z2815 126),(R (R Z7468 u80 80) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4128 u84 84)⟩,⟨⟨(R u18 Z877 18),(R (R Z5507 u63 63) u127 127),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R Z1973 u104 104),Z6758,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3069 u127 127),(R (R (R Z4511 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4998 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5806 u63 63) u127 127),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2244,Z6928,Z2244,Z2244⟩,Z3531⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6124,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u121 Z2544 121),Z7232,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3763⟩,⟨⟨(R Z623 u15 15),Z5375,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1771,Z6568,Z1771,Z1771⟩,⟨(R Z2872 u127 127),Z7599,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨Z942,(R (R (R Z5565 u63 63) u109 109) u127 127),Z942,Z942⟩,⟨(R u71 Z2023 71),(R Z6787 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318,(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4672 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R Z5691 u100 100),Z1047,Z1047⟩,⟨(R u57 Z2100 57),Z6842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3375⟩,⟨⟨Z288,(R (R Z5053 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1337 u94 94),(R (R Z5862 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7037,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z476,(R (R (R Z5191 u63 63) u84 84) u127 127),Z476,Z476⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),Z6256,(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R u116 Z2693 116),Z7322,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3864⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5419 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1888,Z6714,Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z7742,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4729 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1105 88),(R (R Z5742 u63 63) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2171,(R Z6868 u99 99),Z2171,Z2171⟩,Z3428⟩,⟨⟨(R u71 Z318 71),(R Z5093 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,Z5992,Z1375,Z1375⟩,⟨Z2434,(R Z7074 u80 80),Z2434,Z2434⟩,Z3677⟩,⟨⟨(R u76 Z523 76),Z5270,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1695 65),(R Z6348 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,(R Z7411 u80 80),Z2764,Z2764⟩,(R Z4075 u100 100)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5478,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1931,Z6739,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7820 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5779,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,Z6898,Z2216,Z2216⟩,Z3491⟩,⟨⟨(R u7 Z335 7),(R (R Z5136 u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1396,Z6052,Z1396,Z1396⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7152 u99 99),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3721⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5318,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1744,(R Z6468 u99 99),Z1744,Z1744⟩,⟨Z2826,Z7568,Z2826,Z2826⟩,(R Z4150 u84 84)⟩,⟨⟨(R u18 Z887 18),(R Z5528 u100 100),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1977,(R Z6764 u80 80),Z1977,Z1977⟩,(R u116 Z3117 116),Z4526⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5005,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5816 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z6937 u80 80),Z2250,Z2250⟩,Z3566⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6168,Z1447,Z1447⟩,⟨(R u121 Z2551 121),(R Z7258 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3782⟩,⟨⟨Z646,(R (R Z5381 u63 63) u127 127),Z646,Z646⟩,⟨Z1790,Z6588,Z1790,Z1790⟩,⟨(R Z2876 u127 127),(R Z7612 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4214⟩,⟨⟨(R Z966 u84 84),(R (R Z5583 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2035 40),Z6806,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3322,Z4602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30316 ok30316)
