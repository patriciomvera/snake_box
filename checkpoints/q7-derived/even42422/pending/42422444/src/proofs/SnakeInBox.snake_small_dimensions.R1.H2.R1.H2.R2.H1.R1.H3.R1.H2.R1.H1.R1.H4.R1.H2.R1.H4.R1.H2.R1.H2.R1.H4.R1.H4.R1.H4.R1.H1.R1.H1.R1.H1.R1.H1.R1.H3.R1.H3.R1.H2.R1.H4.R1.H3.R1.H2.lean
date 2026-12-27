import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s39127 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 94562832187403) (lf 8191264180520473935898) (lf 155659)) (node (lf 129205167055019) (lf 1053936877918814252) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810573) (lf 1103478674856214536) (lf 1810573) (lf 1810573)) (node (lf 991351) (lf 855771899257929736) (lf 991351) (lf 991351))) (node (node (lf 221195) (lf 981886979388424203) (lf 8560081973902582349860) (lf 221195)) (node (lf 106114751783085) (lf 126450683002932) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 1130525562327777302) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 100065692762246) (lf 1117012562409111563) (lf 1071957878195994672) (lf 100065692762246)) (node (lf 103916399648939) (lf 8633941019886220738618) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 101166210785318) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7453160227091591118868) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 125351037042712) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 128649974693960) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1103509465343000646) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 7453178242589612261398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 100064886702132) (lf 891803996422455334) (lf 1335435)) (node (lf 11068262641749675245580) (lf 9150566939844758159404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 8191093033839028895752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 105562445103168) (lf 8560199067492894195748) (lf 1302667)) (node (lf 837769598262853778) (lf 837769592020877366) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1558297154224275482) (lf 1130522264061280282) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 6272559594774731063308) (lf 3277083) (lf 3277083))) (node (node (lf 120409073901723) (lf 837764092583575576) (lf 1071961177267748926) (lf 120409073901723)) (node (lf 4362592311) (lf 1053944574500323386) (lf 4362592311) (lf 4362592311)) (node (lf 1099004218327990436) (lf 1130507971483648042) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 1044923084413141012) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 1035947767908483096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 1117009263874195540) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 1130534363252768862) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 828753600967917590) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9463472261) (lf 125351036878859) (lf 118759605141592) (lf 9463472261)) (node (lf 792728653582860428) (lf 864793387331960884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 1130522263121756172) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056381) (lf 7305676339897124077576) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 981901273039798283) (lf 891813892429758502) (lf 10403094675)) (node (lf 101717107859607) (lf 981884780365283382) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 134703463268422) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 747685508469276684) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 125351036878872) (lf 1071978769453793374) (lf 4228112407)) (node (lf 105015911309471) (lf 1035933474257174592) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288199) (lf 1130514568956166192) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391835) (lf 8781397857995132813332) (lf 3391835) (lf 3391835))) (node (node (lf 1035927981531652230) (lf 1026915279751774252) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 1053967664244621398) (lf 57729259987013) (lf 57729259987013)) (node (lf 958547) (lf 7010429355525432049672) (lf 958547) (lf 958547)) (node (lf 94567328481304) (lf 8191210135125922136086) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1122439) (lf 981884780365135883) (lf 6494001601647080685604) (lf 1122439)) (node (lf 11879702695) (lf 1116998268757737524) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1103492969312894996) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 972878683709308936) (lf 3318163) (lf 3318163))) (node (node (lf 10000416900) (lf 126452897726550) (lf 8191327237512327004198) (lf 10000416900)) (node (lf 12886417590) (lf 8412697182392592056374) (lf 12886417590) (lf 12886417590)) (node (lf 23623090264) (lf 134702523777060) (lf 23623090264) (lf 23623090264)) (node (lf 3522869) (lf 828759097855049740) (lf 3522869) (lf 3522869))) (node (node (lf 12886220958) (lf 102260353220632) (lf 8781695136252470034526) (lf 12886220958)) (node (lf 106115691389089) (lf 8634058116775067467840) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032807) (lf 1130512370872401982) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 1044936278552674324) (lf 3506533) (lf 3506533))) (node (node (lf 32438747504683) (lf 8043618180232095678508) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 138000118751274) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056419) (lf 7969669054559328321544) (lf 2056419) (lf 2056419)) (node (lf 125353654517784) (lf 972865490777735194) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 548899) (lf 94563771711499) (lf 765702107344224292) (lf 548899)) (node (lf 8633913991695816810634) (lf 8412670155297269645356) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 972865489569775624) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 1035930177937129530) (lf 909828290805055524) (lf 1269899)) (node (lf 105564995961004) (lf 1035947767908483124) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426767385) (lf 1130493676758532122) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 8560199052099731406856) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 1053967666459263076) (lf 7453376415266868084784) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 981886979388538938) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162274341) (lf 1130511269750145062) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 7453178241490100633620) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 116554004594712) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 1053962166686400584) (lf 15235342531) (lf 15235342531)) (node (lf 13355929156955920744490) (lf 1103500669518282826) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473779) (lf 765699907649880086) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 105562444922932) (lf 1044926383753330726) (lf 1597603)) (node (lf 11068532859376786243596) (lf 9150620983040286703660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 1130488178260787212) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 828753600028393480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433759) (lf 1116998270033264704) (lf 8560289139485441769508) (lf 1433759)) (node (lf 1387172460461588500) (lf 8633913996089433210934) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733373595) (lf 1130534358689366042) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 7231790286609372577804) (lf 3440925) (lf 3440925))) (node (node (lf 981886983952621706) (lf 981879282806915096) (lf 999906881764573252) (lf 981886983952621706)) (node (lf 4228341815) (lf 8634058113476532584506) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616103) (lf 1130512369530224682) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 7231862348601457147924) (lf 3293515) (lf 3293515))) (node (node (lf 3691307043) (lf 1053967664244621336) (lf 3691307043) (lf 3691307043)) (node (lf 56630687899719) (lf 9150566961834990714964) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 5534653800828964536328) (lf 7449927759) (lf 7449927759)) (node (lf 3473789) (lf 8191102048734865047574) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000375941) (lf 126453166161972) (lf 891817190561988670) (lf 10000375941)) (node (lf 1433647) (lf 981886979388424244) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 1103464382010146836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455329837244) (lf 828759097586614280) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 12013723795) (lf 1035944469373550603) (lf 1044936279760633894) (lf 12013723795)) (node (lf 105015642841239) (lf 1116992771199664182) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054863) (lf 118757994176600) (lf 6376054863) (lf 6376054863)) (node (lf 3375405) (lf 909815095054909452) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 837769590141796376) (lf 7969885260326791331908) (lf 10805829783)) (node (lf 864796144299262110) (lf 8043735284817523802176) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143297191) (lf 1130531061630828592) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 828759098391920660) (lf 3539291) (lf 3539291))) (node (node (lf 7046750245) (lf 6863008545114027376684) (lf 7046750245) (lf 7046750245)) (node (lf 57729259986953) (lf 1117021358502264918) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 8559955857719852957704) (lf 811059) (lf 811059)) (node (lf 102263909990424) (lf 7969903249436533407766) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1122313) (lf 1035927979182309430) (lf 7453232293481722200100) (lf 1122313)) (node (lf 12819226795) (lf 125351037042740) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 1130488178931875862) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 7305766411889671651336) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 128649974693899) (lf 828759099868315690) (lf 116558232961156)) (node (lf 16644571321) (lf 8486529194683838267446) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1103489671851704356) (lf 7181475939) (lf 7181475939)) (node (lf 3473719) (lf 1044936278015803404) (lf 3473719) (lf 3473719))) (node (node (lf 2617548835) (lf 1053944574500093976) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 9150611986836148224064) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258185) (lf 1103509464806129726) (lf 7047258185) (lf 7047258185)) (node (lf 3424615) (lf 7969885233938512265236) (lf 3424615) (lf 3424615))) (node (node (lf 58827831894059) (lf 864785691287486508) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698504387) (lf 1103463281693196296) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763)) (node (lf 128649974185995) (lf 7453223280784909303834) (lf 128649974185995) (lf 128649974185995))))) (node (node (node (node (lf 1204357) (lf 1035922479140667403) (lf 891802896910827556) (lf 1204357)) (node (lf 26941055131685) (lf 981879282807259180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 6272631650169745866760) (lf 7986798647) (lf 7986798647))) (node (node (lf 3020038157) (lf 1053944574500093963) (lf 1071957877390688292) (lf 3020038157)) (node (lf 3557187619) (lf 1053967664244621364) (lf 3557187619) (lf 3557187619)) (node (lf 16644776148) (lf 1130500273828397082) (lf 16644776148) (lf 16644776148)) (node (lf 3293463) (lf 8781623031379431981064) (lf 3293463) (lf 3293463))) (node (node (lf 1261056275853262856) (lf 1053968765970890854) (lf 8191264192615101841456) (lf 1261056275853262856)) (node (lf 9224227823600260169882) (lf 1116994970222919738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 1103500667102363686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 765699907515662356) (lf 3227975) (lf 3227975))) (node (node (lf 6778429477) (lf 1053958868151468056) (lf 6778429477) (lf 6778429477)) (node (lf 55531042054213) (lf 1117018059967332424) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764498763978) (lf 1130531063375659082) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3408249) (lf 909815095725998102) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 116557292929076) (lf 891809493980594224) (lf 1409359877)) (node (lf 103915460059301) (lf 100060390408244) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486509076) (lf 1130496974353940492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1121531563521933496) (lf 7453232278088559411208) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473609) (lf 9328836680) (lf 8560054953404329705510) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 864791189785149494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 138000119103530) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 8191020978444014092300) (lf 3211559) (lf 3211559))) (node (node (lf 19059130388) (lf 1116987273641295896) (lf 972886383511928902) (lf 19059130388)) (node (lf 4228309023) (lf 9150611983537613340730) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798918) (lf 1130531061228175402) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 6272640663966070390804) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952352403462) (lf 1117021358502264856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8634112170965712289876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 7010393326728413020168) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 7453277321781414592534) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 136347495333899) (lf 1044942876427747396) (lf 13221666949)) (node (lf 7449485359) (lf 1116994970222805044) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1103472078591655956) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 7453277314084833198088) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7748434236364146507923) (lf 1117009264881107028) (lf 7969876236634862157862) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8486457137089800208438) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827034) (lf 138004279853160) (lf 1827034) (lf 1827034)) (node (lf 3522861) (lf 828752500785184780) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 100061329932312) (lf 8781623064364780814404) (lf 12819095707)) (node (lf 175926223028272) (lf 9150539929242110165056) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076843046387410583718) (lf 138001998348358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 7969786154746709934100) (lf 3440993) (lf 3440993))) (node (node (lf 3288637449) (lf 819749695953223724) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 8634112174264247173210) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056437) (lf 6051207670890045292552) (lf 2056437) (lf 2056437)) (node (lf 116553869885451) (lf 8560289131788860375062) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 79791760533807327459983364) (lf 864793387331960843) (lf 828755800930730020) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 116554004594740) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 1130494776001740822) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8560145008904202862600) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 136348770959446) (lf 1044936280029069354) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1103503965503078436) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8560199054298754662412) (lf 3440955) (lf 3440955))) (node (node (lf 6644097059) (lf 105558888153112) (lf 6644097059) (lf 6644097059)) (node (lf 869299194036617376) (lf 981901273039798344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712016103) (lf 1130512371275055172) (lf 16712016103) (lf 16712016103)) (node (lf 3441003) (lf 8191327227616722354196) (lf 3441003) (lf 3441003))) (node (node (lf 90068884532267570048622602) (lf 8412580083304722071596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663173) (lf 87970057986056) (lf 1663173) (lf 1663173)) (node (lf 991349) (lf 828747002958528520) (lf 991349) (lf 991349)) (node (lf 136348770959384) (lf 7453250302382673575962) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1071946882005975076) (lf 1204359)) (node (lf 59926403964941) (lf 1116987273641639980) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107586627) (lf 1130522262853320712) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 94567463469188) (lf 105557948629003) (lf 7969876235535350530084) (lf 94567463469188)) (node (lf 12282388643) (lf 1117021358502264884) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 1130511268944838682) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 5682263784414951669772) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 1117021358502264843) (lf 909831590682116158) (lf 6107389979)) (node (lf 105565801365676) (lf 8634031091878768312378) (lf 105565801365676) (lf 105565801365676)) (node (lf 125909316706469) (lf 1103512761730449446) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408201) (lf 891800697082265620) (lf 3408201) (lf 3408201))) (node (node (lf 94569074278532) (lf 126450683002904) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369543875) (lf 981901273039814740) (lf 15369543875) (lf 15369543875)) (node (lf 7315742821) (lf 1103509466550960216) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 6125057705276382412822) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 9328836660) (lf 104465953980478) (lf 2483134469)) (node (lf 97318390243469) (lf 1026920777309929524) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 1130507969470382092) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056411) (lf 8781397851398063046664) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 136347495497739) (lf 7969786164642314584102) (lf 1812127763)) (node (lf 101717107957927) (lf 8633941017687197483062) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 134702926397502) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408169) (lf 7453160222693544607756) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 4832264216) (lf 1044946176573243466) (lf 1302559)) (node (lf 106115691405471) (lf 954868679756546112) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643271) (lf 1103489672657010736) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359063) (lf 7305658332095684329492) (lf 3359063) (lf 3359063))) (node (node (lf 127005875364007) (lf 94562832252972) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457193447558) (lf 1035947767908483158) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958065) (lf 720657313366704136) (lf 1958065) (lf 1958065)) (node (lf 3506559) (lf 972878684648833046) (lf 3506559) (lf 3506559)))) (node (node (node (lf 73735) (lf 100064886849590) (lf 1044943975939375174) (lf 73735)) (node (lf 4228243495) (lf 981890277923356724) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1103486372243030036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 855785093397463048) (lf 3195139) (lf 3195139))) (node (node (lf 5704458261) (lf 119852807929867) (lf 8560181054193896308774) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062686) (lf 1103475378200330276) (lf 14967062686) (lf 14967062686)) (node (lf 3391797) (lf 7453232280287582666764) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1116992771199516696) (lf 8781623065464292442182) (lf 14966841503)) (node (lf 106115691421881) (lf 1053947873035206720) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500755045) (lf 134705745166440) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 891813891221798932) (lf 3375461) (lf 3375461))) (node (node (lf 1333122667527847972) (lf 8633895976193365557292) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12101532535098123517960) (lf 9150621013826612281444) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2056439) (lf 828744803935240200) (lf 2056439) (lf 2056439)) (node (lf 9328836632) (lf 792721505682587674) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 9195012228) (lf 954865384912748602) (lf 7010555471708161441828) (lf 9195012228)) (node (lf 4362477613) (lf 1053958868151468084) (lf 4362477613) (lf 4362477613)) (node (lf 8120901717) (lf 138001058545686) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 7969876220142187741192) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 1035947767908483083) (lf 909828291610361904) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 864793388808405050) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 6124994653782087483412) (lf 3211583) (lf 3211583))) (node (node (lf 12013838499) (lf 1116998268757737496) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1117009263874179144) (lf 5033730115) (lf 5033730115)) (node (lf 61030211084387) (lf 1130534361507938372) (lf 61030211084387) (lf 61030211084387)) (node (lf 3211631) (lf 6051225692985136201750) (lf 3211631) (lf 3211631))) (node (node (lf 102815948431523) (lf 94563771940908) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 747672312786239496) (lf 13624713357) (lf 13624713357)) (node (lf 2040053) (lf 738678308946083848) (lf 2040053) (lf 2040053)) (node (lf 837764092583575559) (lf 909828290133966874) (lf 837764092583575559) (lf 837764092583575559)))))) (node (node (node (node (node (lf 548875) (lf 94567328710700) (lf 8560199061995336056858) (lf 548875)) (node (lf 129205167022243) (lf 1116987273641525292) (lf 129205167022243) (lf 129205167022243)) (node (lf 120959836651660) (lf 1130500272620437512) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147495) (lf 882793497022201864) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 981886982677020730) (lf 855785095276511268) (lf 352267)) (node (lf 11879702701) (lf 128649974693940) (lf 11879702701) (lf 11879702701)) (node (lf 8120901705) (lf 1130531059885998102) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 8560181037701221892104) (lf 3244303) (lf 3244303))) (node (node (lf 100066162565254) (lf 1117012563684425818) (lf 7453340386469849055280) (lf 100066162565254)) (node (lf 103916399648923) (lf 9150449853951027707962) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930430971973) (lf 134702523793446) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 8191029990041315360788) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 126450682888216) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 136347495612488) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535475786) (lf 1130531063107223622) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359091) (lf 8191048005539336503318) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 102258474123275) (lf 909818394931970086) (lf 1597579)) (node (lf 11068532859376786292772) (lf 8486529189186280128556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1103463281961631756) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 8560027915313891016712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 981890277923356683) (lf 8191327236412815376420) (lf 1433739)) (node (lf 1387172460461703204) (lf 8043618185729653817398) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224209946) (lf 999883787524096026) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 6493920523659648335884) (lf 3293467) (lf 3293467))) (node (node (lf 120409073868947) (lf 94562832187416) (lf 891820490707484740) (lf 120409073868947)) (node (lf 4362592303) (lf 1116994970223034426) (lf 4362592303) (lf 4362592303)) (node (lf 1099005867796758692) (lf 1103489672254357546) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195211) (lf 1071944682177413140) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642884) (lf 1053962166686400536) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377182341) (lf 8412697198885266473044) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960551) (lf 1103512766159634536) (lf 7449960551) (lf 7449960551)) (node (lf 3391869) (lf 7231871356900223533078) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000343173) (lf 125353654517812) (lf 122058140024926) (lf 10000343173)) (node (lf 846773498580123788) (lf 102259413696564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510330671253) (lf 1130525561656688652) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 7453250292487068925960) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 1026937272333533268) (lf 909828290939273254) (lf 12013707411)) (node (lf 135802102669479) (lf 1026920777310076982) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 138001998151750) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 765699906978791436) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 126450682724376) (lf 1071984267011932264) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 1053947873035092032) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108608413863) (lf 1103500667773452336) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 6494019607249497178132) (lf 3440987) (lf 3440987))) (node (node (lf 8486322024707295297670) (lf 1035922479140732972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1117018059967332438) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 7305577260705321746440) (lf 974931) (lf 974931)) (node (lf 9328558104) (lf 7453367393773962166294) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1237127) (lf 981884783653765174) (lf 828753601907441700) (lf 1237127)) (node (lf 12819243183) (lf 116553870278708) (lf 12819243183) (lf 12819243183)) (node (lf 5973401685) (lf 1103503964429336596) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 999900281473581064) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 126450683002891) (lf 8560262118987189125158) (lf 116558232961156)) (node (lf 136352328261814) (lf 8486484158687564480566) (lf 136352328261814) (lf 136352328261814)) (node (lf 2883672) (lf 138001058660388) (lf 2883672) (lf 2883672)) (node (lf 3359031) (lf 7453277316283856453644) (lf 3359031) (lf 3359031))) (node (node (lf 12886220958) (lf 981886979388424216) (lf 12886220958) (lf 12886220958)) (node (lf 106115691323553) (lf 9150566950839874437184) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274569) (lf 1130514569895690302) (lf 7047274569) (lf 7047274569)) (node (lf 3539301) (lf 7453340371076686266388) (lf 3539301) (lf 3539301))) (node (node (lf 32438613270563) (lf 8412553061706957799468) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175328513094792527882) (lf 138001460928574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056403) (lf 8191029983444245594120) (lf 2056403) (lf 2056403)) (node (lf 126452897726488) (lf 1044923084815794202) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328825388) (lf 101166076919844) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 8486457131592242069548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 999887087334047752) (lf 974935) (lf 974935))) (node (node (lf 1400971) (lf 1035930175722176523) (lf 972878685588357156) (lf 1400971)) (node (lf 1466419) (lf 1053962166686400564) (lf 1466419) (lf 1466419)) (node (lf 16644776148) (lf 1130494776270176282) (lf 16644776148) (lf 16644776148)) (node (lf 3211543) (lf 8781559980984648679432) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 1117018059967332363) (lf 7969885249331675054128) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 1026922976333332538) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 1103490771497566246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 8191048004439824875540) (lf 3547567) (lf 3547567))) (node (node (lf 3557072931) (lf 981901273039798296) (lf 3557072931) (lf 3557072931)) (node (lf 14161633475) (lf 1117012562409111624) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164155175485482) (lf 1130522267282505802) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506547) (lf 792721505414152214) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7158066364012550996100) (lf 9060286516) (lf 891806195445710890) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 9150638997438796218412) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 137999447851020) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775325369) (lf 7010510420318724866056) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95668115947654) (lf 5771952135) (lf 8781650068370359042084) (lf 95668115947654)) (node (lf 1499191) (lf 9150422830154240180278) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 137999716450340) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 7305577262904345001996) (lf 3473693) (lf 3473693))) (node (node (lf 981886983751221386) (lf 1026915279751708696) (lf 1044942878038360132) (lf 981886983751221386)) (node (lf 4228341807) (lf 9150566947541339553850) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 1130514568553513002) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 7305649324896429572116) (lf 3342667) (lf 3342667))) (node (node (lf 6912532515) (lf 1117018059967332376) (lf 6912532515) (lf 6912532515)) (node (lf 56630151012419) (lf 8486529211176512684116) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503516619794991923246) (lf 5682227753418909384712) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 828755799991205910) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074117765) (lf 128651921014836) (lf 909831589071503422) (lf 11074117765)) (node (lf 3288719403) (lf 1026922976333217844) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1130488178797658132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986864191) (lf 7010555456314998652936) (lf 7986864191) (lf 7986864191))) (node (node (lf 14161207443) (lf 1035944471856726100) (lf 1071957877524906022) (lf 14161207443)) (node (lf 100617327796375) (lf 954863182332723254) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 134704671227992) (lf 778327) (lf 778327)) (node (lf 3440941) (lf 972865489838211084) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 864791188308672536) (lf 8560181070686570725444) (lf 12819112095)) (node (lf 864796144030826654) (lf 8412670166292385923136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266394310) (lf 1130534360165761072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 7231916391796985692180) (lf 3318163) (lf 3318163))) (node (node (lf 3288653833) (lf 7084369473998944649260) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745221) (lf 8486529214475047567450) (lf 57730333745221) (lf 57730333745221)) (node (lf 679987) (lf 8781316786604770230280) (lf 679987) (lf 679987)) (node (lf 105557411430411) (lf 8560199059796312801302) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 1677860873) (lf 1053942377423388726) (lf 7969741127546529169444) (lf 1677860873)) (node (lf 16040452267) (lf 126450682888244) (lf 16040452267) (lf 16040452267)) (node (lf 5973401673) (lf 134700913049622) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 7453340364479616499720) (lf 3547567) (lf 3547567))) (node (node (lf 14228299908) (lf 128652189450326) (lf 7453277332776530870314) (lf 14228299908)) (node (lf 1531963) (lf 8634103147273783115830) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1103490771363348516) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 1071957875780075532) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 1116994970222805016) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 9150620994035402981440) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032777) (lf 1130531062570352702) (lf 8121032777) (lf 8121032777)) (node (lf 3457383) (lf 8191246162823429537812) (lf 3457383) (lf 3457383))) (node (node (lf 58827831861283) (lf 7822284272944942678060) (lf 58827831861283) (lf 58827831861283)) (node (lf 15772246211) (lf 1130484879457419272) (lf 15772246211) (lf 15772246211)) (node (lf 1728691) (lf 6125012661583527231496) (lf 1728691) (lf 1728691)) (node (lf 128652189450264) (lf 828753601236353050) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 1335429) (lf 1035922481624170540) (lf 909817295420342308) (lf 1335429)) (node (lf 26941055131661) (lf 1026915279752052780) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1103492968507588616) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 6493992579054663139336) (lf 7986667575) (lf 7986667575))) (node (node (lf 3020005381) (lf 1053944576715079738) (lf 7453340379872779288612) (lf 3020005381)) (node (lf 3557187603) (lf 1117018059967332404) (lf 3557187603) (lf 3557187603)) (node (lf 2031833) (lf 134702523695130) (lf 2031833) (lf 2031833)) (node (lf 3326231) (lf 8560289124092278980616) (lf 3326231) (lf 3326231))) (node (node (lf 1261056275853246472) (lf 1117019160485757030) (lf 8191327243009885143088) (lf 1261056275853246472)) (node (lf 12953559227) (lf 954865381355978810) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076773038304034852) (lf 1130525563401519142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 792721505279934484) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 1117009263874179096) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868501719538221060) (lf 1053968763756265544) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1126030764498763946) (lf 1130534361910591562) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3424633) (lf 972865490509299734) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 116557561364532) (lf 909823892490108976) (lf 2483101701)) (node (lf 95119232770189) (lf 954863182198259764) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237843) (lf 1130500272888872972) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 7969741112153366380552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 119856096297032) (lf 828759099599880230) (lf 1204243)) (node (lf 11437512784544503578646) (lf 8043645207327418089526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675210) (lf 138000521756720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 8559955859918876213260) (lf 3227943) (lf 3227943))) (node (node (lf 19059130380) (lf 100059182432280) (lf 999907981276201030) (lf 19059130380)) (node (lf 96111964126363120197550110) (lf 8634112156672061128762) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118798886) (lf 1130534359763107882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 6494001592850987663380) (lf 3473749) (lf 3473749))) (node (node (lf 100617059360931) (lf 819749693805723692) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407344877742) (lf 7453115184498247565320) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408255) (lf 7969786155846221561878) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 136348770959412) (lf 909835987118014534) (lf 13221798021)) (node (lf 3154468903) (lf 105557948629044) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1130493676355878932) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652350) (lf 7969786148149640167432) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1220629) (lf 1117009263874179083) (lf 7453376409769309945894) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8634031089679745056822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062686) (lf 138004682506350) (lf 14967062686) (lf 14967062686)) (node (lf 3211569) (lf 7969732107153134878732) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 981884780365135896) (lf 8781560015069509140550) (lf 14966579355)) (node (lf 21475369022) (lf 981890277923536960) (lf 21475369022) (lf 21475369022)) (node (lf 9076870068535266164902) (lf 138002266783818) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 8560081965106489327636) (lf 3490145) (lf 3490145))) (node (node (lf 7046832165) (lf 8043600165833586163756) (lf 7046832165) (lf 7046832165)) (node (lf 12101532535098123534404) (lf 9150621008329054142554) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2007267) (lf 6124994647185017716744) (lf 2007267) (lf 2007267)) (node (lf 116557561364504) (lf 738678310154043418) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 9195012228) (lf 864793392365174842) (lf 7453250307880231714852) (lf 9195012228)) (node (lf 8781505959783715651750) (lf 981901273039798324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106505241) (lf 1130496975025029142) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 8781505937789120135176) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 1026940568519524363) (lf 855785096081817648) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 9150639002936354357302) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8781559983183671934988) (lf 3473723) (lf 3473723))) (node (node (lf 3422904355) (lf 981890277923356696) (lf 3422904355) (lf 3422904355)) (node (lf 869298094524989600) (lf 1026937269984591944) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712016101) (lf 1103500669115629636) (lf 16712016101) (lf 16712016101)) (node (lf 3457387) (lf 8560262109091584475156) (lf 3457387) (lf 3457387))) (node (node (lf 90068884532267569981440010) (lf 8633941012189639344172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1810635) (lf 137999447818248) (lf 1810635) (lf 1810635)) (node (lf 958565) (lf 7010456377123196321800) (lf 958565) (lf 958565)) (node (lf 94561490010123) (lf 7453277323980437848090) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 1335431) (lf 1116987273641295883) (lf 792724804620124198) (lf 1335431)) (node (lf 26941055082509) (lf 8412697176895033917484) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1130525561388253192) (lf 6107586579) (lf 6107586579)) (node (lf 136356019617974) (lf 7305649318299359805448) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 253969) (lf 105562444988480) (lf 7969885242734605287460) (lf 253969)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 720657313635139596) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897410068490) (lf 1117021359777448042) (lf 972881985465417790) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 981886979388653626) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 1130534359494672422) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424585) (lf 909815095591780372) (lf 3424585) (lf 3424585))) (node (node (lf 125355869642914) (lf 128649974693912) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182403) (lf 1026937269984608340) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742765) (lf 1130531064315183192) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 6493992586751244533782) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 119852807651339) (lf 107764488863812) (lf 4630618117)) (node (lf 103915728511117) (lf 1035927976698888244) (lf 103915728511117) (lf 103915728511117)) (node (lf 117112149942421) (lf 1130512367516958732) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 6494019600652427411464) (lf 2056379) (lf 2056379))) (node (node (lf 3422773267) (lf 136348770959432) (lf 8560081975002093977638) (lf 3422773267)) (node (lf 105015777091751) (lf 9150449851752004452406) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 138001461280830) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424553) (lf 6051225687487578062860) (lf 3424553) (lf 3424553))) (node (node (lf 2080595991) (lf 116553870114840) (lf 999917876880851032) (lf 2080595991)) (node (lf 106115691372719) (lf 105558888218688) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608643239) (lf 1130511270421233712) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424599) (lf 7453232284685629177876) (lf 3424599) (lf 3424599))) (node (node (lf 819750800901554310) (lf 954857684640104492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15436669062) (lf 1053962166686400598) (lf 15436669062) (lf 15436669062)) (node (lf 1908913) (lf 6124985639985762959368) (lf 1908913) (lf 1908913)) (node (lf 3539327) (lf 999900282413105174) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 954863185889493046) (lf 1044946174962630730) (lf 188423)) (node (lf 7449468967) (lf 1026926274868150324) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 1130507970007253012) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 882806691161735176) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 119856096297046) (lf 8191264187117543702566) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 1035927976699150390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23623090264) (lf 1130496975964553252) (lf 23623090264) (lf 23623090264)) (node (lf 3424565) (lf 828755799320117260) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 864793387331960856) (lf 8560289158177139441734) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 1116998268757917760) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498697) (lf 138004280049768) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 909828289731313684) (lf 3391845) (lf 3391845))) (node (node (lf 1333122666856742920) (lf 9150404810258172526636) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1663051) (lf 9150639028225121796196) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 7010438362724686807048) (lf 2023651) (lf 2023651)) (node (lf 119852807421963) (lf 101165808435226) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 1122438) (lf 102260353220619) (lf 7305703376888051138596) (lf 1122438)) (node (lf 3288702993) (lf 1117009263874179124) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 1130507970141470742) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 8560172030501967134728) (lf 3293453) (lf 3293453))) (node (node (lf 100615985488019) (lf 1035947770391609434) (lf 972878686393663536) (lf 100615985488019)) (node (lf 1414162721943142426) (lf 8043645209526441345082) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442819) (lf 1130534359360454692) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 6272568606372032331796) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 116553870278680) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 119852807929928) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084363) (lf 1130514570432561222) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 6125012669280108625942) (lf 3285391) (lf 3285391))) (node (node (lf 129204227498147) (lf 981879282807144492) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832722061) (lf 1130494775062216712) (lf 14832722061) (lf 14832722061)) (node (lf 2007269) (lf 747685508200841224) (lf 2007269) (lf 2007269)) (node (lf 837764098019508268) (lf 999900282681540634) (lf 837764098019508268) (lf 837764098019508268)))))) (node (node (node (node (node (lf 286739) (lf 954857688062918700) (lf 8781559990880253329434) (lf 286739)) (node (lf 6862972516324592599178) (lf 954857684774584364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 134702523547656) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 891800696276959240) (lf 8121147479) (lf 8121147479))) (node (node (lf 614411) (lf 1026922976333217803) (lf 882806693040783396) (lf 614411)) (node (lf 12953460911) (lf 136347495612468) (lf 12953460911) (lf 12953460911)) (node (lf 5973286937) (lf 1130534358420930582) (lf 5973286937) (lf 5973286937)) (node (lf 3260687) (lf 8781541966586139164680) (lf 3260687) (lf 3260687))) (node (node (lf 819742003734659206) (lf 1035953265466703883) (lf 7305793455477668479024) (lf 819742003734659206)) (node (lf 103916399583387) (lf 954865381221662778) (lf 103916399583387) (lf 103916399583387)) (node (lf 59930430971941) (lf 138001058676774) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 8559964871516177481748) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 128649974579224) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1026940568519524424) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475754) (lf 1103512763877933126) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391859) (lf 8559982887014198624278) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 102263909990452) (lf 972868789715271718) (lf 1335443)) (node (lf 90673421184014633310388236) (lf 8634103141776224976940) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698569875) (lf 1130484879725854732) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 6272640657369000624136) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302663) (lf 1026926277485690944) (lf 8560262117887677497380) (lf 1302663)) (node (lf 1387172460461703188) (lf 8412553067204515938358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558295504352788506) (lf 1130525562596212762) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 828743704692031500) (lf 3375389) (lf 3375389))) (node (node (lf 837756402512576650) (lf 954857684640038936) (lf 909834889216999492) (lf 837756402512576650)) (node (lf 34638576148527) (lf 8412697184591615311930) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1130511270018580522) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 828752501322055700) (lf 3244363) (lf 3244363))) (node (node (lf 1368103) (lf 1117012562409111576) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 8486484175180238897236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960527) (lf 1130534363923857512) (lf 7449960527) (lf 7449960527)) (node (lf 3416479) (lf 7453232285785140805654) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 126452897726516) (lf 127555698163816) (lf 11074084997)) (node (lf 846771849111306380) (lf 954865381221548084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 1103509461450686476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 8191120055436793167880) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 1026937272601968724) (lf 972878685722574886) (lf 14161191059)) (node (lf 135802102669463) (lf 1035927976699035702) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087639) (lf 134703731703882) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 792721504743063564) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 128649974415384) (lf 7969885257028256448574) (lf 6375858207)) (node (lf 864796144299327662) (lf 1116998268757803072) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143526567) (lf 1130525564072607792) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 7453250299084138692628) (lf 3473755) (lf 3473755))) (node (node (lf 3288653861) (lf 1053936877918650412) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745223) (lf 1053968763756265558) (lf 57730333745223) (lf 57730333745223)) (node (lf 974899) (lf 7453151213295266594824) (lf 974899) (lf 974899)) (node (lf 100064886702104) (lf 8560172038198548529174) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1368199) (lf 1026920779927552054) (lf 7231871364596804927524) (lf 1368199)) (node (lf 16040468655) (lf 5771952180) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 1103509461987557396) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 1044936277747367944) (lf 3416479) (lf 3416479))) (node (node (lf 14228299922) (lf 126453166162006) (lf 8560289140584953397286) (lf 14228299922)) (node (lf 16644513974) (lf 8634058111277509328950) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 1103486373316771876) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 855785093665898508) (lf 3408183) (lf 3408183))) (node (node (lf 1573025) (lf 1026922976333217816) (lf 1573025) (lf 1573025)) (node (lf 106115557171377) (lf 8486529200181396406336) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 1130522266477199422) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 7969849205141493235732) (lf 3359079) (lf 3359079))) (node (node (lf 58826892337187) (lf 8633913990591875072044) (lf 58826892337187) (lf 58826892337187)) (node (lf 12175328519692063694858) (lf 138004682154094) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056371) (lf 8559964864919107715080) (lf 2056371) (lf 2056371)) (node (lf 126450682494987) (lf 6272631660065350516762) (lf 126450682494987) (lf 126450682494987))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 855774099891798052) (lf 1106053)) (node (lf 8633913991695749628042) (lf 8634031084182186917932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 1130511267736879112) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 1044923083607834632) (lf 974903) (lf 974903))) (node (node (lf 1663115) (lf 1035930178205564986) (lf 999900283352629284) (lf 1663115)) (node (lf 3691421747) (lf 1117012562409111604) (lf 3691421747) (lf 3691421747)) (node (lf 1777876) (lf 765696606900404250) (lf 1777876) (lf 1777876)) (node (lf 3227927) (lf 8191327221019652587528) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 1117018061242564708) (lf 8191246178216592326704) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 1035930175722291258) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280612) (lf 1130512369261789222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 738678309751390228) (lf 3178821) (lf 3178821))) (node (node (lf 3557138469) (lf 1026937269984591896) (lf 3557138469) (lf 3557138469)) (node (lf 15235375299) (lf 1035953265466703944) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 1130525565817438282) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 101165808402454) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 4832264203) (lf 909820593955225642) (lf 1089541)) (node (lf 103915728511147) (lf 837769590141796404) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308436063486623764) (lf 1130493675819008012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835801273) (lf 7231871349203642138632) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 9060401224) (lf 828755801064947750) (lf 1140957193)) (node (lf 34638307680279) (lf 864791188845625398) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 134701315784742) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 1035922479140667416) (lf 1071964475802632260) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 8486529196882861523002) (lf 4228341791) (lf 4228341791)) (node (lf 56631493189671) (lf 1130525563669954602) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 7969732111551181389844) (lf 3375445) (lf 3375445))) (node (node (lf 6912598055) (lf 1053968763756265496) (lf 6912598055) (lf 6912598055)) (node (lf 56630687948871) (lf 8634103163766457532500) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943847) (lf 720652915320127496) (lf 16040943847) (lf 16040943847)) (node (lf 3539325) (lf 7231916392896497319958) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221601413) (lf 128652189450292) (lf 972881983854805054) (lf 13221601413)) (node (lf 3288719399) (lf 1035930175722176564) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 134700913033236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986733119) (lf 7231916385199915925512) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013756563) (lf 1053958870097805396) (lf 7453340380972290916390) (lf 12013756563)) (node (lf 105015642742935) (lf 8043735279319965663286) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 138003206111320) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 1044923083876270092) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 100060390408216) (lf 8191327254005001420868) (lf 14966595743)) (node (lf 860289795624386718) (lf 8486457142587358347328) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870068535266394278) (lf 134702926594110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 7305703368091958116372) (lf 3375457) (lf 3375457))) (node (node (lf 7046832167) (lf 819749695013699628) (lf 7046832167) (lf 7046832167)) (node (lf 48933166948361) (lf 8634103167064992415834) (lf 48933166948361) (lf 48933166948361)) (node (lf 13651122103079349665842) (lf 5682272789415183171592) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 9060286488) (lf 8191327228716233981974) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 4899086345) (lf 1053942377691824182) (lf 8560036937906308562980) (lf 4899086345)) (node (lf 12819226791) (lf 128649974579252) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 137999447932950) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 7969849198544423469064) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 136348502523990) (lf 855785095679164458) (lf 1237015)) (node (lf 34638576115755) (lf 9150611981338590085174) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 1103492970386636836) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7453340366678639755276) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 105557948629016) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305118384) (lf 9150639008433912496192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257893) (lf 1130534361105285182) (lf 15638257893) (lf 15638257893)) (node (lf 3359083) (lf 8560181044298291658772) (lf 3359083) (lf 3359083))) (node (node (lf 90067113590792198824411146) (lf 864785692227010604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772377291) (lf 1130485978969063432) (lf 15772377291) (lf 15772377291)) (node (lf 9224480056518695862450) (lf 6272586614173472079880) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136348502523928) (lf 7453232287984164061210) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1597573) (lf 1053936879865249836) (lf 972867690203643940) (lf 1597573)) (node (lf 24741897609229) (lf 1035922479141011500) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130514566271811592) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 828752500516749320) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652990688889487364) (lf 1116994970222805003) (lf 7969849213937586257956) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1053968763756265524) (lf 3959873587) (lf 3959873587)) (node (lf 16644776148) (lf 138001058578458) (lf 16644776148) (lf 16644776148)) (node (lf 3408153) (lf 8781695088973470040072) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 1117019159478976523) (lf 882809992917844030) (lf 1269787)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 128108474425541) (lf 1103509463195516966) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 101165808386068) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 119852807929880) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1117019159478976584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030764498567338) (lf 1103503968992739416) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3449251) (lf 999887088273571862) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 9060401204) (lf 972874287273410608) (lf 4630585349)) (node (lf 103915460059277) (lf 100061329932340) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 134702523580428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121530463204868280) (lf 8191102041038283653128) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1543675923) (lf 125353654517832) (lf 7305703377987562766374) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8412580088802280210486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 16443179168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711))) (node (node (lf 156132396138508) (lf 102258474123288) (lf 1044943977549987910) (lf 156132396138508)) (node (lf 106115691405495) (lf 9150620990736868098106) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214755541699262988326) (lf 138001058758704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 828753600833699860) (lf 3490133) (lf 3490133))) (node (node (lf 127005338427555) (lf 837764092583641132) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 9150639019429028773972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958121) (lf 5534689829625983565832) (lf 1958121) (lf 1958121)) (node (lf 3441023) (lf 8191147084731138834454) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7231862348606289805445) (lf 837769590141796363) (lf 972886381901316166) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 954868679756480564) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 1103473178103300116) (lf 52232641470535) (lf 52232641470535)) (node (lf 210014640521278) (lf 8191147077034557440008) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3556941843) (lf 1117009265149542484) (lf 7969885243834116915238) (lf 3556941843)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967062686) (lf 1103473179177041956) (lf 14967062686) (lf 14967062686)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 1026920777309929496) (lf 8191327255104513048646) (lf 12819095703)) (node (lf 175926223028272) (lf 1026926274868330560) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 134704671424600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 8781442893991406600212) (lf 3514795) (lf 3514795))) (node (node (lf 7046733833) (lf 8412535047308448284716) (lf 7046733833) (lf 7046733833)) (node (lf 99135754527523827993837576) (lf 9150639022727563657306) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2007251) (lf 6272568599774962565128) (lf 2007251) (lf 2007251)) (node (lf 9060401176) (lf 747685509408800794) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 9195012228) (lf 102259413696519) (lf 7969759141945038684196) (lf 9195012228)) (node (lf 1450033) (lf 1026937269984591924) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 1130500273559961622) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 7305793433487435923464) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 1026940571136852058) (lf 882806693846089776) (lf 84023517546404981246148614)) (node (lf 1414164371814629418) (lf 864793387868880954) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772475619) (lf 1103509463061299236) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 5682272796012252938260) (lf 3506491) (lf 3506491))) (node (node (lf 11208532131) (lf 1026926274868150296) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1035944469373550664) (lf 1597507) (lf 1597507)) (node (lf 136355080093924) (lf 1130525565414785092) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506539) (lf 8560289130689348747284) (lf 3506539) (lf 3506539))) (node (node (lf 102816082665643) (lf 9150449846254446313516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663117) (lf 1103472077786349576) (lf 1663117) (lf 1663117)) (node (lf 958549) (lf 7305604282303086018568) (lf 958549) (lf 958549)) (node (lf 94567328546860) (lf 882806692369694746) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 101166211137574) (lf 1597575)) (node (lf 59926672416781) (lf 8486484153190006341676) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 1103509461182251016) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 954868679756480523) (lf 8191246171619522560036) (lf 385041)) (node (lf 12550824099) (lf 837769591081353270) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 1103492969715548186) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 6051198665889813790732) (lf 3195163) (lf 3195163))) (node (node (lf 102815008776339) (lf 94561490010136) (lf 999903583229689918) (lf 102815008776339)) (node (lf 35738356244535) (lf 1026922976333447226) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099005867797004484) (lf 1130500274902138922) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457353) (lf 972865490375082004) (lf 3457353) (lf 3457353))) (node (node (lf 1026915284114751620) (lf 136347495612440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369674949) (lf 1035944469373567060) (lf 15369674949) (lf 15369674949)) (node (lf 7315693613) (lf 1130534362850115672) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 7453223278585886048278) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 119856096297012) (lf 108864000491590) (lf 2483200005)) (node (lf 103915460010125) (lf 1053942375476805684) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 1130514566540247052) (lf 121510599237829) (lf 121510599237829)) (node (lf 25502318700) (lf 828755799051681800) (lf 25502318700) (lf 25502318700))) (node (node (lf 5570256915) (lf 116557292945492) (lf 855785095410728998) (lf 5570256915)) (node (lf 105015777091735) (lf 954863182198407222) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 134703329050692) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 7453178237092054122508) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 5771788312) (lf 1044953873154637912) (lf 4228112411)) (node (lf 106115691372703) (lf 981890277923422272) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777095) (lf 1103490772168654896) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490135) (lf 7969741118750436147220) (lf 3490135) (lf 3490135))) (node (node (lf 1035923583015338118) (lf 94563771777068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457193447558) (lf 1117012562409111638) (lf 126457193447558) (lf 126457193447558)) (node (lf 15973810352) (lf 6493920521460625080328) (lf 15973810352) (lf 15973810352)) (node (lf 119856096296967) (lf 1044936278686892054) (lf 119856096296967) (lf 119856096296967)))) (node (node (node (lf 319495) (lf 100064618528822) (lf 999917875270238296) (lf 319495)) (node (lf 7449600047) (lf 1035933474257109044) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 1103489670777962516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 891813890416492552) (lf 3252619) (lf 3252619))) (node (node (lf 3556941829) (lf 125353386082390) (lf 8560199068592405823526) (lf 3556941829)) (node (lf 9076653868811560468630) (lf 1053942375477067830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623090264) (lf 1103478676735262756) (lf 23623090264) (lf 23623090264)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717))) (node (node (lf 12886220958) (lf 102259413696536) (lf 8781650087062056714310) (lf 12886220958)) (node (lf 106115691421857) (lf 8412697187890150195264) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274597) (lf 138004682702958) (lf 7047274597) (lf 7047274597)) (node (lf 3424613) (lf 972878684514615316) (lf 3424613) (lf 3424613))) (node (node (lf 1333122667527831560) (lf 837764093523214380) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 58829979639883) (lf 9150639029324633423974) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 7231799291609604079624) (lf 2023635) (lf 2023635)) (node (lf 119856096296984) (lf 891800697484918810) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1138699) (lf 102263910219834) (lf 7453277329477995986980) (lf 1138699)) (node (lf 4362477585) (lf 119852807929908) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 1130512368188047382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 7453376393276635529224) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 1053962166686400523) (lf 999900284157935664) (lf 819742003734659206)) (node (lf 105016045559979) (lf 8412580091001303466042) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772442787) (lf 1130496976098770982) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 828744804740546580) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 5771952152) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 125351037157448) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 1103500669249847366) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309935) (lf 828747003898052630) (lf 3309935) (lf 3309935))) (node (node (lf 129205167038635) (lf 1026915279751938092) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810629) (lf 1103475376321282056) (lf 1810629) (lf 1810629)) (node (lf 2007253) (lf 792721504474628104) (lf 2007253) (lf 2007253)) (node (lf 94562832187399) (lf 7453340374375221149722) (lf 94562832187399) (lf 94562832187399)))))) (node (node (node (node (node (lf 548883) (lf 954857688331354156) (lf 747687708834709540) (lf 548883)) (node (lf 8633859947400709554314) (lf 8043735273822407524396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 138001058430984) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 909815094786473992) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 1026922978950807610) (lf 891813892295540772) (lf 1155211)) (node (lf 12953460909) (lf 1026940568519524404) (lf 12953460909) (lf 12953460909)) (node (lf 8120901657) (lf 137999447965722) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 8191264170624869285896) (lf 3293455) (lf 3293455))) (node (node (lf 13745439023113) (lf 1035953267949748324) (lf 7969876242132420296752) (lf 13745439023113)) (node (lf 105015911211163) (lf 102260353335354) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 6125012668180596998164) (lf 3506497) (lf 3506497))) (node (node (lf 8338730055520019054755) (lf 136347495497752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1035947767908483144) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535279146) (lf 1130534361642156102) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424627) (lf 738678309885607958) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 105557411659787) (lf 999890387479543846) (lf 1597587)) (node (lf 11068532857727317475340) (lf 9150611975841031946284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981901281160872082) (lf 1130485979237498892) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775456473) (lf 6494001586253917896712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433735) (lf 1035933476740448320) (lf 8781623046772594769956) (lf 1433735)) (node (lf 11363716796102272647188) (lf 8486340043499488362550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765570287405265141786) (lf 1130531060154433562) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391773) (lf 7010429357724455305228) (lf 3391773) (lf 3391773))) (node (node (lf 981871590588432522) (lf 94563771711512) (lf 972885284000301124) (lf 981871590588432522)) (node (lf 34638576148511) (lf 8486484160886587736122) (lf 34638576148511) (lf 34638576148511)) (node (lf 61029942616135) (lf 1103490771766001706) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 7010501419716539875348) (lf 3260747) (lf 3260747))) (node (node (lf 3154436131) (lf 1035953265466703896) (lf 3154436131) (lf 3154436131)) (node (lf 1630279) (lf 8634058127770183745620) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 5460866824533992112136) (lf 7449960495) (lf 7449960495)) (node (lf 3441021) (lf 7969741119849947774998) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221568645) (lf 126450682724363) (lf 130854233047150) (lf 13221568645)) (node (lf 846773498580074636) (lf 102260353220660) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834406036) (lf 1130534357749841932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 8560054936911655288840) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 999900283486847014) (lf 10403111059)) (node (lf 105015642841255) (lf 1053942375476953142) (lf 105015642841255) (lf 105015642841255)) (node (lf 778331) (lf 138002266587210) (lf 778331) (lf 778331)) (node (lf 3326251) (lf 891800696545394700) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 136347495333912) (lf 8191327250706466537534) (lf 10805829787)) (node (lf 864796144299327646) (lf 954868679890862144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805726941351) (lf 1103509463866605616) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 8560054943508725055508) (lf 3490139) (lf 3490139))) (node (node (lf 2617548809) (lf 1116987273641361452) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964745) (lf 1117019159478976598) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 7969660047360073564168) (lf 811091) (lf 811091)) (node (lf 102258473893899) (lf 7453376400973216923670) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1630343) (lf 1035927976698888203) (lf 7305658340891777351716) (lf 1630343)) (node (lf 11745452199) (lf 119852807815220) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 1130534358286712852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 1071957875511640072) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 128651921014870) (lf 8781650069469870669862) (lf 116558232961156)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1130507971080994852) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 909828289194442764) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 1035930175722176536) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 8634103152771341254720) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032805) (lf 1130525565012131902) (lf 8121032805) (lf 8121032805)) (node (lf 3408231) (lf 7305793440084505690132) (lf 3408231) (lf 3408231))) (node (node (lf 58827831877675) (lf 9150422824656682041388) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1130480481410842632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 720660611901636616) (lf 1859795) (lf 1859795)) (node (lf 126453166161944) (lf 6493992588950267789338) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 1138821) (lf 1026915282369413164) (lf 882795697656070180) (lf 1138821)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 891787500862357512) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 6125057697579801018376) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 1053944576446644282) (lf 1044936279626416164) (lf 1155085)) (node (lf 3959857203) (lf 1035953265466703924) (lf 3959857203) (lf 3959857203)) (node (lf 16644776148) (lf 1130496975293464602) (lf 16644776148) (lf 16644776148)) (node (lf 3277079) (lf 8560262102494514708488) (lf 3277079) (lf 3277079))) (node (node (lf 1261056275853262868) (lf 1053968763756265483) (lf 8560181059691454447664) (lf 1261056275853262868)) (node (lf 9224218816401005428890) (lf 1053944574500208698) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678058756990325784612) (lf 1130514568285077542) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 747685509006147604) (lf 3211591) (lf 3211591))) (node (node (lf 6778363941) (lf 1035944469373550616) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 1053967664244621384) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 1103509465611436106) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 891800697216483350) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 9328721972) (lf 101166882226224) (lf 872488965)) (node (lf 97318390292621) (lf 864791188308672564) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 1130494775330652172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531563521933528) (lf 7305658325498614562824) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473613) (lf 5771952139) (lf 7453250308979743342630) (lf 3288473613)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 137999850668070) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 7969660049559096819724) (lf 3522845) (lf 3522845))) (node (node (lf 1812111373) (lf 1053936877918584856) (lf 909835988728627270) (lf 1812111373)) (node (lf 4228309039) (lf 8634103149472806371386) (lf 4228309039) (lf 4228309039)) (node (lf 61029808136231) (lf 1103509463463952426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8191093040436098662420) (lf 3391829) (lf 3391829))) (node (node (lf 6912663591) (lf 1117019159478976536) (lf 6912663591) (lf 6912663591)) (node (lf 98530627489893313900199942) (lf 9150611997831264501844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943791) (lf 828739306377019400) (lf 16040943791) (lf 16040943791)) (node (lf 3359103) (lf 7305703369191469744150) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 136348502523956) (lf 891820489096872004) (lf 11074183301)) (node (lf 4228259887) (lf 1053944574500094004) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 137999447916564) (lf 52232775721031) (lf 52232775721031)) (node (lf 7449862207) (lf 7305703361494888349704) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161240211) (lf 1053958870366240852) (lf 7305793449980110340134) (lf 14161240211)) (node (lf 135802505322663) (lf 8412670160794827784246) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087631) (lf 138003608764510) (lf 6376087631) (lf 6376087631)) (node (lf 3506477) (lf 6493992581253686394892) (lf 3506477) (lf 3506477))) (node (node (lf 10671579287) (lf 954863182198259736) (lf 8560262135479863541828) (lf 10671579287)) (node (lf 1581121) (lf 8634031095177303195712) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 138001461477438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 7453277320681902964756) (lf 3408225) (lf 3408225))) (node (node (lf 7046750217) (lf 7822239236948668891180) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 9150612001129799385178) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 720658412878348296) (lf 2023669) (lf 2023669)) (node (lf 9328721944) (lf 8560262110191096102934) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 4899151881) (lf 1116992772475125814) (lf 6494019616045590200356) (lf 4899151881)) (node (lf 16040452263) (lf 136347495497780) (lf 16040452263) (lf 16040452263)) (node (lf 5973401625) (lf 1130493676490096662) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 8191210127429340741640) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 136347495612427) (lf 909828291207708714) (lf 47832447000599)) (node (lf 34638576115739) (lf 8634112154473037873206) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772459235) (lf 1130514568150859812) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 7453376395475658784780) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 954868679756480536) (lf 3422871587) (lf 3422871587)) (node (lf 869299194305052832) (lf 116554004594760) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136904835916005) (lf 1103490773510832196) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 8560199058696801173524) (lf 3391851) (lf 3391851))) (node (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 1130488177992351752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 6493947543058389352456) (lf 2007157) (lf 2007157)) (node (lf 136347495104523) (lf 828755800259641370) (lf 136347495104523) (lf 136347495104523))))) (node (node (node (node (lf 1138823) (lf 1053936880133685292) (lf 1044925284241702948) (lf 1138823)) (node (lf 59926403964965) (lf 1053936877918928940) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107619411) (lf 1103500665089097736) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 7010501413119470108680) (lf 16712130743) (lf 16712130743))) (node (node (lf 11610988677) (lf 1116994971498381370) (lf 7305793448880598712356) (lf 11610988677)) (node (lf 12550856883) (lf 1117019159478976564) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 5534689831825006821388) (lf 3424537) (lf 3424537))) (node (node (lf 3959644179) (lf 1117019160754192486) (lf 891817192172601406) (lf 3959644179)) (node (lf 12953559213) (lf 8412670162993851039802) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425509) (lf 1130531060959739942) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 855771900063236116) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 125351037157400) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295802051) (lf 1117021358502264904) (lf 14295802051) (lf 14295802051)) (node (lf 1126029114627145898) (lf 1130525566756962392) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3473785) (lf 1044923084547358742) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 5771788299) (lf 1044931881311469616) (lf 1409392645)) (node (lf 103915728511141) (lf 981884780365135924) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530389) (lf 138001058463756) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 8560036922513145774088) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 126450682888203) (lf 7453277330577507614758) (lf 1812111379)) (node (lf 105015777091763) (lf 8486367065097252634678) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 16845832352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 720658413146783756) (lf 3309863) (lf 3309863))) (node (node (lf 19059081228) (lf 105557411659800) (lf 1071965575314260038) (lf 19059081228)) (node (lf 106115691405487) (lf 9150639005135377612858) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118569510) (lf 1130507971886301232) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539285) (lf 7231871355800711905300) (lf 3539285) (lf 3539285))) (node (node (lf 127005875298467) (lf 864785690750517292) (lf 127005875298467) (lf 127005875298467)) (node (lf 13356253318) (lf 1026940568519524438) (lf 13356253318) (lf 13356253318)) (node (lf 16040927409) (lf 5682263782215928414216) (lf 16040927409) (lf 16040927409)) (node (lf 3473791) (lf 909828289865531414) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1105927) (lf 837769595577647158) (lf 999907979665588294) (lf 1105927)) (node (lf 7449468971) (lf 105558888153140) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 134702523645972) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 8560081958509419560968) (lf 3162371) (lf 3162371))) (node (node (lf 3556974613) (lf 119855827861590) (lf 8191246172719034187814) (lf 3556974613)) (node (lf 9076653869361651925142) (lf 981884780365398070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826974) (lf 1130494776941264932) (lf 1826974) (lf 1826974)) (node (lf 3375413) (lf 7231871351402665394188) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 1053942375476805656) (lf 8560262136579375169606) (lf 14966579351)) (node (lf 21475369008) (lf 1035933474257289280) (lf 21475369008) (lf 21475369008)) (node (lf 1908841) (lf 138003608961118) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 882806691967041556) (lf 3539297) (lf 3539297))) (node (node (lf 7046832137) (lf 8486322023603420708908) (lf 7046832137) (lf 7046832137)) (node (lf 12101532535098123534344) (lf 8634112179761805312100) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2007219) (lf 6493929528659879837704) (lf 2007219) (lf 2007219)) (node (lf 5771558923) (lf 765699907918315546) (lf 5771558923) (lf 5771558923)))) (node (node (node (lf 9195012228) (lf 102263910105146) (lf 828759099465662500) (lf 9195012228)) (node (lf 4362477615) (lf 1035944469373550644) (lf 4362477615) (lf 4362477615)) (node (lf 5973385289) (lf 134702523662358) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 7453367386077380771848) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 1035947770123173978) (lf 891813893100847152) (lf 84023517546408279848181766)) (node (lf 1414164371814629402) (lf 7822284280641524072506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 1130531060825522212) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 720658413683654676) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 1053947873035026456) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1053958868151468104) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 1103509465208782916) (lf 1925227) (lf 1925227)) (node (lf 3342701) (lf 8781695095570539806740) (lf 3342701) (lf 3342701))) (node (node (lf 129204361732267) (lf 954857684640268332) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832722117) (lf 1130493675550572552) (lf 14832722117) (lf 14832722117)) (node (lf 958517) (lf 7453178234893030866952) (lf 958517) (lf 958517)) (node (lf 819749699509993516) (lf 891813891624452122) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1204363) (lf 100059182432267) (lf 855775199403425830) (lf 1204363)) (node (lf 59926403915789) (lf 8634058105779951190060) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 1130531058946473992) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 7969732104954111623176) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370723245044590002182) (lf 105558888153095) (lf 8560181053094384680996) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 7822257256844736544822) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 1130514567479771162) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 6124985642184786214924) (lf 3244315) (lf 3244315))) (node (node (lf 120407194820755) (lf 819749693805658136) (lf 1044939579503476798) (lf 120407194820755)) (node (lf 4362592315) (lf 1035930175722405946) (lf 4362592315) (lf 4362592315)) (node (lf 1099005867797004452) (lf 138001058709546) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490121) (lf 999887088139354132) (lf 3490121) (lf 3490121))) (node (node (lf 125355399856260) (lf 1026940568519524376) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295801989) (lf 1053958868151484500) (lf 14295801989) (lf 14295801989)) (node (lf 1639370194860933164) (lf 1130531064717836382) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3219847) (lf 6494001593950499291158) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 125353386082356) (lf 111063023747146) (lf 4630683653)) (node (lf 846773498580123812) (lf 1116992771199516724) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237781) (lf 1103500665357533196) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 7010528434717234380808) (lf 2056413) (lf 2056413))) (node (node (lf 10134659219) (lf 116557561380948) (lf 882806693175001126) (lf 10134659219)) (node (lf 135802505339063) (lf 100061330079798) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810651) (lf 138001863934020) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 738678309214519308) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 119852807651352) (lf 1071975470918910040) (lf 6375596059)) (node (lf 105015911309487) (lf 1026926274868215872) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 1130512369932877872) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 8560036929110215540756) (lf 3359067) (lf 3359067))) (node (node (lf 1035927981061849222) (lf 981879282806980652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 1035953265466703958) (lf 48933166964805) (lf 48933166964805)) (node (lf 958563) (lf 828743704423596040) (lf 958563) (lf 958563)) (node (lf 94560952975371) (lf 7969849206241004863510) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 581639) (lf 100064886964278) (lf 1044957170078908510) (lf 581639)) (node (lf 11879702699) (lf 1053947873035026484) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 1103490770289606676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 909828288926007304) (lf 3293443) (lf 3293443))) (node (node (lf 5704687637) (lf 125353654517846) (lf 8781559997477323096102) (lf 5704687637)) (node (lf 136902151184567) (lf 1116992771199778870) (lf 136902151184567) (lf 136902151184567)) (node (lf 2883678) (lf 1130500274499485732) (lf 2883678) (lf 2883678)) (node (lf 3506485) (lf 7969759128750899150860) (lf 3506485) (lf 3506485))) (node (node (lf 1319070) (lf 954865381221548056) (lf 8560289168072744091736) (lf 1319070)) (node (lf 106115691389105) (lf 8486484164185122619456) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755017) (lf 1130511271360757822) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 999900282278887444) (lf 3457381) (lf 3457381))) (node (node (lf 1400875) (lf 7822257251347178405932) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 137999045009434) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7453160220494521352200) (lf 2023603) (lf 2023603)) (node (lf 125353386082328) (lf 909815095994433562) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 106507) (lf 981886982408585274) (lf 7969786163542802956324) (lf 106507)) (node (lf 11215908654132681342992) (lf 125351037157428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 1130514567211335702) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 7969885227341442498568) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 1053962168901124186) (lf 1044936280431722544) (lf 86871553228934)) (node (lf 105016045559963) (lf 8486367067296275890234) (lf 105016045559963) (lf 105016045559963)) (node (lf 8634112179769926238370) (lf 1130500274633703462) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 119852807815192) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 126450683002952) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 1130525565549002822) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342703) (lf 7010456384819777716246) (lf 3342703) (lf 3342703))) (node (node (lf 102816082649251) (lf 1035922479140896812) (lf 102816082649251) (lf 102816082649251)) (node (lf 1613965) (lf 1130496974085505032) (lf 1613965) (lf 1613965)) (node (lf 2023543) (lf 101165808287752) (lf 2023543) (lf 2023543)) (node (lf 94567060275244) (lf 8191210137324945391642) (lf 94567060275244) (lf 94567060275244)))))))
set_option maxRecDepth 524288 in
private def p39127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e0408083191d4a360258198a4e309b4043806524e202aa93bc5a3138549060439240a4e349c41368065029632ac0dd82bb249249da945c45901f14a261368065250f0aec0dd52858ef61a82941c1d104224a040398c14a50318e431b8581143e321c93fc49b199d49de69a81d1180d49c6009864104da021c375926f847e0262375c63b0c6e49fa1a3c6410c7618dc1a39271010e1bac93b826d24de08fc93fc17d041949f629283b4a4f718ec1af82bb068949de3758cfb24e2346c0e39276a4f3495c0555277984249d60209194a45b0d840ae46eba4e20d1c11c8d4b00961bac68d81cb24591bae032826d02ea1bac0dd5273827603c2938c34724d649be9318cd2a4db1e7c34e526b8c8218ec31b8243048e022c1349266a4d3091c933c177041949963cf8680a4c7052c31d826306c60d221a3c3471ab94986320863b068a0d341318372a4af17942ec806300ca0b6491c4347a4ae0d1c6a5835f0511497e31d814b06c20d221a3d2511a660d1c1088cfb0426311c92ec04b24b7021c04c525982a2488a92bc34724a234cc05182631a9608441098cfb188e49560258098a49702fc07e46b58d1e1dec35a4347a4ae35741af8d4b24960d1c31d819b19f6071468d925505760d3292bd24b0c760d2492ac34704da098c68d8d4b038a066c67d52538f621e0a928c63b0c6e068e04581a2a49f02341f7524d8cc21ada925c14b19a549260208072a48f1ecc3b7c7a50edd490e31d86392485068e13482088337066c00981a2a48b18ec31c9235811204a21a3c347247248d2921c0c7025949060248098a47f18e431b840b080e48f66c391bd1b2548e631d80a5014e0d3291ad23904da098c68d92351a9548ee2ab85bca46b072c91a8c20a4730d1c31d8345246a30846ae835f1a96072c0e88d1b246f489c67d523384da489e0ba81ba8ccf072c6a54347868e30840309234868f199c2ec85d1068e369431882bb039e346a40cc44101cd0d1e33383470c5a3572336c06504da05d40de46678cda48cc31b8a2b06362064610856d145213ac30492270ed2199c3da8652a44f155c91385329033206491ad23100f148ce2ab834708c20c6c6ce52318bc2174402280470a41489e0e585bb1a953676300865322f6187a336c34708c218e42f085d10636147c28e92271b3a27ec30086530f5e19b43a6922f898e136a6cec053245a36942f085d90792361c6ce9198a44f17846d285d91406158c5148d9d8dd615321a3c5e10bb217446ce8347244e147c28e862f1b4a014c50183d1245b46546105227868e18dc2b99227145548ae00a80290331489e2ab83471b3a280c2b68a290c1213ac91387b50cce1da429883c7077e30846bc9229808e4652913c31b0ca54896329921d8f5e19b43d0c7a10c790d1e1a3921ca44718ec31c921f811204b290ec6eb1b3a17842ec831b190a48746d2854d0c72487c2288da12443056426c521f8ac2285290ecbe50aae45fe300917e8dd70aec6ae4347857a35721a2c34701520d12335c66b0dd5199617b86ed0dde19b433286d70f1e1b94151862103920ac28fcd1f90dd906060bf81810bd9486e2fe86488abf180c2af861ea433046409852178c0219528f4d1e90dd948563c892138f4a1b62908c7930cce1c141a8520f84ea0d42906c60f075211728fec63d09be47f43d1520b8c2e17e416f8632a3cf17e48f3520982f600aa903c15909ad48163368700a407183432a52018cda1c041a946e38f621b8a8ffc72f23fb1e943a746db8db60d4c3338704a3f71ebc8fcc7b10dad47de15291af8c7a46bc36d46238be2188a8fac4bf0c91456623583a922b147ce07782b28f0f0a340d782b08e7f1e1c2e647318f2a1cc234cc73f0f621a92334c6690d3147c603784731bc147be3a387550de947b639691eb8f621cfa8f4c7b10f1d479e2b8862ea3cb199c37382b2a3c711748f0c72d0e731ec439c51df8d5247763ca86daa3b70a1405551d9804a009c27f51d7830a09ac10351d58c2611bc077845ea3a7099c103441b882a106c32bc39300161c343ce8656a3a3187c8e7c4db0f261e543a851cd8bf614728e5c60d06420ac28e4c5f508ca104c21551c782f205dc8db51c5861646dc045817704d2081a8e1c177046208128e0c64702ca057c0a5836ca37f030c07051bd811a0e141f751bb817e03828dcc0e1004a067a187c63b062a0c3a8dbc63b061d46d618b8648a3671dec3474541877214e629c85410bd946c631e875d235f1e543d3417b82f205ec2f651ad80ce0eda8d5c08d0c6e0fba8d4c14902b93dae06284269e073dc478184531ed5469e26384dea34b05240af51a3892e465c8ce51a1814a058231ac5f90c69467e0548160a33b305424d8c1aa33705340af519980ce0df41dc5197829a13528cac06100e9464e31e83510f461e9438151918c0e121c311518f893e463631e873f23171ec43d0518984d608228c3c17d040946162f886210a1a1e443adc7a50eb5460e111863d0d9a1e043d451818bd617740a7815105ad45fe310917d8ca645ee3c791798f621eba23ac5f10c0a11d43115177819e049a8bac5e70bba15442a5826f037545ce2f886070c4545c620f8421005545be14a831d05e945b60be8267038545ae2629169882e127a8b3c46d09062cea8b2c46d09062afa8b1cb5b08d62d1230fc5f10c3d) (ReplayFast.packedGroup 6 0x2f8c644818d038a33dc645823f04da1baa5f1d2f70e023244919804f1916072c0398bee8e0318ec1af83448ddb133459046658c6e1994376818925d628f2376c6ed0c761c043328be31aca05441a682690c6e2ae41af8641047e28f44ec85f7051e06349654d658c6e2ae41af8d6504e24b926b2c6390c6e2b9431d834d02b24c846524be38dda32540a892988ddb353c31b8665147a2f8c98a86370cca17442f0828f05ee1bb43d886d70f1e0a8c152818903222bac28f855724c22bcc316895702123592930c6010c41199638086370c760a54332818924c20d145f192cb14bd49869958d4f24c232540a59244a4c349840a88c94a65718ec995835f265a0d340518271240a4b969728c90a65b4cac1b08151190d4cae64b9329a65234dc1b58cbaa653022432086390c7609d498c836ea64f1ecc3a0c7a50e81199630682950cca4ca42fb82f70dda1bc437b87b10f2a1c2c36b86e70f760a8c1588191035e4cac9938654a657480c2e885e1265a4cac31c863717a213345e2532d8c7218dc5e684cd17814cae2b7851ea6534cac90193290f654cae31c863715164c962668a828ccb18342f88665264a18843c893298f4a1bbc96653258ba2178431b85570ace147c54846658be20a5433252058c7218ec0a8812898b74a6c5f747018c760d3c1a28be318b60a5417b86ed0de21bdc3d887950e161c043c786e70f764c94994829505ee1bc43ca86e70dda1ec436b8be30c6e48148e581c5039a06bc1518d6b0ae22a52994d203264f18dc31c8bd5099a2f22992c6070c420ac40e68350a64713344cd4c5b8c760d3c1a28c9701124c5431c863712ae4c8c6b38153025a00440608c5b020e465460453238c7218dc5729321899a2b7298fd2970d814c762d085bca4034804376531b8c764c660a381288f271e543c953178d0e027a98acc97248631ea989d24319291cbe3d2872ea62317dc14782a4a61f0fbc6b15307841a3482982c34f0c6e18ec9839304a61b18dc31d930716014c2e6458c970bca176431b863b18d20b74157930715514c261af8c94a60f0ca431b831f157148169668351240a1bb2982c32115514c0e30584cb0ca94c0614782a2a5ff358c2048d6ca5fb05441a652fb828e4912921c14f24854bd604486390c764b76060812aa59b0a5419482f68f5f1ec43d79216a54b17c414782f70dda1ec43c78620a517323c2c08c9e84ef09d413b881719ee4a2a13bccf704ee4a2e68281c50396338c94d8c06a33b46745f7427784e209dc67b92570c6e16cc29f86d524b302ac91cc00f232931e631c919684ef09c467b925104ea190431b863b027205440aa8159029616cc9478373254a15241a282ab247235446ab840b04ee09f463c8c9508b202e496752398c7227bc4f684cd1aad30de02d8d2d1a5230dc0a1928a99ef09d496e92d504e2497c67b82bb195d33de96e827525aa4964138925f25f24afc928928f0c7218dc31d9239068a0d341a781590b6633dc6388cfd259a344c02d824b0cc24b46205840725a133de0dd853f002605d48ca92f5183e074467b52f98c76055415e834ca4b309d496a82710c76054492c834d004a004415d919517f606640e88cd6a5ef030492c52f583a6075c5fd8bf725e705d40cc52eb8bee4baa978c6370b654bbe0088072a5db011403952eb851e4b2a95fd2bf18d9336e07880b9016a312a616ccdb185a30c2974c06100f54b9e31c86371a5646f469452e5a5aa4b7696e922d03962fca971c16d0a5e06c2970c78d0d654b7e0e281cb17ed336e10d821319b54b76916806100e60044020804324b24b6e6158c4f025e321a338c78d0ce14b660318102a5af18e431b8c15237a3042966c0b117f6018496652d5902e32bc916c14b24594b4e31c863708121034968cd0f237a3432967c05b013e4a5407c52cd816202bc5fd9249185d4b2e15191f905ed4b263d886eca58f14a42978d82a58b02c405783f517cd30ee31c8637237a0fd461d52c381622fca960c5f70546485431052bf8276321a616c21118594af60219194a57718ec2f285d90296497c16c834ca573343c2978d7a8cef1e7c33b52b78c7218dc6458c9f0a5e46f464d518b8b9a18f48c58782a43b487432a52b58be2487490b52538a1a17349298758a5671e7c35f52b18cfe1e7433a52af810e010404c52ad881210346bd46638e2e027c33186888cbb1974955c683013d4aa63c687108e2b1adc3a58714a54f017402f8d0ca54b190431d85e50bb20b641b98344a5470dec22c83b4a54318e426c529f804a083294ec6390c6e102420692879a8246f469f52718b020dec24d83e6a48702249214d5ba37a35fa40bcd5b24d649441a39271102e347a61bc0b3017249646474817868e356c9388cb7250e0d1c6ad927124d609b40a58817186d4a6e0229194902f019410980ab0c6e023440b85811aa54a669228c94a50f0d1c6ad92711a694a0e0218072a50302340555271a4d6494413680650c7618e431b82bb24be0d340dd80a102b20544009802902ea0fbc6598cb124e24a041088213185949c69418cee9ab709b4032927102ea4a1c6ad814b196d4a4e949809ea52f1e3434652958d1a1e3434152938d0a46cc07846d58daa301a6adc26d010e019405546d583ae356a330c09f0d0e09fc33086d4a5234a44652814318d14a4609d813f1901)) (q (ReplayFast.packedGroup 6 0x4d7e05486370ae216ca983c0a9014218dc31d816702da4c1a9a6c63909a14ca6699931b19f54c562d98d4a8d1f4ca40a380a90c6e4c849b793150d1e103c205923f0b6615246615315810601fc0428c310db30fd4695468fa642051c658814724861b649af936f262a4d340a881390152029405080590c7218dc31d812b004a009c05983ef01e21a3c3bd86850e26027c12a8257037a358c6b685250a924a8c6b0535f828e01a496180ad26be32ca9b8c255049634da9afc1150dd6051c61583f526be331a9b7c14702a6333a9b6c0a90c6e10142048d7f1b424dae2a485b2a6b716046c65315a62a4ca69ad9328a5a318e431b92d0a6d30974699535f8b024d7a93ec0a9014a028431c86371ac646f41f78d6100520dd422c927d03854c5615580a9014a028431c863b262a06ea913c0a9014a489a91bc2ab0152029491b536787860ec29b2c52503794d3692181531902054463d935b18e24d3463a81d71906193c9b18c84a69b490c0a98c8102a231ec327934ca6c702a431b853f0b654d6e9ad8147039632ca9b0c40f247d4d7e2dc8cd2a6bb18e431d831f15454d6e0a381cf26a14d662dd8d9ea6af331c8de8cc2a6ab1dec37d535399624c6c65553518b7633429a7cd370b7635aa9a6c5b919094d2e1078288a69318ec13192fca4cb002c04f92650cb11a1e34381ed0d8b1d2c36253478c6e18ec66f8d1d24cf022c9335345809e46ea9a0d34119514c6e0bb931a8203018c080534380c6055c07f534185e234ca99fc3ef1a814ce603180bf26714cf60cd819f02ee090a99dc0632673052407f53378d120ecc38bc6ff0e2d4cd604386370c7608bc1045333a3760b72998c6fd0e961a8a958d2b1013d4cbe0258233265b05dc0cc532b8d02027a994d2fb195d4c8e68e82f11a6d4c86045832aa63718dc31d808b0456082a98cc26f0b794c56012812aa5130a1c121523382ea4a22666d233199919e63388678a61b02e4078530b85e207b2984c417098a1282982c63b260933de0328cf6a60b05441318348a5ef020c0f652f5a4c207643328796a4c317c493052e584f20d5a375c07925f61baa902c6410c6e18ec123824519b7097c106432b8c6e18ec19546eb80f21bac03c8cdb02a618e431b89a32646333a66dd24500f1313e3d986ef8f4a1bba625c77b0d851bae92186d998da041c97a8c4e80f301e462592050db232440eb8ca7192a1bac4d6c62d09251bae36c8c9103a232240eb8ca700f2312c02781cb191605d40cf851b0c7e17442f1844501d51b6603c8c4b257a2fbc36c93090db204a42f285d90dd60b5c1b58c868dd701e462580bf0dd6322c0e38cda8db304a44d692e50db21bac2f285d905aa322c0e78ca70c5a0ba2375c1290582325236cd2e50db201ac64b8059261609846438289041e057463481410c6e18ec050814d0dd63294647928f04aa4bdc64d845916b20c7c59052f782520aac31c8637237a327c203809f0d021a0c3cf878d0d7e1c8c34681ef001200141f384cd01f14b969318c868db3325c31b863b0db14b76033837d076d26b64d692318b76329a66dcc891943013c0704c5b829a05825efc239051126b62e885d90aae18bc1748c94865b021c11c925480f332541968c8900f2316a0c5c7930e0901e603c818b025218dc31d8a4f14be251418f8107192e0af46344079992a26b403c8bee935b0cb40c5812905d226b4083810d18d23284160862d1916073c65349ad8c6e18ec4b489770fd30c7c975432d831604a431b863b065a325403c8bef03a2071c6488c8b24f60b0464b8c69020e1b664b4831f12ed01e6069863f0ba218dc2f1806118a6112c0238078865b062c09486370c76293c52f8945192a0c7c1748c9705760af46458c6903920424653862d1941062e0c592e917dd0cae0be82670419062e0948c9505be034c5ef86370c764b744b487e9128a26c40c587a50f2249842b081d703aa073c4d68c911912322c0db8287246206620c5c28f00b22f7c09482ab0db21bbc15182f705f6062c0c681c706560cb40f78c8b0d820b043c68c690d1a336a96ec10718d2321c160836b2597322c0e58c90a463034c31f85d10c6e178c029844b1acb314c4a280d914f1314e06b80df1321197e362800b0e96197a5f1c2610375255e310886b8c7a1e443d287a28d7b1b74332c7810d7904a633281290652255c31b886d0c72359431d886b2632312a435c66502522f8c629886b020e48c46348149020548c631b886d0c724c6a629cc530c6e21b431c863b26322fba629cd6502521994435863f0ba218dc2f18be300e60114023923108962bac51e8ad30322036c62949578c6e21b46b28665025221ac31c863b190e313c9218c6d12ae2fcc94cc073002204aa4abc637020e255a6b2c6390c76359404492dca46731b40858bf290d718dc194886a9acb04a43329305261a1bb46348be31aca481695e8bee9acb042c64a8c8719420dac64881d7194e18b41724be38c6e0ca44ab488f814a4a0a376c063017e0402094cbe3025231a43768ca502ae18ec31b888f02051bb631c86370c761bb4594412997c618dc31d88930c72490c094814718d933de130922697c718ec31b8aa912d203bc59046658cca325c6a7932905c1199631d86650c6e293c449888f17c6481431b863b1896035c4b44be38c824bdc64a87011922) (q (ReplayFast.packedGroup 6 0x334494e8d4b1ae234fc2058d45029a32ca668caa12642092c68e82550d1e324494781390152016431c8637013e1a043cf869d0d7e1c8c6688d3f237a35041ef8d711a9635ee2c083e29ae318dc9b543df84aa0bc4003800902360f7c0f94cd18d1e2a84990928f0496347412a813900b2027c341878d0e22028431c863719a235241e48d7107620dd41bd933e9ae302a431b85250a4e4c52668c24b15424d8c6a58cb3029a321e3278d4484971a3c5509321251e04e405480a100b218e431b8c870b664d8c29285490496093c6688149029a35c404f86830f1a1c446bd81d71b3e320c95184591b220ed41ba83ee9af7075c6c14d7195424c8434786410c76489c64d8d7f1a52360c20382f11af630ec1fa83f10426090c6b883cf13b9489e55093210d1e190431d840b080a4d746968d9f1b1a0bc41e483f51886090c9134cd1990e2a849b181d719a1489e10989dc8497321c55080a90c6e16cc2a4852526c61a3c990928f027201649a79227196232ec6688cc3199e092c0aa83c9081631b404f8459266d489e9a78c87154202a431b85b30a9214949b1868f26424a3c09c80590292052c63d93531ad635846b383c908b2102c33183b2990f1a3c5509321251e04e402c881726a649f495d8aa12642205c9a9868f251e04e402c86410c6e18ec91b9231013e489c3418c8719620dbc3c682f116021c442c09396a46310249185227829a2a8440b932126a64aec91b868f251e04e402c809f0d0a1dec37d864f26ba34b417883330556489c0e88cf2a46f1a3c5509321251e04e402c8cd3268205346d0923f013e1a143bd86fb0666074491b52bb95424c8440b93530d1e4a3c09c80a100b218e431b92bb26b232a46699341029205346428da1017248fc04f86810d061e7c3c6869d0e22046c24d8d93237a0fbc6c3837506fe11641d783c31af14d6602c868f1542205c990935325764a3c09c935927361604918809f0d061e343889397a462028402c86390c6e193c2d19367029a331c8de83ef19860dd41bf83b1078632fa9b3c0a100b218e431b8d8d237a0fbc6bf837506fe4d9a918c6390c6e48c42079396a6b34a3c03c9359273732c49ccc14d2727193c6965359827218e431b82f10c9e4d649c986bf0f3e1a0404f9231272f10340a68d5aa72b46f46c6539384f207c29acc409013e1a043cf86bf0e4607cc00483e2a5774c84947813924fb4d3c65d8c971ada34846b38149257631ec04f80b90d021e7c391935902724aec04f86830f1a1c4431c86371ac649f48de82ab1ac21164967530f8b024c3a956d2ad1b0e10146c953919ace055c63d538f8cfe027a9c6c3f51ac54e2e0eb8d30a713075c6b55353a6e2093c6904aa195424d4c9c4937519fd4e262dc8aa0a70b02c42dc8cb2a6a72a840e581cf0b7216d46a452bb8c7218dc203840b1ac631c68de8d6095432a840aa8c71256f4adc12d825d1a0d4ade68d82591ad931c6550814919a64aec550815518e21a3c31c8637256e344c6b38ca526a634b41789385081210346adcd5b1b194e169a98d2d02da1a3c65280810272028402c86390c6e027c34086830f3e1e3435f871103e616046c691bd07de35fc1ba837f0a5e4d9e9b38d74a6a702a405086370c7608340bb81c719e54ade5508155256e4d4c9c280a90396071c9a3537d893635029a9d2b70d1e4df496552b7881e4aec34781390142016431c863726a61bac6459389251e323c945809f0b0246f41f78683256e326c1ba837f0f1a32643889366a7131a3c98d81c719114d4e550814926fa32bc0e39352a70f0eec2dd854ca70b193c68353838c9e34829bec40f257604e402c8081013e1a0c3c687110d021e7c3918aa10292055405086390c6e4df48de83ef06ea0dfc02c8caf198632fc9c0c52f26cd4df6040840f0c9e358c9acc49b07cb16041f252558c7218dc31d925519754d462c08b28a5772a840a4815518e21a3c05486390c6e18ec05880ad190e32ec6678cd3196630ac99a83f51962495666382f10b02126c5944ce3816216e463a4c7182ae2a865508c71039631d40e785bb19052a862f285d901da495455092bb06360b7467152318c7218dc204840d26ad338e34781cb039e48c40e781cb26a2071c0e582af029a4d64054937d05e24d1c671836b02324dda671cd1f2636338a9bec6390c764df4551537f8b0234829a7c14d02b232ea550caa12577495407680a90396073c9a792bb26a34d4465947858f4a1e142e64aa1a4aa03b42f285d906360b74550934d26b3072c0e793591a894d76652814d190d2a86157935d0c760c7c550537d8c762a862668aa0a4ab03b434780a9014218e42f285d90c6e18ec6458caf2576053416e8d071a2649549bc849b1a1e46f41f78d0d005211641068cfd05e24dee1908aa0a6f30c849ae5255995e053468992d1015203b495d8d070bca176416e868f1916020409c80a100b218e431b863b24aa33f410682090052083c1f78d0f09364ddc1438cff0162093c33053778c7218ec559832915f54956657814d1a2602a407692bb1a0e1a3c64586390c760bc492a8afb099a2be292ac0a901da32bc95d8d0704aa053468992d124aa33fc1b58d04a4ab1a3c64580810272028402c80b10cc2335e1078213042230bc92a8cd6a6eb16d40eb8d16a46348c46485373850e0dba9b7c2f10665) (ReplayFast.packedGroup 6 0x342269dc0b1015a30ca684c0590e220ec41e18d09039634ea938cd1d24ab072c67e523f9a82072c68752278c7218dc6134d75a4c635026b5c6370c76022c61dc20d003630a604580aa984f0234550c3ef003a02aa347c21104ed0ede31d808b0c6e09ac10680290c720fba125c5e10bb218dc045832b047309ac2d985b50aa1038e34780e3016202b411c8c9118520fd42dc92ba8473038c05680b1154202a431c86370c7608e40a5814d076e30ec125865f184e35ac6b38d8d1b420bc49a84d6b849618ec31c8d6b09962c6a6b5c239029602a455080e301620edc32f8c2705e235b40568c3b1ac6160461c93212646092c31c863717120ffc2dd8d5f079e35aa613c0a91542038c05883b70cbe08e40a6814b26424da232fcd710b7234fa125c3b70472053407180b1015a092c91e814b262a30ec9b183b70472053455080e3016202b4125923d264248c40a5931505e2126c2c080e3029a02b462180b11a8a18dc31d8b0f07fe16ec6ba83cf1b3d0ede11c814d0296052407180ad15424c8431c86370c76197c1db9369247e0bc45948b1b24aa16049138c26a4ab368422c8c84a47f18e431b8d6718f635b461c845907ea49c45dd43b78cbe08e40a6814b01c602b40588c31244e309c24d83b71a89489e671864f19e70fd46214ce387ea311a613d3631b250ede550932101c602b411c814d0db2052c61882f10292309c05c865f013a1a3c947837b093636846218581076e0cb46794c319ace30e424d938c984f4d741fa8c268db334b4618849b0db1197e11c814d0292052c07180b115424c8431c863b19c6197c2dc93231a8a32fe22c8b1a8cbf038c0588239029a02b4125c5b9186635141fa937c8473038c0588aa119664cfc07180ad18560fd4663823906f20ffc65f423981c602b461583f5198e2a849908cb10496334c2c080b119660274347928f197649541788ccf02ae31b405c83b7195605d411c928c876f0164019816b0cbe07ca125d38501c72a8434780a90c7218dc071824b193646f46b892ba8497038c125868f15424c849478139015201649a083b70292052c0a69357266e027c340879f0d3a1afc391923f1ae218dc31c923f237a4da4913927b0172046c178936aa44f32149138d6ca47f31f46948d61244f02e4178811a876f489c1db81592682038c31c86370c7648fc9ad8cc3237a4bfc1788b290b4a334a9add23f244e02a455080e3076e05649ab815726821a3c990928f0272016431c8637013e1a043cf869d0d7e1c8c6698cc3237a49ec05c811b05e232ea93dcc7b18fe0f7c1f343b795424c841db92270152038c9ab834704ae092c93d8d1e876f489c550824b01c64cdc9a0868f26424a3c09c8059013e4d6c93d8347272e4e4431b8639237a1a3c5509321251e04e402c809f0d021e7c3919341076e0f9c6a943b7814a0eda9cbc0e31aa14e4655093211a3d4d6e340879f0e464a3c31c863726d2334c9ad8d6126db46f49b5c3e51ac54d6e31c86370c760bc46618b29237a193c9ad53699a424d9e69693658c9e34ca344c689013d4d06071824b0d1e2a84990928f027202a402c86390c6e4d040a5814d262a4d5c9189337013e1a043cf869d0d7e1c8c9139359237a48f46bd93638c9e36329aecc81093631fa91ecda1093648f29accd870c9e35fa9abd35704aa095c6b08d711ad94d5e9908d211a5235c491b43b786ea0eda9a6d23726b14d069a693409af70f7c6bd5341999e038c31c863709364d5a99bc6390c6e16e49b08d7f26da4e5291ec6390c6e48f298ac6390c6e35846b391bd0936358a918d2e7093634b2071c68f15424c84947813900b2489c91880e31952323c98a8257013d49c62c08d6281c74cdc93880e3244e2a8499086390c6e052c6c18d211ada4d0463d84591ac6160424d8bbaa6b3348412b8d6ca4e3038c91892270d1e2a84990928f027201640768155272234846b68257013e1a043cf8723268249c46b153418d1e2a84990928f246204e402c80e3244e35b46908257013e02a405280a10c7218dc1f7839306fe357a99bd33704962a8499fd27b196d4cde0718cbaa62b48c49138aa10d1e02a405280a10c7218dc95d83ef07260dfc64c46fb88821252071caa12642489c0718d33273248fa071d22701c64aec3478aa126424a3c918813900b248dc04f86810f3e1afc178931503da083c37d5315a44e2a841d3824b015202940b385e10bb24cdc0de46fba44e038c95d82f10d1e2a84990928f246204e402c9237013e1a143bd86fb074e092c05480a50bc2176498a93378b76152a98ac1c105120aac1a78332a5772a84990868f25171bac93ed28b19510f9e2c083e6a47f2a849908cb0a46f09549b440e3a462489c3478aa126424a3c09c80a9014a028402c86390c6e0f6c1f783f107ea038c6998d2504ba0e4c04f40e386ea005401380292462489c3478aa126424a3c09c80a9014a016412a809f01c60e4c3278d7887271a0c3c6871106ea00a402c83c326ca0ec2071c68f15424c8494792310272016412a809f0d061e3438880a9014a038c0a6936526cd038e3478aa126424a3c918813900b2095404f867f0f3a1c3465f803507860e4c21480e325b548c6913840d081636840a68cd2a44f16e41254d83a69e359c0a58cce99a349ec6ab424b8496334469b814b19653346550824b0152)))) (q (q (ReplayFast.packedGroup 6 0x354e01980e31a3f18e426c8cc38c7218dc31d8d7f1a5a36848de82f126a23632081c4d9006602046d08d2d020636341f3c37b07cd32de2658bba98e335849b6839291f70dec1f0464d827a04fc6b340bb817618ec13180e306920d7c92b80330c7218dc32692270b7202ac6878347011623fc2c08cfc8c9b02ec01985b9068e18ec13180e306920d7c92b86390c6e19346a891bd1aa602ac04588ff0b02347a326c0bb0c76098c071834906be495c01986390bc217641d38cf3068e155429788fb01550f9607182630c760d241af9263196d02ee01980e30c7218dc05d83e50b724bfc3268c7087cb02ec071863907ca13646b343e5817600cc04080e300b218e431b813f0b724adc1c9809f0d021e7c391864d1ac2019c8de8d63186e02ac12f83e4986f18e431b808b26fe23fa326c3931a0e18e42f085d90c6e18ec1d3852f0aaa23dc47d8bd1164e02ac12f8d210506079c50e40bb81c618e405d84d90c992f9631c91971985193631c86370b724d846d0840d08124e549ac40bb872a02ea296c287041102ee2dc80bb1a26193c68d40bb827a020402c85b9256e027c05d80670b7217842ec938681774adc01980e30c7217842ec863b0aaa4d6405d852f11ee2c9c17880bd8c9e30a469640bb8d021e7c35f869d027a00cc04086390c6e18ec6d08be5186e0bc40b68b29023607b4593864d017a02ec2cd852d23150f7e1ef83e0a5771c3c94ac79f0e4530a612f8c2887cb0f946904c3186d60572617ccfd186230ba93dcc3918623482938c09f252a03ca91fc639232e32ea91bc1150c764afc65d82cd069946ae31c91aaa4630abc6bdc581155134fe0328d3e9af318e48cb8cb29ae318e48cb8cb1186230aa6b6cd331862311a679c5e10bb218dc6794d098d3a1afc3918d089abf09bc6b84035827a020401a4d09827a02046bd4cf384ca16cc2db8550999f18e48cb8cb080670e540194c379a66022c1958d1b038e4ca2550c24f04b233fa444c26b1ad50e5631c80e309b100d605c82af259d00ce95d8033006a0e540818d670db32a8461b41038db2020409e82f102051b660568cf28207368412b86370c7246f46bf840d00b2027c33f879d0cea040c6a283f50cba310a081c6370c7246f46d08d7f081a095c02c809f0d061e3435986d91b42095c6bf80e300b217842ec863b1a2615540b6852f0362222415582af020632021cac033006a34b4046832b1a260e54071825f244d00d695d80331b42363401a80b1015a333c6a28c4324c6359c6188d2d0b020bc46844d3f84c202aa692c5271665342631b863b00da2c3a671cd131b4217842ec86370c7635fc2aa8cd18a5e2cca618c25f266900d695d80331b1a00d46b38c31186f344c6688816986300cc550c39501c618ec131927b069100d695d80331b4210240408059027a097404f86810f3e1a7435f8723006a4c846bd8d2c806b4aec0198da10812020409e805904ba027c340879f0d7e344c01a8d2d0b020bc40b681f2806b00cc68992bb1b421024040813d00b2097404f8035072b072c6a24035811619fc3ce86750066020431b863b04be4cd41048c43041e4cfa019d2bb01c648fc0198395006a2a840568c3104da489a550c033257648fc1ca80350726095c9b0813f0102016404f867f0f3a19d455088171a6e19746184aa1a47e0e5436cc0e304c2489a01ac13f010200d41309237006a0984327936104aa016404f867f0f3a19d46a58ce30cbb084c99f4395a47e4aec1ca86d90cba02b46188263246d197695d923f072a1b641c9808d0c7218dc1f7837f06ea09248de9361027e020402c809f0d061e343888aa104c61974684852f0ccd2a8695d839300b24c5468393811abd1b6604686390c6e0fbc1bf8375049246f49b0813f0102016436c809f015a193c67146d98c9e1b62386cd0d0a4e16ec68b46d98d061e34388936100b2361c6bc83c3099a0eba333d2d51a09197668681cb1a7d0e5691f80358c6e18e404680e3154100ce31b923f25764d8409f808101c618ec0198393006a4c849188d2104da0d349ab82ab059a31cc05c8459259e04642d38b20806b00cc01a839504d2097c68381cb1a6d0e5601a923f0c7218dc046863b26810e4e1a38d6c806b00cc31b8639247e46f495d9361027e020402c8d3319fa348412d839326ae197401a4393806634841319270806b1a34071863b069a0aac61b8c7325f2347a019d23f011a4aec9b0813f0102016432086390c6e00cc12483ef005200541ba837f07264c8413092311a4a347401a83c301621b6404f808f0cfe090c3ce86750e1a02541ca8c2d0a0206721c9c0330726097c333523787ea34ea333d2bb0c9e199c68d4393a5764d92019d23f011a4aec9b0813f0102016431c863726ae00cc0329321246248dc04f83f11a4a0e4c1f75357811a038c31b863b015a30ec36c4033a5760c6c95b923f26c204fc0408059013e19fc3ce86750c9e00ca9a0c20d00520fba99fc02f012900ce04680810c6e18ec6998209041a083c0bb8cfb07ea00cc04a8c46a47f126c99f93411ac609b4131923ea683126c95d864f1b254cfe95d849b1b26193c6b19341267d35d60588d75198d4d0640b9263198d4cfe071863b1a1e193c6b183490396354c1af8d40a66f072c68952bb898e16e42da8d4503ae367a93dc35f1aad342602c840b0cba) (q (ReplayFast.packedGroup 6 0x266020806300ed00ce0719245013202dc071863b04da0d3415d8033192904b6982934906be0b6205bc3e50b4a026401980e30bca176431d826306920d341af931305b10266019809907ca325a04cc0b70066038c31c832b0c9a0194990812d0cba026431b8639237a023401980e30c760fbc0718667248a00cc07180590c723244634928f195202c4206809f0d061e3438891ab06ea0dfc64c83c3075e116426c8ca48ccf038c8d5802701fd1976032826f2501026626c8098872b13646c6432b872a193499083e5065502f605e8c848c9b02dc1f285a580664b2a1cac0e3248a02dc0198c910066075c2da8ca6825b4dc49a98d1c816f00cc37580e30c7218dc31d85b9072a325c1c98089025a009c9878395016e097c69043ef87de326c013812c872b038c31c84d90b72038c922839487cb038c9224395806632a43278ca4865700cc94540bd8b0231ca05dcd330a5e33f205bc03301c618e431b863b192e3484044929f025902660a081451902490c652403381c618e431b8033013202c405b80bb1a7632cc04383f51aea02f41a38cff1a3a160419540bd84e2497c93c40bb87ca02de05d80bd016e0e4c0198099015a30e41fa8d630b0218e431b832b80da2e22125cd07072618e42f085d90c6e15546b0852f17a102ee05d80bd813202c405b80bd1af21b6205ec099015a02dc6b68d7124f602f49909392817b02640568c2f1ae202dc6b680e30066092c9ac80670179092e31c85e10bb20e9c297855511ee02f205bc5b9013202c407180b7017634da081d26d0e1d02ee1788099006618e431d806b12c5026605d809902060cac1a388170496072c969432b8206026405d80e300d2190431c863b04e20d241a685b5244e0e5415d8373232e1b541954395872a0cac0e592d11a250cae6a084071a89040e04c80330c7218dc31d810306564d8432682f1165216946d0919719a5193604c832b26c218e431b92ff0726359c8de840d17c90cae081809901c60cac0328d5f04de489c47d8d61080a358a195c0e32542193499b832a8c9b026419581cb25a10f9e10989e0865702ec04c80e3065631d42038c3687bf4de49bb432b813202ec20583951a89040e04c80bb01c6040c9b0824b0656103420492a10c7218dc6ad432b9a66022c19581cb1a35092e94e8d4a82070264071888902064b9c20383951a59040e2058ccf1a5902de4448d1c813302ec1258099016e205c33340b78132092c07180690c7609c41a685b5016e0aec36a40b7849619349ba4099849602ec019808101c6016431c86370b4e0f7c9909353013e1a043cf869d0d7e1c8c43f8d53020631c49a985a7010218e431d82f11106046c00280b703da083c10982110132193c68f41039aa621fc2d3808100b2092c05d83df26424d4c04f86810f3e1c8c33f879d0cea00cc081839307ce358c1fa865d1871040e6a9887f0b4e020402c824b01760f7c9909353013e1a043cf87230d7e1a7401980e30c7218ec17888830236001405b81ed041e084c10880990c9e040a04ccc67188e33ec02780989ad701942a183ba9aa70f7c43f80e3264234d631c84d926d121fe12583df0c6e09bc43f8d350b6614fc9c44d3584de019447dc03301c623ea43fc26f264218dc2d9853f27150f7e125887f07be193468d839519af193c689464d8396092a1efc5a7049602ec326937107bd21fe0e58d068c9b092c43f92548b4f04f491f864c87bf00cc04080590c7218ec04f86810f3e1a7435f81cb1a0e0bc4441811b000a335c0f6424b817600cc07186390c6e092c1ef8d4b0b4e31d467f8d1d0b022e2403789a299ff09a46b545a7902e33fc6a586410c7217842ec86370c760e9c297855517a22c9c0e385a703be16040f38d41143a197e1fa82428b4f3474134934687bf092c05d85b504e235241ef865f039e33fa1efc0e304e218dc2d9863b069a16d42f085d9074e154415d8d34849702ec12583950db1092e05d8d37027a092c99085a6849702ec69b813d0066020407180591542027c340879f0d3a1afc391824b18ea22241ef8d1c849702ec69b813d074e092c2d3c5a71a39321e17882af154531d631c8637250d199e0e58666986f4a846a2487f81c6222236ccd37190e352a2d3c08100b202ec9b8809f0d021e7c34e81df0066038c31c863b264621fc08d80b3017203fc63a40bb8066038c31c863704ea02ec032932104c2169c36c865f186e0e4c05585a511fd30de9b08d528db309841d392270b724ab22d3c0bb04c2038c2d3813d246e498c63c864c8b4f02ec130932100ca09d401980e30c7218dc2d386d924c6197c1a38cb1244e02ac47f8581198d1b662d380bb04c24c8403282750066038c32f8c371afe23ec36c4c378726489c61b80aa91f718e431d92d48db34e0c69945a78176098401980e30c7218ec47d834d055616e41a392f90b4e136436c52bfa57e027a97cc8fb0176038c130863b069a0b34990803301020164639922704ae31fc04f83e7257f4a5434045a7810218e431b80b908b22eec2d392ce91f702ec13093210066020407180590b724d3404f86810f3e1c8c95f808100b202ec99082610b724d3404f80650066038c31c863b11f64b56178888301554afe6908393244e0f9c6b148fb8d021e7c39180bb04c24c84019808101c6489c47d8d2a986f30dc6b14d7fa642) (ReplayFast.packedGroup 6 0x2dc03d8c14816f010c2dc80b70417019403d40b7a6424d341308065006617442f086370c7630845ff84090b020bc4684879f0ef202dc60885bb0b56307c29281bd233205d4606851d17ee141c59740b7881200cc2dd85ab0a4e307a03ac08b2311010e0218075191632440198bef038a4a6c6444075808601d468380b71a6d082613585b2816f00cc6048061038a01dc0228ce680eb18e41049197008600cc03a8c151a1e350494d81c519dd01d60218075016e0e5466b83950726082c93a932f25bd082e04586410c6e18ec07180a707ba4a6c12382ef04150f76019865c872b0e4c0198c2125360f921c9c08b006618dc31d8c0325360e4c0098041240a082a1c9c033232a300a05bc07507ba08248d280b68413331c1ca80a90142010c03a86370c760e4c0ab83df0412038c1198caf1966071465543e59a36071467d43df8bca176416e86370c7632bc6588cd318da0abc34e439387260f921cac0750c720e5432592a10727010c03a839307bb49d4333439381c6029c12581eda5064b6a071c08b0c8218dc31d9269041102ee04380aa80eb010c31b80bb011609ac31d820d02ee006c00980e300ea00cc96f8bfa81c7006c009803300ee300a05dc13d0bca176431b83dd015216cc29280bb1a1e34ac6638149029a0b7463f83ef1b1902ee1ee80a503da05240a680b70726492407140b7808602dc05d867e816f190412185e50bb20b74019863917fe347467e8d2d18e6126c15780b713a507b61ee80a503da492412541ed80860f7431b80a90b660f940ab8525154202042da868305e232cc657805d02da07b40d881cd055e320a0f6c16d0d661e3436083df03d91a0e68e8cfd039a34c21eec043154204f4040803307ba30546878d2b00ba05b41788cc724ea34ac6a086410c7218ec1218c3d042602bc4f081ed0d7e1e7c340809f099e465c6c643dd82be192a05dc2f100862a8409e80810c8218e431b863b04860f9c05d8213015e27843fc89e509360f74689809f02da1a1a1f3c0330c7218ec8ce83e717cd19fe1788639232e00cc320863b18063514030849b253608fc66f89e1042a4924619464b8c7213641f2457f8d0a027a1f2c043049649d4320824319620bc4659927f0c7218ec4f083df842630aa05dc641048618e431d8c331886126c4f080b7a53630b2021c0330c6e18ec05b80a10152010c5f785b90cfe1932021c3df016e02ec2f285d900860b749a7815b1a9e0dac17040438292010a1efc3df00664ba460a43df816e02a405086370c760f7c0a683e5041a14b62d2824a87cb02dc1ef814d0bca17642bf82dd0b7202941f292490bca176416e83e5111e4b6a1efc5e50bb215fc16e85b901760e9c05b80a9014218dc31d815b07be08342d2866687bf4d9c17883df0a5915fe2dc80bb074e02dc05480a10c6e18ec0a481570cce192c009820d0afd192e05280768aff49fc661864f19a514b631c86370c762aa4551858124790fbe15780b904b2017431c863b05e205b455181b1099a192c35b4393814a00cc9248bfe849700cc5f940bb810202dc9538cf3255a02ec6b18d0707263584983837b0a5e0fbc63d80b904961604690927b2636339c01c800b0cb21e7c38792a31b05092e2ec8d0719e60e4c6b0852f0bc2155431b863b04950fbe0a48cba8177176405b8cf30bc2155405480a10bca18dc31d80bb1a1e364c95c852d19e6364c0ab9362817702dc67985d90bc215542f2868305ba0fbc0a686d901764c6c2bf8caf055e31bc2dd81c9190515fe2bf870d0afe16ec963457f8c7218ec36a40bb8bb217842aa86370c7602ec2dd857f1a1a33f468b82f10b02349236cc5d90bc2155431c863b1a3632146c385bb055e369429586d5954e046457143ef816e33cc05480a5014218dc31d83ef0cce4da4177820c8a5b0b7463f82af154e0bc418f8d2b0a5a2ada2bfc2af0afe0bc463940bb8c6e18ec05d869d85e235ea1f2c03317fe0bc41f24683816e33cc05480a10c6e18ec0ab866707de4da433fc5a5041902de31d80b70c6e022c12f8c3a8ccf00cc610865d8c9e306a2d2c01b05df004c03940bda562025205bc0b70b72193417785a5017a353c61880438066302403380770086010496d40bd8c7202f41cac3951b25192e3a5869101f102f617885e50bb20b7431c86370c76192c32e8b29017a16041578d1a8cbb192c31c84d90cb90f7e32e8cc307be193c1b58d5c8cbb126c9ae82af1a25192e17886390c6e18ec5518aa90936160426c8da08b4b0bbc2dc864d0bb2178431b863b0aaa192c2d28d628c9717642dc85e10aaa0bbc32685e5016e0b7431d82f10c96343c63f8d9325720abc553464b85de16e432e864c8aff18dc31d82af18fa321405e8cd087cb00cc31b863b17f62fb49188c2085df16e469a40bb9a662f8431c85e10bb218dc31d8d290aaa02ec5538ae315de0bbc24e864b0afe15ec8c540e38bca176416e80330c7218ec5fd8bed1812467464340b7816e16e432680e307c90e5632783948cbb18e426c83ef85e20fbc2c0864f19c50fbe2ec85e10aaa361c6d0849b0b760fba326d27d00f116966838d61072614bc2c0824b8496046459943ef8c7218ec178864f164e346c2958da487cb00cc31c86370c76302460a8c2105e2160459492a123390cae97780fc81c7018c97780fe816f00cc5ff806300f5))) (q (ReplayFast.packedGroup 6 0x1e043af465b8f62196a3b2c7b10ed91bfe3d887648b3f1bfc2cf477d8dfe1dfa3a5c74b0ef919663cf86588c7b1eb431e47a38f5618f23c5c7a30c791e263d4863c8f071e9c31e45cd8f1617323bbc7890b99196e3c185cc8b3f1ddc2cf400b8cb6002a32cc65900152f96178813d04aa0cca5f1c0b900b649ca5f0c06517c52b8e2fb93009543022c8eb4a9b8116474a508c04f237d23ee04591c28a3f17ec28f41bb80ca06ea2c9c6370b25070e03281c2837f01940df41bd80ca06f20e0c06503810836045820c840b022c10242078116081a47bc08b230d0c2e31d830a8c5f17e431744478bfa111a25ac6390969165e31b8596896f18e425b44b98c7212e2259c63909650416031810481ff018c07f45238bf6148a290c5fb0a4111362fe844c889317f422444458bfa1112225c5fd0895165631b85948b2318dc2c846318bf218c2319c5f90c650c4631d8310861b18ec18643098c760c22447c08922ed049e0448126824b0224092412b811204aa25dc63909750eee03383ba80f70f6c03d40478116011a444c03325ad21fe30a91e68ff30e148d6477b80ca45b23bcc03318411cae0198c1a8e4700cc60c471180663052386c03318211bf60198c0c8dd700cc60146d980662ffa36ac03317f51b4e0198bf68d9b00cc5f646bf80662faa35bc03317cd1ace0198bee8d4300cc604469f8066307a34ec27101551a366e2812f1b651a1e76c812f1e7509fe0a48063249503f613f80fd234a40ca342c4fb00550ef63c086cc81fb03f41de868120451a0e0e58df68d03072c703467f862e08fa32ecc53149d0ef613f832b82924b6207ec27f06563fcc04c8ee3077a40cc031814901f90ef605f812f1e9d0cae13f83bd00c60cac04c865d038a4bb47f4465d8cba018c07e888f0c95197605f864b9d9204bc78d432b80c6052419543bda34a408a13fc27f077a4334881851d838a133e94d9092877b0ef47f990b721d63ec4040813d05e202e402e825902da0abc0f983750d821afc3c6879f0d1a1be407c936f069e13348198c5b22210ef693a84cf077a071494d9072877b0ef494d81c51f390ef61d68fdf055e05040b68083049e0bc40f986bf0f3e1be49b7834f05c240fa1d6c073038a027e8ca80451fd101ce157814102da020c02e824f00c20bc405c81f306ea1b0435f878d0f3e1a3435986810df203e40d8936f038a14941a7827d099a01cc0ae809f002a01140a683ad077a4272267c0611fda3b6409792831e750f9609e805d055e4c3213fc27f0c950ee600c802707710dd604083e484ff09fc1ba90b7215e38c47f68fa501060bc409e80b9099e046c81184970106093c0b3851d0a5b465c86d451d8d7e1e7c340852c82cf020c0b344cf85e2020c12786a10ef61b0c0b3c1f303e2059c0b5820f251a41a21efc0b9027a02c41788083049e0f7c08d83ef21b6466c81143ef899a133c96743df80b2020c34f86a10f1a1dec34686c3261a07c4083820f24823cea1bac3df0a3a0964040813d06ea0bc40b681f30d7e1e7c37c936f07260d3c17043e7827a020408d83e701723ec21bac64d21d509fe325837507be42dc8578e311fda3b64127808305e202c410981f10d7e1e7c369902307de093c13f452d8162016412784cf013d0fbe1a7816486eb14b432583ef010204f41ba90b7215e3b6412782f1042607c435f879f0df24dbc1d5c34f02ca408a1bac13d0102017412c865d1ca243ac7d88ee305e205b405c80ad005e07cc36086bf0f1a1e7c32d86b30d02002c0d8809f06ea0eac29291090ccf019c1de465d84b204f404084970c9a0bc40b681f30d7e1e7c37c936f039609f46ef8e07006b00d48cb8e868c9b072c721403584b2133c26680348c97433488185d1839639aa1f7c3ef0a5b3fb428ecdf703963fca1f7c51d010204f41f7813d0102096429690eb1f620bc40b680b907cb046c1f281f28a5b0964296834f039604f40408e431bbe0bc49b780b92662046a296c3e70396390c6d982f104262a6c4e5831506190f9e12c813d0102072c13c8e431bbe0bc405c83e68a3b14747f682af1f011476040813d07be0fbe85b90af1f4a3b6412782f10172084c1f3c11b03e20f9662586a087bf0abc7d881cb1bbd0e563a586fc872743e40e58e5e8417430c096c2af1f6d01ee02185e50bb201ec921812c83db132c508407b8416010c03d839324c6495c0f643938086495c92440b78dfe1caa03dc04324c6098c31d835f0692028405b863b0086098c1af8349014a082c924804304c60d7c03d82888417010c931824a816f14b4023407b8c824a6c12240478c6e18ec66d404380864bec02340778066301a023c0430496018404486390c764a62021c0432642011c326807700662fbc94d8c9104de322497881d30a7e329a03bc04700864c842dc864c808f011c021803300ee3022023c0470416010a023c04705e201ec05b8043264200cc32086390c76300c1c9839507ca2bec13c89e1180e08fc0ba83de87cb00cc8d14395808619041b683df00264c841ca80870c820f7c0ba926e87bf00cc6af8c1104de019431c863b03760b0463c8bed233a32fc60d43958066300c32086390486465c1f3404780864c840328033008e2ffa1c9c033184231e41ee42ef829202aa05bc043049601de032804780ee18fc0208047080501ee02180650066) (q (ReplayFast.packedGroup 6 0x9f603082630296496205dc0bb1cbe381c1af84ce847708ec99540bb84fa02ea343c011232909f6343827c8df313bc8e6427d811e09f2343d22d257a2ffa05dc0bb24ea09f205dc14b04c648b405d8ee684770a24959820f03dd02ee03080ba813f07c401a823b1ffa37dc7ef92751d7a027c7c091a90a5b0dac7fc409f855e0504610825302da02d4078868b256607bc10a809e847707c401a823b0502023c129816d0c96381c82582f103e61b0494b83e50ee63e42140c08f04a605b409782811cd61a3417881f30d821b0c94b935507ca082c8d48dde85030a0495e8f628503094c0b682f103e61b04361929726aa0f9414091a906d6082c7ad4281a57a3c0211dc03503e2094c0b6808300ba08ec14086f90a5a39ac6d982f1010e07cc36092b3252e4cac1f28ddf00c602ac0ab8e87081e16e4745452d84a605b493a86871dd90a0611d81f104a605b41408e6b1b660bc404381f30d824a5c1f28ddf05df018c177428183e2094c0b6803500c249d477682f103e61b0494b83e51d7205248d480ab0f920da4186423b806a09941408c391cd636cc178852d047630f261cc27d05064aba37cc13d20951a1e32582f10ee607cc75c86c10aff4a5c1f2452da55e381a140c035233e0a041b58ee7255e397a0f8c03503e230ec81141f19fda433485782f104aa1a1c7188c391db202b401a812f20463cec296857f0512083c13f81f08aff00d4811836b218514b68668059015214b4105815c8a5b433409e82f104aa020437c935524da4acc2bf81f30a5a001424b811a84ff1b1433d878a84170d3c1b58be5055609fc105452d84ca437c207852c987b0c342ca896898731a1c7188035065a41a40ea8c3898770d8c2674c398b76437261bc23b0c911a1e7f692750d0d30ce1a58297236d1a1e95e8686985f0ce4055469d82b21a72616c4f50b2d0e4e1bb83ae806b00d41c990f898570554031869c9833009c8d642d187060e92164c2d1059217b25fdc4ef0b2d0e4e01a83931ff100d601a8bfb1831308695e8f08983f0a3c17a4c1b8982111a5fdc03507262fea60cd22d20653056014819e98270a8c909870306a1304635a81b0981b08f43244c09a5921e82603c5f90c912fee9168fde8e2b116407c451d853e03821c9c51d006a07140e581cd17f60e4c6638cc51c0e404c81f905b008a1c543254393839a072c0e28c07257a1c446098e1d07263a240278714980f48b4601cee717ff04bc7ad4bfb83962fb4916927507252fde260864897e7052c0af4bef8cb61b5a5f6d2751c0d2fae138834a97cf3f0c8cc8fc68a3b1474811473d8e7a17323d8c15525b11eb620086488e2b1e7c50880e10a2e03142f682bf0c520b92341c51b03351a061be83a48c9b18f42e8c70906a50e0e1c183810bd91476861922d0069133e0a5815c85b70a8c0b3c2b101fb1b8c36b4035808603f40b382db006a3fcc8758ee3220605b40978f4f04aa0bc4155813d03e61b0c9aa8333069e4af41c98e51038e41f417483e78c2e013c5089332875b1d4c26d4035806a3f7c0b382db039600d4703827da57a192a01ac167006a07140e590732536390a039c0bf01fd00d60b382db008603f4155803500e607140e58fe9253637da039c16d049a17443619355038a072c03984cf1cd501ce5f2834f235100d60b382db008603f415580351ffa3e041d68682806b05b412685d10d864a149aa81cb006a14747354035839607141788be504fa01cc6ef83e7092e00d2039d29b00e63e722e8c1f303de0bc41098eec85b7059c02180fd24ea0b6c81982ab22063fcc8d2813d21d60bc412a816d03e61b0c9aa8be50d824a1494b8fb107ce02e407c84cd2336444216dd27502ce19340b39275008603f416d868087bf07cc95986f885b7174415591a502da09340e58df71bbe0bc409e80b903e60dd4360929701f213348cd8e8685a70b4c2ef82da87571c541d84167808603f41558fed219a42bc85b82f104aa059c76c821303e21b0c9aa83ab17c9059e86690af216e010c07e82ab24ea38c48118fed07be3e940a4813d05e209540ae8167069e1eae361935506650fbe0a283ee817b01fc05e441b8c0e4a9220cc4190835150603385408f53020c98547a780be4b8a3d2c40725451e7e02791b88f3b18ec8e24795a2ce458a3c6c06701551e2e03f933e8f0300cc8ce477f809e0662038c05900e1143e2f9850e8a2317cc288409580fe02520f7c08303dd046e040811a8763017c1d843e3810a0f8a1d7c05f075d0ed602f83b48767017c1d941b180ba06c207cc05b01f103ce02d80f281eb016c07a40f780b603da078c05b01e10f8604283e0854f17dc15342a58bee0a92154c5f7055110c62fa8430885f17d4217442d8bea10b2151c5f7054507ce04181f28c4317c431046258be21892215c5f5085507c604181f08a2717cc289450b8be6142a286c5f30a191dce03192828e7f1e5439f47698f2a1da239dc7950e751c6e3ca871a8dcf1e5437346bb8f2a1aea34bc7950d2d1d763ca875c8eab1e943c546a78f4a1a9a005c78d00151c863ce938e8e171e7439047098e161c2237bc70b0ded1b8638586e08da31c2c36846af8e161aba34dc70b0d351d4e3aa87528e8f1d543a3473d8eaa1cf239ac7550e691c7e3aa871e8d5b1d54356476d8f021dca3b5c7810ed51c763c0871c8ebf) (ReplayFast.packedGroup 6 0x31ec3a1873108ee308448a841508561f961c78391120a15cc8e685db0c5d1aee2608c9711f2111c2088cb311c61d0c3a3860b099a1aec39d87b9197e117c32a85dd18422454317855701da17ac2ee8c21122a0c6c3f280ef10ce0b7442381a500de076c0c88573120932fe23987e4992f12f420e8446984330843c88c9698433424482876f1842243c630c59917fd30863a08081010a308425f8cbe98431bbc68e8d09120a16744088c690c6e1d04662808519e623e466d8d1f119219246108c609a3f347468489050c6e1bbc2ce881118d2486a679c081010a2fb46794d1d8be21d52253c4cd094d346e20e844a9a2f0c7c17c4d138c6e1922687c4ef07da47342da85909a13325c3c88741198a342446486a7010201fc61081349a1302040428cb3197623e425e8d089a1b1074684c39d0895341e265846d09b933fe3c4876d0b111b263b286c899fb0e742904cfba3ba4c42679d21b119133be0fe830e99cf130c25a4ce38d5e04d266dc59919b5337e277859099b70fb44874cd786360c2a669c4bf07da12ca668c72f199f132c663c74f09b53316069808100fe04d43548793192f325c64e4cc389e600aa65fc8f91977131c2514cb381020214208841d094a23e2658c7350f32188a657c081010a2fb4655c415194b1d0c398842c993b18043114c9989e613c40154c9788da238a64ac41d096531a60408083062a31a2648c2830155322618a8648990f1cc4642d1c911c5320e0c5835299031bd442386ad18ff037c09a4c7d8eda1e2263dc4bf11f131e696486a498eb07f42c94c7389de147a638c7a1051e4b2417d4c6f90d6187a636c1fd061131a6445884718cf0a3c17d4c4b82ee081a5ffc08501062ffa61ec18f044d30ee43586229863020403f81329843037c4234c038f26188a5ffc4e90b112fb620a84a4942309a418392fc8eef00440cc4773897e12e2361c5330ed61dda360c04f033d1a16360813b0d091b063608f7f02863ffa360c141027a05147c14685827e04f47e0467b8bf6067a338c4f50b2115fe2bf910b079a44122bfc3c3078e441a296cef30a5e3bba1f7c019024d0dd60a780c702490da6256888e825b17b40bd802b09e2068204ec141055e03c204cc125246a033c2594035806a0264816867121dd026604c812d00d60272140c37502c9027604e8fdf013a19ec140427d986e496a04ec27d013a15fa13ec09d1ff2027413e8e5e8417055407f41f1887e1232096c03503e20da4096820a87cb13f434243df892e134a11dc49709a1082e2dd81cf20b504b60f88035025a14b40ae80a9029605240a68ffd1f0240043b9825302da01740418141047504b601a809903e20da4096816504a605b41b1836b041644621bac04901d613042fe80ba825b19c41ba8149188e19c41ba8149223204b40ae437586ea3eda096c16d04a60bc40f986c326aa04f41a78333234a04b21bac1071eb50da61b48e07257a3f7c93a864a86d307c4129816d006a0f7c95e8df706d20574129816d010604e40a58149029a39ac6ef8e8705e202e415783ef06e90f7e1ef86711cbd0f7e1ef86711ff10f7e338827c86d30d8c735820b85e20f7c105427da4ea300a04fc389070e17b204ec6710069026601a81f1013e026404e8e43015a3b740e3832d20e5027695e809904fa3fc204cc09f006a026401980ad013a32747ef8ebd080202ec0b2409d813e0264056809d03e200d41b48ec914222fb40b682f103e61b0494b83e526723ae2508ca1117db30ec7764a1182da0bc40f986c1252e0f94610467186d605921b4c09903e200d4338809903e200d41b4832d038e404a1b4c09903e2027c04e8035038e30f45ff816d05e207cc360929707ca0cb46188f9c81770da4324409981324ba46fb4099806a02ec04c44cf8e7e1d0c24f40998132133c33dd2bd1c0d133e04c803503e2027c267857fa57a397a267c09d257a30c433d409983e2027c04e803501320a065f6864a81330a042bf84cf1dce026472f44cf82da133c33d457f82da30c433d92751dda15fc75c467b82da39ac6ef857f85e20f9498f81f2899f3b9c957820f03de1b0488c857f1f6d027e01a809f0cf643bc1af84cf205919ee04f90ef013e07c433d8035038e41cc6338c4b205a0dac1748a1105c2185c16e4c67a0e60cb476e8ff1025e3d12625cc31205919ee04f8e431fe24af413ecf4524ea04bc76e409f83e200d404f867b04f9311e1b181608cf7094c0b68671039e19ec2dd91388cf70d7c1318289041e07bc362867b0f1616ec7784c4380c60554055467184c6071c338835f187b0cb48444671839e2f7c2dd90a084fb027c13e80350ce207c25f3c02501c119c60e785bb20050f9e1b2864884fb027c0f881c7006a09f4338909322323bb4825836b025e3d8c17483e705c119c601a81f1013e071c13e825302da0bc40f986c1252e0f94338864b1f224d14809467183e2094c0b682f103e61b0494b83e50d864d549708671006a027c0e3827d1842082c8d481cf1f963edc75c802f05d20b84038862d05563f240d883c7079a14945f34c21984230c46014c398ae60ba2618c1491861308675c812f1e0109f613e8bff865a424a13ec25302da0bc40f986c1252e0f9413e8bff065a404a5ffc149065a30c4844427d865a3e7204fc035013e02ec6fb827d1fbd1dce20785b92009))))) (q (q (q (ReplayFast.packedGroup 6 0x2340458bfb08f217c47e18eb9011a022c5fd886d03ce43c42b588589f8717c42ab8fc31d0e3f1e3aa87910c493f0e046808b17f617c475cd1730f223ae43aa47f58be21e643d191731d0d1f0677687f70fea1fdc3e28eed1de6203404487c102323df4077880a9deb057c7ed47f58fea1f0414a801f001e022c044880701ce036c15286d70dc63bd44054fc1854a1b843cd86229f6f021c007808b00423ec60cf82449f4b021c04582429f3b14347c2c75f0db93af618b8ebc9f070a3406b82a49f030a341524f7fa2e611b443e4f7b811a022c2cd859d11262fec4434f798e964c5a7b1c5f1065245fa432c32910c9338e671863c9e2346bc5714f078bf619223e2c7c505c93bee3c8921315c53b2e0c6818f10853b0e274850c907b022c765883d025e3c4241ec08701163b0a3ecc41508591f16051802103763bb43ec8efb107a1f1406b8820907b3bcc0079195014220f43e187c90fba04647bc8f071ec6057c6464f79801e465401080891ef637340d781c7039e1f9c7bc8f850ade067a7b1c2af038e4baa783c0891bd60abc6f983611bcd20f677980d7104a20f408c8f0701de20e2783c0891b9a01bc4174ef5852a3bd2779c08d011212f47794efb9e0e007c00780e1014600840dd91951dda02840af8efa9e0f1f6400f800f01c2215c3e28821051e0a9436f86690d5a3c1c089806f10b13c1e2308c970262046443147d98fa61f6442b87c51042216c14782a50dbe1cd47bf885e8fa73c1c3e180df0fa53c1e06c80d710651f663ec801f001e0384776808b01121f4c43c8833052a0a9436b86e3117e3bd630980ef1dea0aca77dcf0f1b723bdc15781cb1e2e0d7c78947d98fb2209414682a50dbe1cd448a887c8fb3007c00780e1014600840dd8eed0fb23d8c14a808b01123e0c15286d71f023bd407782af11b604647834ef59df60bc477a4f83811220f441c811901de3bd27c0c2950dc64b2417b811911b6184c8f94f63852a02243e187dd054a046436b8ef51e0e4b2415782f68fb3028c01081bb011a022425f84b908220a5400f800f01c202840af8f63054a1b7c39a8915085a11ec3ec4f7f882611a42164f63801e46543e1847b1e3a3c3c6dc862d039e3c827adc61301de11a406c845f23c210b27a2c42d1e370a94780c6e10e6d3aee043808b01123aec7f282131fcd3bce20e84b89de3003c01081989ddf021c04582449ddb028400f81049dcf17dc4294c8d81123f52604c08b01120bec6468c088cf719ec12246f38eda1bca771c7890ebe142a765c08b01123f5a764c76d0b0931f663e85849d7b021c04592889d731fd42cd884c9d1747943da4d938dc2364a335c66b0f353a1e046808b0b361674743886c9d13131c2504679805e01c433c878a9d0f2fec4324e5181be20926d2cc870855368632383729b271e6c3104d8d825e3b2a6c5c26702fa06f26c3c2611ae9360e2fb92130eaa087c1544d7f8b36079c3d092c905e906160c181850bd935ee8b5846d1af31314663c741198d35d60ba81bc9ae30dac1444d6d88120dec29783b49acf02e468f4d6382a20c1c0924d618c12194a6afc14b0155357612f822b1ab705dc10247af8f5e1e3a6a9c4e90a21352e757810b1d2d351699384a09a830b843194d3b849a09447a04d3789360f8269ac04f01cd34ce2c083e29a5b098c1444d2b8ea61e8a694c08b04d202aa692c26d0375348605a80b91d31347e02d92709a13014c28d819e99b7014c0154cb382d6085497b4c8589ee31ee30c85ec98d30c6c0ef8308987b47743824c21866a0a5c1844bff89ce143248ac41308c610b2487c6ff0eb122de20988b6920b139c92948f98996238e98188c989ba1d4c3dc48b788c64c0c21687310f69222e30b85730c6103ae060812481cb03ac00880e48d77020403f86bb08c2238c26584dd0266219e353874e908f179c8e6481184d20d2a3f2c41d08891b2e13588fa870b0e1433346bb8d76034c45b8081010a01fc3658c7b119212f447c8cbb19c61d22365c6cb184224542fc8847102232143f248478d9622dc66d88c9088a219c2ee884712091f963f288c9088a178c32447e5916e308448a85f90fca23e431c864890cf11146598745077a30f2423cc21122a15cc31746cb8d76034c61089150bf20e3c365881110ce2324221839d120a243c3248c69062a1bc44458cfb108d243e61089150c6e1764487862f0b3213a45ff85570a1633ce3ae8770990b31a437a8c818d5a30c2433c6cb102222dc63d8c21122a17e43f288f90c72320432447e5810202143f28bec8d9722dc35d838f0d96232443385f5190e3212365c38f01a60e7448286cb108d30f62ce8c3c8d97167403f80830326089c36591dd0eba0a9c2e48510987b01fc0418c3c988317dc3c446bb916e1aec4648d09190211dc63d8c21122a17e40428cf3116e1aec4648c7b08ee34246408c21122a17e403f83f51881342645b86bb1192336c4084c4198821922679cd8b0c91336e2fa8c21122a01fc04188670f120ef4113818919b624142b9862f0bb6147a66dc08300fe17d43c483bd187933162b98c7290cf308448a859d0b362414487857309de18bc8e6851f0c2e0e3c0c488e310ce47244238737197f0a3437082a29903020403f8c8118d1321e39a87a28fcb308448a87e5190e1d0a63dc081010a32fc5f68c7a997f) (ReplayFast.packedGroup 6 0x12fc1f7518b8c0219428c4c3ed0b21461e241846b11d945de95d83e0a2db10d4245516386f60f826b3c13b1acd0fbe05283eea2c3006400680e0a2bb0294030863922831354395512d8f22444690982a2a213064457151079b7236b66d6812f1bcd44160c9859d0a25440e42e8492a1f3096c1268e670b6e392287bc6db26211cf6275873c833b06342cd819c812716740494373862e0a1c1b950ef8c2e0b7c31850eb882610aa609c28d18253e662298f98a0cf419c0e890b4a14307140e38e52a00b3e141514fa980ca40923e6c7cd08de121445647cd8f9a11ac3ea485da1ce40147d4885d1f76019487081cf0396457c7e8c5bb22253ea6802885d21423eec03180651f52073c0e58fd10b763ed2850c85d08a640147dd806500ce435c0e781cb22b616ec8864fbb80ce018c0308e8d1bc6114c740485da00a3eec87590ef10ba0294030816382c6382a42ec06105be217485083611c1543be8028fbb21d643bc16f885d035e21fc47050efa1de029403181631f2943be80280a502c61f54085905ca1d7018c032806121c238d47d4810b0fa93eee03090e71cc64014873806300ce44ec8998fbb078e114c45650e7814a135a802c0a509ae401286ec06321b601846ff50db9e2a041c7c650cd8032003407350b78c7247d2802d0b70c5a424c80250b7a126410a857c0611c15428603180611bc60abc7375093814a057a842d08521ca435c29390e6a10b42148ad852922b94216295852f22c141ce30b8630a0d3232432a505b91921942825c351207f1c243dd4e57838a395a81bd1dd0ea140ce2958dbaa05b0e742465027839a384a811cdfb1bfb07346fe501b839e075c80d500580ca01848138e0b039e417a801c31306dd40067a98dbd039e3cca7ffcf0126211f8e3f187cd07521f527fec06500c238a485981d120c53fee0e581c720ed3fe603380651fe713b42a84ff1838e421a7f7c1cb21ed3fb6006801b033d1cf6307873d24193fa6209920d09b63f9639c874c9fbf036c48a467b8c8a19ea7edc01303753f5e2c6858f0a953f2e2f385eb030d3f2610682071f870a5c7d5c31506153e460a780fe9f13005400e8023005245c42244f7fa06e072c8144f7d84a202bc955474b830206ea2d5c3e30b561d2c3944f7b8936046a07cc13b017203e27bcc38d0bd93d1600980e08efb094c0d8427b80be14bc042858102da09ec0f786c70efa16aa13dc27b1ef216aa788c3a3009e148277ac7890eda160a76dc76d0e893aee3b286d698430c4c6104eb79d6e3ae606b80df13193ade4a080d914e93a1e31d83130c9135fe2e482a699470e44285c4e90a1530b62e185c51e8930260a58d288d9713bc5fd86cb0b2124261f6840291eb13bc0fb859291b7131c24f48bf8b3a063c13c822890fb0c841a9486b811a022c616485fa25a399c1e19136904317dc788480d9c5242fc1e190c0901742b4861858121951f760d790c88b9b3af401a432781a60a9a0cec78323ba0a8a01ac035033a225c2f888570ff63dec4358f7e864b17c42418c3a833b00d43fd88570f8a003c0108865064a18c42b8888d0ae6221c0ce818f035e418a192c0a30c2a1fdc0f184d110fa223426588930b66168c8a041e3811a022c19340358b9a0a54192803503c63bcc481881d011a003c04580210fba246c5fd8595121a16e442981a10232064c75d47dd903a166c0f38ef31206046460447bd8c2213ac8c541e3864a00d42e687c511aa2074046808b03c62fec3de891a83c722ec46a881d0046003c010890d074a06741c881e28f7b17d414a84d3865235fa264c21b1db5078e0c790848127063c2894035806a024c3e281e31de613220f1c03501261f140f184c98142022446d84d3117d078e3e28820806b023404484c3006a12fc25b403581261f140f188db10ca0234044808b006a126c05080891de9078e46d880b011602240f381191fdd078626388da822f185431840938142217c26985cd0f8a3bb40118089235a057c47a87dd01de3df409f808d010e01f40458119022e20343de84c91f123adc7c88f8f03c2078c048809306f649923eec4c50fb923d60448ffb11ea04643ee48f581de3eea45fc1191ff521960518863804206ea42fc7c51de620863fb8631097e02340438023001e15cc1d284028fef028404680890bba135c25d45cd8fee3a1c2e688631de6216c2fa87a30e6a217c48a80df1041216669584dc8f83321c48a45cd8232125c3fb8e8701420224269885f261213143a38ca30f4510a62e6873508550c963e085f108520c94743885b0f423bcc8f5886302324c2442f432588521f042f887c51dda0c942ce87550f2221648b9846d117d216677687c50f8210a42f883250b3a1d543c8863d0dee0a54779832905ee04648b9846d11b50c9e2ed8596864b181c2f8808d010e01f4045808910b21e8c3aa87530f224644311846d064a23ac5fd88de864b0a540f38d7f1fde3eac76d90ef064e0c940488d67080e137a42cc08d010e022c2cd885917f6233c260839d080521660508089118a3bcc47a84d50232131c7fd44298f8217c43e2808d011611e421488590c0e188c3c8878f0eaa45e42cd859d1212165443285a10ca5216623c85f11d0e1d543c88c9c8feb16b42de442988f21fd439a8429010e007c007885901be03a421685c30c463a946c1879090b3)) (q (ReplayFast.packedGroup 6 0x256324835d234100fe11a8061034e397c202808502e206a472d803f06ee3d3c0318dd9016a01947148c0500ee015c04780950806191c87c85bb07de39246f880af02764caa0d4c17100c2018c0d38dd9016a01947148c0500ee08d41ff8daf006e0fc41fe8e5f080a0dec04a868b013a06a472c813b1be22384324409580fe01940308e29014e015c00d92950cee19646b683e302d238f42bb8e15040e083c1158095015e39220d4c1a700c205c40328e2900c63764602823507e237fc05a809d01e6396422984591cc2398c42e9197091610743b988e1216d069e11a80670792069c05681a923720ffc77441a9834e02c40568235078616ec87a83ff1dc1069e11a83c300ce01940d3827f2371069e0d385bb1fda3ff20d3c2350792069c1f89138834f08d41e4817100ca43240e590ff038e423c0318fbd016a00c4042840506f6069c345809d223e41140528c46834f018c7de80652192029c02b86591ada06a40d390f1252608ac0a08289208a0d8c88f433382861164079427fa17e16ec0e590f4846b424c11a817100ce40f4726903104fe019c66080610e1a100461b427f80ce3b1c0318f8f016a019481080d32322029c0528019234604941758f052092050412c82af013a1a440e3839520220ccc1a78289041e08ac13f902a9e0b0064052812505d6029c033835f1ac640ac9a5827f80ca019c810816d04a602b413f92f69c9b08d40338065039640821f7c3ef0c9138ee2458d7c9b97071c83d4dbd838a393a6b6c08302da1962470c0a500320bfc09247cda39a154e2f3844a84f70e746db424d8b72153a11ac06700c2424c702417180ce01842a987cd02e235b411a8dbd00ce01940318061135a09347168ddd1cf6116429581cd1c9a16e42a788e0849b26b40308019001a0f040708dc8846b35b40b8855300ce0194031806100ae01dc6028e5d1c52376472d840b1e9e050c22c83770b6a16ec87c885f1c9214bc1da8717049a36bc20083f50c92397c7bb827b046a38f2126c07f049a02bc3444dbda2c2370a46bc24d1b791b3626180a500c6018400e80190c721b348d5922308b21e0446b4dbd84a638ea6b6c06700ca35b48a78dbd079e35b403391611e623db26e2c21b012936f66b6817100ce45847b34db789da47326b6c3c9078605c43e68d6d135a424c8284d6da12640ea40cc4590fa920566dd852f1b9505c63e68019001a206403086bf1e823dd41c7855300c605c422c8db507922054782417180c21afc2a98f411eea0e3c0b883c9102a35b261bc0a707ce30dc1444d6d82e2102c03280631e7e3c141f883ff02863dbc759837b1b6e35b479d4db7815a02140328f3f014e015c00d870f25524a5433b92ab07c61e2c1298577041e081c7a3417180c2102c052806500c6015c00c8db51b7605c41f883ff028637146d3837b1b7a372429587a50e1e4a541f084970936049c6db4dbd80c201946dd80570b6a16ec6e58dbd1ada4aa47be4f418f9a3d4c8498f40a2a31b841545149a29239741e69122a2930f1c1df8e5a9e9b181431147cd9e9a45243e683c722a245840e58f50a2a301948b08f3c9e9b019c0328f4d229f458479c4f4da292019c8a791611e99453e0e587cca297188490a82a48f9b45843e64e75878a0f2c73a47cd80c21f346e3514980ce01848b091491b86371c1e285bb1b9145268b0914907920f1c2dd8f72a293019c7b483d10b763db2885d10b22920f448a5510b879a0f3c8ab510387860f241e3914ea1cf16740c982a91f0a144a866c1df22dd1ebe3d792609f533a0c1df8e7a9eef003492d4f75803a00342fe85fb07491a3e34786d89eab01ec3884f53888243327a7ce650782396a7a5c5c505493d0e3c892131f013d060338f189e773cec7bb417180fe02146d383f91b8905be0b8816f0cb5395e22987d48aa701842a9885d237e45842498dc680031c4c95491b3255600040794d3b8dba19940ed491389d2166428646fb89da147a360ce571c6d154e88186fb0aae34ec1e38ef91a760f1c1e186fb0aa62174032801b1e96244c7a08f4f1e86146c3604f4f8b6a45427a5c065003615b43608f439e86071c0e885bb21713d0e83581cb0b7641fa7a0c3c70a5e424c7d44d3b90ba461c37d806700ca43542dd81cb22151bee2a980671a763d041e883cf0df6424c82a46fb90ba019c37d9093209d3d0642e918700ce217424991569a7721741e183c9078e34ec249914e9a770f1c42e85530df60f24873915e8aa734ec2a983c921ce3dd279dc5b903963d4a79bd2130551154e69d806700ca3ce40e78f6c8a9f154c2ed854e9a7734ec03280671e723cc62dd81cb1e9934ee8ae83c31a76205277cd1cf0c4934ee00e800d0bfa17ec1d28c5c902b16ec2da8065102a3cdc0e58f4a902b16ec1f883ff07fa19247a788151e86029418b816103963c4a40ac0a500ca018c02b80191e663be479d8e9f016234ec202802f102a083c18b80bd024a058409d8fd4902b01947a08f3b014e006c10285951e62084c2c088149e9f02940328315062605847878f439e86072c7aa4f439e86072c7a74f438a5e096c20680a700360dec2d585770b02081c0e58f42a37f21748c351b9a3720f3c1e19134a373448c1e4912a9ffb3fec7fe4fed8a363fb28d1cfdd025e3b1a8cec5cb0b8a11728c8c06700c63e3c0838f1887df) (q (ReplayFast.packedGroup 6 0x317462a8375022a18e40b88f4f0eea230c3228185041a029c01580cd232a0b74171848b119a3cc44bd8991131a264c4c485990c0a0c92461c1df1062318c31c8649235a083c8ca88c3106931262fb8b4b169e424c57b483194ea29e45318a7b0be61ef62cc848311c108b602b8c6318ba0fc462a83f5022a12fc1f4863903be20c42e785db0c920c5c11682310eea14843de848d189217d423b846316fa2e048498b0698d711dc2318b3a8f7b17d43de88e70916238481a9025039a3e423dec5f50c2e18543de8c5f09c623843a786ef1efd317e23b846314c91ef67bd87bc9063318c62e8c55011a358c1ba863918be17ec324831704621dd429085230bd213b42b982dd232a0b8c473848b106231ac06f8f5c98d73fe44a24c5f98c6317462a808d1ac60dd4258863902e21dd47a78c6b11ce32b43228185041a029c01580cd05ba0b8c62f4cad8c7219242458cca98d7077c0468c5d1e9e3d6c3ba85f518c60dd408a8c6b0c920614116820d04d616f42ab8f9111c131ae7ad85f50bae0b7465e8cb918d632b447082af1f22140c51c4f4f8bf219240c28f4f045a08342b890dd84d616f20b8c28702e1436e271906790ce04c2626c0df18993d3e0c2820d09fe029c2f680cd0055318e0be82670419317e06f8f149893037c78e48359846312402d883482e30c5c0b84c5d8026004410680a90249316618f84cb228d315606080e891cf11dc23c84631705234623b846312f92336782899308da2622461c5f701ae314c75b909312bd20c623d8f3088370c7420d4775828e05820b8c24702ee067a02bc3f5097e18e40ef808d041e0c5409183070c92419c2fd85f90bde0f6c00680e907e21dd4466817100ce019403080571062037c41acc6318b2317462a8c5f17d2051401d8259081602b405e483181be308a3bac831107e3d3c7ad884b106a13a42c484cb075a1dd20b8c8d1118605c430085991875233646688e701be132c63146f38de6162a849c59918e1419e0fa8121015540c62d19158a057291453c8a77146618242d18329259a313e62786529ac709a46b1815120430064055501b94ea29e47fec5f31f8b16647e24ff98aae15cc171919509163cc44a38943126a24cc2d18f629fdb10b47f0c5cb05493f162748cfe99c717d406f8ce29f233df43008f7b1efa187c3c886ef1f22166468b8a4a9f23345c5274f7f9efe1664525916f14713dfe527916f14793df6549859915313dee52f8a418b32296a517c7930c491ef62fa8a5f1482295c52e8a2f052a104c3de4f5b88f211ec4a34f4f907e166442545ab881216aa6e2d01b1efd1f762b087dc954317a45504039807237126a9d103221504fe09f8f7a994716646514909897e2422695c2631abd32a62098f5a894f105c25347a984aa1ea23d3c2570f4d1e9602f87a4993f17c48bf417f82fe3d3a64dc1531a55323e2cc8d529917031c7c84beb8642480a3c5c15917d51c36056878a876f020431b8639010a327c8de8c9b0106323c9908c8b076e32a42f085d91ef904ae31c863b0256009c31b9235249e054402146cd814a0184033870d0c721b348a048bd8a7622f21b4c15306d123de13388f69f5b0dfc2254fa38b8e12927cbc4b50bd646da7c7c0810106319a7c5c26b01553df629785550d75089e0c982269eef1e4c3104f7582ea06ea7b7c55d031e16745ff4f6d84c207027b3c75b0d713d4e0128011033d2a861858311062a2a827a7c2b9037d3d1e0ba81be9e8317a42a84f3b8bd60b623bec16d0ef936366c68fe09e63436c7304f05a1b637fa774c61909da152a763ca6901be2dca45bc0df116d395e20e84b49c9b054c0754e3d8bda0e0c6e5c4f90055311e3008c469b5f0d341a58313236d2a6e0be8a9a9adb419c0e58dca9a5712bc26a4cc189f60fac2c848c783fa08fa45ec5db0ba617842f381810fc709840de47df809a496a11ad1b502b905c623c846d117900fe01f823500c6018484981710786373a0b8d09300c6018401f82351b9e0f24031909302e23e5c2dd8fed1f1607447c3417180c601947d18fc50b76072c7d6403f82e200fc08387e2813b1304225403f8fbe027401f823509260184316909319820f0470147e3813a08d43f184928fbf027401f89ad0fbd211620a842a8fbf027401f823502e21f7c08388451a56124a422c01d001a0e944228ff90c561242422c06500c23304422852b212637ea422c8c701b62112695c85d08b20e7446e8569198301848498e0c8fbf08d43f187de90331cbc3a784e28fc7206442e47df813a1fb4248809d08c208d403380650faa0e743f1845908b61f7c2a785650b42311e30f878f22f2194261bc65122f6188a470cd2b09c5217e0cc85208cef17f42fc848a8cb30fcc32441a9897e049a04ec171013a041c11a8819035202740b8810707df21743f643638f3209fe3a984e2835308d404e83c7079218943cc87530352116427041a982e2027408387d4813b05c404e82350212395a0d3c7530e0d027603090931c1102562ee85eb05b900fe0b880d3007e424c86e403f834e06a401f86930e2e08d40308e5b06ee3d3c0318dd900ca38a405280670b6a217c206852f076a116426b8e62807f01840d3827f00ca38a40318dd902e202d404e8e59180a01dc05280951b5e00fc1f9864906ba058204ac401012909fe03081a71bfd) (ReplayFast.packedGroup 6 0x77c1ed87450aae15c45968b0b09d618242d19141212512c62c48c63237a077c1ed8ba3164a037c2588bcf262216fc36e85570eda153c8498bca89632c940ef83db0e8a15c45e5909319f61dc2253c03703be0f6c2c584b11632046463386f50e8e129a258c0370b16162463181df0b8212c2599c31f24c247a460f44b187b6037c5948415237a2cdc59784b10f2249842ab85590a9e2cca258c5f724261cbc3aa902b096117060ef83db0e8a105406f85c1165304645f691ef18cd17062e08b2e8e8b16242de825f236917062ab857116662c3c0c884e70722143c21787350ec1162e2c48c63237a077c5948ba7179a037c2c58bd50b7e155c2ac854f17a116fe988921524c1162e14782a50dae4b2460f831b063e0ca45b08ae5062e0a1c16f836c8b1309ac8da42f982e2015c01b82f8894b162c2df85c10b123b6c252458b8f4233fc8f58fa2806f17ec63191bd041e46d4054824904d2097c1359235249e009c00a838d06fe03a48ca8521046608c41f986490d661afc39592a70dd61adc96293610b4e00dc05e42f998c6077c1ed901b0bea46e47e28a4b150e04645f687450e921db437b909305f20bec9668a8f063617241458a390c32162c16e864f06ea039475b8f0aa373293c54591b902321d24357813101b225128dcca4f151604645f651b5841a00a492744a7894e2e7a665cccb0f6946861468bef1f0146468fd8652829f053c0638126a31b188c8c3c79124261cbc7f6517fa2d647b448a516f8db63e028aec7910c4145668a28bd4994b20c420a847919493dde7bb8770a29f15bc27690f8995711dc65588309b6f15bc6db5147990e10ba8a2d18d106145063b887310ed210bc21683bf0a6144e63168dfea21720c45c450f98c2a152a812c0df1ebd3e468ee82a898cb1b5c1514c5181de47c25ccc4c709962e62468c47b11a1313618d8faa97d311b42418b6e906b3cdc3c84831882a236a39ec3a920ad17be20a8bed23da10aa0b8c05702e240941f9924f06fe0e341158521003a02346488027002a03a41c58239062a18ec8de81df07b6301c32485bb0b7217bc2eb85cf232a152c7d58d8b06360d04604873d10623f1475b8c5117d207546324831989a3e4239ec2e30e7a43e20b8c057249e009c00a80e906fe0e3418a863b237a077c1ed820f060e049c0a78147204a08bc115852121ea20c42fb83f30b7616e432491950b9e152c6c581711069440e1ab818b0c4120c61bf83db0b761cf44188a78a1f32a5451e87dd153143d61f98c06a04b015c0fc83150c760fd41239025206b17ec32c502588be493a626cc4d0bd91cf66568fc5150e2a4c6bd8a7e88bf00540cf4239862a07d40468287249e0074013823907e618ec05591b50672175c7d54239860e049c0a3836e814f319c8fc8ae280af12fc02b84b5082217542ee85e7084a409422f84bf07d218e48da80a721ea17dc31c84bf18c60fa40ef83db0c9208c481a91ad0472155487c8fc50bee2c5c5d58b73099611ac39e50f99f8a2e6a87ac639097e46d40ef8b19173e2d3c878c31f183e1bdc6cec7bb2605029e0ef808d07b6291453c8a7114aa0c7c80d8f31014e05dc28f85570ada15cc5318a7714f6168c2388d9c91c70ea429846f38ae6147a22fc057204a12fc25a84250bce17742ea845f0de6238a849c4eb0b46162a39ec28f0e79412626584dc8de70fa404686f31e62029c0bb9034a0630c7c5984f7b8e7611722bcd1790cb61e8c2bc86508de718e425f91b518c60fa40ef83db235a08e42aa85f51f8a3dec8188b1d177e0c7c2d186f29ef72d5406f8c6b1ff1238e25f863903be0f6c3248317046240d42fa8fc51496296c53f84cb08c60c7c4714b0181be2452379cb1d177e307c27586f288bf015c81284bf096a3dec2f585e70bba175420884bf0c72192418b823118c6117c580903587e21482580c1df160240c623180df1ff3206448a40a7841a029c0154b0196420c7c818445f96022d647fc84630996037c305831b065210b455c872d05ba1ce4076845ea06317d45e08b2101be0a3c17a86f10dee4774398863d054e40ae284842e9ef717545278a83097e18e42318f7b236a297a7bdca8309960c7c4648f7aa04b12fc25a85d50c7232227fcc8b716b13e465a78bb5173e0d4c302846d18061c127a1cf4322e53dfe39b86e11f013dee9818a829e9f320c8b94f318742358e0cb852099971e4c9304cbd8b920a9265cd1dd054932b62f885f514f531760c482a898b31d543c8926098ab14ac6234831952229b44188565153120ae01f882a989311dc23c8b90919b11dc23c8b96918718048c24831952229b41c890508963037c154441b89962a0a116c0df019905c675b8fc518a503362188f010551015e1fa84b1022a12fc1f4863903be02341ed80571ac60fc411680cd0b9e176c8d68649062e08c43ba8521119a20c42fb8c49091605c4461861908363f145cd8c59162d106e58c8bad176a2ddc56985650835233630b8615091a40ac461c5f7189205c44618fc517562e6c58b8b7307520c7c82448c396322ddc5d88b9f063e0ea48a2417182e23f145cd846b16e505c65bb846b173d03366318c5d18aa358c1ba8639019a17ec3248185062e08c410687750a42148c13585e909da15cc2a082dd232a0b8c24588cd1e6225ec4c8898f20622622066cd6318c6)))) (q (q (ReplayFast.packedGroup 6 0x37c91e87c1051a272c5ac8ab99efe24524e5c5f50b3618f43d187890dc21cd43b682a7122a48fc0c491f116ad1f062fa8ab91562166c3e0472d8bea2db45a2859b08ee18f43d187890dc21cd43b6842d247e172c5b5924b054d15e606f801b097e17ec74389f313ea17d44f6923d0826182c265891513961cb439a828d0af1213e62f8a2f06aa037c00d84bf07b645bc92292790ae62b7423084770c5e177c30b884f158d2b7625f80df22de3f1c7fc923d15b949e64738fc71ff22f22922c0df248a49e423b846313f149e606f8ff9247a2742922ca0308ee3fe450c4fc78bea166c31e87a30d5e1cd409892450859317e00d84bf145e0d542fd8e870bea0f6c62f8a53136e297c530859b0f461e2439a876d247e29746db838f1f8d317e00d8a2f06aa49e462f928714da2514972806f01b21c1434b8112a50f17d4941c59b11c149e64e389b908ee48f44d9832111f226f291ec5730c2e4536246862e945f48b41aa801b145e453491e927189da15b4924c3f1239945362cd9278945f18744dc847909161fe44de84cb07e213748aa914d0ea20f04517523d94da11e454a855f0f321d4c20d84dc9b4b17d46d2512d8326161e896917286ab006c1aa8587245a037c2fa84bf247a49c492b863b145649244f952718c762f6c9248b66a47b037c2fa8fed247a495e0c9859d22a148f606f819105521b7c39a8915142d3fb65128fdf831a4b94651cc3d055127c678d8fde8b0f006c1aa80df0bea0f6c2c38ca313e216643c1878923ba1cc43b6924301be464c7c08599139a48fc1c889d724ae10c24f8cca301be17d425f83db13e2166c3c1878923ba1cc43b68f8115da48fc7f68ae893e327548b789f09947328c2fa85990f06477406f923b83220aa28c9ca03072211dc2184ca381be17d425f8ca313e2166c7cbc78319ff47740c682a899470a5c1ed883f109f17d42cd863d0d5e1e0c8ee80df05520a942e48cff03be08541088c7f2326045418d83108d371cdc34d8112907f037c41f91dd0e620a942e5842d08ee27f241fc751142627f423290488a0f0aa415285cb0b8a10bc28386208b0f006c91683558bea0d544e28a910b3a1e0c3988a6d07224724541435587b649c41aa85870b3217d425f863b011a0f6c41f8fc51dea1e0c0ef85a10eba1cc491e8313180e3e5c4278a6f0242328c8ed923aa47b294c1c88fc7a392295a634c5f91d0d20fe2cc85f50f061e4c3ae9289146211e48b9458787b60d542fa84bf0c76023441f89c11472296c2cd860d06263a1c60385d50bae2a4c25a81210eaa1e248ed87b30eda3f1c2d0858718d2194a7e3c5f50b7a155c534847d1f8d0d5691e85f51f8a3bd49398354a4fb17ac18843558bea166431e87090f061d742d0835524fa15c4941527d8b3249fa1aad2770b4628ec535832107220d541088c8ea47b0d3c2fa89c114720c842cd923ca4e312fc1ed9271250e16642fa8fc50f06077c3ae8c2124fa15a452952898aca328a943c5f50c76270452d859b0626301c5498601187612044a0527187b649c42cc85f51dea1e0c31e85a10eba1c2493e8557250716f413a8356a4ff17d4537847711c149f62fa91bf1946063c4dc527b8b4629ac2b48ca2a4e717d42cc9272a4f317d4939c47911c149c62fa89c124df166c934c63d24bf1c2497252598266084c1aa525788c221fa92ac19324a70a341514f7987163de28a8d1510c79492e0c491f093e318ec4f88a2724930c4c60352458822045425a524383260aa242fc029002a217a91fc4eb0b46160a91ec64d14b548de2ea8648997f32fc31e523186260a5c19a830a90bf0e341bf885ea45b11e4913c0df231947968f28b9ea437166431e518d985a463290ac5a314b945be190916ea40b1abc3848315061e0c2408a831b02660d540478275048547e62d18ef49fdb21fc2308feca3e70e3427f51f189da15b428f51ef884a048c25a51ed83222ffa7c8c1911f2147a60478246a3cf3f8421751e588e22dda87cc57121f147862fb8c3a990f321c21851d7899621628e9ca931ffa2a6200dc3f3003530ce0938c32a38b16643aa51c3822a128a7d8ca7314ea29545198a7b14f2131c2cc8321256930362d08ef4806f0a5c1a083088037006c18a8037181a05447d84c0d862a3034184401b862a00dc00d8fb1a36e30362eb8c888037006c0938027249d0fee18a863b050e08fc12183fb181a493c2eb8027061e197e1848151024d006e25f801b0bf6322200dc037062a197c1fa800d00363ec28dfc4e90b3246e68d8850ca25b0a34896465f806e0c5404684bf1f2e0484648865e9deb13a42cc8ef498f331e47c751b59ffa21028a0c4c107e2111420f841d249d40ae26085fd191318ec6444fad811a00ac0708faca037120c24389809f47132c5db4f4f802a0dfc76d4c038c02300a785c317180d3b6e2258cfb818203825e8c5f10be62a4a5d3c3630c452cb631c8b29898217f46444b1786423d3a3a2c11918cd069e0d383568b83034c152458b851a0a9a00ec01d249d16262368b9a8963118c5e142f985d233820b8c60d0642194a02bc027002a039a01bc05702e200dc17c44a7a3f2307a01bc5f703be0f6c01b84a71f8a12c42c48b170232319c37a87471975162601b84a707b6077c2fb8fc509620f6c0ef85f71f8a037c594841507b616246528b308b13) (q (ReplayFast.packedGroup 6 0x272c5c2916b16f932e60698f808267006c09984bd073a107422580d3088a118425a811521b530368f087830b8a32e2517c4ed0ada47323dec7f90a9d04ce00d87bd083a12f425a8a2f0266335c25e841d096a04542cc85f70f461ab46064cd780361ef420e84bd096a28bc0998a270b3617dc20e84bd096a04543d186ad0262034c2238bc308c2475a099c11507b6271c5498f7d17a21e0c3d191d30eba1ab4098813301a60854225838f191d28be3de801b19ae3ec42f8841d097a12d408a8fed01a6111c2308a2e9fdb1e8c35681309f6316642cd89fd1eef120c5d3c601174d335e3de87c1003617c43d186ad083a12f425a8115181b04c40698add088d2cb614b833f06110e36230838c8f7b2cb400d438d81a6325a1aac4bd083a08e6029804f0895006e1aa8fed003503a626387430f6a32ec90b811519ad006e074823914f20d545d68c0d003628340c9859d0bee493c1c5838d094a1ef2606c0e904722eb400d8a79176a28345bac59d22b11ef665f8ad284730d5400d928b047218ec60687bd003608e40748355237a493c014838b071a12945ba85710c2a43e42a885b103752dd62fb83db16ea49142cd87a10eca48fc8f28b4c981b0c4c87a47bd81d208e41aa8a750be646f41ed924f071a1ef460690f88f7b03a453a8a770be60f6c8fc45898b4648fc9238d60894b17e431d82970c2e17b211cc3551f621624074835507b61ef42fb823917522ebc2cc91c284730d5411c801d011a12949278029004e48441f98f770bae3a1a908c31301520cdc1358127061928262ef8550894b0d5411c831301d200748de808d07b60fcc9278e8700520e342eb85cf1eee0cdc184830b03be2a6c08a8555141248442cd84a49eef0c4c055820706720c221fdc59b0ea908e611c83fa8f7b03a46568a7b14ea1ef45314a0994123ddc505521197463ddc5d2517fa42218822c4c3550b123ec62fd83f3249e322442f4f778c0216642ac8f77247d16260748fb106aa16242cc85f707b645fc5d491c38f461d1c8b58ba0a3270a5c1884c138642304a8bfc59922b318042fb87830f26159c310514588da2e722c4c0e91f622ebc2c4859b003628222c4c6010b1247827d8c3551fda03a41aa8a73098e29ec3008cad07b629d42cc921d1f8a3ec43d1831b03be0a5c3a391c30621442e2ce87549fdb006c9454f29a362142a655c0db085932963ae8704979b014c1d24a1d8b461824328473181b64632074c35500364a2c00d873106aa03a42fa83db1956037c50e9287179a32942ce81930f061e848ee91eb054e0a344188ae4994b0f6c7f64bcd979a0f6c8bf8bc0943b32ac06f83db0bea28746528a2b0b3a456250eca1d17b503a639883db06aa006c2fa8cab01be493c0148027002a0dfc0d080e9197a45142ce81930f423ca48f583912215451606f8fed943e45fc50b4cbd9fda2d9a652c5f524ae329450f4cab8bea0f6c5458a91138a10542ce87a123d64c9424f4a1d994a2f32398c01b06aa4a2c93d801b24e60d5406f85f507b632f42cc8ef50f0616842d191dd0e62490c8de83db2326493c1c690f913fe32ac50e4cbd8bea46f41ed9145249e0e34944859b0f061e848ee8765247e4a342d08cbd0b054a3687c8bcb19562e32944ca1b22fe284a8a2c5f5144e2f3c2cd9144a4f748b4939c35524e6006c93d527f8b9e174c2a5527b8bea46f41ed928d0f061e843ae91eb25164a2477a85a1249e0e3493d90f924fd49ce939928e9867049c619528f8bea0d541ed801b251a1e848f5928b25132a1c20a9289093d4a363e0928b90be493a944c4cd14fd30ce619830c9e373c6c2185287852e308419a861705be2a6c16a5279899619427e3c6ff0f1d2ec62328a02900b0a34308865a8f8316642cd89c08e5b123443f43cb89d6168c471435586aa12fc1e585fb1d0e006c8f783db17621cb452a8b4f13d617dc2cd87890eda48fc5a683f11b6d1cb63e088050e5a1184271925f0ead201604683e90ae6201466181890e5a1184271874f24260aa406b89248f831cb423089bb14f2166c1ed83f109c636dc3a787c114ed2ec625f83cb0bf63a1c1aa801b1f8e2d445a789eb17622ce27e3c35500363f1c2fb9279250e49bc5da5287803649e4300928316ee120c31187990ea613742658b9ea507166c2fb92689987148c28f83a11985483e18d920ea4f3283c4fb86010906188c3cc875309ba132c5024fc786aa006c4dd8a7914f6298c5d8c59b1397180419243cb86aa12fc00d83db139617e47438bb114aa2d3c5a589eb0bee16740c98789237e1d7c6478b39079623825d8cfc70bee4794230887f16ea28345d68bb1249316743c4875f1edd2dd62fb92450b361e243af876d247e2eac0c991bf191e0f2c5ba5245941247e450551e58bee47945068bad0b3a49a28f2c5f7250628242cc88e09f8f26ec53c8a750b3617cc77a85a314ee2fa643f8add88c223824e5c01b06aa272c56e8be923ca2ed25f4c5f715ba3f1c2cd87890ebe2fa45d78193237e323c1e58b789f8f283c62fc46d14092b7656e8c5f175a2ed42ce8a2e98bf2b742fb928295bb28245068a0f0b3228be30091e0939726ec53a8a7b195a1674470884f88da29c23e0c76f247d1cb62b9862f0bb649222bcc75320910d5625f83550bf63a1c5178c5f01be213c1ed85790e5a12fc2fd8e8707b6) (ReplayFast.packedGroup 6 0x4d4614d802aa69f09bc0de517d8c0245f29a6c4d7269702a42d94c378c0230da87ed0c71cc6072c87e534996060ca455d5347a18a422c0e38e60a42b485452f5341966e168c59a533f83a2071471453379cca43fe87f81cb21914cd62618ccaa51b17dc6384ffb863e4dea56ad28d15a911a693984689f7f3fec7df51c9863e0bd27fdc1071cd9234646891c89c9342cc7fd8e48a6670144073533195ee0ca4557532f86420c7c55553299626133458a46e78dce1ed2993c0c3018a17b2992c29b05a94a2694490b3039e3922253cae3063e129a991cefb24c147ee8fd8170a64306bc8e5525785d2495a944c1cd03ae38a2665cccb231530be19b8c2e98d731ac5a38b3908e625ba234c46916a149ce9448467251212044b84bb1a4e611ec5d8446996b611a44bc4c5f98be11f423389f89763261c232899c941f283c5d88a18a63f2cec55680ef12d90d560c98354a63718245e35089a0e242442c090888b0713a42c153159c2a418c0e59076a62718642a6435186420d42987c2e10c614ad695a87a0a5c740fc3294d458c16133420b8d450ca122fe7b792e3117d372e275858489ef13dc6e55005872e112a647c5cb094114462ce851098074c0c60187b48ebb401464745118be6064c3c1875d23ba0aa415180d30b921444225530d80de3852985c46d090e2652983c59d0b3228aa982c4c713494c062ce859914194bfe30a85710c614bf6780842e97df2fbc15352fb8c16105c2668d450ca94be62378cc6a5e3170c2504fb3820e3eca288c38f0a2107b626381eca5df2fac8fdd1fb24a54bb626384cb1329470e26391c2a5cf13a42c24ec383223b0a971c6d10ec53b0e9298f851d854b868028ec29d931e242748ec8a5bf30f415252db85524b5e9098694a5ab06bc2994f799ef2493a969c6970e094b4604f8666a37f17cc8df52cb8092039a963c26f0e954b168e68053033147268e48b6f08de25ea8bed17d0c454aee0658100a5731c0c972516b871a45aa95ad1eb0941472623584851311334623b8cd123914ac62468634a3ab105c26291d4a55b0aec1844811a36e204418552a58c122dfa4f8c0db13e14a8e0ba8550a5431d5494fc7b30ca14a7613781baa5330a348f9473189021cc2947d1cf0c4531ee2fd84ed18f53a2620a8e88a51b11dc564528b84f20d427adcf5b14de11dc53d4f5b9eb6213a944c48316714a1e14f8308a4f7239c8fc9273932611bc5d05259a35a153a92bc0ff05a5491e241846b150935e66bc9308a48b491449c846f14c94916242846b12793dee7bd8750a487132c2638a7ca47f0c2c186808b053d4846044808b061947e6243846d090625f214fc29d053e00aa8fbc4f3030d47ce2fb91f6a3cb493c20151e184be081a8e9c4c5198f331c8b54fe19fc212822e0c4110b9617028e1c4cb16a5461614582a2a097177421a862e9ff3412c3294fc5831a0a8a7d6d1ad0aa117062e0844a9f4706349294f918eaa3d3e38183569db7118c7fc4cbd8c7600ac14e8e3c9057035c154438d8e761d0a1aad261230a1e442e49110803b1184224401b906a1892006c01b003a20ac00d84bd083a12d408a800d0bfa0d54644838d138a2a442ce85f30f461ab409880d3192e11848eb8a82871b20ac00d84bd083a12d400683551af612f420e84b50bfa322408a838d197a167476d80d7125d3b6e0988f910d5132f665e80d713510e362fb87a30d5a04c41c685f70f461ab4098885901ae132c4cd48dd8bee1abc31e482b803616262499140801b006c006801c8267131c7d1401d803a13049278029004e00541c58fac801b006c25e8133083a12d47a7812123de17f431d808d1af61924644830306aa16242cc859b11ba20ac30a85ed0ff213e46bf802b073e0032415c9fd070a288c50984cb0752059482b45898036107425e84b50bfa04cc31d8649060604848f7808d1f8a162430a87f91afe00341cf882b1c7916261f8801b026610746bd8fc5097a12d41aa83db1db61114009846123e612942c490f58be623822c4ca5b0b120c8451c400d9db600340554fc58bee006c20e84bd096a17f4099863b0c920c0c090808d07b61e243b68fc50ae218542f687f909ca160c2d0854f1a7e16f27e2c01b0bfa04cc25e85f70f121db43aa874f083a12d41aa8c891af643d41f883db0bee3bd47e2841d0c7a1abc3c4876d0eaa1d3c3818115097a111423084db247e132c3278a1524b22d5a87ac3db07e2111423084db247e132c5df50db86424c0a7f6c0d722dd237642e84cb11b935fe2b885b10a9e2b7613085bc86ab12f420e8573073a148c1aa8eda939747746bf4133803613042fe8c8913962b7409989c70b362a341ed928b17a21e848f5916b15093d2e30c84f90bd92b7600d81331fda3d2c2fb85990f061d7456e838f0322323a56ec4c115ba11127f6c01b205617dc4e5813307b64a2c5e78a270b361e848f5916b178516262c48a8e9f6301bc08949cb803640ac4e54f7da36e0c2c13482069397006c4e5813325161f042f887a30ea6450423084e2981b17c46064d7b8bfa13047434c3b8be230ea637c5f118dd272e00d89cb026616642608f4b07e235ea7a5c41f249d35ee2f8878323ba1114225846101a63d2c8f049cb8266006c2fe84c11912272a66bc5e90611272e1ed928b1396166c50d8d7b1425272e2f887a30e8e))) (q (ReplayFast.packedGroup 6 0xbeaa04c4f50b254f560c893229d17130474552d58c224b52255d0af1eda16f21c5c38b0956493a9abc2d505b205549ab80fe9c9b1dcc72684b2858f0b1c0dd50bb89820e74222466b8652181c2b090810cd6498276fc1531dbd42060d793d48d8342043608e22a10342ec0e581c7210142ee83681d12175068e320823f03450d56300859d06a9501e20e90fea80b17f431c84bd0c91462e263918aa807181426291d0a803191c12149e393c606444da53ff80a211128f1d0eb0826478a17ac329052a0bd29b7c4f526dd4ff606080c5096919c62d686709f17022c7c54affa22e14ac85e4ab795fe0ca455b53fb84d60832978c4c722f247ac9788650a2a71304226503fa07e21f286fc5f50ea9434e8a990d30a4e437a8a9c52b0a52454a728ce5110f14fe68d6801523293f8e0978fe2a7ef06340c78a92a7eb4fd451c818d13a94fd60c8818f1365201e419880703262312431c86301554fce0e081bd058606029f8ce23078e427a079c0b901e54fbe99380e0a7db125c09353eb82561aca9f0c02f00e14f7614a82f6a7b3054c09253d182ae4b627cac05300560e6c7ca42cd859a0b041b853cf899624f29e1c4ed0ade147a0bec17d04ce06ea9b9c1c101524b628b0c687020143fe1f68772a15f09bc0e04fbb81a616fa7cac053034103f607e92529e0706dc0cc4c0388da300a764c6030b46194234dc69b08613a2e31b8c068f6f13d42a647ab867a0dc2176c76b0f6d05ce17681730f564bda72bc31726e531562f98ec89823119c9e18c9c80d301a494490fe91db14bc294913490bb051c04480aa8fdb0dec202805f010a04ec344932b016e4acc1f0811925ed1f561bd85270b551c560c081be88eb10141bd83ae86bb0d74324445782861c521f7c4ef0b2509669ee870282df12f472b40f19e022452030c46f08e900fe01f8061014b1874249406389ea31d2030d16100c2029426b80f111da057c03190af1e3e041c7ca40f1a79e2172033c60b1d164c0a030c7ed27a2217201fd161014a135c033806500c600fc2f8860107de32743c7917900c2132c9818fbb22aa43847e68f0327c2096422b8c55016a050408380f102de3042030c3ef22c2029403180610faa057c9c243efa7b200fe9f5803f099611bc1f753eba2c2029426b803f00ce018c265885d1f763f3478181070fd94fa68ef8130a7cf40fc9b853e58b26077c6334475a39e11d29f1c3db0b214f86032806321c20abc7e653df8926111a9eec6ef27ad2c0631187910e5e2c029edc119261122b606f8f80807f00fc45653d988da121c3ea4fc1851a3f029ebc28f05ed3f062438fc0a7ab0a5415853d38b4230da62ac52f18a94f3e01f93cea7a3132c3ea53cf899622b2476c4cb11d94f36147865aa79738a42978e5ca793243c29a53c78b321d6c3b78bff25ce06240ef823ea78b0a1c2de53c38f221cbc8754c6d862a31b22a9c5530a414f0663a81fd19ad15262a4934e8b0716642c152e78b324b9a285c5990a15231e18a88c6807302bc01c47e5897a1f925e8c5f717a14a4e02d92928003016c0004d678102359a9dfc04524113d3e10e8d831e9d442e2f9910a990f17d464353bd81be4c4290cd2192777477c9884c83990618829dcc28f1f83035c7e052dfa5be4dc27dccf5d1cc2041c7dc53b7898e480a9dac59311ee15529d9c087011a100a9b4c089011a12e273ccd531cf24da474753b1857e17b29d7c28f063e1b6a9d6c5dd0bbe03429d5c4f1073647329d4c31f14852d065a085a316854e76300931a8a8f151c2f650a7863e25227dfc6190aa12b567df8ad4a12b42549ce90a6a43f1074210921ea74f13cc0ca851ea74b318c2a685ad0b6208329d1c245048e148414184f309de08328c8c245048e0a0c106481182962042638c1e718e13aee18f919115c50b1616285ec8b0b079c9ac8ebb0b09494637592510d6d4e861cd841f08954dee1ce8a2ea6df16b42c945c58b8a1952874c1df26f541d6044808b236d41c618f936e899343a4264907086ff02341bf4edf82b20c2a769ced30422086c76f4ed39da6084c83a539f863e0bda9cec64f2145068e375804303461b4a9cdc0a305114e6626b84b6a72f097c1328592a72b13bc8f885ad1aba164a9a8c4ef26a13b968798ee50436420a9a8c51f26a24e4e02991cc8feb15b43fa539184f207729c7c0a905114946928827704261b62962c5e902f24b128c1c1e723054e369c292eca717054490f4777804a1dda1bfc37f00554d6e23c935aa70b4e1478e5389816a03ca9c3c287048d4e167c99383820e38229a9c26904191a3e9a989c6834718dc0d1868ea70316040f751aba356010a105c2d904160b529bfc4c709962ef27dfc4831f7d1b6e36d82a2a6fb398487d81cb21894dee2d08592995b17dc656531b8c164c6a9bcc26d03794dde13885b2a6eb02a426b5371863e0d4a9b7d28b187a2b8a9b6c4ef19be165c0bb8204a6d73a3488981cb21c14da61e08e7ea6cf446c89d864f227d3efe55e847915913d967df8f64a6cb17747d653498c324cfc2f6532fa65e4d229b1c31f15394d862658b22a6bb00c403853158b0216aa986c18d261939267249314a6b7120c5825359831a2b8a9abc2d926ab032c2f6535394a2079c54c42058b2e16bc102535189de165c996851ea67f0a649a84bb198be2ec2724d33f1c91) (q (ReplayFast.packedGroup 6 0xd6c8db81990bd2147a048c1032472022c044855701221734186830f06be1a142ef8631122d02460029239285e028c07e81c3012216cc3428e7c8387155c98740fd810e022c437891705c6214c30881af03860a34186831506360914158818901f9093690992528387028c05083430042070c43788a9112e245c18e8afe820748e408141eba3463c620b1c08701160932081c1eb02060014a1780a30142022c0448557069636bc9bb86850bbe39f448b81630c620d846fe41eb8206028c0108557037607a605180a1011602240d08dae82070014a17808d010e022c0448557069248e425d886f123622a439381031dda225c346831d1be638fc6d88e6b1c96376c0f481e703d602bc3f64103a85e028c22d81028e4f0014a17891b115221bc051808b004202242ab891703861c9c3d2889706220c3442985e9103a147c2cd8189197d1e96346831d0a5638aa393cc0f0a562fe225dc005285e028c2ab84bb0b6616f2342c0a3000a50bc2d9802103861a14a1c44bb814612ea346c08b011239047348df48d0b14ac0b144bb89da18542a8845b9eea1bea1a4c0870116391401a83170485093618a82428343177c7a041038a9e022c044831115422822002d2390206001405180a10aae06841268917111a43bc1a488a7063e028c0078021037a067c71581c91c2d09360d08103000a3a042ab852b0aba028c0508021121a221c8778349114a0c7c0de8e2a8343040c0028e810146003c045802101120a5c18781a1049a14ac2ae880f1d9606f4707424d801e00840458089052e0c3c0d08c210146241c4248813032606f414490271c1d040e0028e810142007c007802102c614ac43487e7020a067c08180ef039237420b1c0a30042070c050808b011238946f581630b6607842f48daf1c56510418882f110e60c8442b4163814600840e1808d1c62022c0b18e390a4e165448841038a562392048c5db0bbe028c01081c30142022c0448daf062202440f0810310d90786046808b0b2d040e48888930a560ca471540919dda028c01081c3011615dc2d980910206058c2958869065222320b1ce250b0238e2081ce3f0b0239ca048c0a30042070c0468e6b1bbe38c486982af10d1001605180a10116022400280910bbe18646d74091820650f4048800506363a0405180a1001e022c01080890aae058c2f484f51b5e07848778631033e0d24a1d830f0512093422c88eb11be22842f982c78b321932126ce211c6a071472a41e191e2114c22d845920d1058e00280a30042155c2a882c70aae1544002943b0c62040ca1e8903098e398a081c0050636023404485571de645dc25d85dd0bce17ac2a8943b0c6223c446a88b710a5024605084d70122028400f80fe81231494740808d010e008c00780891b9a36a46f18ddf0936102c1bd83e10e4a4aa41da83b1025e113c1e08db51bc2377422083a4800b3a0402f808d010e01f404580891c2220a47768e6f22ee1a140818dcd1b5237546f18ddf0936102c1bd83e104aa0bc43948727016e1b149428689027e024400287a88207155c4148eed1cde040c050944102c5040e292808d0046003c0458089081611640818df71c860bc412a824d076a0ddc73b83a51de60782126c089011a37dc0458e43010e36cc38792b3196638743cf868c8207149404380890f4a1c3c9368103049a36ac17880b9027d040e3d287132366116404580891bda02e407c83290205093629287a52552102c0a0805f00fa022412a8de9255602bc6f78865049939be292808d011239ac6f991771bb637a473751778142135a6f4c37b080a126c8bb87a49053022404591930aae43bca1f8829110e15a443b4829801e00840cf808b01120c7c4528829032237a2a1fc0a102ba3802708d43f0112022c8c98897121a003c0108e1110a550fea1f82e3288339142e6543f90a62434007808b00420224a1f9193112e38460cf81911c2e37a66f482f11c2150fe486800f004221bca1b88a91c8a225c0cf83290322385aa1bc3211cb1391604580891c890c360458089062a0c32722c3130619040e04580891bda375472287a5020604fa740d4371d0150f605084d89cd30bc4734543b814602840458089057636baa1bc0a10aae50dc877815d1c0950de0518021037638bc00794369d03028426b8e81099623c2a1cce850a5238baa1bc1c9033e386a73ed42f011639040468e7d1d0a160448d914f122134ee69d82a6906b159c0c8883524c10a860148027054150d624987e48aa713041ce85529d8716647615433804e108c9ecc77327b212caa18c315045e098c8db8151015550be045808d17f5358e1d18d62a85b13cc0ca8cfca5c70c7c149d2e326e1035614980d5054922f66c588bd0b25096618f825926e150ae2fe94299266253e06f894ea84f44442e4850ea84b12bc8cb40f5816a03d266ec5bb19b9508e2fc85fd24f550860c88bae9b27181c6c99252982b014c60a83a4a83f1724151541183fa30825d0c5fd28222e8424080d714e15076521811914cd506e0a093889dc7139c7714ba18bf22e82a0ac00d09653ca62cc8f2897432a142fc85fd282a2e82507c5f90bfa3d6c2fd8a0f032612c62588bae989331245b954198bf617f43405417928e064c4d5541581b62672a09c5b10b7950462fe940f927a037c4c4540d8c320b72a05c28f03ce) (ReplayFast.packedGroup 6 0x1edc34287c901a231dc055815105ae35340dd942b055e340a3e4c5f9050e0ba465a8149050e0572342c685050e17e417487b7020e31dc8d48cb48f6f17e41748c568f4b1e945d0468580220a1c34247a58bf217f43d2846308da29ea3d2c5fb0bf217f4231846d28411e8e0a880d08d7b1af4294852b1b091af668c85271a151a168ca872685f317e40ea82f8805b1e8c01686851aee35bc1e492e918151a1601692290bf217f424586bd0d091e362fd86450bfa091433d8bcc8d7b17e42fe927b1afa0f2460b4685983a36041e38d98805b4ba43d1802d25ba302a016c02d07a20a1c35e402da5d21e8c2e9864505060a1c1078d77183a1b04a0c86850b7201641f88013001e00b40298c451b46363c2c8878d048a02b4204820d027202f41a0825d1ad11e8e2fc828705d21e8c1e78d588f470a1c97487278bf20ba460246c18bf20b8c6ac467b8052005433d46bd8bf217f417484951aa91a369748c1c8d0b0134a0c43af8b5a1eda000cd1f0002001c1d7467d8cfa423c86481c71cc919f633e81cf0392385233ed06303aa38a2331c30f02a20c22325d289266d1736853894a8b3f37148118e0c8afb4b140cd4507a5d203f222dc45b200e073c6fc445b83aa07246fd436189aa058c055430d861a18bc22d848c83a70d9c62d4105a00204146e481cb1e7d041608281cd1b7503f636081d301fa0d8436081d301fa384a26cc32126c5116e26b84d102a6501a0e9c6c103a607540e48e2686c30734707435f882e11721a1d3970b5e16f2186c5dd09a2135c0a990fe85b7182c95241a7834e13720f1d04b0919039e06f91f2800b039c0f180050c3a021c00f800f01121f0c070848704320b6c42181e909290b6e2b380048433363478e40e7800a039c10c81e90fc215943e7421981ae0014007801f01c2078c16d883d010e0c346068e9b04320d0c2cf867d0e1a46546dc4343801e00842808505033e3c32186c0d70686001216dd1f90009039e007801f01ce0d7c0f187d3000a17c4045883d061a0d8416d855909b24dbc22d857d0eaa1e8c8f987830f221cd4147828d23ba141c43c885b05520d6c40344d98fce1204465436183c6003c00f80e70fa63c74002861d091d0d7e1af800503c6003c00f80e7285e1f4c2f8836108b7233c24087ea86c30c3441e942f014616042be8f230f064774154818923e216ca1afc00503c61f4ca17835f231a233a1afc00f003e039c3e98343861a20f42be8c0c861b023404380890c963c2216dc7e1090223120f4c4c1073a4eca0f1c0a102bd070e81f8bea82c702840468089273104160e781d71e65001601191ad000901f6189907480d317cc77a402f8bbe17a42a54017851e4b7a002c0050142021c00f800f011600840348163002e073c017807d1f4a09140cf815d01c204140e187d31e1d070e0e780170c2e155c0b1802f00fa3e94050815d001e007c07080210116021c122819f020a32341a18ff306c2022477981eb02320f244594105814600842ab81c3037901f600b816301460a240ea81d700b20234043807d001e022c01080890332041483b907d1fce41ec767906f037a0b0415d840506f60f2405685251f3641e41d8813b04aa198a017c1d503ae005c30b81630146003c04580210112155c318802f03c60a240cc81051fce41bc15d82f120f1078e0eb80a1010e007c007808901c205740f182371e263b140978fd883c702840ae800f003e03840ea8087011202e675f8fd3025e3c32017c1d503ae028400f800f005e0d6c41287c901c2057406b8f13046e3c32017c1d503ae0164051808d010e01f4007808b004202241448199020a3f9c83d8ecf20de41f40de82c1057610141bd80ad005e21ac7cd919320f2224c09d80b90ff609540f29264802f005c0b182e0820b028c0078021051207a200bc0170142028c431808d003e02242ab81170c62078c3fb810509b216cc0e790c71f42430c7f590c12196149c6f441638aae43bc2e680170142028c2ab90ef10c6003c0458021011239146d785df0c620d7c0b181e9833203f60e781d703aa4182034c00503aa075c0e780a3001e022c010808908b6225c16d806923260d6c144819920c20aec83b4069800a073c0ea845b112e0b6c05180a1002e155c43182e300d20a2407e81e906190b6e429808924623914437831b051a183416d445b800a07540eb845a8977105c250445b88b622a41ab870324262b8c429445b88b6246c77384bb0b363af440e44bb88b6246c75e91831039116e045942f121a15749b789168693220c0f388fe86870a5c83a40918a563a12002c0050122028400f800f0aae0d24877923902ba03841a188490fce035c6dc4343801e007c0708021014606f41a14361911a158c43b435b8116022414b830e8693001448b856311750d0e04380891b5a40cc0f54235825e3b02081c6bd15c5001600280910aae13b47df81030aae070e2dc8ee8820748e430c85fb0142021c00f808b0aae28bc8f881891de250040b18ebd048619040e1863119420ae411a8c7b2096040a0e1c89710a64ebc45441038fa636e2048c0050aae040c04892390146028400b81c306860c3443181e88687070c9cd80211c8a2f840f441c38b9a028c05080170686218c7f9861510de0b8ca1b88a88123040c00285570122028c007808b0042022414494410b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10141bd81d703a23acc3db8e9d1d4a3ad46ba92331eea0b0415c82c304a2149429d8ea71d2e17b40a092ab25520ec41e383c31d5e3aa4316916c81f3019400180ab0046001475985430ccd032e7518807000a4ba46d38003039e07ca064c181037902ce6b58eaa80031034128806d01663a84041806b1d5e0f1c9198f471d4e0b0474b8d4b08a6050400040b39b1601ae3e48e9e80b70e1433383890b21006627785208013306475580091d32006420584051d62326c756401980323ac48cd8e9a8033006474f805b04da151202dcea718323aac059806b1d2e032422b86930e2e4a5c00c8e9f0286116402d825b01964b3c3fb8828819701b475182610a89032600c8e9f0556009441281ba803303247518c191d56006475a852f0a8a3064755806b1d2e02cc12f82631d423a9c157825708ad006606480191d45032600880c88013032c0048eb50033006400f800304b9032e751854500da002475a813d1d3e01ac74b813b18323aac059800304e209ac7538ea1055e0bc406585490236102c24b83b8801304f474f806b1d2e151407c8ea300da04fc0048da7055e055475340f98a8a3064755813d1d3e01ac74b813b0166000c12f82631d423a9c0b682f1055e03e43d38eb10d6249b41ef811a80133064755840d00d63a5c09d825b0102016c3448717262e493409e8e9f0a5e02cc94981b1001205a41d88e9d00de1e9209ec02504ca04f403687e31d4504f613286a3004a151c133826d1d423a9c09e85488a8f09942a346a398323aac00c801f0006103475a826f01550996012826504da1f4c0dd42659d4e0994759853f1d6a006400f8003103a02aa2a4c06b1d2e020409d825b00b64c5c1ca8be5069e059474d43b989aa3ac2132c06b183204542ab826504de1512132d3ad005e152c2f380d082ab098c0aa42578d6a1df20f9cd3f1d3d04f615581be81971a8c1ca86c502da0abc3d4827917c901ae2a2806b1d6a09bc74f801104ca3a8c064c1cb0fc101ae2a280cb0192309461185491d46098474f806b25d2369c0e78eb304ae14e4755406b83e615142a48ea304c23a7c02e80c71d32098c753825f1d420bc40648311027a020412d87fb26560ee4755852f25d2369c035896683e7031c74c85450a923a8c1318ea704be3a8417882611d3e05b409e825b0166009c959926d03e6046c2bb8581092e493c75645498f923a7c75282c10a9104fe0e2878c827b15140638e990032007c09e8e9b1d4e4ba4695826d1b4e04fc75147fb881a102440747e7841a3eac103454980064b622a3c0250379151600c801f000602aa213c5450a8d0ece7d58a9b0621096e001801f0492408207cc25b08b214bc07c42c58536032c162425d84ca02aa12bc3a70b4216ec2a7400784ae4e02001c003000d05560e58ea2827f072c74f400380063a7c09f8eb3039620f209fc003039e3a7a07bc185041901b60588007a5d2369a001c0031d2e02a40038da7232a004c3f381ba800f000c74b80a910ae3ad475287fb05823dd2001c0a9000e0aac9748da70006215c0378eb51d361fec0a3814d02ea35d46908eb10a921494755845708b2102c34987170765001e05481bb002605d48ca8da710ae1fec75a40038152369c09f8eb3000635d44214003827e3acc29f8eb500063a5c0aa815710923a9a001c13f1d6614fc75a85431d5610346d380070006218c7584007827e3acc05481bb02ea3a7475280070ae20b8a003cda71d4a0744751836b1d35000e75584591d6a149409c82ab01ee1a4c38b885b076a01b400180072526097412b84271d4d04fe6d3813901523094611886303aa075c7588e9d1d4a3a8c7ba8d7505820aec15c82ab05863a5c7538e9b028e35c474c8d2104562f8c9b78ea10d160bc4936813f02363ab424b8f7890c7053474d47fb9d3a07540e887fa90af215c74d485b88b20eca42bc14b1d4e0534424c64f1d61210e74e81d1107b16ec751482980063a841da85251b151f868ca8da6884f1f8475042cb80ca0b2c2f68383019645c421347fb8ff63a8a412c26f1d6a2076054864f09ae3ac207cc1b10d6a03e2409c0c926a9203e75683851d55201e2dd8eb28ff716dc75947f78106095495547ed813e46b23f5c38319b51f9e1608ea48fc305f43e9c2bb1d491f260e281cb0f4a3a723dbc5b51d651e9694d8da68f1b4a6c74e4727a51630f47e246c1a0622da235ec6bd156a0ca457e46bd86420c7c5524685956e0c8418f8aa68cf741046ff810b1f1919e6085810d1ded198e18a866287570eac06b80d913750eae49280df123900b6974802d050e1c9a016c5f9050e0ba401642f98b7634ba016c2f9005a1a142fe828725961edc3d286771aa90be62fc85fd050e0ba417c80e50f6d0be661a812f196a1dd4649422f815a19e2016c2f90b7616e42e985cf005a14942a586430bf646b43fc8029002a067c67483ab045e100a1d5ccf90c8a091466c825707ea33b41bc9314805b16ec01685b90bf617e414183ab1b0e06f467a8cf90052199c67585270f910eae17c85bb005a16e414182870f1a2f7c115867b0cce1af46bb86c11b4634546978d8105560ddc20687a70a5e0eaa35ec5fb0bf21af43e4cb950ace2e323c6ccf5039e335217cc5bb050e0ffc3c6822b05f233d2342c6850bfa0392342c019003e00942e785d70bf21754141828705d2) (ReplayFast.packedGroup 6 0x183400e85a11506221c26588c924f115361ba82dc825b22945488079153229b454184cb090600742d0856b188d01e62b990ee803b00742ab88a5152215cc54c8a6d0906106c77c401d914a2a44467854d152a1824425884d278a16f487782851532158447280790eee23ac8e6812d0bce32643518c6f009e007453c48eb914a2a441c7839d14da29e46688a8280f3229454885fb00f2148c914867d07fa0f9a472c1bd1b0e13cc28f454d945e47c42b684ed0c32014c9e292f30a99233e4528a91119e28bc8f8856d11bf16f467b88d5a5ba153a467ca3d114a2a4454a81af119e2a642b985bd095629b42b190c906d640a2467ca3d0c1a15843358621149e1e643a988bb114a2a442fd8e8709b6131c46a48a5914a22ee4438a82914b229454c8a830996233c4e2910b199d229654188a5152a17cc265885909ba29b42ce8751138a1cec45d920c914b17cc2b88a830996229442c859d1389235625f8a8a9177104c45d48a5914a43bc3068a3c919f1804452855723a1019e07780669197473c7a648bb94f2105c3be8a8a91670a1c99e9386914f18548a78ff30df609bc7ba488788de2512030ca8309a225142378061153217e445984bf1d0e293c26e874d0ea645e4453930321de221a459c94508de22cc53c84bd1176297c2fc8c89138a231613c81a69177297c52793e71039019e194829500cd22ce4a288a981b23b6a453c5570c721d843cc87b90c4a2a642fc85730ae22a4454a8f6f138a12fc7858c89103922969e285a120b5225e24391cf1939224e7b78ca525c922360db81868b9317241584887865228f2441c119256921e62f88c5890ef139c96a40798c7618e40958079149e0464545486d83164dc2096c9c50b3a2a445178a6d0c3a17ec425884d0a464734962922b0eee179c2f085db277e04b4027809d14f211f4333848b1cf1097618b825c8863037c218480381be04c23ffc4bf07d20e6420147fd8b3216744f946b589d6168c29945ff848e090418a93fa8873130422242b586ce0592150c4410fc1043e150809e817f26e405f89cd051a034c3fe8801021e1b7436b86650ed61b8c21c85570ae615c44fe89ff0322139c0d786111a76076496a8535056a0ac412780b1081a050499086608873043c36b86e3137202fc4e6828d124610e4317887f0bfe27fc4fc81af01de0ad221cc0bf139a118449189b913f2095e07786b4821f26e405f8cb9139902fe4dc80d3021e155c05f89e905be10e42b9857113fa27fc0c88bff0ec61b843fd89dd052e0cd412b92308ff70a3c1534439821e02fc4f482df241626e42b989fd0322166450080e51af610fc22089f909961fec268908c817f03944dc8923017e034c00b89dd094a10ec20e843913f227ec0f692f907b64904201410f817e185c4dc862f01ca43bc4f480d3086e129400b89dc817f139430b89b901a6200c3ff810f10fe18bc90585570ae627a44fe81910a760aa41c786dd0dbe484c3af876b0ea6244c50084fb09fa21b405f802b009224248d389fa90db1c0c4ff85e909ca0d4c18d82dd034a1824299864f09bd043e087862d10da27f4291844101c921b64dc85e701a6064415486dd0ebe21b44ff855d1226280418690a919a6131c4fd486d81a626e415491dd10da13d450088738b321e0a087c9b9124611842f485e10bce185c2fc8631111615c44fe886f01da064406982a90dbe19a4087486f85ae0b6413680c890db17dc4dc486b8be2255a432c1910f11218e14a878490af118c47c47898bee1e2431e875f0dc2215a42dc59d03261d6c9098857a83e1432424c11b0bce43fa421cefb193920f63dd86549053168c6e5482588da3d3240eca8314be293c407c31f2605201e1d884ff23b23d123fdc41d07da393422547f78a7e42ba3f1d21708131ecc17bc6ef0e82323c17b406b881201aa3f0c05100ae0e923e9c08f042613223e4c0250052330c1d247b780a20b423d4c7a901b2037c4a147a9931e035c53b47a78ae613bc28f91cd00a64cb23d2c4071a6d1e36104937706111df618b94048d6b035c08792d71f011ac67fd8ab087f3165c1fc82448a77064429d82a88d4711e4637468983fa0c5412245cd83220a3c96045ab8982301a2a4c59918a9151e54389bf1ede2a22031c5ad00c515162d780aa8a870e7c04e453b9f0a143a22bc0d723e50ee654d940c8763009c00a80e08713036406b8a7286ef11e48a242d5898a4be2161c4cb17710abe7dc82af1dfa04346ec42af821604246df42678bba17ac16b4265a69e164a131c5f718e10976143836c84b73a34748864f1cd9095e2ba81f38c2e322c16b4065828e057a001c065000506d614785990326502c0f38227025e0a9a0d8c5a107dd05a61bd85aa82ab46bc7d1413f83ce0bd209ec1fd0b2d046e1f6859681f317a42ed82d4819709c46af40b38182049a036c5cd06420ca44ad406b86f234ca004d27b1eb9000e0ba87ea8003032c03580cb25d2369c00081d71d65000605992e91b4e000c07c826f1d6a032c0e88e9d1d4a26b4000400381f209bc75a82671d42020c1368ea70492032c0da80091d5a0fc475483770005002675a8ea101060dec001c525081a01b49748da700b2002400181d11d3a342475483c307624aa407f92ab02823a5a07cc065019601b49748da700b2000c6128c2325023ab404280f91d56)) (q (ReplayFast.packedGroup 6 0x1e6c3778e450e124f7408c937116792ade55b8e4b1c7d2a4654e8aad22ca2a42159d27b056539f62b3818a856739f430384d9193a1e3c3718e81052a0acc58b931e9d032c5c57a4e7d953a2a445564e778bc6339a4fdc329193a1e443778a67108644b460f81891cd627ea739c9e914cd39be4f48a649cd7077c33f4e419586390454e48f1898e23c2734cc03160d391619491792592480c2618e4527b93956263921c9c97070c55b84c31c8b04540b74e4382fa1ef2720c9e9146138fe08c8b8489b3136455684d906522bd271ec3170b5538d614b815702a60ecc16e4e31852e0c5468a8fab280a362c715c14f05b9389e26288588a9f1fb42a74e1d883a12f428848cb88da232a709c3190c9138462b08b8c9bfb16645cb4df78926410212bc46f04ad1d963ac876525cd37d60688543005537ce1958fbc9bdf37e480a810b1f0d37b60c6818f14d137ae2368b7e9bd318144354d0b9f0a325201fc03f1a150d8601f83609a1300fc6844cf9807e33e245dc03f1175334601f8cd08f9300fc3e444f7807e13da2a2c03f0a891fae01f87ea819700fc0654de3807e50c26efc03f2691326601f8c989bbb00fc7ca4dd9807e3e2a6eac03f250d217601f885c86ff00fc1bf4c2f807e30ba6e6c03f267d0a7e01f829e9b9700fc91f4cbd807e32f2661c03f1985371601f8e3c981300fc6044c29807e30a2694c03f1a51324601f8c908d3b00fc34e4dc1807e476a055c03f015500ae01f802a9b6b00fc8b84db3807e45d26d8c76725a933b62ce8cec9b5f037c06c8938919713144654dad822a33ba676c19319d9319606b90f6900b0644273828d100a31926d5d1091f0a3dba6d4c4f52769368e2fd8da90bba368a6d4c03f21fe048466983ed097e0d842a28da784021652183c03f21fe334c1f683070d3a165266bc1fd19ae04f26d1c03f285e13bc8fa8d0f02360e8410183011a11343625e8d0c87cb00fc1f24d9f81b204c265fc4bf1d0d32ce65f8cb28363077c0d84d9188da2c1a6c7c397087136360db93129027204c07f4d85a2624314297913e9aeb428c74681c721c135c626184dc9a3712f468d4d699f663d426afc1c71f3d116e22d90171c1a071c8144d5981de3e4a4f8c28d13e1355623688ca988f0a34623409b89ce14ea038c09b00e1352e6a590869a9b18543194d4b8a5e42426a4d1890bce334a69fc1d11c6534ee10191b69a6f107444745e58bca2f642b48b948bcb158c2ae8b90805f17a42ef85e50bd61544963802e8f9b0e7426087cc9237246c15285cb228d34ce2d091fa99e713cc0ba851e8b0733cc2c14d318bfa49ec6cc4d2b898e2f3a108c2111da1348637d83a494db10c406f8a6c9a33046497d4d15862a0c22685d1710895114622984512219342631c85ed19f31094211802a99ef34d4999852084a7012c0cf41ef82da094c0f741fb89fa07ec2c94ced8bee037c8a84c9589ce064464a4ce78bfa2fda66dc313061133668b9917b02e13356006834899a34cfc9d84cbfa3f211bc4c34cb583fa0fba659d1f9133a12145c14bdba60e289c2cd8bda994f06443058eba992b15742874c93a176179c67e4c8f8b422802646c609098e195263bcf010fb131c62f98f2898b3054c91a4ab7863a480455b4c5781ae4c4496b8c55890a3ec2623c607229508be11781dc987b15842b58a6a986b3f8c7664c278c0615843104c25863e062a611d08b21f607148624c1981ae2572607c4eb25a91f8e26387e28bff0ffc2ff45c58e921d1c37b87b90b8930366e0810b1dfd062e1a9818b24c1302e0de8d8b04c20902602c01f01c12ffe0ef94089507046406f8a828fc704643f1489784ce09b444b498b945a037c54f468180a6146c34043898712262c06f893e97f32fe453cca7912692fe606b80d914892fae09886a90d4a47748f58fe097c73ffc3ec48dd91ba200a5efcbdf01b2035c53d4bdf9326037c4a34ba181ae005a57ec31f0b8b17149cf4ab7863a4f7255ac19116952516147819112892a661208d8b01f902f630492e2815f02bc05e4a95969a168c5a74a9190da3272545c8c917d52a0e9dd880294f3037c06b895e94db3c041534a5f822a339a527c5e90bbe17942f58185274928f620b84cd08b9282619493028d6b182435a457988ca15e2500c60b24f127ce1f4943293d3159c9ea41a38c76068a488c5e7122127162029162909b174c426498f8c6e3c2a4abc4c12009252e93592508d9b02b49f0467f850e19fa1a4c4bd192909de31b814b0c7209c461385b50d9a032c0028d910112329c8cb8d9f093618ec9318d490c82021c7c5824304ee0d2469844298bea10a24a2c59925c1246e2fa91ae9223108c9b242278b3a089a486c1092705241e18b938692070a647a548ff86fa0e1c22548f189962dea475c19b033e05dca0048cf8be217dc54648bb809e482209dc0e101ca01443f240f3827603ca452c4af249d225e2ee8f3a909b176c2f485e125a1207613681c08837121c77c401d8836007454c88971289018699e8246803b0184548801d109a2a0a00ec01d02ca25142b9862f150629b4246806f073a4eac2918db70cce4a6c54a83a91c09018600e8165150617cc00e88bb0bf2132c26e806110b21d3482e859d22f2271440e8c89110f1304246484d803a297c30b8a3d1097132c0e1412d8c22420200ec12d147a) (q (ReplayFast.packedGroup 6 0x2aa46fc00d096d00be2eb802e846b3c3c11a8fd48587131c16147c98f9227542cc89d88f93166c2ce8aea87734a8c6d941a9835230f42b581a90f920ee43038fc08f3b037c78d4467831a27e21dcc0750ac22b120d4c1a90aae09ec03a81a90ad60ee4233861d1966181c61d86230f1e45e43ce89dd167d1e762cc85050b0e00721dcc61d05662b0c56385990772130c2638cd515810bee08c82fa855f0abc64b44678ad601d430e82b31af606a21a8c55704f50a16679819883530d4403a91f1031206a4142856b16722af45318a6d051a1e74609428586a2155c0d491f1031228bc03a828508fa119c46f9273157e34cc532479d839a1b5c37191ca850b06a41a891f1031228bc1c780750ad6180464e82850f22172c90982a314a62c5c51841a986a247c40c480750be215ac3ce81a916ee27dc4c58a6d957a494c531498b8b3646ba3cec351145e155c18b8287278a16c41ff824301c615920d4c35123e228bc0298557035211e42ab835123e248ac5178053033205d492c85a10ad606241c780751316161c6088a6484c7166c13141a98bf63a1c1898777265a4b143ce8cdb067206a24c5c5f113162aa4536801c9317321c2cd898a990f33644e4498b9316321c66cc9b314db0a3c5364c8783ce36942e38c7c9317262c64343519ce601d4300855719b2159c2b58b7d1586355459f86230f361c241a84d558aae4f142d08cb899b301d42b3856b158627f45348ded0b0d0d4666c85a11d3a0d42661c39d0a4532c61cc91cc9757362c5d543a389da3fcc1be8fac87370e6c1d14c4b873a473261bc0a918952eae0de8261047d2b761ac8648874713b41d18e9e85b303ec16c45ffa74e148c63985fe84cb362c132484f837a4d3c56e4285996210aa0dbc5e9175501d68fc80a5036e187414282e90aae01d41658d54908f4a6c91485228f9315842b58982850b155c03a80a5059647e41428c8b198603943e483ff234a08623e4c2cb23f2148c8e684f30f9206648d28e568f9303946458011009603fc0a4821885970e7442390ba850b06dc8fc80a500ea17ec00285570596330c072884f07320e849148dcd0e460a143e482dd0bba15943bb932d18421c8c1f883fd27b219241f384d106ce4e349b547c999e64d3c9e28198850b17ec00285570a3e1f242f385db05ba4fcc9a782850b79213e29191cd0bd2176c279884f05b90b2e52780050aae36341cc83a11b9a0b2c2ed851f033233cc61b82d29b1b148c8e692c50bb60b2a6aac0e51eba15843d44cc3800a30de19d8d549797148c1cc8cc297574b1428f4a4f86e600142ab88b3a78a032c12e42cb85b20b2c16b484fa69e361c2de42cb99e64de20dbc61d00ea213c51791f100a613b430c85fb000a155c1ce8399091649ec7d68dcd036e4a6c684872309a231ec16581651d364172427ca2f23e2014c27686190aae0e741cc848b24f63eb40db929b0e4606642b2c31707fa3c1a03ac07504b50ee62f891fc875f15845e5433d977e24545d542cd84ce032212dc5670ad6384203ac07501ca3a046bd807501ca186474088b3067a01d4166819b257a155c1d7861d092647e48a082af09a23a149e9825a859b0cf418b8ce7076246aa157c41d097a393203ace810c3a01d4739849525d20ee40cd88b301520cf4157829724620c4c76f885d06de16e412d42af9d0222cc1dc80751ce632743c8921325d2187424a82af029a055c9c285651c964c445718eb703260eaa157ce8111660cf41dc819b00ea39cc30e849525d21c8c2ab825b0b4216e461b8e85109e0b3425f8149028e0abc25a8367246d0b361b78647270a322c16689110969213e265884e916700142ab8dc1282602aa1dcc0751ce63a040028557050e4f1418b85a10b6216b48be80ab0636395c0a38ea524620ee21d7d36f0b5a0ebc9e288f68773175c14c8a4f04a501d630e8075030f124c8a940759d02187400285571af613041cf839707e20ffc6e68671030e066c03a8db527bd01d627c8074830f0c5c459414f852e0cd49188c21029e0ee203ac1b71b1a01d40c34ea59cae3a940af8149036e5032752c287278a094c72b85b100ca1f9a751cf5512953a8673e802a9d3f17f46da8dde9d3b09d42de4e9b9ed64e3274cc33f068202aa74bc4d702a612e2740c61d05d2124c8fc8e809d0b15ac4784253847e094c1214e8182ca41023e0c7c10039096e12d81d5212939f69ff84469ce718742b585671891159649c8565128139a630084c7251d392e4ae856512c9213e4be8565132d12064278467090224f2720c159015538fe64582dc9b230c6c6014d55867a02aa65cc4cb08da30da5d3c4cb1aa92ade18a93c093bb436c5be48b785662e445648b110be6277445b840917161df47228a030b3a1e82204c329276e131c08c8408916f0acc5648b1114de0ca45bc88b717052a4620a92fd2621277615987e3968a2b245378fed130d0ace2f882b31c822a444ee84611b222adc3f1877d1c8a325c36b80d31f021e842ce89b88fc739cc19487e2956f0ca423087e3170a29a47228c970dae32e24fdc4c7051a181c2f893b71caa1ebc3d985052221277664e87910f1e1bbc4ee832927ba391408c89fb1c7d277664e87990ea61e44585910b13ba1df49178b08952349ec5d342b389b20acc5488e4b1cd2459c73e8ab69c97327474087910f1e) (ReplayFast.packedGroup 6 0x442c3c8447da3163e9446d430787da04f464385e7060d0f4e6178c6c874f18dc24084f50b5a4dbc338918902fa11f418b806319ce0fcc32483f50b9e241c2aa8189074e0f4c6c98ef487a7140415992610f2e1c7430e8a6d1eb63f3c1e98391148911f624084f50a0211f41aa85471af620d46c98fcf13c520d64f489c88a8f0d549308791242618745d88e4d185a273a23ec48109ea16b48c492610f221cbc88589b9136626fc23e8fcf137635ec4da44818a8e0c5c41a863719ce49843c892130902393477ac61d1dea2b547344ef5a45a2b32240c317106a18dc673828724c21e5c3b58a6d1dea12047344ef58a022a24273866b25aa29242d081fd03f6094a536ca6d1cd228da41ad0b70baa174c7e94547a4c21e442f9875524c21e44909859d0a8e393441a45478b3a49843cc87530f2e1dac4d989c30a8e139c96a8d7b0b4226ec23c8ef5245e26fa77acef5097e49843c886ef21fe3f4c08a85d3259a3a1c4da4fd3a312334c2d093349f9f49843c886ef1ec643a417a4547a4c21e44377875b0a8e364c4e1866b1369151e28089e30a020bd496681df022a046442481910a8d20d630089b3106a173406f89c91af6273a23ec39108f93f362d088769f8f1c249b84fc198da483c463450981be0aa428491e69e8b09d48bf4ee3937a3dbc5404ecd871e3b8a6d1d42f1b4522362738f4490ef157443b44fb873a3b3227cc4f9111908162fe820487d713ec1f54d8f883e363a6fac9571be93efe2fb91a084ff121413f4da38c6e368a402c5f7100934c62fc8d309f7b0eac2ce8eb69f730f0c6b94fb38b422ada7d8c5a10b8e4b526d4c7f91b513ea6044808d096d3e9e14b8e3f06153e962d093e29f3f35b46de8e1a911b0a644464f95a64a4d0c1694c2d81be30b48c3861e9f2749847e386b49f1b0f6c66f4e61a11639840e890fa87f30c540fe83f88d631ac426c83a90d0938ae7158faa9f17362c9564f879b163922422c5b507e2337a23ec47d10893e162ab8c7303513de623790489ee7155c7214f6ba32a19f27a6c5bd06860a2256fcb2308122b7a7a5c5b51aa53bf613c8a209b7b35b46de8e2e8ecb1d94489488f9efa3bf444746638cc6049a7a2c611035e15749e48f6e97f7077c1ed8bfa9e830a0c134840104853cfe0c78e8e9e77034c01f4db18aba13a49e38db09a1b1ec496c81491cad184e3098adf0c1e2bc2309c6110c262f1a01fcd0d007d3cce0df8d8719e53ca675a836e9e47155c37c81a89dcf07f47734f1b84ea47a278ccbc3122a2eba789c49524f64e12787d24123c93c2601183a527653c060f085e726d13bfe50e85a3278e1eca059cf7d1dfa02ca773d1b71dce02ca77ec0a9040e3b9a77dd37125c61c0c2d086ef219a0fba77bc4c30b42352277ac5e723113bb6184834b1dcf0c240a891b6870b2db41908af2840b1304689411f870a199c014820481a3047c0684ed188e644c2759cdff1d6640ea624c4e70a62243c286420589f60812358c6b106523fec57c44b19892120c2584a9fa6620c7c1908a9e9d670f0c81e4e8f8be646e2102c2050b2139e62658bc89ceb27cc25f816300550fae1f5859698df135c25a4c2b8b3631ba58bcf73162e3a3a05cc0b9220d1e8e2de827118561e8c0554d539cf2354c73a8eb29d9f3f340838f709d8b15a45134e438b5a19c4721936e9b5316b46d4423589e6148205cc0b9038e08d2459c8b306e53b069768ec49b0f05f43fb83ee8cdb19b46c3836c99673b046594ecd887207a46da4ecb9d6a0dc2762c4d122bd3b068fc8eb09d5713042014e3989a23b02085d0c502163e82716d1491d55149e71783bf1c5902460488e2f0a4e38e229ec7f90a7a337a760c8f122750f962c98595011a0f9269fcd3f2142387c0e5907e9a7f42e469f906a9ad33b040e58d689d833cf40838fa691673af445945298ff23d52048c52901213afe75f8e328aff15fc0e58ebfa1a20f0c86a4eb58152057a2c1c58312253ace6a98fa88773179c2ee83b89d631214235899c9d573aac8934eaf9fca4752756d137219614ac8a14eab9cc20f0c8984ea9823204a2753c6b903b93a9670691391c1132167e38620807f154c0f4839d09824e848f2804b007e50b492d44f7990a13dc6ef4e9f8c0618145ab4a0d81be283261dc793187510be2e3842e9d37154c1ce942d032e00fa742c4eb0b464b52740c399074200aa52fc4dd14be04c2708c6070c421e449098f8101a638446c942e7a3f20b9a739c1950a4139360c892529c970d5c06b82a903a2044a71ac553075538460c485529bef037c06b896e9bc716940df4cd7a4a6335c7c04dd587fe14826d9c61d1b4b124c6494d8d839643ca173c61d05ce35560b28df69a6706440c789b699b30f0c7324cd78312034c2a94cb1870e11124c5c01f131532461a08e348bcb17dc9e642b38c3a0aca12dc25b0bc928f63058a3c88db11b4a014c87862a335a4f9c4bf13e530f62788cb092af107c4ab41f385be07ca61dc5f30f0517362b385cc91cb021c6f148a78ade229a3e9c26111c9095613a87d282e709540b94489a4223752238c48908e130463fc804288e311c44b84b17820e3f3a441c417099a220a575c0d31a3529b623c8a3293ef2554190897493bb04844ec84b70bd63b7a4ecc12109712756648822b0cc5262e18a8027002237546e581f5023a)))) (q (q (ReplayFast.packedGroup 6 0x1ef44fc8315040a42dc5b78b7b11e24bbc06f8abf17d60a5c6d643d3863610a2114c5010bee04fc5bf88b103ca49244fc41e5862607f41438253053a0f4a09fc8ab027e2df40f285a10b5a2e045488b830c0206a41d38229193e18840c4831b0f221dbc97381df0cfe2cec18f8b07189f0a5c68a4a9190fe118409f8b7d03ca16b45c088d58b3243d2455c13f16fa27e42ce8a6511562afc4be80d7253122be03a8354915727e4532813f16fa22ac59d88af06aa2e0c461c57121dd22be2ab856721de2e0a455c9f914ca04fc5be87bd832609e44be854b81ae328c1ab413f8ada299409f861909da17ec458854b13f2147c9d391cd032e0e3c1d18c3d04f63f5c8138b6f1a122dec3de8b070c76377c99380cf1f860aec47884d120491ef654880db12f9152e09f820f1fcd0ee630c84ed187a09ec8e683a11f5a3c0c690413f957e07942d685b10ada28bc8f88189027e4e9c53281bb074618545c181a91b2504fe55f81e50c1a16b45c085a113f20ee4583813f0652313a1dcc1e50b5a2e044fc859b23e228bc029856d09da17ec458863b07320a7c8d683b90bda18546e88b8283cb0794338936f0ff2152c2b687bd1dd205f22a5c54b1cde07922a5c1e5083313d433887f921f108a65c084e90b320a120f2ca6503ca2df45c084e90b320644142822917050a160d488c2845307945328b7d170216642fb8be883cb079430c84ed145e15b496e854a83cb29940f28a2f0ada47c4029818904524f1414288d484532afc59d8e9d182507965be83a7170618542b8930f16fa0e9c5c18abf0c1a29940c88b810b3213a414685f7115e22ac9e289f924aa1b7436b875d077a4b2432d813f160e18ec1898e9d044608a40f2803b08322dec7a2c4bf180d39be5c18b7d0ace3ebc4fc860103f639bc2ba93c5167629944f48b07156e07f418a831b1e8a094a737cfaf13f2018c7378b069f5f159c1aa8a649f3717cc2fb8a689f333a1400e47e982321fa2619c31503fa30ca7b2d3a914a53a060cb81950055397e170861705d1073e72c90bd039e447a727c29f062115f618c857d0621034607d80d09abb35742de4e2f9c9e397c74181cd1c5d397e0eb81cb21b1393e8878e4f039e42d229fd29b24521482213c26f27e6109c29f82b9005d38162b88e429c07014c02691909be3397c731849b1be1367e5d18d9f133d375e5e981af15cd37460d488789aa7199c6a94dcf9c060f041e78e049b7b15b47214d6d88c6232626588c91401342e685910887d70c542778cb503fa3cc41f58489053e09c44da490d8bee454223ec93103ce25aa229c4f50b2608ac0cd40559d020152228c7910f1e1d048bc847c889f444c2288fb5089e3eba177c2ef121a35b40e28dbd08a6374a6b6ce1b08a63742486cd6d03a2072c7cc4679a70a19e46eb890d1b9d375e33c8db89abf428c88981c521c10bbe17784531f36357c6eb4e53a01a07547004e03a09e0f247014ddb8c760d1402183db0d421ac44444c0d9eca303408681091bb537960828de51ca604240868dd7039a374a729cd691c6607347294de5962e04240868de4a0c305f47b68240902320447d542ef9b7a41ea133c0ab05de052c133505b91fe199a6aaccb31aa94126a0b89309d5317747544807900e17b281fd0c10816431a819c075193d40c618d825c89f307e427c50299b164de4184405580aa1482813d3a70056065c5e54e7389e639ca6b1c5e71ac636d27c4c3b11f11408e31c84bf1e15408691791ff0fb1401e2359068a00b132c1e5500187da4d427ffc5a30b364a827f9c4bf07da4f627f3c619145e15b48f883a300a63c0a1e5c60b143a0bb41e54fe381ae419a7f0c4ef23113f664269199239932662638b8480ab015464c4fd787320e846e64fd589ae12ca79fc417231d36762ab825b0c324dbc79f86709a8b07f46369205063636722e2c31f098e239408c85c48e7f0a3c3058119082e35149ed85a10e861d2439f86f709ca4f927e9d1df026d3f3e06f8bb49f73037c5d94fa5a302487a3c1c59d0f053cfe3fc8fd69deb06448df4eed83220072169c191031e26fa166c6170bf20b341694ee7831e064448e48ff876223fa409c81323b203fa0f9c297066a07cc91849578762255a754c5e70bd64d5a214c29718d9104e209860f085139ae23b86090752132c8f14deb8ff24b742014da989964832643c3151dcd30ee08c8b1082a7334c8c4811b21fe054c6ec4aa9926a24f4441893e920b17cc4824783832617cc3c14a6d9b5219c2522c4831bd5287e7a98d3493f70c540fe83071865272e8df801c8f071e0c4e58e8e93cb3ee46be445f8052117a157c3ed055d278e2ce8f3e91cb046474446c5862e1f22344c31503fa231c34483eb010e025c14f88e5091107be36281ee9393054c26b49b583fa3bb21d3c2e70ace0e9a41ac1891cd51f2625f83ed216e17542e984b30ee646240a98544874f0e9c2cc88788a8f268c7bc8bba874f0e9c00e854724c21e449098e4d062e48b45698d7b0efa339c5548ea915c9173e172825c8a8f0e9c93087912426173c41a85010a8e120443c85990f821f2450f832913f5173e1d392610f22484c2e788359af620d461d9260906b14043e087c9115a4c022e7d2610f22484c3c785f30a8e1d5428087c10f9222b472293008a8f49843c885f3090247144f24481a4c2) (q (ReplayFast.packedGroup 6 0x2bc414a8bd904362e541c88575278a16843ae883525cd0bbe8ee8a970346393457842d397b22f742cc85f303462bc410d83290c1a1df472a8bd28437086c6bd8b3503462bc41778bd914522a5c2fb859d05a50bbe10d8d7b166a068c578839d05de343c2048bd285df0bbc047821b073a162475542ef952e068c57882b3135d0b4e20487a11c8a2f4a159c0d71fa63e0a138c0d7135d09be39a842e84372f1c0d18af1152e2ecc4f889ae83f3045474441e7922e1b120d1ca97172a068c59a81cd98ae26ba0d1c9af152e2f1c91881151fc63de20b6cb7101be299a094c2ef1a7d032e239920c816f004c5f34009892a002203dd0912202086c775406ba46204546108201052e01f4a088335062618dc035807b07b6163464d80cb1b822174090812900ea339c05b92610f221e4c35380e905a6367a05bc0e500ea066c80c80b71e4e3ef443c4129984208049188313066a01ec2c680cb052e01f46e0812119365044035819b03e618dc0198129016e4dfc855412999ca1962065c85d06dd02de327863719e2196203dc3131842080c14b867120520cd403d85db03f203e203dc591062630841009231066a21742dc836e80d75044277806b0b2216d49a8406b8c6e0c4c81a405d833600cc67a4047898e2faa019c02327ee06444e34023a7ee289a003c015004e008c014863b0c6e18e40199195008e01ec36a805d0252010c3888f55068a4d4c9c580850dd60d3c36c88d7034605b422f922b041e001c138869d0196310c39592912586101c3304007841e1b643bc85bd000e146c36386fd016e01aa094c6d50c8218e42f085d90c6e18ec00a802700520f6c8de837f11121bf41e083f50d3e16ec2da894b0ef21554350852f0d0a193c1b791970e5501ee31c8d2503761a84054826f0ef213541ee4047802a465403b82b30aae00548ca863b005214a436a804705e61612023c015232a00a415985570a521b5431c85e10bb218dc31d81cd0e02011c7aa807b0d421b648de888909b20bc42a8852b050e04a40f389fe839b0acc00a9195039a1baa294cbe1263206ea179c5570bc217640d281cd0aa214a437542b3856600548ca86390c6e18ec01380290ac222dc34f8571037e1b542c286e715862b1c56285990b4618243bc85b726be4fec37592230db2071435982f3120a160c24e8ac08dcf00548ca8029037e1b5431b81af171a2e4c7618a6a8b0b2a740d78b0c8ac318e431d8585171630ec2b045858ae6211c34f42b38c7218ec1598561283a18ec31b81a90b0a2a7460c8c468b0b046431b81a90c760acc31c8ac1264619ac0c491f1170d15862f0853f27d5142667e8c4b0312155c99144cf882e133426743f989de0fe400c42b18c1a0ac43739202884f11ec8104229a4261cbc114432fa7ce203a16dc72f2426142486f413f827e29920fcc31308cd06b62cd85848357035c90c413f835a27e40fc8b3b03562df409f8b7f031a0b6c5838ae30dae1b84371879b025a2afc03c8c27170504b6194812c85b706b44fc81f9167606ac5be813f05b617ec2fb8b7f0c760c4c7438427170601e42b98abf1fb212ac14681af1f461b5c8bc91eb0dc60ac41978ce716de12fc47884d116f620c47ff865121ae1f54872442783f22cec0d689f9031a04fc5bf8c270f22484c1548d7b01be2dba0d6c1f9167604fc5bf84271706309c3c886a7035a2afc2b08b07246225f408a85d181ae04c22b0c427170606ac5be813f16fe309c3c892130ac24c8c2df93bd0312034c2a98b6e835b109c5c181f9167604fc5bf8c270f2e1dac2b082870cd6364c7428b07031206b2213c1f9167606ac5be8287027e2dfc03c8573157e12ac0d7897d108e035c36a81051e160a4e26080e484530a942e58caa83f306ac5be813f16fe08a458381f90b42168c5c08cb513f20a4c5c18c2724be1e6a149ccb50f4e0fba0fcc1f923f62afc09f82db05262e0c03a86210f22484c15480d712f90a4e0d58b7d04522c1c0fc91fb157e0a4c18d857312fa109c2a54467852e3e2c7d34427852e04fc13c8e9d13f20c54214878c852704fc16d829283f304fc16d81f90527194c2e887ba83f308a4583831b06422afc0fc8275031218ec0d58b7d0bf604fc14985730de6222c1dd85bd0bce109c2834293852e2e0c03a8ccb24c21e443538293062a119a149c4c303562df4185811511e2200c6d18cd516dd07e61908abf063608a4583813f05b606ac5be8293031a27e418a81f90ede2e0c03a91028edf15cc30b884f1f4d0a4e1148b0706360c8455f82971a2a119a114c13f05b60c7c14981ab16fa04fc5bf85a10b462e0427783ef03be129c0c4851f0de6155c5998b82835706ac58382290ecb0c7c14785cd83221b6a114c1ab160e04fc16d8b3b045217345c14229832208a40d58b07051e04fc16d8b7f09ce17dc57186dd0dae1d7c32d876513f215744898b810c6e408c2d58b7b082a2dba3b2c13f1ede2dfa114c1ab160e04fc5bf83171b5627e20d6c8c7170106ae175813f05b62dfc27382291702168c2cc81910aba14343b2858318921d643b181df08ea1bfc384870f1d0a14cc9598abf035a06ac61092f725ca2cea114c501027e2dfc3b78b830ab20d544fc81fd062a0b6c1148b3b0c421e6c3848791242622c40c88e4d25822afc1458b2d006e3f047a989fa8edf06442fc82291676) (ReplayFast.packedGroup 6 0x316c1bb85b504d637641038157061a122c7a58679027e25ec0578eda86ef1dcc2f384bf096e46249ba87e686bb175425f84b313b2135a183c35d097e0c544ee84d7060d0b3e16780c886bb0c1c18a84bf0c7212bc32483150bae3b7c7d58d29236d0c1e25f8fa9060e003425f8639062a48dc259434781b2035c5194339873a3c8c2364049809233ea199c5990aee17cc19985a312862fa46e88946866716642f987550f66280449e432d835e002a178c31b06420c7c499842912690ab627691cd25ba229a140c67124e20a042d684530b790a0630e82e90c0224dc8f889410ace1884847879b1dce1c240319371126909f603a8e430351093e9c78c288493179c28c844a8427180c642853283e3399c0e5910082d74f2c733413d87ee04f20aac77b1eda08fa0a4c6150ae24c3a0a0c5db261d04be170800a81eb0c7c81940f39d3210a205dc03b0ac902d62fb8154815b0c847fc4071831e26f202fc92b031a2502020c789139500f67928f4903a236fa013c057265e009a01cc0570f520ddc7ae403191da3ab2013caff223d005653c82a88017407400580150491002e00591ad070e0eec01390bf25d238a405d83cf079a4324862809d0425005600591ad002a02ec79a92e91c5200e46818d0500624d7436680b11daa42cc200827c806304fc08590c3080e009c85f83790cde1c2c26683e0804f4b74005d01d234a430480e8fa1049e00c408590c32182002c3459295138a125c01390c709363fac80e81470d0e049a013d0c10216430c1bd84051f4202b41da800b0d164a541f184eb0aee271424b8691072a1494018901d029a017c6ec90ad007a4ddc85e80411fd6049c62c8011004e0c4c2444041869e168408590c301763cd4680849d17ca04bc30882ad1daa1b0c0208a4f24b5017e860810b21860dec2028fa1015a0ed4005868b252a0f8c2d190ca807b316c80e400b8216430c8608fa106f6101401880bb1e6a02d402f901d010a00e407a833301e6506c15590c71fd642f494d9063007a01c41f18725001605ac60490ac80e3022434e810b00e102b605d8f35016a042c861837b080a00e43878713252a46cc1f180f5066603cca0d82ab218e3fac85e80890d3a01c6508880a80633e84860810b218602ec79a80391c5200c414080ad00e211d2056c28103e238a47d0810b2186430420283c9219202ec79a80b5203a042c86180850072340c68283ff07fa052476a80ad1a3e359c0a08feb217a0d743ba42819f42430480e824f88b209220f8c0bb1e6a3e8405a810b21864304202901d007242fc40681f10493466c86340718e261c5c8d9867300e24e22109c571091505262dd85b50291050e74b84d0821740740a1810a83af125c927414381763cd4178807f01763cd401c81d71f4202d4a1290c70286217412487f9218240fc22c8d1f015a4ba471441f18666116434987170725075e063933a8293432c12890b282732d5c2ae8b54817702ec072410b87ea3b52070d37f074e04ca05dd01d0072057c0a3814d02de4bb4863405992ae46b201cd01d25d238a408592e91c5240740af81491f42041c79a814b02ca3ad41408ed51a06341412e81f101763a1c85980590e1a00e410990631ab642b202cd01d02be052c85e8d0302ca34149748e2902923e840838f3503e202ec859824f2336431c09c82811daa02b402c807f0cea1c840eb840f219216d486540c581ca03840628444850340740af92751c5201641ff90bf203a341409c8147029a052c0a48feb218e42f47d08081020e3cd414090b307ea02c412790c306f2101c95f87a482174314085810d26723cd2179c69502250bc60978fea84ef33cc94e4271994a3dba122c18d20e107e60ab84d683df185431740af9b5e25ec06b8a628087330c28f85db0a4600ec2b2848d0c5e0ba46aa403b8bc23cc401d851f239a0ffc8ca83f100863a8c9198076807718fc31c86370c76083c0f78c6303f20654115851b04664d4c9fd8403256e0f6c8de929b11124a9c37e93eb0dd61adc3bc840d0076169c05741f98c7618dc0f78c630c821784290922907fe091c1f88f5483df178432081ef1baa09120f7c64103f2146c31c820f065a09c41fa929b232e010c37e93eb0db21c443958277102e0de43d283470daa1ca42c081ee84e34a6c12541f98b76090a0e6d3bd0dae47ac9648bed17f6319a0d1c41501be3efa02bc1f905e22a5c7dc81a316d609c417981cd166a0c5419c8189032e0aa436f92130d5a1c0c09b813106ae0d4c047811504ea0c6c1218fc31b96362c17180571e6a4a6c1bfc1cb1b7d0ce61788a971f72068c5b582711766073459a8315172a11dc19c87370eae1f6421684dd17a6104426184bf28290ce638486af06ae3c6c09b42f397b207e45ee8a9705e23ee40d18b6b176617d413881cd166a1664326929911ba0c6c57881151f8507e613882f11766073459a81a316d6245c0fe830717a6131c0e18af1052e4814677874903f10bc613881cd20562cd2138c1a316d628a413c835714522a5c0c68703242609c415441cd952e07345ca42ef898e046417b41e78bea246a0d1c1e7166a068c19b891704370ce405541a38436068c2e742d383ea090a0f3c21b03ce0c5c1698bd30c7212fc78341e783ce2f4c169c1a308122bc20f3c21b03ce2a5c5ec8bdd05a62ecc17787710346))) (q (ReplayFast.packedGroup 6 0x6444d543078bee0122181c003249d0a06230827d8596324c1ce8517089a3c44062404984fa01244a3828112820e745178f23128649843c791790502250449e93cf19720ce476485a1127e3f8400e4049927a49140248941073a15cc16b86f9128600742d188c8809324e426085f30666007419b89430606156c6bd898f060e2474024859d1d990cde2d68418860f24fc2f9893d126a2aa408c859d25f6247418f898f126d0c0e49c93cf127a491426089430ab60ea41e5801d055e416c0b290590c5a40f2157cd8f0cce45542688003055d09f649d893d08c64f3c49c848d0af21e6418189470abe18944a1855704f90c0e43f8fe912850bc611b85bc85af13b42b78c4b0e5907be2b781ee85030c1c30e8303066e24dc17882810f5e0b5c263893e85af0cdc30e893705e20b5c77b87ae866f0d7419b893e86bb0e9c03a92610f320cfe3a991a6866f0c5c3e187c88093242420e8d1b009243fa183c01d0b3206a46f4893c8607251c48e8301874e01d424042818aae1564140894285db01ac1d342d7928e24dc1788c9e85a30cac3d8836e84e7037c0f341ff815e1ea41d4940e839b27542de41b992f630b449c4159a726147a0abc59b1ba1053614b8e2a8277168c00e412395a229dc7d18a0a8147028c2d9410b8382362c8c940f98232073204acd8d1cb102366ae83ee80ab4e543fa40318c123ffa001c307097e18e4018819b0eee17ec7838da31d0e01547d4800d19aa237c259803d02420c0c17f85dd0a36000c914808d0b72322c04a80f908c218bc93d40f9891a18bc171937c811b1774046923d24ad02368a6848b24f60b8c9b3405580620c1c31c84bf03363c1c02a803d0a3617ec7438053265a050c256812280ab12fc31c8031060e066c78385fb1d0e368c915808d114a01542b6857301f2135c61b814c81f30b9c7a382e300ae03e40d7810a80ab0154091d2070af901560bb82fc807b497420140318276368c25f813b0bf63a1c18380550062048c8f882e701122f2c2b9805705c603e40d7800b037e169401e40f985ce2aec5798a3f2506276a01ec2e31eda06fc2798cfd19ee2f7c01e4031897e04ec2fd8e8700aa0b9c8f8863911be03e41718057006206e42f385db09e2055c38a866702b2002a0dcd1f1097e17ec74382e701f2015c171851f0a420e641d086670b6a0564005877b038220740518e4e82b3071c6a540318276015425f85fb1d0e237c07c82e302b2316c0184159a3e212fc2fd8e8705ce03e402b841d073a33f497487730ff208d40ab81bf02d503e62b986f30a46179c1f88772806312fc46f813b0bf63a1c02a82e301f237fc09d84bf0bf63a1c02a82e30a7e47c425f87ff0cce17ec74382e700ae18e42f385db02ae1c5400580310b7649ec2458c2282af1e2c55040f9860e4abc6ff405580aa12fc09d85fb1d0e055c9d985210a463a6461c80f882af0a5c25f863902763c1c1f883990742055c9b48773060a048c8fb802a82af12fc31c813b1e0e0fc41cc83a102ae177464884d682af3ea48f784b7096600ac1828fca80ab12fc09d863923e20c1c6c5815702b202240908123037212cc1a485e719ee148405583ff245206cc02a41b9897e0da40a14183943a0bb435a4159897e12dc8c98159067e0d820abcd8b0bf6217c00688a50716464c19f82ce829b3a648c9413b829a055c1ae8377027505360ab835d0c7204ec25f800d07d222940c1815923260e2c05483110bbe1d2c1838e87271e0534170810b20160714817413b82ae06e425f813b015204840ff8e41096d06e625f83008277055c1ae8307097e02ac09d82d1062619142d8863927320c0c17f82d70372186413985bb0a9d0b5e2d882d71afe18543f642d785ce0b8c019908321120e12168c1570c7212fc1838c070c922cb41c3833705c60b9c0198ce0827718e425f93990276175c1818648827712fc18381570c7202ac1c99399076a0e542da85bb0aea17e460382ff04e604ec0df87150026107492d82d1080504ee25f93990c72301c17f85b5060e055c1ae816102460f8416b862d25d204ec33c8c97080a017e773805e880b404c7869009203216046b243e18582135c82190470c9e40e21eed0830c9e42321cac157076a12fc055839327320e5474c8e3f0366213a1dacc2f19b50e5625f830707260b9c1ca930f04b50e561ca82e1211d0e569878032872717747ea43878c92175c184435d897e0fb478088490b2a04842a24301801e3bcc78441ff824249f44ec41859b1e3a820c1c6450bae46da0abc1ff060219140ab83ed001a060c0c283ed07160fc425f8639088a346ca1a85710c4e201a0c2c1ff062619140ab83ed001a0e2c0c18307153618e41c380a9029a4e3c1038185002618e48ca83930aea240c1ae43938c4e18a44689040870f055c1f6837789ae00321aec2e31c9107fe31c84bf02ae0fb4183835d0c92175c7be81ff001a3b7c04580aa86bb12bc0064183860e055c1f683e9001a0bf40ff8a9b011602ac0c192590b72141a0c1c2fd03fe060c10485bd1dbe0c4c14442fd840e478486e4157860e12fc31c835d0c923a1c18082fd060a12dc3b985dd083a108c0ab840318b61edc1d2801306ee16d41358207061a49ec245821882af12fc183835d0c72192418284b70ee6108c8d68425083a0bf41808e87255e4b2c92d8013009a) (q (ReplayFast.packedGroup 6 0xba422982871a7d00e630e80e50aee06a49a38039034a3e4a137c5771ba1091602481a90c3a3eec2a5422d8c0215dc0d4915c83c717c41fd41b987f624a20d6c2712515062e4af839102e3037c09ec191055214ec13786de815b078c024813d130e01d4056898502e2101c277818b19fa49ec0dc418b845a25b409e898700ea02b44c281890c024c8c4ae9103031609e40d6422d83c6012409e8987015a26140b8840709de01d4035895d264616fc0c48cfd015d078e09e8171080e02b44c2894d05ca078c2b68d87065a260a0f1c13d05ca25344c380ad130a05c420384ef18e60d0c7218f750fba260a09ec0ad130a05c420385730df204f405d81a387e24d4209ec96d015a26140b884070ae633140c486f909de17ec0d1892306aa257409e8c88834725b402480ad130a05c42038573198a062437c84ef041e09e41228c1312ba253430b84a503c618ba0b8c2ed045a248c2ce81a312da01242f9845b0aae43bc0b8445b845a248c2ce804903261e22176c22d124601245ba8986845b068c4b68049015a2614116898705da27a44ae422d834625b418b80490a0202b44c286370f9e07944ae85ab093a25ec541897e83470c1c1168987069e02b44c280490346248c1cc859d130615743c441a3860e08b44c380ad130a0d544ae80631306139c056898500c6260c304831500920d3c31b85ab000625ec05780e512fe05940d184c7129a3c7c910842886ab4ebc024422d8ace08b4183c191009108b630080ad130a01241aa93231b26248c4ae894d08520c6c64141ad87a6248a056c0ad0ac206b42d1898310fe118446a8406835b02b42d085610b46260c51792dd229d05c64a691af24a902b60568407045a25b40b8895d027e329c0244171835a02b4116896d080e16642f985490eaa18f40ef87b302e2253414b9204845b02b4203804903221664116882112b908b605681ad050e0c5c203856103e625346d8898310fe1184464813e835b02b420384e90ac2248c1838049035a25740f9894d1d86155c1164307815a101c2f9896d24de248a056c13f015a248c2cd8a0122f20c1c3d0422d8b3615848778049016a2532056c561017615842b993a7108e1f3c05692ff278621fc6db82e1031211841c7804902ca08b4125839b12f502b64c186090ac215cc9d3884f12da211c2bb816525c6167c22d895d04ea08240568ff907c2253205dc57321de02ea2b0c049130e15dc0d492610c021e442b0896d0be215dc0d4922d10d60fec4bd85991246101c2b2c3170076339a2b0c577035249843cc875310da257400191a712fd157e1f6814319a5156e3ad8191284d15661e983528aab064c2ce88208aa30e3c11680488a9f1e4490982a901a6152e1ce81868a8b132c8ad452b89de312a294c5730f990d766e7835c8a33176c62544d980f215cc26c44f58ae601e424684d999861f3405d84d58eee328225bd03715c512be63b8f80873316b41cc42778fee09da213c0d9084d034621280d0895b3d1c830449d9d7a1b121c2c1e90709121e30086128903007c3d144758bd6223a236c60d1df5114e15c8f8a829f01ac0a7442f877644c2211c523073a48f220cc38f0f39103e06b8f791e6e1d3a122c923048a25b2206cb11065e2d12021c407129a1034021894d01ae0aa436f87530845010e0c4818d00862732206c5570ae62b24300848708364ee42638a9d00062b02203c4531616101c4fe8419167e29a420681f3158610bc7d1440d881e2e44300840d0dc21e6c2588622881b29a420684811585103620c840d167d118e03a9260881f103c59f8419880e27f413c898114d237b42a5440f88a635ec585440788a62c2c31d831508c62e4420385ab16e5101e53484071586114c58588ad0dbe1cd406f84190fb2103a231c8b508a62c2c2318b3f03ca06a49308791242629a42038ac31f0235ec7634463880e2b0c2298b0b000632640e14407881a101c59f440d88a62c2c0f98a6913022e443988d7b16e5101e203840d171a114c58583150c76301c14b846303fa31b4677831b08da48143dd446d9ac232342d08b8509521652231c63b171e168c2d58b731ada04fa206c45316160c5431d840710fe118400185ab170a3b1c8108b72880f2e442298b0b080e0c6c7e181150819114e534845308da118c571842f8dbe1d4c217446388c611d45618329031219fc0ef8c1f0de24774240cf83130111d60c490ef05be15c40c689fd050e241c33f92751f0d11b61758b91116e01d42df80d71301118e6f689fc88a72cfc18f8c65130110be4c084239ef204fa20cc463027d103603a86010c421e443a0840c881f000c5c2440d80062e14984813e880f300c09f41f5850e0cd49188c21200607d442e408d811a31ca1f7cd15041308ac10485bc839b0d1418a878d20ea07321f5d42f07d503de0d782e507dd02ee9e288b3050e3af418b85fb007630f4673902701760b940728f0b0df2473420085e70bd2176c12187a304d6262c07b44058c6e159437c43ef84ba207400543e18636313a1e5c31513690ed6a1683a1873a358c2498438873313d42b88f4c872b183c2b188e2872715747b7890f1d090e2e32c8cde85a70c5414182d2870f30f4813438589823a6a1bbc19104f2216c75342ad8ade0ab21b7c3c31aed0d8606b89aa86bb416482883c31c190ce68b591d48667) (ReplayFast.packedGroup 6 0x1bc2428dc682973ad433c40c580f6482c56d813f133201bc0a98a811f061b743af80d70bf2130482d81ed04460c1c0628445009e178c6498f0b0296192415a8df8860f1304540899901ae0e3c1ce8bbf0f3e15a40c890e70da63c2c50a422389822a048a98dc70d7e370c1c7839d078a3c2c5df9105142907b691492bd0899054e540899901ae04fc0728b9d08fe4ba46e34071829601c453f414b832207b2022c247008a23aa03dc1530c6a01ec2b9830714fe139c9058a35035e04fc41c85570c66176c2ec8d4d0296066c4de80711dc60e4c2ce888d0eb21d8c00e86ff0da24b542d0859303be1dec111906b04ea0efc724922920c9052e18b8287029600742d18db0860f353490583070c6a01ec024857302a6155c31985d91a9a482c1aa832d06863de44d9910b0e9d0d5651c8407035e0ea423583bb21a90d0e2658317050e3edc0a5801d200a3bfc2034307903a07047b68eca80f70d0c31985dd1a9a18d4905857300f623442248445060e1e7c323836d069b16ec724407b869a18d42b9834300f635340c883551c723d7484587e5143d0d567ae92bd077638b21a6c6350ae6101c0a98d4d24160d3456c8955075211cc217434d8686054c31985dd1a9a482c0d78453001623441b686470889052e18b825d06e63c2c0f2814b1e820d321a1c6350ae60d0c2038d4d233248a40a9835504ba2fcc1b9435583360d544cb930d14250d560cd83a91da2017c843434382a6139c1c7807b0c6a155c29d433d9d7e149c1e683c7219d0c1e95e844882a718d42b98633060e01ec6a6863524160cf4107819b0aae176c2ee8783177e2ba4265818d016a42342cd84d102a62f5a19ec30700f618d42ab8d4d24160cf44348adb15d2275c0c88355154e0794577891306861d621aac7fb0dae0d0e8bc903126050cf6183833d032218d42ab807b1e6e1ecc2c586df0e6a1b743af891308b224541a18d4d2606280418d825d0336282c1aa83dc88b318cc2ef8d4d142a2f1422c920320460b0a22cc31b065231b458f433d860e0d0c03d8d4d177e132c22c913b09a21f947bf833c88b32efc235840686ab1f942684343860e18d46a683430ae6066c1aa8a23142a27fc0c8846b21150d5618383430c6a15cc0cd8d4d0aae01ec1c7818d21ce101c845846b177d0d0e18b86330bb20ff46034307868635341838a770c6617642ee90bb098229ac5478f0b08d617cc4e1859d23ad0d0e6a68a80860f3534540920b1a9a28ec02484cb195101ee183807b1a9a1ea2183c63301a60d0a03dc63301a6177460d8355060e18cc2ef8d4d0c6a482c19687f70ef620747a381bf1eda0db466d8013004a0c5c92d83e508b2168c890807b0652277a22cc01d0cba28341948ee486db20747b6836c88a7353490581af00163d1c0df8f6d00264654730435581be0d4606c8048860f034c31985dd18360c1a1a1c5dd18350c1e90583470092482c1a3894e85db3d1c33382870afe378474684591cfd09ee58e831f16a909be47f91ac845b0ba472441ed831a284a0eac1a90be218943c884cb098e07b41fd8bba839307540e481c71c8d075685881d51c49084e724862d01f9078e23591d6831730f422f4167851a059c7c0408d811a25a40c5896503c6084a046c08d066e06e20c5c08d037215bc13d895f0316118437d818909da15448e6408d811a062c23088c912c102362d089670b4625a413781b9011a25942738cc1015a18240c581e305da1d3c3a6875b22f2195418d8667045a16f431692e91ede248412e8165205e37fc81e81d10786143a116c5a112ce168c4b48cc10372199c13780ad03c616ec186822d22b50bb62d089670b4625a4137818b055f118426d426f8986131c6a48962811b15cc046418b8372062c31786171292258443f896703c606bc25590e308d602b20c5c1b90092078c2b98965015a21fc4b3818b1dea25844b4846b09960ea415742458c5e397c31a422d87522582109cef50091078e05681e30ac6259a0f1c1e312ca0d4405681e312ca06e42b1923d055a259a0f1c569015906e64b58049037225840f189650092124c4b58c930312153c41241e392d601242498961104a1e440dc88cb12c6325c06981911e6d06e64b0860512be4d6c58040e989ce39340c8855d1f3900e61838996802b03a41378599045a078c37792130aee06a402481b924c21e6c384801512ca2b8c2df937103123ae44ba867f0efa077c3a2899e802b09bc2cc8577035208b490981e301d206e4024860105da0054122803f26f6256c4b380d3220613ac2d18213038a0aa200ac57701d206a4116921303c609bc2cc81b90c3a0bb41748015031247c424a927b25d200e200ac01500910bb601d80490352187418b8ce705da062400ad32300290bb618b803b19ce0a1c33f92e9092a49ec6318d3e83730124495892115c616fc0c480d31c6903a6001826f0b3208b40f1872f0c3a17c42bb80e9125606e4138892517620eac3ec4271800613044ab803f073a3c3a074c049000609bc2cc857703520c54138899f245a131c930898d19961e4c6bd857b05ce0a5c07442718bf6187413882e705ca0a1c74391c106e509c62bb902b000606a430e82710ada125493d8ec084e315dc0d492610f1e45e48158049000608b4909827103120aa43d485a323160e22138c3150c3a4ba424a927b0072))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc16b86ba823f08ac040808500f2091c61886a523d632ec41d86ad0e0e089411c811f1182037c8b7855910c1091e11c822b00f20204042807f104e228c65d87490d5e31fc44e811f83fe047c2d5422b845608e618a82390102020c61886a50d5e4b243ab8d1710f63de43e3423980f2020441388711f1e1bd435685d10f9508ae0ff811f1e8907fe0408c310d4a47ac0ff8239120107fe61886a5259207fc1154239a61223ba113c61708cd08960408083259208944518d17110108968f58081010a32ea08fc12b076d032e2cd807f0106063c63086c9044901e603c80cb023e1fba0ffcf8f10a1047e03c80cb1202021416a88ee8197020408f81ff0196089c3e887d726121d2437b8f8f1af61f1a113c0cb010a020465d80810e921abc2e840cb810202140248837105a105c262930906721d0c40f873b05be032c97f86ba83ff01ec2308caf06a201ec23080df195d047e46c87db1076020408f81ff1101047e41d87db03e6095c4304079844e01e425f8c6880f301e408f830d00f60fb41a4848c823f408c2b886bb023e0fb411c85b52312496c2f380111fe508e6042807f01063b7447b85b50a5a3b6203cc08500fe020c11c882311223ff4442807910aa0acc3e342398472091c042808304fa46d400e427d8102020c946424789ea01ea11cd02300f6118411c859b003a3e3c3778ccf11d108e603d84610fe63e3c3778ccf1011089e428808100fe17dc11c881b048e18f467186af0da2234c09a822715d5091e40d859b0b3a246448583ed1a1e23bc33888b9071e0e7435d8e6b11a508e611c877d11a508e6040807f18fe1a949648f8f0457000c44a422780fe020c113839d121507fe63c85d083df04c434c84ba838b0cec76541bb801e30120c2c22b26a63ca41064179a5361a7a0bbc239033d05565ef8f1482a7166c63e4105820a2ea2094c4e70aba278a082c47b134903165ef927b1e5902fe9149152816705e40bb8663238d024e1b48e7d19f6111a03dd2e9241601ec9e88093009202cc8cd867881670a4c06280930092482c03d80b3017e066c9e8919b020902fe13e80e480f702fc25f86390126301c062807b009211bc1b384cb20b902fe062807b0126012423780b3241602fc37680e5016e1dfc64992bd020a0dac75a81bb1a7d04162378def1ab24fd205fc0c50126012423780bf020a490c82e4105818a01ec024846f24160dac75a929b232a490c7ed8d5e817f031403d8093009211bc059920b017e041433c8d8f22a60dac8d6839d2486113c0cd8e8d0213074485140bf82024b6401287770152490c0dd8d748167024c90590230166130405f92e91a1a041607280c5009211bc90592431d9e054a05fd02309a102ce0628093009211bc8118f0b248613446cb4093817e02cc04980c524162344082810910fe04a479687a9015e0ea41dd909a825306341d58f5103a207146e38de31e79042643f80b3017e024c4688105241601ec7b692e90e460d9460384bf09a204a2082c07b11a2482c2fc922b03361ddc94d81ef02021c8c082836b07ce19e4056857307fa354a082d22b033607bc333920b1e8e4a6c3bb81010ae6041205fc0b30126482c18b80bf25360424317818b0c2a199c7a3828705a2041671781051bca07fa084c573017e024c059929b10fe04220a9c4d11d1a371c6f092ed01de054a084c0c524163d4c080845f179a234481181091e8e134417680ad015e35a46e340bf817e49d448340bfa04602cc04984d1062e482c05f81ef11a20554094c0c51aea4bb416188f1075201bc061c3bb1cfd02fe05f8eb70322234405790a31c3e01bc97640bf817e064409988d11ee102fe0628f2f1e5a11bc97640b381ca024e04980b7016613ec0278c928167024c05b80c524161bb426081ed1b1e1e7c09480b3199a3c2c6f7818d27ea314405f40b381261e7c06280ad0166017c18b846b048d02ce26081ed016e1b4c0618f0b016504a6062807b24160dac75a81bb235a04a2061cef3083a030a059c07b016e031490586ed098207b46c780b30f8a030c2ee862f235a21fc2dd81bf0251030e03d84c103da1b4c062920b0dda17e421c818501860a041f3812910fe06fa140c5f92332185429c862e816702dc2608313040a02cc23a8e7d0a39024e6bd84c1089a111c82585570bc63c2c1ce838f018a482c03d92bb0822325c0f6828106ce19e4046805f15c61b7436b875f23d60bec04993db133d024e402809310fe24b217dc9550126247a140c4c11cee111a123cce7257a1c8a111c367180d05fe0ef82fa82cf298c2138a66809b0e940268246818b21fc0624153868e50a2084c287033503161dd920b00f604244a880c50c2201240d7815302ce05fc09f828125d20cf20bfc31b12a21dec0bf8cdb04450a060848049241625440a98f810dba1dac3af80c5035e04fc2b1838f192a265c1408f331d0a266a140d229027e0c1c1408dbb078e3ce2140c0e508860a02183cf3d073a03920a9c10902a5088e194808c82a7034c02480df1312325c4ca920b12a210240a5cd7b0119042609f80c5241601bc0a98223035e4ba4069920b021206fc0e080250202052a084ce33021237ec1958dd28447035c51a4153827e01bc062807b24164ba40a980b7037e088c0d78a35090a3154704869506d6484c62e8d3e844704fc2428e3282a7) (ReplayFast.packedGroup 6 0xb0c56d84871502335c370879b148a188a161c29306722efc02b833b00ea0b0c20d899886771df450a82c5858a2a02149ca810526015a19cc05715020e9c231879124261d6c03a819115c6244c58f806b17890c9e5ce80df22de2b6c67682db002e28543818b1f06a60a5c18d8fab085204545e2859911b90b16149839d1e460b147088ada858b0a4c260839d0bee118c3c8921307f617045e284ef1a1e11445dc4293a45a2e72142c2e1256108ae0c9829283070b140c18b51050a2d343049273251d060e0c18b4b064e08aa0c1c2c5050a2d340c18b4f09d62a5450e87b50ed22ce41ca8b46858b132c5a34183830648f45574183998a06241428b4d0306158c59c418384562d2c2b982ab050a2d3425581af168e132c0c190e5061a2d3a115c285169a157452a8285169a139c1158aaf237e2d3c747859d13d6494c36e86d70ed61b8c308878725aa0c6c7d98a9e84570b145a785990be60a145a68a55236208aa162c5f3050a2d34162924913d50b1652a82c506721ecc6fb8f36858b2954162896e86730a145a6842900060c6c6468b48864f064452a428594aa0a145a7833716a20c9c03189eb06022d2c8f88189023e49cc2c38aae864f2bdc1428b4f0ce229545a889e924e22d2a142ca550aee0a1457b832716a206a46e893230b32062419c42858aee295419d833d169613a43968191050a2d4219ec72d16a2047c173433b8b322d2c001856d16922ce4263872d091649ec2688b510ad6457a193ca5510fe118457b833b064e2b8a19dca55031247c455a4339a3e22d2a193d213199e2d1a162caf718ae2ce2144c55d1de905e614485bc823f047c31d85fb09da186414b85ed058a3f9c1ad81791ac50b167f391f9023e18ec2fd84ed0c320a5c2f6841108c61e4439780750c3a3cc41ad81791a1215b4517848b071e13442158b9922bd05e60ca84f8823f492c7f391f1032a13b47988179023e118c3c8921315c64d6c2fd86190e5e01d430e82a30552172c1458e511a1215b4517848b09a20e3c8af842b265105e67f3811f08c61e4490984ed19fa06240f485fb0c3206546b181790c7e46142f6417989da33f40ca8189023e118c3c8921300ea358c162856d02f10b1627685fb0c320e6c2f685eb05160c9c225411fa6f615b4231879906721874245927b09da17ec03a83b9227a366c1c3811f058a4ba458b8048867320e44198579105d0cce2318d1d0f210cae1948a42860f0644518407980f2195a17ec0790cc10bee782807e85db4dbc639825a85d744ac66c913485af0e7c6da42d58cf601fc03a91f922790b462fd8bf68597035c03f42a781be31dc15342b3871a4f6a149c59d0f1102fe95e80be808b49d4022428180f6350213ece7f0c5a3a0a12ad2e91c4508fe037856907b2156c38c42299f222d8a0ffd22d140d07263108791242606e479d82a8837318843c8921315c648b458a41b581b608a20bfc5691de9054e69a85fd117503de2648255042a41da078ce371d0614bc74a40cb81e20aa2062d3d90bce165a03fc0cb018a26c403f8979009217dc6bd80f713564dec02b84eb0b461594498847d02a503de06289b10b320124065807f12f235ec046828f0bee310431e83bd0dc21bdc0da8931062e20843be8287031226940bf823e819703144d880cb1262166c0248bdf0bee3e5a065c04917be264c06289b100fe25e42fb83170196062415486df0dc21cd431e8599135617ec01d864924f612fc3ec89a4819701245ef80c5136217dc06589ab0b3218f4370923a819701fc4bc83170076032c78340c58092031419980c5031200644228c72818b01fc4bc8049018a06e4001806b1af626944ac899324a61b7c39a927b17be1f62062c0f7126218dc02482eb15c61b7436b86e10ebe47ac0e484bf07da19c402b8f6f1356343c78386cb073a039424a80c483930bac02489310bee269498288e5132618f42ce89ab023213bc2518cfd07b64db207bc07f12f218dc02487f1062e1f2467389a5132603dc0468ae30dae47ac47240f780fe25e4031806b00ae03dc4ac407f809217dc0e489b100fe26ac2cc81ff134a32cc713899c848f0644486407f83920d3c112834f02ca0e7401f895726f64af4056866700fd08ae2ae91ec839308ac0e4808c845708ac4c984c10bfa01242fb8c891262091c4d590490b3a1e2431e86e124aa36744ac424792ae0d3c277839d26f633f433380ad2536059403f4239806e2cb47e08f53186508ae473804901be07fc4d284af0fb2256439b82970e121b8415481891f820634498422585d20552110c493217507fe0e48003037107267e387bb101e26720aac0e502ca055209acc6d03fa0c6c902883c823f0b2c07240838b3620a203cc08300f2118c03c8601010601e43108c270aae06a472186ba81971004483408580ca395a041c7910d4e30c2040c0e50bfa4fba03fc2e91d6501e603c80830f9601fc06b882680ff020c03c87cb010201fc09a86a90d2e315444c4083810a020c3f98083010a30c435486970f7e035c62a88008107047c0c481ff010a020c0658573198a47c4379852309e648a417e884f0391032e08f818d00fe032c35d88bf1081032e04281ff00f20e6400e884104f2032a08fc27900fe020c1108c810d9d021611581ff010202140418c310d561a943b691eb1976047c47e8ffd2126)) (q (ReplayFast.packedGroup 6 0x3d600480e3048a312c24640d1821213bc06880f48213002462540f580124eac01d81e90b560e741c2852309820e1c11e93fd23c9009e06880c700124e9c07182e705c6009c63181bf04ee3494517932f07e2447487691212232160473c402781c6031c17182e7001217ec1a2932f004e13b400480e305c614fc0e74027868a4cbc6a780270c36043c1a28667004d034606885fb216e1342068c0090c8e034428f85230bce033a068c009046e16f406884ed269903460048647239a0fc40a1800922ee065c9d38cf909a1033e1f88142818f002407180d10a3e473407a80c70746177c30a861905c60c5483a89d52452192a063c0d10012147c063818b062a00240ac851f04121222063c0e3018e00240688159239a147c0c580cf06960ffc16940cf81420a7c0e640c7801203448e6863b01c617ec14b8109018e4eac1c08383094a0b2415f848b0a7e0492063c341052e0d6c00481590a3e18ec07185fb1d0204ec18780cf018e03042528cd1029a06a48fc8493227904ee00482090a3d04960b282d482130a5c00480d107de147a07ac009062a4e9c07a81bf052e40a207ac00902b2473418a93a701ea34940be830909120df401740f58012147c8e6863b274e038c2fd835b052e186408f8c7b07361fac06783b324664bfc0aa40d189da0c542f4878d20ea00242fd8c890b7a27541fe85228013002407a831501a216bc47a40f5801200ec2fd85b50715034608480090a2e23ec2da8592801304ec2b980e3021204940c2851b032a065c07a84bf13e650d40b18e752536373467c80d105d2039400440d1897e034c0688c6f06ea034c0b28d651e26005207ac13b0ada180407185730212062409284630f22484c0c2878f22f21d042ab81f3066603d457182a3055206e42e5865d098e462c2bd849e81eb118c3c79179003a490c07a8a1d242a21b452641f3832a07a41d04185824a04ec01d857301c60c5414b91f9030a07cc168848a83e70ba4820413b824a00ec08481950ae615b409d831500060a5c168902924f6122c268937f25363a3487081cb1fa104ee2b6857300ae038c0f980bd94c2294409d80bc83e715cc2b680570aae07cc5888b37200a2c8a0f9c56d0ae6015c071855703e62d145b6900516b507ce084816183124eba092c57301c604240c4856d1e8e0b8c005812505ce015c0b081af15762aac147932f0db505860d78a3e824b0c542b980e3007617ec1738124829b4a6c0b082fa824b2fdc1124109824a0c542b681091ce62eac2b980e3029a0b9c171805703e61184649832d15a907ce071856d0ae6053409283f9062a04247398bab05c614842f484f10bce00ec17380570bf61e342a084931b0905360928315021214842ed856d1ce62eac77780031d3205320c2c315233e21740b0881106820c2a092c125046a042608481850ae615b42dd92290482124c93d8d8b1a7d049608485730ada038c60581f3003214849d185e709e2191c8f285bb048208340548c6f024a00448ca822c83e716ec28a81090a7e15cc0c2927b092615b46058d3e830b15cc6d241098ae615b41ff85210bce213411083ff08020fd429085e724ea15cc07185bb0926050c259810905d238b2084d27b11e23a340849112814750bc05140f580ea332c2638a5901ea2922071c1f3047239cc2da80e303ea0a1c18b85fb007619643d68cdf120e061412141f381c607d49e293a7050e0c5c0f985ff080a0612071c1f304364f141358287062e3af42fd85ff0466038c32483fd015628bc37c934a843700ec2b9821b0b9d09a624184771751086e2fd83170c9216d410d83f319bd086e0f9826904fe3af410d926684ff08e418b85fb120e14842f087ac8473146c1ff89068087010c51841f3862e0a1c12185fb00761eb20abc4630f22484c03a8b27108616fc9de818901a6154c5d240ed803a055c4e140bb950207cc5ce80bb08f6266205dc1f3173a037c05d84bf20422ee205dc0bb177e03b40f98b9d01be17ec6448b1f26222f8c36f8bb90d5a1cd43a9842d0822297a0f9c1f3163e0a4c4cc41f3a05603b205dc1f304fe015c231879b0e121e4490980bb16ae2a0428080ed22b20644884859905462c7c5e2828b062a000c0fe823884ff09fc05d8b57064e2a02149c0bb17422d5a13fc0bb16ae17e454080ed0322130464493af163d07ce1d380570bf202ec5ab8a8115b60a3407683270982322458f831d0b9903b60768bbf142a2a0405d8b5703e60ddc09f806f133107ce0768bbf0ad204fa076ca1503e6266405d8b57142a09e42b983570e0a1c1c34b8753027e211c242806f18aa48bc08880d3177203b42948003091a48f41a28ffb181907ce1628056833b123403d40bb95020a4c05d855721de2b6c4cc813f01f33e0c13f86de817702ec14980f9033a285418b8e8a833b266409f82c315023f1436f866901ae315207cc29301760b0c540807b08c22e7407c8a1504562efc27785730832473207cc0bb062e06745df8b9d062e2a0414985f9216e07cc5dc80f9163d06765ce82c315020a4c03d84610bf2064485b82a7177102ee5408bc5033a02ec77a8bbe817702ec149419d978a0b0c54085f7033a28520f9c29303e62b6c1898a8100f611842fc8e8b197e2e745dc80df095d040e08181da85872a04149828d051e2b6c0f98b1e8527015c19c8bbf0526) (q (ReplayFast.packedGroup 6 0x28c4034813f00ce290c63484bd14ce3abc7bc4069808a28c4021806325fe02b403185f901660cac05780e502ce01a431c8add180e0d9c78b40b380c631a4034c0ad097e059a022c0630292010e09f80ad000229ac12b8ac48003018c0ac820f0c12010c1a78317000213ac2d180452046299c0a984071f3616642a480690f424a8491284990cb605141438db102e5011600081530512101a000c063028205640008043003a018c03d8191008a1d9c059831b04ba0b7c3168ac71f9a4f12059c0010086056400e8191008a1ecc0319023191a2e22022c01d24260b6c5718b771af62c3a021c0450086000400e404580c6028c20380b30aba1d9c02291bf1d0a0c1a059c0630146101c2f9804300021d542cc801c80870114000852500c6010c14680b30dca1d9c9908b4110ee0502059c0450086018c9098e4d02810116304800102b2018c05184071f36139c2ae80b3018a00742cc8c7d008a48940ef83e0818b018c051840703223bd45a18ebb161e18ec18a800319ce2e245bb84c705b64a7a059c0630146101c00081590a4a168c5a0801d03221d94587863b062a339c5bb80df01a901167b292248087000456382890085000603181590c6e00040518317050e3c2c02280c51ea63af40f281890a4a02cc06e8a6716122b8c26086d702da34d4371812d15820b7c336800b06fe3d2206ec0632046056206ac0cb027d02ce24b80630002056431b8f0b016613040b380ac8167018c051815900023af431b8f0b03ca101c2f984c101662c1439f813e8167018c03d846100f3037c810400180c6028c203855d018a01e40c48159041e17e406a8c89062a07f400184c11ea6294c59e80b3030634d40cf825305b6037c213804b04ea1ae4117800081ab031403c8af51136062403180a3080e139c30486370bf23d4c22f8a5315c61b7436b875f0dc6179464a812d08220e3c5568ff30c2e2cf445d8415013a2ce2062c0c500c6028c203863702b214942fc80dd025e06440a68af51912130406a414d80c6028c203852502b218dc062812f03220374273860915c61b5c2f28411029a12fc2af414d967a06ac056412f94a6037603180a300f63c2c18b82870cfe01146c5821281ab059407280af1e19031609f80d5018a018c0518407032204fc1a780ad02ca11bc80a40d5827e018c05184070aba03140c88063069e059480b862d20150316265834f0c1205640628a31026a290c7b293e70ca9031603180a31f36101c1a78159055606bc190814d0562290c14588c705060f2a03cc06301460d3c2928f5300f205f415581af1e8e04ba03cc18900c6028c2038f9b069e18240ac8647062a08c409f818502c221d406284cd082e058c90980d509ce1d6c3a082db1e6e1e1464a849f01ba0a441bc8078818b0314584418594863d9468c8a67018b0fb4062417d80c6028c203817d0c1205640c480630146101c2fc8205216e06145338b7102da0b6c381801706a60f4c5844185830a298c26381350fd22c1209ac297026906162e2813f10ae3b6c18d80df0852290a0bec0630bf228c410290b7157a2b0416d84c702c71d3c26f415982a6101c0aa812913710556056813f02a6101c0c8840e82a7028c031414d89ce0ca414a8609035e157409682b10dca1ba4431876b08aa14d20a0c0a3080d049606b890c81d307a41da406380c62e9c09f40a789de147c0c4927b0b0d018e05380e900c648c408a8a6f024a2e2c056804781ae011a031c0e9168a29bc2fb80a7052e04945c58141029a101c2638063172e16648fe406380c64c6c09a414d814e03a414b81251716031c031939d098e04d20a0ca03168a04945c592e5067e1c1a074ca6f014e03a418a863b0282339c5bc4141828204945c580e915920a3420380a7082a201402b8063172e166407340e99592280c0748b45064229bc146872681d305042038a0301d22e5c2748a6f03262b24146860d0be6029c0928b8b1af62de420a80df17dd03a60a0840714de064c564828d0b3a04945c58fc501d21b7436b80570ebe47ac3388f7307b614342e388da82832b240538125171604ec50187e314de0a340a0860d098e3f1436b917923d635ec3288b790b423e34418414194de280c5cb859b016904ee07183eb004d029e0538a03162204945c58a6f0276038c5a2811904b104ee092840714de17dc5888b8b027e220c39f8dfc814f2c445378125171604ec0c6935902321b5c13192f1014e06c45cb413b94de1554203412594de04ec0928a03031a000c5888ae310421b5c2cd9179172e3f84647813e82770494501840719da38745bc4125827e000c588812514de0a3c09d8b97080e166420680e70efa2de2092c00301c6049209dc49d00060496206813e821f028c5cd4109853a34ea07bcc5f185903d65e48fcf157103c626480f704223b82076c1a9003a03b460789b2809b2f3402640d1891634c2051c0d109b2028a068c19d0145024604880f0814703d405180d10ae604247f387d2821315cc07a861701a206dc051938f02121ddc07f8d2d05b904262b9842301eb15cc07a8141239903d62b9839d0509028e2b980a300f60912051c8870ae6034461e85bd01ea18ac084810f014640b429191cd0eee179c2f0815304921232087c0d10ae60ee2084c0f509ea0b8207ac5730c62146495840d181a203d400485db2299) (ReplayFast.packedGroup 6 0x309202ac16100aa0cbc5de405580963e14612404b808a21b42314045802a01141d38ae0802b012c02e805508c61e643a991f909c201ac00a805d00aa012c2318791119e132c3aa80e30b322eda035c02d00d6005418b804b00ba01542318791242602149218cb70106344c2608b98810b012c02e805508c61e643a9930b09c101ae0259231066a021400ac04b00ba015423187990ea601d403591f903aa151c20d801480d7012c03580a700ba015405680af143627a44f040af8096017402a84630f321d4c4578d07176d02b64df8301150d029e025806b00ba0154300807509de029c05681b9031a03dc50340ad80ba015402584630f3229f40568a72814f017402a80010906012c03a80a724863be2053c39d0982017402a84830096047c231878f0e721e44909850902ae17046d48b1a811f028c592408389964ef458d405d833a020c02582df00f6028c97f84d100ba26844cf92ed1aae04a471e892880bb134400080d7011e04cc037819100ba4af43cf8e14811f00047af843f08824af482d91291cc60f0c89940838096000402482df00de490c26892e91cc501769748dbe80ab020c5e78a8d00ba2cac1478055062e01fc06b84572622166436f8bd50ea6081408284e28107038c02a405d80aa2a340259231022a038c5e7807f0322035c9f482a880ab2a340258a2100aa015c02e806b18422f540ef8083031a1dc403f91dd105501765958a8d0002315c03f40559442012c0a78b2b151a01542aa8bce80ab2cac8f8805503122f542cd8820809b16845ff404b809a012c047805d014e2b9c5e78ba9051a000413483910f39029e02e804d00960e9c9168ba280bb0134025805d074e2b8405385570352390c1d740a79b26498405781890f2219fc3778d7b03be029a057ca1b0c02364c930886b0f22085c3778d7b014f0bd4592405d809a012c0478ae7179e017418b8bcf119e029c1028bd4814f39348ee887280bb023c5108ae70b3a02d2026c04b011e233c0268ae7051a038c510805d1af64dec59580570652134c5ea8f33040a375c196835906ce407a02ec08f01c628845738ba90c1a000413480df15ce0a347c080e70f3a063436e86df0b360e3c332876b0e6a2f54517842d0df2015c6eb85c70aae076c1e18534809b180402580e3000201340d4805d1b263844053405d8352274c572848318550136071808f09de01346bd839d0a123c8c7088aa2809b00042418c9d0f221cbc026855700ba364c053c18d03fd01769138acc809b000424186f9014e0e3c2188acc809700b40478a8d074e2a1c07189bf146e02bc539860701661a8c2cd801d09de11e430f87970ed619943c8872f000236f45448f330cd606bc52483131d0e013406880190312066497a81db0096087402e8ed681a30e3c1fb842b1f621642062c6f907ee4d42059c56b000102be6bd937b149219ac54440ad8af20002047c08f000229f456b80f91329023e000807b08c2023c51b80491ef203bc3a8869700de0442047c07b091a023c06b84cb0002254c05689a1014638144cf817f134502b614681af05620ca40a5408f811e254c7c086d722f2282404684c118d1023e03d846100d3132c30582571ef241a43a7831b0d4e484c0988137054a4c4408a8d8305162a8c7d589d280c7063c9c8405d890649843c786e30f2e1dac30083c3251e14dc29a864f0b91013627e802504060a74084811b0cbd011615582e6805b4ba4a11802d0cee305a016c02d009a000433b8044809b013432185d5019d013632185fb0bf217f42ea80ad000202bc33b802d008a0e3c1f883ff096649ec6be8d89187e102c1e4837b00c604cc9bf830108c61c343c886750eb61c2c28583e2808b27941e683c71add00b60168677000202b496e8045284635ac0e58d10808b01a402e402d8cee0004056802d0bf619142fe8d43078e0f440478d3d1a8e0df43408cdd009a0112057c5f90bfa19dc93d8d94815b17e42fe9423091e305a047c02d18020f3469c40458002120c507402d8166023c02280010bf617e412d802d0b5a06a4762408f811e17ec2fc80ad0aea096c34640ad8b76023c2fd85d30bf249fc3fc859127f230740d4802d033600cc5fa408f8bfa17e4000808f25ba16ec034848b00b9023e2dd80010bf217f40478d81078e12446cc408f8bfa00042fc83d1079238ea022c5fb041e066c022406987a20f346bb405d9ae60f3c6cc404580d2083c00085fb0bf216ec04780ad008a0bb42dc81a924fe00cc96e93f900b90116107808f0b7634bc67a8045042e21e2056c5bb000217ec2fc83bb04b63604622927507fe0dbc60e408f8bf617e40474069841e17ec2fc8069011f16ec04785b924fe096c059408f84be46b43fc83bb005219c41034069811e000432180691bd602b405783c924522ff410a8bf4816717e42fe85bb01a101a604780010c8601a46f580ad078202be057821505f102be2dd8cf4815b33ac10a8d2680d333a410a8d2280c717ec2fc80e080bb2fd41e78ce8808b17ec2fc805c80870c7c326400182aa010c0319245015a0004535813f14a6132c7bc81a70e9a09d48bc8a010ae24c72021c043000205540228a6a80cf064409240459186018a021c063008601141568406808b018c0228067032202b403d813f091a01a412b8a9d096e3de2034cd7b0089019e056804500c6)))) (q (q (ReplayFast.packedGroup 6 0x4fe00e805d1af62ed47e78af30006005446684ae827711ac0004139883a005209bc317097e0342099cd1b002904c618a8297000607f432f8cee8237178c08d412d89660052094c16f0029049e10f813680f31194000402380462cc4549812700fd008e0018a9300462da400a8d7b175e12c403c40239526008c1b08bc3025a0054695884b15da182c09481ef022a3f0c18d812fa00e0002096c00302530d3c59886c1152631944d54127851e035c15286df0ea61cd435681ab0ba2005408a8bc31e3211bc6b8816e823f121491740239526008c08f870324260d84154411fa5ca289a025c0010ad20e3c2ad8791009648a40c8811f047e01bc2308df902523ac208fd2dd000215a41c7855b0f22012c08f9229032201fc0938df92016404431683c72029049e08f819124521b4c09380010ad20e3c2ad8791009601fc094c07b02c9049e9148493091a10d40af81258c4e18b405485bb25fe048e0648e48823f064491486d3000215a48478e2300de047c8529017091a0fc467381d321520d24976411fa45200042b4819125ba4fc2079d129224a126c7fa40b18146066a03ac8151b85006e08f80b11562006c52b813901762d5445081291dea27b45ac80f300e9006e08f8b550036295c19b8b5902fe0002058ca57023e2d5444f8e4d0dba1b5c370875f0cca1dac371812301763dbc05841238be6006c19b921b16b102c630681910aba06bc43b878703b6076412885a9066202c417e411f8146006a025c4630095006e5ad801b12e101d657c8075002a06ac4b8407583222be457186d713d22d6c25f83370176139c30485e50822157a00dc61d0036060c23480d9193a1e44909872f085a172c1528a5680370004025847100ea295c06b801b031236cc0c88b54805b00b4167411b805a3aa2088c02d1025032601680c8821300b427b4105805a21ba07cc02d0e2903de0168cbc81df00b448140ed805a3712073c02d07cd038e016818081c300b43a5409f805a027a06ec02d07050356016817a81a300b432440b5805a17b2059ca5127b62a12057c2b9034102b60168d12814b00b4709408f80e603fc210844a810b000413782ea80fb14f41dd4053897e0052025c08500961874013800100fa47c42b68a2f0eee014c0cc8175011e000c25f891107e24f6203ec04b0c3a021401381a900fa000424185f10c02187c3c887970ed6029400e83fb24ee03b2052c4830352180430f92270f2e1dac3c89213035217c409180ad014a3e62056cad307f6273a052c7970ed61e4490981a9035e3d0c7d186b51419023e2418e6900290216025861d09de023c0718009027647346de82e3068a02148cc911f0d6244d2047c04b011e343c00a8001090639a2047c04b108a012c0d186f880fb012c052808f0ada01f42778cfd2456199c28d861d2536000417284931c590296025807d011e18042ab839d007e4904755914108c20d8c30f408f805a012c9d5807d19863bc43bb852b011e179c2f085db117600fa047cc4b009501f6025861d004e0024295403580fa00d2025c2e70002012c05283a7090632743c892131d6e463404740a7805a3a1a052c3a7014a005480d8e68814b0e9c025901b193a1e4490980a526223d0c0018aa4814b107425e80d3014a111a025c001074e28e4016848300960c5c73490b70029012e2b5926109061e643a98607064a1f040258a4b000648bc00a404b8cd6012c547408f94ea3e0456740858002158c000856b00ad020e0f68e7f00d7199c8cc8cb080d3185c3174067851a0c8436d404d890a0002025d2610f221bbc7b1804d05e901161c88000806f00b46444015806e0124000801502ca00dc02280a3150e12142b4806f25d23a9201bc015008a012c0b280370146019c4cf819100d20e24000817f13460cdc4d084c109a24bb482d873d132901a600b890d055202342cc859d2426268c49487030ab1019e022804b006e019c00080d703224b6c62a406781ae005c051808f052e019c62a800080cf035c2fb86950cd21a9c3aa87070ba204dc7a78353022a313450d404b8096254c56b80d708de01a2025c0371fda4bb40e14037802a25cc00a8a59008a028c5ae803716c216640334037802a25cc00a80371566296412b8b52806f0054022833716be18dc0518b5d14b2064409489ef00962bec14b81fd062a321c67780370b56049c0c18f5301be0574786404b81462d740c88ae30dbe1d4c5a98f7912e5011600a88cf009629645b1806b01062d74022830108c627bc3c8921316a602148848afa810b01146c884288107005452c922d030613bc67e80010312120c64e85870f221e3c55992130e720a8c5a9811f2386172c9068b5e80d7005452c922d03060b9c5b081a908c61e443aa83fb0b3227bc5ae800900aa4dec6618e9f03120722025c06b00ba012c5958a8d0002020c053916f15ce02145108bbd26fe3d3c235813710ce1372053c2cb1519020e46781e3177901ae041805d00962cac00a88cf17aa031c510859b00d5020e02e8a8d179e020c5ea8599014e2ea406f8246814f233c02e801501062f3c5ea85990452012c595902b1df9020e02e8bcf00962cac0418a21010a2b9c4258bbc810b0a5c6a28bbc8107017400a88cf0b3a01ae13c822880bb3ddc0004055818e09c2025c055151a01740258c2508da01d451b405d8352) (q (ReplayFast.packedGroup 6 0x42401f40af98223542020c03300fe057c0b181590302203c265813b0f661ed4377873b233a4722019ccb303de02bc01180f5045604dc0cb8057028205ec0198040828304dc33883db23a605b207ac0230be601fc0e9815e815f008c0d88153028203d40b38197015e015a07ac1410006008c07a814a8283050418f807f0296006c001802303ea2514571803f0dae47ac9ed814e8283052c0a98167032e015c0a0803f0ce2053c0c283db0276331a0a0c0031dea008a057c15302ce182c05784cd025d02be0a581670c1601fc0b080230be604640578109027f0b1c01f40af82ce182c01185f30986326c90e8599015d04660a58139098217cc0948175098605b490e8599007d03d60fa894525d600fc08c814e80ff01fc0a5814526f635ec07a861914da04fc01f40f581ea01fc0a5937b004616745e88d7b028200fc33883db02da063c2638f3e8283052c0a2807f26f604fe0198023036246fa07ac14b028a01fc07a8137028247c47f3813b0312333c126813e8283052c0a280f50bee04dc03f8d7b028205440bd86710e7e05b20a8c14b028a03d40198820829f130409c814982da050c084c16d01f501fe0a7807f09aa042203fc07f1b4a052a084c14b00fe04242a94117832e0d7a084c14b00fe042428d8186821301fc3e6814a81f704e40ff407f829605140cd803300fe15d412d806f04a9017608c805c807b05b42778053007a1482077d1331fee126c89740ed898a02ea06ec19103b9030606e8f8880bb131c0ca82f70b860172057c671007d026606093ec80d33d840348f5723323d640e192291b7d01a60d783bb1eb100160f980a3000a01a421a843d019d01a60f9887f00d1001696e855703e601a491480050252026405784c102ca088c08b409987e21e02002c1f3073e155c0348615000a04ac04c40af83e60e7c2ab80690c2a48a4002824b01de0266057807b022e43bc21a843d005e03b47a983f1014e039c04c80a901c2141a077d22902520fc407780fb0386414c24d8fdc81f7379c24d8e0681df382c0e19056815f155c0f980690c2a18bc825843d07e202bc0ba89c903fd02be0f9855700d21854317922925ba0594230904b073e001405781150256080c0a880fb072e03bc015819f023a394c0d88d7904f503ee034814903e502be0f980690aae185411d862f24520fc496e92ff0882412c1cf8781040a0b840028557015e03bc08480fb1be908160f9806925ba0014101cd7f015507ae88381c303d507fe062812c83eb008c0c88003006507ce1ce81ef8362008a034c069073a096a034c06903d306dc0d880bb0146269c12b8a8e80d306dc03480a303c501a62ab80bb00d2118487781b10146269c5b28a8f099613843a787510eae484c34b87091c95079609c80c5088d078e0db81b115d10766265813b09b907560b6800c83a7000c07a802724d100061ea8000839f0f5c00041cd87b200020e5c3c3000107261e3800083870f2400041b9879a0002037c06f000106de2b18000836315a400041af878200020d5c3cf000106a623f800083470efc00041a188e600020cbc3a90001005625a801482eb12e400a416d87da0052090c1210029055e1f48014823f12a400a40c5897a005205ec639002902ce30584ce805b004c7014009903a09b4016400382a605640018bd1029e009c3aa87b302be0c7c981816280070024013814f01d2000c0af8cad00860562004c02709de002405e8c4b02ea32b442c4027817a05d426d803b029e03d42ce8023018a15b402b8609004e05d43a7874d0e8245e432885a11fc2337c00a80b307b635ec4188156818b00ec0a780f50b3a008c0139001018a029c059403b82be00ec07a8175118a02f692380008077057c0a98159065e058a013c16d007e166c2cc80f5004600ec0a78003004e00240598387017a109414d8c7b00ad02ce00a80b300021d043a7811f00fd065625087490e8e1bdc3dc8afc82eb132c0b140c78bee3f9c0c28175273a4a82001c03f018e008c5e885990eaa1d3c001801520563d6c917419381ca059475b8f1c831740f4316905482ff0d74000417d938249a452d41778012094a0b9c0d502ed05560cd8e4882a740ac0c5814f828a052e000807f092a49ec974817301ca01bc6e341458efa13440be831719ce4ba4395404783c6000201fc047007e40ac0a94047808e05540a2831f02fe007201fc03f000211ac0a7403f808e05540a58153003a17dc7ef80d3007e05ec8eb814e82ff319403f415382a605fc76d814e82ff05fc00e405d8f661952011c05d004502ce02e80b2831f017456f418b80ba089205ec05d0179061602e936080ff017403f405780ba015a019c05d0065060602e868e82ff01747e7417d80ba4dfa0bdc05d17b505d602e934082e701745ef416f80ba4cba0b6c05d10a5059e02e8b2282c70174542416180ba2c0a0afc05d14c1056602e8a5082af017453d415580ba2db20a9c05d1769053e02e8bc8829b01744fa414b80ba28aa0a2c05d166d050602e89e6827f01744ed413780ba286207ac05d138d011e02e801d008e2cdc09b801505964862023c05d1af62ed400e80f500ba2bcc09b8015003a48c408a804700fd04de31c813700ba04fc59b805d003a01fc14780d7054a1b7c3a98f79179104fe02e813f24620454515807f003a035c2e88cff0d51) (ReplayFast.packedGroup 6 0x1c699413f800e37da09bc0070ff904d6186800080db001c0364131800e4e3a097c007242904ae0038c6a8247412c0004119894a000208bc6350001043e0038318820f18bc00040fd8c52000207cc617000103d630a800081e7001c5b340ef800e060a074c0070689039e003815c81c3001c4ba40d5800e25da066c00714b9031e0038a5a816318cc00040ad800e26da02ac50500a9029e00382e08147001c00081b10146296a00dc007003502960038164812b06a402281cc8087000430a8001000e0d142ab86290016025435e86850136010a035c00108c205fc2ab862d03163a940e5903a80d313040354047a4524af409940438002001c0518043099604ec0348571066e059400e804925d23de43a69179140216842de8275008e069c5204069800e0004021813b01460eec0348a5d14b606c40cb816503164162034c001008604ec265860b014613040ec8a8b20d21d3c3a8874d06360c8c18f87410e7645e450080690b462a3c526807b006e49da034c5a1098200740568069027205b40ba85950b22362c18285e90bb6153451640698c1645a408b81691479010e00080070146130400d8a7f00f617cc4de8037148e4dc4021831f0e061664177814f0039011e470806f17e100b60168047000e060c425813b03b223e43a6875706362a7c8bc870914021684003800103064b941ab89cf04ea028c55b85bd159e155c03440978aba08aa040c11325a64dc2023c001000e00b40c1813b01ca05942468f1d1992028c0c9860b008e0cbc26585991f7a2fe409a8d64805b00b4040408585020002040c10f000100b60038183005a281403dd10b257100b60168b9f0b3206c44328a7080d32b4c77a8a32805b000419b8069005900be0988f530d1100b60038183159629c40178191275e2c4c09a802d006d01a6003818310fa1c0c9098e4d14e10186022813c806b30d4790402f8c12182c05d402d898e014a003c001033a00bc0168006805f0004034807b00c218b416f800725ba00bc01a80810152080a040c00100c201ec00382df0c5a01a496e802f006a48a4002869f0c5610d40708081015501a60038069005b0ffc01640818002001c050807b00c248a4316862b087a10d4002869f180e02041b280fc81031ddc06a8ddc80d3000403082df00f6001c914862d0c5610f421a839d0336001434f80e701f203f2030c00707fe01a4016c00100f6001c21e898f062e028c1438061014e00b2034c06900fb4bfc00040698002001c03d922900ee001421a80a3033601a431385bb00fa0dc40048e4880fb000403d8007245210d475a812280d3000403d819b000e110487780691cca423c02f81071be64112003d2e9000201f403d80070c5a01dc2b880811d6a028c2dd84c11e1602740cd93b304ce07047244081800201ec003862d06e60214000808100f6001c316837300fa04cc11d80a30b761eac6d0808f1e0a017c263908c8103000403d80070c5a15c42dd8371103a0202042c0b1000101f6000807b00fa3ad4003843f086e06ec05b862d00ee3c2c055877f024901f600080070ae202dc03e81bf0103000403d862d014616ec1b9815480fb000403d80070c5a06ec2dd81c50f5602aa003d2e9000201ec87780070bb6185431588b300fa191c8e6836d033619f203ec07d0109001e0008631000e0d9c323807f84de05fa003c00121de339c31b80bd0256001c11d81d70f0101f600080a303d2078a01dc03b01e5015e06d81b505e5015628180cc809f014c0ba40419cb2446c0e481b9222e466488a403f8ae2000201ece5921060744879403b9be2072c0774033a13a428c0e492e91c4100c643f8000804f028c0004023800221fc00085dd0c5e008c00080130bce178c2ee807b02ca020433c8c8b098211341ff804d0431008e6da85e709820b5c04b8403089a450402785bb04ca013469f4003896e136a000c003000203a40a54003800201fc001814b02be17dc0a6801b26f6008c02b84cd0476065c0188033007d000e00180238002052c1ce803d018a02f403f80550149000e000814b00060e740138023098e09e47ef80d306ae454c3838461075900ce000814b00fe14ac03e82e92265008e0a581370c161334000937b00ae076409d87510e76045a001c0030002052c1ce807f00aa131c00c8189007624342fb80d30eaa454c3a782ae800701fc000800302ce05643058417099a17dc950918f243a16841ed816f19be031a001c31f0006058c2fb864c80070c7c68c40018006000426380330046010409d81d91fca28f2020c5f3026e16748fe400382a6000c02080f5063e059a07ac001098e00cc20b860b02763dec0ec40418002131c019807f00361e540b084170c160acc22e400380fe054c0008003003634640b0400382a60004263800300ba059a001c60b025d0006001814b000240ac09c84c1029205ea001c14b000240ac07a81390982008c2f980470a2204da000c0010232000c0204119829e052a000c07f0296130401980230be604640c2816102ce04ec0ec860b10b21d3c3a887570b32484c38d873b0e1200fc22e919d06ae05b433885c10546096c1c781d10001046603f814b0046046418f801b027e053c01f413f8be61664023411980fe008c2f9814b0232182c00d814f027d04662f9814b023204549eb86f70f7618f432a85990986))) (q (ReplayFast.packedGroup 6 0x179c272804b132e342c1c7804508722622025c28f07b617dc059816c8073012c0ef8049004e006c01c84a68097012414780270c6e00a429281970776014c0708191009603bc09d8ce70462426a029c1df21e2012201dc297085233bc0fe8037063604542ca92fb023d007e0cb81a11cfd0026013801f0b46007400480010aae014c01d813710c9014e037819b003a00a4512807d031a13040f68bc10342387a01dc06f003a06441bb80d71e6e1a5408981a1142d007e2d1801d001224bc01380971351002600485a3003a000401580290aae1494974801f01aa009c4d4803b0c9e0c7c0468297006e3eac7188053022a314c5f5403b814a413470083530372156c381401f80760004004801e8077149400492e90b460074037806900ca069401d8d8b032e3454013806f0002155c2d18075063e040c0c880f280eb168c5904069800200a4032852f009a38ca032c0010052149402680c2803f01bc01492e9009a39b2004c0010052168c29285a1007a007c0328075098201a401b808d164201bc0d0800880d3000401485a10b460c6c01e801f00ca01d426081ed0a4a01a4013801d033601dc03780831dda063451240839c1e14bc70d40758056155c03a407d80de00a45d68a250352036c0c68f2d257a387a03bc0d500ee26a203ac027003a01d44d48991008a359404d4075804e007403a8b2f163201ee273804501b614ea03ac06f0c764ba400e852501ca314c03a809f0ccd01de0d6892e80cb000401385a3003a00a42ab860900ca0354079806f09ce06440818ae30a5e1b7436b875f0e3a17942878411071e10e409581ce80cb009c00e831b18ca1d944d440018026168400092e90a4a016c0db813500ca0244749803d0c9e39c2032c001036e1684292805b00de01dc2d085bd004e066c02f815f04c2019203bc013026a1684292805b01f2041c0fd884f210a123426381088003004c07c8107004e168c29285a1003a06dc974869f000201bc4d481910776266c0cb909f00ee191c673848c800316842d180010026149497481b7003a009c1dd8e830122065c01d803d1b162f047388377063e285c68a8b2080ef009c0cd82f101a101b60cb915680cb41b4297909e800314941dd801b032e06dc2d180010036035409a85448003006c0cb81b70a4a01bc0d083bb25d20002027c1970035012e02284e700f2104a000c1590001010e0aa800080830b04000403d8576000201dc2b9000100ae07e8000805326b40004025857a000200fc2b70001005600092bd087613041f8919b00ca013c3c082b501a1004e0538000802337e480a81b9201d00260cb8082800f004400480e502ca0294013820f03363c34972807b031a1c0c00386a7024d004600480ef001601240c680cb0035002e07788a900350026021800902a235942cd816524d100263d4802711263ada000c07d002203e4004848d25d201dc0098001086a002c05080a901920e5c1cf802b1b9a0b62005c00b00220004004848d086a03e497480770a0210f40b9801f01a20a840738f0507e2005200fc04b0091005600881490b6a03e407f8111003e165405581f70402043a000c00907764ba42468015191607e4094803b00020fcc047400180224ba400483bb002a07e4645848d025200ec01280770292002c28080f907e605cc000401580224ba403b801526ea481c0a2401580224ba403b80f9004a041414b800902921234005850100520314099801502e600040754029804a00440a485bb0b6a0eec974807701f200a406490fd008203b2014c0091d6a01aa012c013002200241dd92e9091a179c20f8139023608ec0de826500da225a009c011029216d400483bb25d201dc24680f90026009401482990416038c6c581b3086610d409c83e501a208ec0368145007a004417f8fa480db322c01ec1d70075002e013803d00da265c0cb84cb015e002c1dd913280170024246801101f208ec9ba83bb0272031402380c902e639747f8800a815f355c90380ae80db0024246801101f201b411d9375017a04e406492071f2901b6004848d007a118403684c7036e01bc02380a502b901b6974806f1cc500f605d89a7099601bc01e92e92336398a01ed2e91bfd00d60f58034802300f48b0807d004e04049b98f53069a009c01e81011ea6004403e93731ed500f6974807d001202c4052803d07621104333806a807b009c03e80b102960294782803d03362ca403680e9207100f601e8e490b7619f201ec0a51e0a0124013807d103a3db47a3803d029a064480540f181be28ea058c48d0011010e09f835101dd00260b780088083002c0f8816b0a5e3fba004d2e902d200c41dd8167016217741fe83f1028604b400484c51cc6072489940098062045c0b483bb02ce0ff405885dd11a2111c06983ff071e03e401380091e8e066c01b80428013006c03b8e491b16002425680f100820c844e84169806205a40b7c5bb022d05a605880f925d24df47a38e6082cf059c72e81b92245059e0d181c91cb5058e0cd816282cb17d4016416380be058a019c0270336131c02f803282c73e7c69f81c9034638620b0c03100d1001e003817c824b001c0c94001824a00020afc00702f10576752800082b309f40004155844e00020a9c007049d054619b8000829b001c4fb414b800e376a0a4d0730001051616680008283) (q (ReplayFast.packedGroup 6 0x11400787a90279002e001802d0062118401f80a5001e011400580df00aa09ca005c00f01be000c0728f20800f000c00780ef000e01140d88170800f0384001800a8003000c00080ef001a003c01380e103520042000c003004e00b400780df001a0004909872f054a172c00b842c8003000430487b30ca60c7c0018027005a001c0068525001e004c00a8017835201e44cb40158636005c00a808c802f000c008802c800f000c006800f004e00b4003883e802301bc02b40078006001a006c00d001e037c007855d09ce011429d400f800600440078027151e123401840118006003c0138a7514fe00046b6400f800606c400b8011009201bc00c800f137629dc00d8f6e801f0064024806f008a06a4007869a80373d9c03140198026012403781b1002e0064001804914ee01140d480110a0231c400e802f0f52020452640198006004c024806f002206c400c831b063e00b40018049008a06a4638801d08522fe434d4019800600040d88d610f6a1c6c024806f012a00b200bc1b1009201bc01f80a525d23832008c011004e031a008c003014603bc0228011015a16740a085130ec21c7c024806f0129004601380c70032054406686090002007c00880030052005c07740118006031c0a880cd0aba139c077801100421ccc3af876b0a1e14cc0e3804901ca4ba406c8dc88023000c077801b0776004200fc003008a03ba00cc003018e00740d880ef008a142c3b08735004200c4066812f003d005e00c80490b6e4ba400b4021800603bc23090eb0035007e00180c7036203bc022850b0eb21bfc2748609009e14c200cc003018e03bc024801925d2000c2ae8525008a01bc73d8c1507fe2a6200cc0290006012407781a90a4a006c072819701b20eec7b4401780de06a47484015862a010a008c07900d9003e001800707550036001802c800b06c40304003801a001400184c1006e04c2006c0050142005c007801501ea0044001863b02a2255c2a1809d01ee0a7c2de811d016a120455040058982004400b844b07fe0054007922904de000c26b8151001a03ec05280050069005e95e800f002a03d40838441014a10fc03f4015802a004495e9229013900161ef80a50022003c04c8005089500561dd8015047602940078017000b001400f4017814a003c0bf4015802e0044062801502ea000c0a7815706050056001812109ad0046052800f0bba041c219812325d201fa007c00f00520582007c0a5004202dc0018013052e008c014800f004a0104645807323764d141888fab015201440a98fc90032058c69f81a100e20042007c039004202dc26b800f0bce108469b8ca1002600542dd8003052e008c01484c1006200dc019804d1a7e00f413283b2801f004c05b802b00060a5c31d80290182003c2608119088a14541f88031015616d46d384fe8073008405b800300260a5c015802901520d0416e80310379008601180290982000c0f280390076051c64580930cf2008201dc0a500521304226800300260a5c01c83411f561a0c3ef80230076010405c403b8006004c1a080a9052e00ac0ad82dd19220544085403980521304223842103ca008c00180ff01ce19e411d8021806e00ca007c0030026008c04480210116003c04380a106b6464c0cc81bb01ce00f405c4023805202fa00bc00303aa03ea00ac0c5027200a473e801703c9000e0528003002a4ba402c806a802b029400180150052001411d801f898e417a00ac0470272031400180a5002a033c0a187f900d500560238003014a03ec3fc83f100d5000e052801301f2130408381ed0b760054001813903ca111473e80cf002f33ec0944003800601bc70440038476023402484c71d1a444c0e88002802b013409d9245011a006c18f805d0036079406980168013064403340018012000401580290109002600085570a4a16840048023003e009c974819b00b60054024805f0072020c70d81a5032e068c0ed86b90ab6265a01cc19b0372072484b85bb1f3e362c1f88594802b168429280090046007c02d8027033606840388039021a06e40e48f2b212e404400a87e0807300040118009003e009c0d080710b42149402d819b25d200a4041803d0082385c6f7864f2336388200fc0230012000401485250b42007c01392e900be066c70f803900b6426a01cc0290a4a16842978197039641ac84c8d8b117a0ffc83f8ed3124d007e0118009000216849748027033600a40378e1f0a4a016c00f8070804714941dd85a100020024011803b25d200e4014806f009a39fc2978e33007a39b418f801a80774ba401c80290a4a00ea011c5a10a4a00040048039004600a4974803b877601bc00f40238b42000400480390046009c53f8b1d00de00dc260804d00ae2e6a011c5a10002002401c80290aae012c0f08c75148e00ec03d8b13098207b4011404b8b42000400480390052155c2f3804b0b2a07f401dc4e700a6291c01d853b1626034c60d404b8bd2179c01c802907b6163c029804b148e33bc01b8115023e130402685ef14e1014e013838f008a10e40178b12809700a42ab803b0096130422380d30135012e0fd855716260c54037855b02ee1ae413a80dc8077036c04d4039804e00e4046829719de00dc0fe803b022a13042ca898911a20f6c08f8997008a17ba01cc049004e00a401c85930b2a) (ReplayFast.packedGroup 2 0x2700060394002802d001e00040038125014a00a406f8f21103210c40d592e91b71001e23081a90062269a002c003000e002c0168045000a118401480a500060004016800f0f5203940f380551e410016004800301f200040168005001d0026083855700190016002800901e100360018001005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39127 : (runProg 6 (evenMask 217) (s39127,get4 s39127 0) p39127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h30 h48 h63 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39127 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4207 u100 100),Z7385,(R u1 Z12 1)⟩,⟨Z1064,(R Z5254 u100 100),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5986,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6784 u16 16),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4391,Z7520,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R (R Z5385 u90 90) u107 107),Z1210,Z1210⟩,⟨Z2258,Z6224,Z2258,Z2258⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4643,(R Z7696 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1478,Z5517,Z1478,Z1478⟩,⟨Z2560,(R Z6409 u28 28),Z2560,Z2560⟩,⟨Z3614,Z7047,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4843 u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R (R Z5676 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6646,Z2735,Z2735⟩,⟨Z3830,Z7182,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4256 u90 90),(R Z7416 u16 16),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),Z5290,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),Z6028,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6803,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4436 u107 107),Z7555,(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),(R Z5422 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6280,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩,⟨⟨Z641,(R Z4770 u76 76),(R Z7740 u28 28),Z641⟩,⟨(R u63 Z1560 63),(R Z5555 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2611 u118 118),Z6460,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3661,(R Z7080 u16 16),Z3661,Z3661⟩⟩,⟨⟨(R Z915 u90 90),(R Z4878 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1757 102),(R Z5759 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2825,Z6708,Z2825,Z2825⟩,⟨Z3873,(R Z7217 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4291 u90 90),(R (R Z7449 u16 16) u28 28),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),(R Z5327 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2177,Z6088,Z2177,Z2177⟩,⟨(R u126 Z3199 126),Z6822,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4559,(R Z7590 u28 28),(R u65 Z418 65)⟩,⟨Z1375,(R Z5446 u100 100),Z1375,Z1375⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6322 u16 16),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3521,(R Z6933 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4793 u76 76) u90 90),(R Z7767 u28 28),(R u7 Z722 7)⟩,⟨Z1591,(R Z5593 u100 100),Z1591,Z1591⟩,⟨Z2647,Z6512,Z2647,Z2647⟩,⟨Z3735,Z7106,Z3735,Z3735⟩⟩,⟨⟨(R Z968 u84 84),(R Z5202 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1821,(R Z5803 u107 107),Z1821,Z1821⟩,⟨(R u57 Z2936 57),Z6739,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3984 u76 76),Z7262,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4339,Z7490,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5350 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3326,(R Z6844 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4602 u107 107),Z7627,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5482,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64),(R Z6362 u28 28),(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64)⟩,⟨Z3570,(R Z6982 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R Z4817 u76 76) u107 107),Z7852,(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨Z1638,Z5628,Z1638,Z1638⟩,⟨(R u20 Z2675 20),Z6576,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3782,(R Z7135 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z1025,Z5227,Z1025,Z1025⟩,⟨(R Z1893 u38 38),Z5906,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2958 121),Z6760,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4028 u76 76),(R Z7303 u16 16),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4219 u107 107),(R Z7399 u16 16),(R u1 Z17 1)⟩,⟨Z1073,Z5271,Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6789 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4402,(R Z7525 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5392 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2262,Z6240,Z2262,Z2262⟩,⟨Z3390,Z6872,Z3390,Z3390⟩⟩,⟨⟨Z550,Z4680,Z7712,Z550⟩,⟨Z1495,(R Z5524 u100 100),Z1495,Z1495⟩,⟨Z2579,Z6420,Z2579,Z2579⟩,⟨Z3619,Z7062,Z3619,Z3619⟩⟩,⟨⟨Z864,(R (R Z4859 u76 76) u107 107),Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z5683 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2744 u61 61),Z6658,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3839,(R Z7190 u16 16),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4264 u90 90),(R Z7421 u16 16),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),Z5305,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z6040,Z2136,Z2136⟩,⟨Z3106,(R Z6808 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z330 71),Z4464,Z7564,(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5427,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2330,Z6292,Z2330,Z2330⟩,⟨Z3454,Z6893,Z3454,Z3454⟩⟩,⟨⟨(R Z649 u78 78),(R Z4776 u76 76),(R Z7745 u28 28),(R Z649 u78 78)⟩,⟨(R u63 Z1566 63),Z5562,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2620,Z6468,Z2620,Z2620⟩,⟨Z3668,Z7087,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z919 20),(R Z4890 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1773,Z5766,Z1773,Z1773⟩,⟨(R u63 Z2842 63),Z6714,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3877,Z7224,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4296 u90 90),(R Z7454 u16 16),(R u65 Z66 65)⟩,⟨Z1129,(R Z5332 u90 90),Z1129,Z1129⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6829 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4571,(R Z7595 u28 28),(R u65 Z427 65)⟩,⟨Z1379,(R Z5452 u100 100),Z1379,Z1379⟩,⟨(R u48 Z2406 48),(R Z6333 u16 16),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3527,(R Z6940 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R Z4799 u76 76),Z7799,(R u71 Z736 71)⟩,⟨(R Z1603 u127 127),Z5609,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2658,Z6528,Z2658,Z2658⟩,⟨Z3741,(R Z7118 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u20 Z974 20),Z5208,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1828,(R Z5812 u107 107),Z1828,Z1828⟩,⟨(R u57 Z2946 57),Z6746,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3996 u76 76),Z7279,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4352,Z7495,Z141⟩,⟨(R u71 Z1169 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,Z6172,Z2246,Z2246⟩,⟨Z3337,Z6849,Z3337,Z3337⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4607 u107 107),(R Z7633 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5494,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6370,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3577,(R Z6999 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z814 1),(R Z4822 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,Z5641,Z1646,Z1646⟩,⟨(R u20 Z2682 20),Z6594,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3787,Z7154,Z3787,Z3787⟩⟩,⟨⟨Z1038,(R Z5235 u100 100),Z1038,Z1038⟩,⟨(R u102 Z1902 102),Z5958,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2962 121),Z6765,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4035 u76 76),Z7314,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4235,(R Z7404 u16 16),(R u65 Z21 65)⟩,⟨Z1077,(R Z5277 u107 107),Z1077,Z1077⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6794,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z261 14),Z4407,(R Z7530 u28 28),(R u14 Z261 14)⟩,⟨(R u57 Z1244 57),(R Z5404 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6252,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3428,Z6880,Z3428,Z3428⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4696,Z7720,(R (R Z571 u16 16) u28 28)⟩,⟨Z1499,(R Z5530 u100 100),Z1499,Z1499⟩,⟨Z2585,Z6434,Z2585,Z2585⟩,⟨Z3645,(R Z7070 u16 16),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z879 20),(R Z4864 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1726,(R Z5696 u100 100),Z1726,Z1726⟩,⟨(R Z2766 u118 118),Z6668,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3859,(R Z7196 u16 16),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4274 u90 90),(R Z7437 u16 16),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5315 u90 90) u100 100),Z1107,Z1107⟩,⟨(R Z2162 u46 46),Z6056,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3119 u128 128),Z6812,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4480 u100 100) u107 107),Z7576,(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5434 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z6304 u16 16),Z2339,Z2339⟩,⟨Z3500,Z6898,Z3500,Z3500⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4782 u76 76),(R Z7750 u28 28),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u63 Z1572 63),Z5575,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2634,Z6488,Z2634,Z2634⟩,⟨Z3710,Z7095,Z3710,Z3710⟩⟩,⟨⟨Z943,(R Z4899 u76 76),Z943,Z943⟩,⟨Z1788,Z5779,Z1788,Z1788⟩,⟨(R u120 Z2858 120),Z6722,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3881,Z7242,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4307 u90 90),(R Z7466 u16 16),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5338 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6114,Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6833,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4582,Z7608,Z436⟩,⟨Z1386,Z5468,Z1386,Z1386⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R Z6344 u16 16),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3534,(R Z6949 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4804 u76 76) u107 107),Z7814,(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2663,(R Z6544 u28 28),Z2663,Z2663⟩,⟨Z3760,Z7124,Z3760,Z3760⟩⟩,⟨⟨(R u20 Z982 20),(R Z5213 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1838,Z5828,Z1838,Z1838⟩,⟨(R u121 Z2950 121),Z6750,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4011 u76 76),Z7290,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4371,(R Z7502 u28 28),Z163⟩,⟨(R u71 Z1175 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,Z6184,Z2250,Z2250⟩,⟨Z3353,Z6854,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4616 u107 107),(R Z7650 u28 28),Z514⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6390,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7025,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4829 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1657 u128 128),(R Z5664 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2697 120),Z6604,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3805,Z7167,Z3805,Z3805⟩⟩,⟨⟨Z1047,Z5241,Z1047,Z1047⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5969 u16 16),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4044 u76 76),Z7337,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R Z7410 u16 16),(R u65 Z25 65)⟩,⟨Z1086,(R Z5283 u107 107),Z1086,Z1086⟩,⟨(R u57 Z2100 57),Z6016,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z6798,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4423 u100 100),Z7542,(R (R Z294 u72 72) u78 78)⟩,⟨(R u121 Z1276 121),(R Z5413 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,Z6264,Z2306,Z2306⟩,⟨Z3437,Z6885,Z3437,Z3437⟩⟩,⟨⟨(R u14 Z609 14),Z4715,(R Z7735 u28 28),(R u14 Z609 14)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5547,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2596,Z6446,Z2596,Z2596⟩,⟨Z3653,(R Z7075 u16 16),Z3653,Z3653⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4871 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1744 102),(R Z5753 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 Z2777 62),Z6694,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,Z7202,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4280 u90 90) u107 107),(R (R Z7444 u16 16) u28 28),(R u1 Z41 1)⟩,⟨Z1114,(R Z5321 u90 90),Z1114,Z1114⟩,⟨Z2169,Z6068,Z2169,Z2169⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6817,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4507 u100 100),Z7584,(R u1 Z398 1)⟩,⟨Z1369,Z5439,Z1369,Z1369⟩,⟨Z2346,(R Z6314 u16 16),Z2346,Z2346⟩,⟨Z3509,Z6911,Z3509,Z3509⟩⟩,⟨⟨Z705,(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z7757 u28 28),Z705⟩,⟨Z1582,(R Z5588 u100 100),Z1582,Z1582⟩,⟨Z2642,Z6502,Z2642,Z2642⟩,⟨Z3716,Z7100,Z3716,Z3716⟩⟩,⟨⟨Z961,(R (R Z5196 u90 90) u100 100),Z961,Z961⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5791 u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6733 u16 16),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3885,(R Z7253 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4324 u100 100),(R Z7472 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5344 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z6134,Z2207,Z2207⟩,⟨Z3319,(R Z6839 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z453 14),(R Z4591 u107 107),Z7616,(R u14 Z453 14)⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6354,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3564,Z6965,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z4811 u76 76),Z7829,(R u71 Z751 71)⟩,⟨Z1633,(R Z5621 u107 107),Z1633,Z1633⟩,⟨Z2668,(R Z6562 u28 28),Z2668,Z2668⟩,⟨Z3775,(R Z7130 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5218,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1844 u40 40),Z5855,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2954 121),(R Z6754 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7296 u16 16),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4384,Z7513,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1193 20),(R Z5378 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u48 Z2254 48),(R Z6196 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,Z6859,Z3375,Z3375⟩⟩,⟨⟨Z519,Z4631,(R Z7691 u28 28),Z519⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5512 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z7040,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z845 65),(R Z4836 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5670 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2720,Z6628,Z2720,Z2720⟩,⟨Z3820,Z7174,Z3820,Z3820⟩⟩,⟨⟨Z1054,(R (R Z5249 u100 100) u107 107),Z1054,Z1054⟩,⟨(R u102 Z1957 102),Z5977,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6779 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4197,(R Z7356 u28 28),Z4197,Z4197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4208 u100 100),Z7386,(R u1 Z14 1)⟩,⟨Z1067,(R Z5256 u100 100),Z1067,Z1067⟩,⟨(R (R u102 Z1975 102) u118 118),Z5988,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6785 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4392,(R Z7522 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5386 u90 90) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2259 48),Z6228,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,Z6867,Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4644,Z7699,(R (R Z544 u76 76) u107 107)⟩,⟨Z1479,Z5519,Z1479,Z1479⟩,⟨Z2572,(R Z6410 u28 28),Z2572,Z2572⟩,⟨Z3615,Z7050,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4844 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R (R Z5678 u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2740 u61 61),Z6648,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3833,Z7185,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4259 u90 90),(R Z7417 u16 16),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),Z5298,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6030,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6804,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4439,Z7561,(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5423,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6281,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,Z6890,Z3447,Z3447⟩⟩,⟨⟨Z644,(R (R Z4772 u76 76) u100 100),(R Z7741 u28 28),Z644⟩,⟨(R u63 Z1562 63),(R Z5557 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2612 u118 118),Z6462,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3663,(R Z7081 u16 16),Z3663,Z3663⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4879 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1758,Z5762,Z1758,Z1758⟩,⟨(R u63 Z2836 63),Z6710,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3874,Z7219,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4292 u90 90),(R (R Z7450 u16 16) u28 28),(R u65 Z63 65)⟩,⟨(R Z1126 u118 118),(R (R Z5328 u90 90) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z6823,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4566,(R Z7591 u28 28),(R u65 Z421 65)⟩,⟨Z1376,(R Z5448 u100 100),Z1376,Z1376⟩,⟨Z2401,(R Z6324 u16 16),Z2401,Z2401⟩,⟨Z3522,(R Z6934 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4794 u76 76) u90 90),(R Z7768 u28 28),(R u7 Z723 7)⟩,⟨Z1600,(R Z5594 u100 100),Z1600,Z1600⟩,⟨Z2649,Z6518,Z2649,Z2649⟩,⟨Z3737,Z7107,Z3737,Z3737⟩⟩,⟨⟨Z969,(R Z5203 u90 90),Z969,Z969⟩,⟨Z1822,(R Z5805 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z6741,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7266,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4340,(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5353 u90 90) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2243 48),Z6158,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z6845 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4603 u107 107),Z7628,(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5483,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64),(R Z6364 u28 28),(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64)⟩,⟨Z3572,Z6986,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z4818 u76 76),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1640,Z5630,Z1640,Z1640⟩,⟨(R u20 Z2676 20),Z6580,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3783,Z7139,Z3783,Z3783⟩⟩,⟨⟨Z1028,Z5229,Z1028,Z1028⟩,⟨(R Z1894 u38 38),Z5918,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2959 121),Z6761,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4030 u76 76),(R Z7305 u16 16),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4220 u107 107),(R (R Z7401 u16 16) u28 28),(R u1 Z18 1)⟩,⟨Z1074,Z5272,Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6790 u16 16),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4403,(R Z7527 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5393 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6244,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3424,Z6873,Z3424,Z3424⟩⟩,⟨⟨Z555,Z4687,Z7714,Z555⟩,⟨Z1496,(R Z5526 u100 100),Z1496,Z1496⟩,⟨Z2581,Z6422,Z2581,Z2581⟩,⟨Z3620,Z7065,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z866 20),(R Z4860 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u65 Z1703 65),(R Z5685 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2745 u61 61),Z6660,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3840,(R Z7191 u16 16),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4266 u90 90) u100 100),(R Z7427 u16 16),(R u65 Z34 65)⟩,⟨Z1103,Z5308,Z1103,Z1103⟩,⟨(R Z2157 u46 46),(R Z6044 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3107,Z6809,Z3107,Z3107⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z4477 u100 100) u107 107),Z7565,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨Z2332,(R Z6296 u16 16),Z2332,Z2332⟩,⟨Z3455,Z6894,Z3455,Z3455⟩⟩,⟨⟨(R Z650 u78 78),(R Z4778 u76 76),(R Z7746 u28 28),(R Z650 u78 78)⟩,⟨(R u63 Z1568 63),Z5564,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2623,Z6472,Z2623,Z2623⟩,⟨Z3670,Z7088,Z3670,Z3670⟩⟩,⟨⟨(R u20 Z921 20),(R Z4892 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1777,Z5774,Z1777,Z1777⟩,⟨(R Z2848 u56 56),Z6715,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3878,(R Z7228 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4298 u90 90),(R Z7455 u16 16),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5334 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨(R u63 Z3229 63),Z6830,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4572,(R Z7596 u28 28),(R u65 Z428 65)⟩,⟨Z1381,(R Z5464 u107 107),Z1381,Z1381⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6334 u16 16),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3530,(R Z6942 u16 16),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R Z4800 u76 76),Z7801,(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z5611,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2660,Z6532,Z2660,Z2660⟩,⟨Z3756,Z7120,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z976 20),Z5209,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1832,Z5823,Z1832,Z1832⟩,⟨(R u57 Z2947 57),Z6747,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3999 u76 76),Z7281,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4354,Z7497,(R u20 Z158 20)⟩,⟨(R u71 Z1171 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2247 48),(R Z6174 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3339,Z6850,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4608 u107 107),Z7637,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6374,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7000 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R Z4824 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z5645,Z1649,Z1649⟩,⟨(R u20 Z2686 20),Z6596,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3789,Z7155,Z3789,Z3789⟩⟩,⟨⟨Z1041,Z5237,Z1041,Z1041⟩,⟨(R u102 Z1903 102),Z5960,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2963 121),Z6766,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4036 u76 76),(R Z7322 u28 28),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,(R Z7405 u16 16),(R u65 Z22 65)⟩,⟨Z1079,(R Z5279 u107 107),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6006,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z264 14),Z4408,Z7533,(R u14 Z264 14)⟩,⟨(R u57 Z1245 57),(R Z5406 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z6254 u28 28),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3430,Z6881,Z3430,Z3430⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4702,Z7727,(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 Z1530 126),(R Z5542 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2586,Z6440,Z2586,Z2586⟩,⟨Z3647,(R Z7071 u16 16),Z3647,Z3647⟩⟩,⟨⟨Z882,(R Z4866 u76 76),Z882,Z882⟩,⟨(R Z1734 u38 38),(R Z5698 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2767 u118 118),Z6672,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3860,(R Z7198 u16 16),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4276 u90 90),(R Z7438 u16 16),(R u1 Z38 1)⟩,⟨Z1108,(R Z5317 u90 90),Z1108,Z1108⟩,⟨Z2163,Z6060,Z2163,Z2163⟩,⟨(R Z3120 u128 128),Z6814,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,(R Z4484 u100 100),(R Z7578 u28 28),Z387⟩,⟨(R Z1364 u28 28),Z5435,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2342,(R Z6308 u16 16),Z2342,Z2342⟩,⟨Z3501,Z6899,Z3501,Z3501⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z4784 u76 76) u90 90),(R Z7751 u28 28),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1574,Z5577,Z1574,Z1574⟩,⟨Z2635,Z6492,Z2635,Z2635⟩,⟨Z3712,Z7096,Z3712,Z3712⟩⟩,⟨⟨Z954,(R Z5193 u90 90),Z954,Z954⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨(R (R Z2877 u103 103) u127 127),Z6725,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3882,Z7244,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4308 u90 90),(R Z7468 u16 16),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6116,Z2198,Z2198⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6835,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4583,Z7612,Z440⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z6348 u16 16),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3546,Z6955,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R Z4805 u76 76),Z7822,(R u71 Z746 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5617 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2664,(R Z6548 u28 28),Z2664,Z2664⟩,⟨Z3762,Z7126,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z983 20),Z5214,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1839 u40 40),Z5830,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2951 121),Z6751,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4012 u76 76),(R Z7293 u16 16),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4372,Z7506,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1177,(R Z5374 u90 90),Z1177,Z1177⟩,⟨Z2251,Z6188,Z2251,Z2251⟩,⟨Z3359,Z6855,Z3359,Z3359⟩⟩,⟨⟨Z515,Z4627,(R Z7688 u28 28),Z515⟩,⟨Z1464,Z5504,Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7026,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z828 1),(R Z4830 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1658 u128 128),(R Z5666 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2703 120),Z6614,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3806,Z7168,Z3806,Z3806⟩⟩,⟨⟨Z1049,Z5243,Z1049,Z1049⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5972 u16 16),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6770,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4191 u90 90),Z7347,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4247,(R Z7412 u16 16),(R u65 Z26 65)⟩,⟨Z1088,Z5286,Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z6020,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6799,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4424 u100 100),Z7548,(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z5418,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3439,(R Z6886 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z625,Z4716,(R Z7737 u28 28),Z625⟩,⟨Z1553,(R Z5551 u107 107),Z1553,Z1553⟩,⟨Z2602,Z6448,Z2602,Z2602⟩,⟨Z3654,(R Z7076 u16 16),Z3654,Z3654⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4872 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1746,(R Z5755 u107 107),Z1746,Z1746⟩,⟨(R u62 Z2781 62),Z6696,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,Z7204,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4283 u90 90),(R (R Z7445 u16 16) u28 28),(R u1 Z42 1)⟩,⟨Z1116,(R Z5322 u90 90),Z1116,Z1116⟩,⟨Z2171,Z6076,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6818,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4508 u100 100),Z7586,(R u1 Z404 1)⟩,⟨Z1372,Z5441,Z1372,Z1372⟩,⟨Z2347,(R Z6316 u16 16),Z2347,Z2347⟩,⟨Z3510,Z6918,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4789 u76 76) u90 90),(R Z7763 u28 28),(R u7 Z716 7)⟩,⟨Z1584,(R (R Z5589 u100 100) u107 107),Z1584,Z1584⟩,⟨Z2643,Z6504,Z2643,Z2643⟩,⟨Z3719,Z7101,Z3719,Z3719⟩⟩,⟨⟨(R Z964 u84 84),(R Z5198 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5792 u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6735,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3886,(R Z7254 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4332,(R Z7477 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5346 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨Z3321,(R Z6840 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z456,(R Z4592 u107 107),Z7620,Z456⟩,⟨Z1392,(R Z5476 u107 107),Z1392,Z1392⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),Z6356,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3566,(R Z6972 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z754,(R Z4813 u76 76),Z7830,Z754⟩,⟨Z1634,(R Z5623 u107 107),Z1634,Z1634⟩,⟨Z2669,(R Z6564 u28 28),Z2669,Z2669⟩,⟨Z3776,(R Z7131 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5220,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z6755,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4019 u76 76),(R (R Z7297 u16 16) u28 28),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4387 u107 107),Z7515,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1194 20),(R Z5380 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u48 Z2255 48),Z6200,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,Z6861,Z3378,Z3378⟩⟩,⟨⟨Z531,Z4632,(R Z7693 u28 28),Z531⟩,⟨(R (R Z1472 u30 30) u61 61),Z5513,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6400,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7041,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4839 u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R (R Z5672 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2722,Z6632,Z2722,Z2722⟩,⟨Z3823,Z7175,Z3823,Z3823⟩⟩,⟨⟨Z1056,(R Z5250 u100 100),Z1056,Z1056⟩,⟨(R u102 Z1959 102),Z5980,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6780 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4200,(R Z7359 u28 28),Z4200,Z4200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4214,Z7387,(R u1 Z15 1)⟩,⟨Z1070,(R Z5268 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5990 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z6786 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4399,(R Z7523 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5388 u90 90) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2260 48),Z6232,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3386,Z6868,Z3386,Z3386⟩⟩,⟨⟨(R Z545 u107 107),Z4675,Z7705,(R Z545 u107 107)⟩,⟨Z1481,(R Z5522 u100 100),Z1481,Z1481⟩,⟨Z2573,(R Z6412 u28 28),Z2573,Z2573⟩,⟨Z3616,Z7051,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4845 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5681 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2741 u61 61),Z6650,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3835,Z7186,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4260 u90 90),(R Z7419 u16 16),(R u65 Z31 65)⟩,⟨Z1099,Z5299,Z1099,Z1099⟩,⟨(R u121 Z2128 121),Z6032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6806,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4448,Z7562,(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5425,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6284,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R Z6891 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z646 u78 78),(R Z4774 u76 76),(R Z7742 u28 28),(R Z646 u78 78)⟩,⟨Z1564,Z5560,Z1564,Z1564⟩,⟨Z2613,Z6464,Z2613,Z2613⟩,⟨Z3665,(R Z7085 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z917,(R Z4881 u76 76),Z917,Z917⟩,⟨(R Z1762 u100 100),Z5763,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2839 63),Z6712,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3875,Z7221,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4294 u90 90),(R (R Z7451 u16 16) u28 28),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),(R Z5330 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2183,Z6094,Z2183,Z2183⟩,⟨(R u126 Z3206 126),Z6826,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4568,(R Z7593 u28 28),(R u65 Z422 65)⟩,⟨Z1377,(R Z5449 u100 100),Z1377,Z1377⟩,⟨(R u48 Z2402 48),(R Z6326 u16 16),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3524,(R Z6935 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4795 u76 76) u90 90),Z7778,(R u7 Z725 7)⟩,⟨(R Z1601 u127 127),(R Z5596 u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2652,Z6524,Z2652,Z2652⟩,⟨Z3738,Z7112,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z971 20),(R Z5204 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1826,(R Z5807 u107 107),Z1826,Z1826⟩,⟨(R u57 Z2941 57),Z6742,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3992 u76 76),Z7270,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4348,Z7493,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,Z6162,Z2244,Z2244⟩,⟨Z3331,(R Z6846 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4604 u107 107),Z7630,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5484,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z6366,Z2507,Z2507⟩,⟨Z3574,(R Z6992 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z4820 u76 76),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1643,Z5638,Z1643,Z1643⟩,⟨Z2680,Z6588,Z2680,Z2680⟩,⟨Z3784,Z7141,Z3784,Z3784⟩⟩,⟨⟨Z1030,Z5231,Z1030,Z1030⟩,⟨(R Z1895 u38 38),Z5950,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2960 121),Z6762,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4031 u76 76),Z7308,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R Z7402 u16 16),(R u65 Z19 65)⟩,⟨Z1075,Z5273,Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z6000,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6791 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4404,(R Z7528 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5395 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6245,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3425,Z6878,Z3425,Z3425⟩⟩,⟨⟨Z561,Z4688,Z7715,Z561⟩,⟨Z1497,(R Z5527 u100 100),Z1497,Z1497⟩,⟨Z2582,Z6424,Z2582,Z2582⟩,⟨Z3632,(R Z7068 u16 16),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z875 20),(R Z4862 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1704 65),(R Z5693 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z6664,Z2761,Z2761⟩,⟨Z3854,(R (R Z7192 u16 16) u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4267 u90 90) u100 100),(R Z7428 u16 16),Z35⟩,⟨Z1104,(R Z5313 u90 90),Z1104,Z1104⟩,⟨(R Z2159 u46 46),Z6048,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3117,Z6810,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4478 u100 100) u107 107),(R Z7568 u28 28),(R u7 Z335 7)⟩,⟨Z1353,(R Z5431 u100 100),Z1353,Z1353⟩,⟨Z2334,(R Z6298 u16 16),Z2334,Z2334⟩,⟨Z3456,Z6895,Z3456,Z3456⟩⟩,⟨⟨Z651,(R Z4779 u76 76),(R Z7747 u28 28),Z651⟩,⟨(R u63 Z1569 63),Z5572,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2629,Z6484,Z2629,Z2629⟩,⟨Z3707,Z7091,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z924 20),(R Z4894 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1782,Z5775,Z1782,Z1782⟩,⟨(R u120 Z2852 120),(R Z6716 u16 16),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3879,Z7240,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4300 u90 90),(R Z7457 u16 16),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5335 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R Z6110 u16 16),Z2188,Z2188⟩,⟨(R u63 Z3230 63),Z6831,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4574,Z7599,(R u65 Z430 65)⟩,⟨Z1384,Z5465,Z1384,Z1384⟩,⟨(R u63 Z2413 63),(R Z6336 u16 16),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,(R Z6944 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4801 u76 76) u100 100),Z7812,(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),Z5612,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2661,(R Z6534 u28 28),Z2661,Z2661⟩,⟨Z3758,Z7121,Z3758,Z3758⟩⟩,⟨⟨(R u20 Z977 20),(R Z5210 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1833,Z5824,Z1833,Z1833⟩,⟨(R (R u57 Z2948 57) u61 61),Z6748,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7287,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4356,Z7499,(R u20 Z160 20)⟩,⟨(R u71 Z1172 71),(R (R Z5359 u90 90) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2248 48),(R Z6176 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4614 u107 107),(R Z7643 u28 28),Z493⟩,⟨Z1458,Z5497,Z1458,Z1458⟩,⟨(R u121 Z2535 121),Z6378,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7003,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4826 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1654 u128 128),Z5648,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2693 120),Z6600,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3801,Z7156,Z3801,Z3801⟩⟩,⟨⟨Z1044,(R Z5238 u107 107),Z1044,Z1044⟩,⟨(R u102 Z1905 102),Z5964,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2964 121),Z6767,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4042 u76 76),Z7326,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4238,(R Z7407 u16 16),(R u65 Z23 65)⟩,⟨Z1082,(R Z5280 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6796 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4415,Z7535,(R Z270 u38 38)⟩,⟨(R u57 Z1248 57),(R Z5408 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6256 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3433,Z6883,Z3433,Z3433⟩⟩,⟨⟨Z599,Z4703,(R Z7733 u28 28),Z599⟩,⟨(R u126 Z1535 126),Z5543,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2589,Z6442,Z2589,Z2589⟩,⟨Z3649,(R (R Z7072 u16 16) u28 28),Z3649,Z3649⟩⟩,⟨⟨Z897,(R (R Z4868 u76 76) u107 107),Z897,Z897⟩,⟨(R Z1735 u38 38),(R Z5700 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2769 u118 118),Z6690,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3861,(R Z7199 u16 16),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4278 u90 90) u107 107),(R Z7440 u16 16),(R u1 Z39 1)⟩,⟨Z1110,(R (R Z5318 u90 90) u107 107),Z1110,Z1110⟩,⟨Z2164,(R Z6062 u28 28),Z2164,Z2164⟩,⟨(R Z3123 u128 128),Z6815,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4492 u100 100),Z7581,(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z5437,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2344,(R (R Z6310 u16 16) u28 28),Z2344,Z2344⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4785 u76 76) u90 90),(R Z7752 u28 28),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1580,Z5579,Z1580,Z1580⟩,⟨Z2637,(R Z6496 u28 28),Z2637,Z2637⟩,⟨Z3713,(R Z7097 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z956,(R Z5194 u90 90),Z956,Z956⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6731,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3883,Z7245,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z87,Z4315,(R Z7470 u16 16),Z87⟩,⟨(R u7 Z1143 7),(R Z5342 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z6118,Z2200,Z2200⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6836,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z446 14),Z4584,Z7614,(R u14 Z446 14)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6350,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z4807 u76 76),Z7827,(R u71 Z748 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2665,(R Z6554 u28 28),Z2665,Z2665⟩,⟨Z3763,Z7127,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z986 20),Z5216,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1842,Z5833,Z1842,Z1842⟩,⟨(R u121 Z2952 121),Z6752,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7294 u16 16),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4373 u100 100),Z7508,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1182,(R Z5376 u90 90),Z1182,Z1182⟩,⟨Z2252,Z6192,Z2252,Z2252⟩,⟨Z3372,Z6856,Z3372,Z3372⟩⟩,⟨⟨Z517,Z4628,(R Z7689 u28 28),Z517⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5509 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6394,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z7037,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z840 65),(R Z4832 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5667 u100 100),Z1659,Z1659⟩,⟨(R (R Z2716 u84 84) u100 100),Z6620,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3808,Z7170,Z3808,Z3808⟩⟩,⟨⟨Z1051,Z5245,Z1051,Z1051⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5974,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6772,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4192 u90 90),(R Z7354 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R (R Z7413 u16 16) u28 28),(R u65 Z27 65)⟩,⟨Z1092,Z5287,Z1092,Z1092⟩,⟨(R u121 Z2115 121),Z6022,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6800,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),Z4431,Z7549,(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R Z5419 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,Z6270,Z2313,Z2313⟩,⟨Z3443,Z6887,Z3443,Z3443⟩⟩,⟨⟨Z637,(R (R Z4768 u76 76) u90 90),(R Z7738 u28 28),Z637⟩,⟨Z1554,(R Z5553 u107 107),Z1554,Z1554⟩,⟨(R Z2607 u118 118),Z6452,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3656,(R Z7078 u16 16),Z3656,Z3656⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4874 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1755 102),(R Z5756 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 Z2790 62),Z6700,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,Z7209,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4284 u90 90),(R (R Z7446 u16 16) u28 28),(R u1 Z43 1)⟩,⟨Z1119,(R Z5323 u90 90),Z1119,Z1119⟩,⟨Z2173,Z6080,Z2173,Z2173⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6819 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4554 u107 107),(R Z7588 u28 28),(R u1 Z405 1)⟩,⟨Z1373,(R Z5444 u100 100),Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R Z6318 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,Z6926,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7764 u28 28),(R u7 Z719 7)⟩,⟨Z1585,(R Z5590 u100 100),Z1585,Z1585⟩,⟨Z2645,Z6506,Z2645,Z2645⟩,⟨Z3722,Z7103,Z3722,Z3722⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5199 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5794 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6737,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3942,(R Z7255 u28 28),Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4334 u107 107),(R Z7483 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5347 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨Z3322,(R Z6841 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z457 14),(R Z4598 u107 107),Z7621,(R u14 Z457 14)⟩,⟨Z1393,(R Z5477 u107 107),Z1393,Z1393⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z6358,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R (R Z4814 u76 76) u100 100),Z7831,(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨Z1635,Z5626,Z1635,Z1635⟩,⟨(R u20 Z2670 20),(R Z6568 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3778,(R Z7133 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5223 u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1885,Z5864,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6756,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4020 u76 76),(R Z7300 u16 16),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4388 u107 107),Z7516,Z194⟩,⟨(R u20 Z1199 20),(R (R Z5382 u90 90) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,Z6208,Z2256,Z2256⟩,⟨Z3380,Z6863,Z3380,Z3380⟩⟩,⟨⟨(R Z540 u76 76),Z4635,(R Z7694 u28 28),(R Z540 u76 76)⟩,⟨Z1475,Z5515,Z1475,Z1475⟩,⟨(R u121 Z2551 121),Z6404,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z7043 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5674 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,Z6638,Z2729,Z2729⟩,⟨Z3824,(R Z7178 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z1058,(R Z5252 u100 100),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5982,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6782 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4205 u100 100),Z7364,(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4216,(R Z7398 u16 16),(R u1 Z16 1)⟩,⟨Z1072,Z5269,Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z5992 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6787 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4400,(R Z7524 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5391 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2261 48),(R Z6236 u16 16),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,Z6871,Z3388,Z3388⟩⟩,⟨⟨Z548,Z4676,Z7708,Z548⟩,⟨Z1487,(R (R Z5523 u100 100) u107 107),Z1487,Z1487⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩,⟨⟨Z859,(R (R Z4847 u76 76) u100 100),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5682 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2743 u61 61),Z6652,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3837,(R Z7188 u16 16),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4263 u90 90),(R Z7420 u16 16),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),Z5301,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u107 107),Z6036,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3105,Z6807,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z328 71),Z4452,Z7563,(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),Z5426,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2321 u61 61),Z6288,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3452,Z6892,Z3452,Z3452⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4775 u76 76) u107 107),(R Z7744 u28 28),(R Z647 u78 78)⟩,⟨Z1565,Z5561,Z1565,Z1565⟩,⟨Z2619,Z6466,Z2619,Z2619⟩,⟨Z3666,Z7086,Z3666,Z3666⟩⟩,⟨⟨(R u20 Z918 20),(R Z4889 u76 76),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1765,Z5764,Z1765,Z1765⟩,⟨(R u63 Z2840 63),Z6713,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3876,Z7223,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4295 u90 90),(R (R Z7452 u16 16) u28 28),(R u65 Z65 65)⟩,⟨(R Z1128 u118 118),(R (R Z5331 u90 90) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2185,Z6100,Z2185,Z2185⟩,⟨(R u126 Z3209 126),Z6827,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R Z7594 u28 28),(R u65 Z424 65)⟩,⟨Z1378,(R Z5450 u100 100),Z1378,Z1378⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6328 u16 16),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3525,(R Z6939 u16 16),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4797 u76 76) u90 90),Z7791,(R u71 Z733 71)⟩,⟨(R Z1602 u127 127),(R Z5608 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2657,Z6526,Z2657,Z2657⟩,⟨Z3739,Z7116,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z973 20),(R Z5206 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1827,(R Z5809 u107 107),Z1827,Z1827⟩,⟨(R u57 Z2945 57),Z6744,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3995 u76 76),Z7272,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4351,Z7494,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5355 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,Z6168,Z2245,Z2245⟩,⟨Z3333,(R Z6847 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4606 u107 107),Z7631,(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5486,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2509 57),Z6368,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z6995 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4821 u76 76),Z811,Z811⟩,⟨Z1644,Z5639,Z1644,Z1644⟩,⟨(R u20 Z2681 20),Z6592,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3786,Z7145,Z3786,Z3786⟩⟩,⟨⟨Z1032,Z5233,Z1032,Z1032⟩,⟨Z1897,Z5956,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z6764 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4032 u76 76),Z7309,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R Z7403 u16 16),(R u65 Z20 65)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6001,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z6793,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,Z4406,(R Z7529 u28 28),Z247⟩,⟨(R u57 Z1242 57),(R Z5403 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6248,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3427,Z6879,Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4695,Z7716,(R (R Z569 u16 16) u28 28)⟩,⟨Z1498,(R Z5528 u100 100),Z1498,Z1498⟩,⟨Z2584,Z6428,Z2584,Z2584⟩,⟨Z3644,(R Z7069 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z877 20),(R Z4863 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1712,(R Z5694 u100 100),Z1712,Z1712⟩,⟨Z2764,Z6666,Z2764,Z2764⟩,⟨Z3858,(R Z7195 u16 16),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4268 u90 90) u100 100),(R (R Z7434 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z1105,(R Z5314 u90 90),Z1105,Z1105⟩,⟨(R Z2161 u46 46),Z6052,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3118 u128 128),Z6811,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4479 u100 100) u107 107),Z7572,(R u7 Z337 7)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2336,(R Z6300 u16 16),Z2336,Z2336⟩,⟨Z3458,Z6897,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z657 14),(R Z4780 u76 76),(R Z7748 u28 28),(R u14 Z657 14)⟩,⟨(R u63 Z1571 63),Z5573,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2632,Z6486,Z2632,Z2632⟩,⟨Z3708,Z7092,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z926 20),(R Z4896 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u120 Z2855 120),(R Z6721 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3880,Z7241,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u90 90),(R Z7461 u16 16),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5336 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z6112 u16 16),Z2194,Z2194⟩,⟨(R u63 Z3231 63),Z6832,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4576,Z7605,(R u65 Z431 65)⟩,⟨Z1385,Z5467,Z1385,Z1385⟩,⟨(R u63 Z2415 63),(R Z6340 u16 16),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3533,Z6948,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z742 71),(R Z4803 u76 76),Z7813,(R u71 Z742 71)⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨Z2662,(R Z6536 u28 28),Z2662,Z2662⟩,⟨Z3759,Z7122,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z980 20),Z5212,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1834,Z5826,Z1834,Z1834⟩,⟨(R u121 Z2949 121),(R Z6749 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4004 u76 76) u100 100),Z7288,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4364,Z7501,(R u20 Z161 20)⟩,⟨(R u71 Z1174 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2249 48),Z6180,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3351,Z6853,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4615 u107 107),(R Z7646 u28 28),Z503⟩,⟨Z1459,Z5499,Z1459,Z1459⟩,⟨(R u121 Z2538 121),Z6380,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7016,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R Z4828 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1656 u128 128),(R (R Z5663 u100 100) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2694,Z6602,Z2694,Z2694⟩,⟨Z3803,Z7161,Z3803,Z3803⟩⟩,⟨⟨Z1046,Z5239,Z1046,Z1046⟩,⟨(R Z1923 u103 103),Z5968,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2965,Z6768,Z2965,Z2965⟩,⟨(R Z4043 u76 76),(R Z7333 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4240,(R Z7409 u16 16),(R u65 Z24 65)⟩,⟨Z1083,(R Z5281 u107 107),Z1083,Z1083⟩,⟨(R u57 Z2095 57),Z6014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6797,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4416,Z7539,(R u102 Z292 102)⟩,⟨(R u121 Z1274 121),(R Z5410 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3434,Z6884,Z3434,Z3434⟩⟩,⟨⟨(R u14 Z605 14),Z4704,(R Z7734 u28 28),(R u14 Z605 14)⟩,⟨(R u126 Z1541 126),Z5545,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2590,Z6444,Z2590,Z2590⟩,⟨Z3651,(R Z7073 u16 16),Z3651,Z3651⟩⟩,⟨⟨Z909,(R (R Z4870 u76 76) u107 107),Z909,Z909⟩,⟨(R u102 Z1743 102),(R Z5703 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2770 u118 118),Z6692,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3862,(R Z7200 u16 16),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4279 u90 90) u107 107),(R Z7442 u16 16),(R u1 Z40 1)⟩,⟨Z1113,(R Z5319 u90 90),Z1113,Z1113⟩,⟨Z2166,(R Z6064 u28 28),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6816,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4495 u100 100),Z7582,(R u1 Z392 1)⟩,⟨Z1368,Z5438,Z1368,Z1368⟩,⟨Z2345,(R (R Z6312 u16 16) u28 28),Z2345,Z2345⟩,⟨Z3505,(R Z6902 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R Z4786 u76 76) u90 90),(R Z7753 u28 28),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1581,Z5582,Z1581,Z1581⟩,⟨Z2638,Z6500,Z2638,Z2638⟩,⟨Z3715,Z7099,Z3715,Z3715⟩⟩,⟨⟨Z958,(R Z5195 u90 90),Z958,Z958⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5790 u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2911 120),Z6732,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3884,(R Z7251 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z88,Z4316,(R Z7471 u16 16),Z88⟩,⟨(R u7 Z1145 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,(R Z6130 u28 28),Z2204,Z2204⟩,⟨Z3317,Z6837,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z452 14),(R Z4590 u107 107),Z7615,(R u14 Z452 14)⟩,⟨Z1390,(R Z5473 u107 107),Z1390,Z1390⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6352,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3563,Z6963,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R Z4809 u76 76),Z7828,(R u71 Z749 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5620 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z6560 u28 28),Z2666,Z2666⟩,⟨Z3764,(R Z7129 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z989 20),Z5217,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1843 u40 40),Z5853,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2953 121),Z6753,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7295 u16 16),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4376 u100 100),(R Z7512 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u20 Z1187 20),(R Z5377 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u48 Z2253 48),(R Z6194 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨Z518,Z4630,(R Z7690 u28 28),Z518⟩,⟨(R (R Z1470 u30 30) u61 61),Z5511,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6396,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7038 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R Z4834 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5668 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,Z6622,Z2719,Z2719⟩,⟨Z3817,Z7172,Z3817,Z3817⟩⟩,⟨⟨Z1053,(R Z5248 u100 100),Z1053,Z1053⟩,⟨(R u102 Z1955 102),Z5976,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6773,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4196,(R Z7355 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4255 u90 90),(R Z7414 u16 16),(R u65 Z28 65)⟩,⟨Z1095,Z5288,Z1095,Z1095⟩,⟨(R u121 Z2117 121),Z6024,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z6802,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4433 u107 107),Z7550,(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),Z5421,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6272,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z6888,Z3445,Z3445⟩⟩,⟨⟨Z638,(R Z4769 u76 76),(R Z7739 u28 28),Z638⟩,⟨(R u63 Z1557 63),(R Z5554 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2608 u118 118),(R Z6456 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3658,(R Z7079 u16 16),Z3658,Z3658⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4877 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1756 102),(R Z5757 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6704,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3868,Z7216,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4290 u90 90),(R (R Z7447 u16 16) u28 28),(R u1 Z44 1)⟩,⟨(R Z1124 u118 118),(R Z5325 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z6820,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4556 u107 107),(R Z7589 u28 28),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5445 u100 100) u107 107),Z1374,Z1374⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6320 u16 16),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3519,(R Z6932 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4791 u76 76) u90 90),(R Z7765 u28 28),(R u7 Z720 7)⟩,⟨Z1590,(R Z5592 u100 100),Z1590,Z1590⟩,⟨Z2646,Z6508,Z2646,Z2646⟩,⟨Z3733,Z7105,Z3733,Z3733⟩⟩,⟨⟨(R Z967 u84 84),(R Z5200 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,(R Z5802 u107 107),Z1820,Z1820⟩,⟨(R u57 Z2935 57),(R Z6738 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3983 u76 76),Z7261,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4336 u107 107),(R Z7486 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5348 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z6142,Z2212,Z2212⟩,⟨Z3325,(R Z6842 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z459 14),(R Z4600 u107 107),Z7622,(R u14 Z459 14)⟩,⟨Z1427,(R Z5479 u107 107),Z1427,Z1427⟩,⟨(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64),Z6360,(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64)⟩,⟨Z3569,Z6978,Z3569,Z3569⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R Z4816 u76 76),Z7849,(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1637,Z5627,Z1637,Z1637⟩,⟨Z2674,Z6572,Z2674,Z2674⟩,⟨Z3780,(R Z7134 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z1023,Z5225,Z1023,Z1023⟩,⟨Z1888,Z5890,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6758,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4026 u76 76),(R Z7301 u16 16),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4390,Z7518,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R (R Z5384 u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2257,Z6212,Z2257,Z2257⟩,⟨Z3382,Z6865,Z3382,Z3382⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4636,(R Z7695 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1476,Z5516,Z1476,Z1476⟩,⟨Z2556,Z6408,Z2556,Z2556⟩,⟨Z3613,Z7044,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4841 u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5675 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6644,Z2731,Z2731⟩,⟨Z3825,Z7179,Z3825,Z3825⟩⟩,⟨⟨Z1060,(R Z5253 u100 100),Z1060,Z1060⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5984,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3018,(R (R Z6783 u16 16) u28 28),Z3018,Z3018⟩,⟨(R Z4206 u100 100),Z7367,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39127 ok39127)
