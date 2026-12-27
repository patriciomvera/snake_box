import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 981894675969933352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490487432) (lf 1130496974085505032) (lf 13490487432) (lf 13490487432)) (node (lf 893029) (lf 7453151215494289850380) (lf 893029) (lf 893029))) (node (node (lf 79791760605869320014209030) (lf 981884783653765174) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450159) (lf 8486421108292781178934) (lf 1450159) (lf 1450159)) (node (lf 1745107) (lf 1130514567479771162) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 7453367392674450538516) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 1035944469373550603) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 1035930175990972474) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 16845832296) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 999889283538681892) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 8043618169236979400728) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681079912863791333380) (lf 9150621000632472748108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 6272631650169745866760) (lf 15504007331) (lf 15504007331)) (lf 3178821))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 1026937269984591912) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 1130484879725854732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203773452495) (lf 7453223273088327909388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155085) (lf 1008908580172857402) (lf 1155085) (lf 1155085)) (node (lf 20669939732) (lf 8412724203990356328502) (lf 20669939732) (lf 20669939732)) (node (lf 12544200349672429617172) (lf 1130525563267301412) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056315) (lf 828755799991205910) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235091) (lf 1026943869403299936) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325103) (lf 8412670170690432434248) (lf 12819325103) (lf 12819325103)) (node (lf 6510321741) (lf 1130514570432561222) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 1302683) (lf 8412634115505134338072) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 1026937270387376212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820014244) (lf 828755799051681800) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178833))) (node (node (node (lf 1409392645) (lf 126452897726475) (lf 1409392645) (lf 1409392645)) (node (lf 2885984269) (lf 1035953265466703912) (lf 2885984269) (lf 2885984269)) (node (lf 1062970472097464460) (lf 1103472078591655956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 792710507210866700) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 954873081494143048) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 8265042167208377647162) (lf 101717107859607) (lf 101717107859607)) (node (lf 122059885166742) (lf 134701315325990) (lf 122059885166742) (lf 122059885166742)) (node (lf 2007261) (lf 765696606027989018) (lf 2007261) (lf 2007261))) (node (node (lf 10671562903) (lf 126450951569419) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 8486529204579442917448) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 138003608223832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 107764488273988) (lf 3326247) (lf 3326247))) (node (node (lf 1843345) (lf 9150593950447406153752) (lf 1843345) (lf 1843345)) (node (lf 15503794375) (lf 9150612001129799385178) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846534) (lf 7453340364479616499720) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440987))) (node (node (node (lf 73735) (lf 116557561364520) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 837769593363054646) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130511268676403222) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1008918475777507404) (lf 5435957261) (lf 5435957261)) (node (lf 136351858475160) (lf 9150539925943575281722) (lf 136351858475160) (lf 136351858475160)) (node (lf 12691900403601361141784) (lf 1130512369932877872) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140203773386943) (lf 8781397866791225835556) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094462601) (lf 918817891967893528) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161584323) (lf 9371900864724097204300) (lf 14161584323) (lf 14161584323)) (node (lf 17114587295) (lf 666607518621007880) (lf 17114587295) (lf 17114587295)) (node (lf 3522869) (lf 909834882774548548) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 1008906378532012072) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1144037459111002208) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 74773770665992) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 109958276907048) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 1130507969201946632) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 666609717644263436) (lf 15906676941) (lf 15906676941))) (node (node (lf 900799099506311300) (lf 1035927978913873974) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 483379) (lf 8265096208204882935862) (lf 483379) (lf 483379)) (node (lf 1794259) (lf 1130534358689366042) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 891794095985967124) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1117009265149542484) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1144016568390074426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 1130514569895690302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 156132396138508) (lf 837753100688637976) (lf 156132396138508) (lf 156132396138508)) (node (lf 117111747289283) (lf 8265123246295321624660) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422340206660) (lf 7305649318299359805448) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1144030862041055272) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973843120) (lf 8781388846397831544844) (lf 15973843120) (lf 15973843120))) (node (node (lf 79174300680324) (lf 1035930178205564986) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638307680295) (lf 8486529194683838267446) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364884) (lf 1130496976098770982) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007675) (lf 6125057707475405668378) (lf 1007675) (lf 1007675))) (node (node (lf 116558434312338) (lf 123154631311456) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819292319) (lf 9371900862525073948744) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 138001997692998) (lf 761933) (lf 761933)) (node (lf 3277083) (lf 792726998811541546) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 8265096191712208519192) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 9150621005030519259220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 7453250292487068925960) (lf 61029942616103) (lf 61029942616103)) (lf 3342675))) (node (node (node (lf 4630814725) (lf 954846693215076376) (lf 4630814725) (lf 4630814725)) (node (lf 7315169293) (lf 126450951569448) (lf 7315169293) (lf 7315169293)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 101164465848332) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 1008916277022687304) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 9150485882748046737466) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568218308758) (lf 138001058709546) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1810621) (lf 101165405175834) (lf 1810621) (lf 1810621))) (node (node (lf 6715326495144419672198) (lf 1117019160754192486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548465) (lf 1035937872572366920) (lf 1548465) (lf 1548465)) (node (lf 123710025195727) (lf 138003608305758) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 1071965575314260038) (lf 3391789) (lf 3391789))) (node (node (lf 3422855203) (lf 9150611964845915668504) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 9371981937213971415130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 7453367386077380771848) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162463))) (node (node (node (lf 1122439) (lf 125353654517800) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 7822320307239519846454) (lf 11879702699) (lf 11879702699)) (node (lf 1071978770998051014) (lf 1130525562327777302) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007269) (lf 7010528441314304147476) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 1035940071326973963) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 8486484160886587736122) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398212635) (lf 1130525564072607792) (lf 51133398212635) (lf 51133398212635)) (node (lf 1148555359906676926) (lf 765702102512386084) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393353) (lf 1026904284635398168) (lf 12416393353) (lf 12416393353)) (node (lf 15235342531) (lf 9150566957436944203852) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348696) (lf 7231799291609604079624) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522871) (lf 107759119564868) (lf 3522871) (lf 3522871))) (node (node (lf 335909) (lf 1116992771199516712) (lf 335909) (lf 335909)) (node (lf 48933166948361) (lf 9371981942711529554020) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801067) (lf 1071931485487562760) (lf 61030076801067) (lf 61030076801067)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 981896874993221672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 1130514566271811592) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 828744804203675660) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 101166076616740) (lf 1744981) (lf 1744981)) (node (lf 66528440295513) (lf 909808495569223700) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 8265060189303468556360) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 134702925938750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 156136825323532) (lf 7822320290746845429784) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907840344261) (lf 9150566961834990714964) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134568226422339960868) (lf 828753600028393480) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 119853881704488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344237589254090412032012) (lf 1130514566540247052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007735) (lf 828755799320117260) (lf 1007735) (lf 1007735))) (node (node (lf 112159649513604) (lf 1144016569262653498) (lf 112159649513604) (lf 112159649513604)) (node (lf 65425170161687) (lf 9150620988537844842550) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005383) (lf 138001058676774) (lf 14967005383) (lf 14967005383)) (node (lf 1007725) (lf 6272640667264605274138) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 1144037459983581280) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 981894677043822664) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 1130525565817438282) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 101166479114282) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 9150539907251877609496) (lf 14966579351) (lf 14966579351)) (node (lf 12027628456416746422278) (lf 9372062998708729348180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108203214782563847118798886) (lf 792708308187611144) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1035911484024225803) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265060569100) (lf 139646433312808) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 5302214727) (lf 134700107366420) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 909804095912099852) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 1035937872303685643) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925142) (lf 8412634134196832010298) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1130514568553513002) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227967) (lf 909811792493494298) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945346057) (lf 136348770959466) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 1144024264971468872) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 828739306377019400) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 12348883032) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 9371981900930087698456) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 8486529217773582450784) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 7453376393276635529224) (lf 57731273498665) (lf 57731273498665)) (lf 3293535))) (node (node (node (lf 1122313) (lf 9329000488) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 8486403093894271664182) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 1130493676758532122) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 7453277320681902964756) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559979) (lf 8412724206189379584058) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 134703329247300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 792723700276658212) (lf 3252619) (lf 3252619))) (node (node (lf 6107127827) (lf 1143997876691861528) (lf 6107127827) (lf 6107127827)) (node (lf 55530505150531) (lf 1008918473831350348) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 108857557385286) (lf 3473723) (lf 3473723))) (node (node (lf 11074289796) (lf 954865381221548072) (lf 11074289796) (lf 11074289796)) (node (lf 57729796874249) (lf 1117019159479009382) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609002) (lf 6051198665889813790732) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 112157300195368) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 134699302060040) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 828747003226963980) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 918836587893719098) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 8486484158687564480566) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 1130514568150859812) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307046488) (lf 6272586621870053474326) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 204821) (lf 119856096428122) (lf 204821) (lf 204821)) (node (lf 69823216672815) (lf 9150503904843137646664) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869909) (lf 138001863278660) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 101166210482214) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 900803495471939608) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 1008922871877861460) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260036) (lf 8191102041038283653128) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244363))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 1035951066443415592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 137998105378828) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007715) (lf 8191120057635816423436) (lf 1007715) (lf 1007715))) (node (node (lf 647199) (lf 918844284475113544) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 9372062982216054931510) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 1130514568285077542) (lf 14966907031) (lf 14966907031)) (node (lf 2056429) (lf 828755800259641370) (lf 2056429) (lf 2056429))) (node (node (lf 10256632915856673923078) (lf 125353654567012) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9371806279240076607646) (lf 8486511190180933402696) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 138003608223824) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 93465468403754) (lf 3211559) (lf 3211559))) (node (node (lf 1843359) (lf 9371927857734559154200) (lf 1843359) (lf 1843359)) (node (lf 12027736546106338197510) (lf 9150593986731289870426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 101164197281800) (lf 135805726941383) (lf 135805726941383)) (lf 3277145))) (node (node (node (lf 11074183301) (lf 109960223064104) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 7822257256844736544822) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1130496975025029142) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 675621313871790100) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 1144024265575612488) (lf 1695919) (lf 1695919)) (node (lf 12416639129) (lf 8043735281518988918842) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 134701583761450) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529086) (lf 6494001601647080685604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122774184073) (lf 1144050654123114616) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570650179) (lf 8412670172889455689804) (lf 5570650179) (lf 5570650179)) (node (lf 17114587355) (lf 828743704423596040) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 891820483728162884) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 837769590141796392) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1035951066711900256) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 891787499989942280) (lf 66527500738633) (lf 66527500738633)) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 900819990360948790) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 7822338321638029361206) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 101165002588180) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 9371954898024021098554) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350227) (lf 16443179096) (lf 122610379350227) (lf 122610379350227)) (node (lf 3449251) (lf 855774095059959844) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 8412535036313332006936) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 1026932872340865100) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 828747002958528520) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 111057654448202) (lf 3277119) (lf 3277119))) (node (node (lf 125355399856260) (lf 102261695397928) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514207752328) (lf 1130485978969063432) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742821) (lf 828743704692031500) (lf 7315742821) (lf 7315742821)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1008916274136809512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 893005) (lf 666609716033650700) (lf 893005) (lf 893005))) (node (node (lf 110511187370117) (lf 1008906381149601846) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450129) (lf 918834386655871030) (lf 1450129) (lf 1450129)) (node (lf 14698586323) (lf 137999044706330) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 882786896194338836) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 116557293109332) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 9150620990736868098106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 138004682702958) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 90166933520420) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 8264979098121896673304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681115943860034904068) (lf 1117004865827848268) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1035953273856082082) (lf 6493992579054663139336) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3195205))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 1035944469373550632) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 1130485979237498892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144045712428351662) (lf 738667310608580620) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 139277) (lf 1008908580441292858) (lf 139277) (lf 139277)) (node (lf 169328146415636) (lf 8486511180285328752694) (lf 169328146415636) (lf 169328146415636)) (node (lf 117112149942421) (lf 134701181108260) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 101165136805910) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235077) (lf 1035951068658057312) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 8486457146985404858440) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 138001997496390) (lf 794717) (lf 794717)) (node (lf 3326231) (lf 7453376409769309945894) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 8486421091800106762264) (lf 1302679) (lf 1302679)) (node (lf 8412670172896167502018) (lf 9150611997831264501844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 7010528434717234380808) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 83572212170776) (lf 4630618117) (lf 4630618117)) (node (lf 7315218469) (lf 125351439925288) (lf 7315218469) (lf 7315218469)) (node (lf 8707854107422429315212) (lf 738671711003901972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 855785093665898508) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 981894678989979720) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 8412616119798322495546) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104726) (lf 137999850209318) (lf 135254830104726) (lf 135254830104726)) (node (lf 2007229) (lf 855785094605422618) (lf 2007229) (lf 2007229))) (node (node (lf 12282175639) (lf 126453166194790) (lf 12282175639) (lf 12282175639)) (node (lf 1564849) (lf 1026930673317609544) (lf 1564849) (lf 1564849)) (node (lf 12913288357932668928030) (lf 16442523736) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 107764488405060) (lf 3195179) (lf 3195179))) (node (node (lf 123155906756752) (lf 9371954879332323426328) (lf 123155906756752) (lf 123155906756752)) (node (lf 127007486173379) (lf 9371972930014716657754) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846502) (lf 855758701897170952) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473755))) (node (node (node (lf 188423) (lf 119856096297000) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 9150422830154240180278) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1130512368188047382) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7010510426915794632724) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1008918476045942860) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 9371900854828492554298) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 1130514568956166192) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1148555360443678942) (lf 6494019616045590200356) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10268876937) (lf 954846689523728408) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 8265123241897275113548) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 5682272789415183171592) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359031) (lf 107758045757508) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 1026920777309929512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 1071931485487497224) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 1117002666804314152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 1130511267736879112) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 900803497552822404) (lf 1035927979182309430) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959873587) (lf 8412670160794827784246) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1130494776941264932) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 891794097059708948) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 1144030862645379156) (lf 10403111059) (lf 10403111059)) (node (lf 1548475) (lf 9372062984415078187066) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675210) (lf 138001460625470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 765703203097755686) (lf 3326217) (lf 3326217))) (node (node (lf 156136825372692) (lf 9150422813661565763608) (lf 156136825372692) (lf 156136825372692)) (node (lf 125907840311491) (lf 8412697198885266473044) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568226422340206628) (lf 738665112659066888) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 7181131819) (lf 1008926169741606952) (lf 7181131819) (lf 7181131819)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843120) (lf 6272640659568023879692) (lf 15973843120) (lf 15973843120))) (node (node (lf 918813498284261508) (lf 102263910383674) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307680279) (lf 1026920777712959542) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098995421161226388) (lf 1130500274633703462) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 6272631660065350516762) (lf 2089211) (lf 2089211))) (node (node (lf 954846693886673028) (lf 1117015861950873696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325175) (lf 8265123239698251857992) (lf 17114325175) (lf 17114325175)) (node (lf 15101305051) (lf 1130534361642156102) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 792726999885283370) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 8412670144302153367576) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 9371981933915436531796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 765686708812726280) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 981868290979348504) (lf 9463472261) (lf 9463472261)) (node (lf 1351139265060618276) (lf 1117019159478976552) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 5436465223) (lf 1130512368053829652) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 855760900920426508) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 1026930675263766600) (lf 1433739) (lf 1433739)) (node (lf 135801968320663) (lf 9371846811632964010042) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 1130507971483648042) (lf 53332287332425) (lf 53332287332425)) (node (lf 1126034063100707004) (lf 101165405241370) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1253401) (lf 1144040758250029158) (lf 1253401) (lf 1253401)) (node (lf 1515697) (lf 9150620998433449492552) (lf 1515697) (lf 1515697)) (node (lf 140202833862875) (lf 1130534363252768862) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440941) (lf 111063023288394) (lf 3440941) (lf 3440941))) (node (node (lf 2886000675) (lf 9371972893730832941080) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1117012562409242714) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 882780299124572168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211615))) (node (node (node (lf 1237127) (lf 126450682626059) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 8043681236124437119030) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 134700241584150) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 7453250299084138692628) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 1035940073810214988) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 981886980462428218) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905947) (lf 134701986414640) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 765702103586127908) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 1035911484024356888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 9371927886321861476428) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348688) (lf 7305586267904576503816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 1071964470836396100) (lf 3359035) (lf 3359035))) (node (node (lf 6778331173) (lf 1144014369366392872) (lf 6778331173) (lf 6778331173)) (node (lf 57729259970569) (lf 1117018059967381604) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 999873891047030792) (lf 61030076604459) (lf 61030076604459)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 1008918473160097832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 137997836746760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538449985582) (lf 6051225687487578062860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 9371900852629469298742) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 138001058660388) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264484952) (lf 81370840432660) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 8412634141893413404744) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 138001460822078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 882806693175001126) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 8265042148516679974936) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 9371927890719907987540) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497681061) (lf 7010510420318724866056) (lf 130307497681061) (lf 130307497681061)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 1117012562409111592) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939109294114947084) (lf 137998105182220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974947) (lf 7010528436916257636364) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 918844280247222279) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 9371981917422762115126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005335) (lf 1130507971215212582) (lf 14967005335) (lf 14967005335)) (node (lf 1007709) (lf 828753601236353050) (lf 1007709) (lf 1007709))) (node (node (lf 84022336846697872777953286) (lf 1035953267681312868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866551) (lf 9150566955237920948296) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 138002266128458) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 7453367404769078444074) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 9371900836136794882072) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 891813890416492552) (lf 131407143526599) (lf 131407143526599)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 100059182333963) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1144050653250650152) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1130488178931875862) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 909804096448970764) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 109960491778120) (lf 1695879) (lf 1695879)) (node (lf 9076626847213796245654) (lf 918836585679126586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 138000118448170) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975096895) (lf 8191264180520473935898) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48929945329673) (lf 139647037456490) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 9372062992111659581512) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 7305541231908302716936) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 122058139566174) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 1116976278525526040) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1026943867457142880) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 891787498379329544) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 136348770959400) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226795) (lf 900819988146356278) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 1130494776270176282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 855785094202769428) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 1144026464867303500) (lf 1450129) (lf 1450129)) (node (lf 105016045559963) (lf 8486511182484352008250) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 138001998348358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 792723701350400036) (lf 3318163) (lf 3318163))) (node (node (lf 6107389979) (lf 6863008534118911098904) (lf 6107389979) (lf 6107389979)) (node (lf 55531042021443) (lf 9150593979034708475980) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 6051225685288554807304) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 108858631127110) (lf 3506491) (lf 3506491))) (node (node (lf 15302172834) (lf 1008908577555300392) (lf 15302172834) (lf 15302172834)) (node (lf 57730333745161) (lf 1144040757645885542) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261412394) (lf 6124985642184786214924) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1117004865827602472) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 137997836943368) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 954865384912748602) (lf 1269899) (lf 1269899)) (node (lf 837769598262853778) (lf 981884781439172662) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544200349672429731908) (lf 134701180911652) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712122612) (lf 828747003898052630) (lf 16712122612) (lf 16712122612))) (node (node (lf 5704458261) (lf 1117012563684425818) (lf 5704458261) (lf 5704458261)) (node (lf 11732412989545260630046) (lf 9371864833728054919240) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 138001863344196) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 101166210547750) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 9150485864056349065240) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 747672311913824264) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 3288686629) (lf 123152416636968) (lf 3288686629) (lf 3288686629)) (node (lf 1062970472097464516) (lf 1130534357749841932) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007699) (lf 765688909446594572) (lf 1007699) (lf 1007699))) (node (node (lf 647215) (lf 954873077803057159) (lf 647215) (lf 647215)) (node (lf 101717107957911) (lf 7527172404258653405242) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716375) (lf 137999850012710) (lf 16577716375) (lf 16577716375)) (node (lf 2056413) (lf 7010528444612839030810) (lf 2056413) (lf 2056413))) (node (node (lf 10256632915856606773254) (lf 1117018060974129252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341497) (lf 1008916274808094792) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701915) (lf 16442523728) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 101166881767472) (lf 3227943) (lf 3227943))) (node (node (lf 1253521) (lf 8412724187497681911832) (lf 1253521) (lf 1253521)) (node (lf 13490512067) (lf 9371954915616207143002) (lf 13490512067) (lf 13490512067)) (node (lf 135805726941351) (lf 101164197412872) (lf 135805726941351) (lf 135805726941351)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 109960491499560) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 8043618185729653817398) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1130500273559961622) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 828747003763834900) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 1144024265844047944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622839) (lf 8265096210403906191418) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 138000118644778) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 828753601907441700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462613) (lf 819738698689347608) (lf 101715094462613) (lf 101715094462613)) (node (lf 6644392003) (lf 8486457149184428113996) (lf 6644392003) (lf 6644392003)) (node (lf 14967070879) (lf 7305577260705321746440) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 891820484265033796) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 900819985864507432) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 9150621011627589025888) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738601) (lf 8781541966586139164680) (lf 66527500738601) (lf 66527500738601)) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 918834388602028086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 8043699250522946633782) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1130507970409906202) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 101165002719252) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570207763) (lf 1026937272333533268) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276699) (lf 1026922976736215098) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 16845832280) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 8191237164420267802660) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 9150404799263056248856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7305604282303086018568) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 6980042832) (lf 3309887) (lf 3309887))) (node (node (lf 15302172804) (lf 1116994970222805032) (lf 15302172804) (lf 15302172804)) (node (lf 110514207752328) (lf 1130488177992351752) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742797) (lf 7010429357724455305228) (lf 7315742797) (lf 7315742797)) (lf 3506539))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1026930672914726952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 134702523547656) (lf 58829040083011) (lf 58829040083011)) (node (lf 1941733) (lf 666609716570521612) (lf 1941733) (lf 1941733))) (node (node (lf 684626317392527492) (lf 1008906381418037302) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 9150503894947532996662) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1130525562596212762) (lf 14295916739) (lf 14295916739)) (node (lf 2089207) (lf 882786896731209748) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 116557561544788) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 9371981919621785370682) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 1130511271360757822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 1071946878650351652) (lf 3227913) (lf 3227913))) (node (node (lf 1812111373) (lf 8412553050711841521688) (lf 1812111373) (lf 1812111373)) (node (lf 117111478853827) (lf 1144026463994724428) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 828752500516749320) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 116555346772008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1130488178260787212) (lf 1679437) (lf 1679437)) (node (lf 16040960177) (lf 8191093036038052151308) (lf 16040960177) (lf 16040960177))) (node (node (lf 630797) (lf 1026922978950807610) (lf 630797) (lf 630797)) (node (lf 20669825044) (lf 1008906379203444790) (lf 20669825044) (lf 20669825044)) (node (lf 121510330671253) (lf 137999715991588) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 101165136936982) (lf 1007723) (lf 1007723))) (node (node (lf 83572884127876) (lf 1035951066443415563) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325179) (lf 954873079279550536) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 138001997561926) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 8781559997477323096102) (lf 3490073) (lf 3490073))) (node (node (lf 1564831) (lf 9150503878454858579992) (lf 1564831) (lf 1564831)) (node (lf 7822338331541218279556) (lf 9371972926716181774420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65428391796839) (lf 7231889363602151653384) (lf 65428391796839) (lf 65428391796839)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 900803497418096664) (lf 2483200005) (lf 2483200005)) (node (lf 7315218445) (lf 1117018059967332392) (lf 7315218445) (lf 7315218445)) (node (lf 1062970472097415308) (lf 1130493676355878932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13651140118577370775602) (lf 891813890684928012) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433745) (lf 981894679258415176) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 8486403096093294919738) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254024700054) (lf 1130534359494672422) (lf 135254024700054) (lf 135254024700054)) (node (lf 1941725) (lf 891813891624452122) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 1117019160485757030) (lf 12282159251) (lf 12282159251)) (node (lf 12685090993) (lf 9150611991234194735176) (lf 12685090993) (lf 12685090993)) (node (lf 12913288357382577569822) (lf 8255242328) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260715) (lf 108863999836230) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 8486529178191163850776) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 1035947768177016922) (lf 15503777987) (lf 15503777987)) (node (lf 1071983720075411622) (lf 8781505937789120135176) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490139))) (node (node (node (lf 319495) (lf 123154362794024) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 9371783759039157452854) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1130514567211335702) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 747678907909849108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 1026932874287022156) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 8265123232001670463546) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 138000521101360) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678910) (lf 828755800930730020) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393365) (lf 981868287690604568) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 8412697194487219961932) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 6272568599774962565128) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 107759119499332) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 1035927976698888232) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1035953265735155812) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084331) (lf 999873890375893000) (lf 61030211084331) (lf 61030211084331)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 1144024264971190312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1103490769484300296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 6051207673089068548108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900803498022609030) (lf 100064618692662) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3959840803) (lf 8486457137089800208438) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 1103475378200330276) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 909808493958610964) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 1144030862913814612) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 7822338331533634011208) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 138001460691006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 156136825372684) (lf 9371783742546483036184) (lf 156136825372684) (lf 156136825372684)) (node (lf 125908377182403) (lf 8486484175180238897236) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 6272640657369000624136) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227975))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1026940568519524392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949872) (lf 828753600296828940) (lf 1949872) (lf 1949872))) (node (node (lf 918813498284261508) (lf 1116994971229945914) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 134702523793446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056411) (lf 6493992588950267789338) (lf 2056411) (lf 2056411))) (node (node (lf 116558232961156) (lf 1117015862219309152) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325167) (lf 8412697192288196706376) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 138002265931850) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 909828291207708714) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 8486457120597125791768) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1117009263874359380) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 8191120055436793167880) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 1008889888475185176) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265060618252) (lf 1144040757645852712) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 6376005711) (lf 1130514567077117972) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 882782498684698636) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 1026930675532202056) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 8043699252721969889338) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1130511270018580522) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 101165405372442) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 1144040757645852683) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222612656) (lf 9371981927318366765128) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321423) (lf 5460866824533992112136) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 12348751952) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 1035911484293300248) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 1144034160576118874) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 882780299661443080) (lf 66527500755045) (lf 66527500755045)) (lf 3244383))) (node (node (node (lf 1368199) (lf 126453166161960) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 8265042165009354391606) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 137998776467478) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 765693306419363860) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 112159515033676) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 9150566947541339553850) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 1130534360165761072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 83569997578264) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 8412724216084984234060) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 7453160220494521352200) (lf 15101321437) (lf 15101321437)) (node (lf 3391803) (lf 909835983359918150) (lf 3391803) (lf 3391803))) (node (node (lf 6778331173) (lf 900822184887795752) (lf 6778331173) (lf 6778331173)) (node (lf 57730333810761) (lf 1144039658134257764) (lf 57730333810761) (lf 57730333810761)) (node (lf 58830516477995) (lf 5534689831825006821388) (lf 58830516477995) (lf 58830516477995)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1026932871938015272) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 137997836812296) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 6272586616372495335436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 900822189115768890) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 8265123229802647207990) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 1130507971080994852) (lf 51133264076821) (lf 51133264076821)) (node (lf 206716307161192) (lf 81370840498196) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7748434236364146507923) (lf 1035947767908483083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 8486421118188385828936) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 1130534361105285182) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 891813892429758502) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 8412616101106624823320) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 7305658325498614562824) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266259726474) (lf 1144034160575987752) (lf 102266259726474) (lf 102266259726474)) (node (lf 100344827939107644646129676) (lf 1130525561656688652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974931) (lf 7453250294686092181516) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 918844284206678088) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 1116992771199942710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14161600663) (lf 1130511269750145062) (lf 14161600663) (lf 14161600663)) (node (lf 893021) (lf 747682207518474266) (lf 893021) (lf 893021))) (node (node (lf 10256524826167014998022) (lf 1035953265466703883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551833775) (lf 9371927884122838220872) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 1130534361910591562) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 882798991359115306) (lf 3522845) (lf 3522845))) (node (node (lf 1302681) (lf 8412697165899917639704) (lf 1302681) (lf 1302681)) (node (lf 12027736542807803314182) (lf 8486511200076538052698) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526567) (lf 909828288926007304) (lf 131407143526567) (lf 131407143526567)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 100064886702120) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 7379535399074901999670) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 76972793987084) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 1117002667811340360) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 9150503897146556252218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 138000118513706) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 84669375381530) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275853246472) (lf 139647305891946) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5033746499) (lf 8043735291414593568844) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 7453115184498247565320) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 130854232637544) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 1143997876692402200) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 9150612004428334268512) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 891787498916200456) (lf 66527500754985) (lf 66527500754985)) (lf 3342687))) (node (node (node (lf 40134926016521) (lf 837769595577647158) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 1130496975293464602) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 882806691967041556) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 981901276328181844) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 1008908578226700346) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 138002266783818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 101166076330020) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 7379517368183718068248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 6125012661583527231496) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 108858631192646) (lf 3522875) (lf 3522875))) (node (node (lf 125355399856260) (lf 1026922976333217832) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1144050653250650218) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288167125515646877738) (lf 6272559594774731063308) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 1144026463994478632) (lf 57727649128487) (lf 57727649128487)) (node (lf 927853687049044106) (lf 1103463281961631756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 828752500785184780) (lf 17114718415) (lf 17114718415))) (node (node (lf 1400971) (lf 981886982408585274) (lf 1400971) (lf 1400971)) (node (lf 3422855189) (lf 9150566945342316298294) (lf 3422855189) (lf 3422855189)) (node (lf 12544200349672429731860) (lf 137999715794980) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905708437688) (lf 6272631657866327261206) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5704458261) (lf 1144034161180262490) (lf 5704458261) (lf 5704458261)) (node (lf 96114251522628260181950494) (lf 8043735289215570313288) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761947) (lf 1130525565414785092) (lf 761947) (lf 761947)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 9371846792941266337816) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 9371954912317672259668) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 8781397851398063046664) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 3288686605) (lf 1117015860944044072) (lf 3288686605) (lf 3288686605)) (node (lf 990904631520952460) (lf 1130485979774369812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007667) (lf 7010555458514021908492) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 7822320309438543102010) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577519767) (lf 137999850078246) (lf 16577519767) (lf 16577519767)) (node (lf 2056381) (lf 765696604954247194) (lf 2056381) (lf 2056381))) (node (node (lf 100615582834835) (lf 1117018061242564708) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819341489) (lf 9150593976835685220424) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701855) (lf 16845176912) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 104465953390654) (lf 3260711) (lf 3260711))) (node (node (lf 15100747921) (lf 8486511163792654336024) (lf 15100747921) (lf 15100747921)) (node (lf 13893181639) (lf 8486529214475047567450) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 1071957875511640072) (lf 131407143297191) (lf 131407143297191)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 112159514787880) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 8264979114614571089974) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 138001058545686) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 7453223277486374420500) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 954875280517398604) (lf 1187857) (lf 1187857)) (node (lf 136901614297241) (lf 8412670162993851039802) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426767385) (lf 1130534359763107882) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204310388959) (lf 7231871364596804927524) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10268893321) (lf 837753097467265048) (lf 10268893321) (lf 10268893321)) (node (lf 13356277955) (lf 954875278302806092) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 666607517010395144) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473717) (lf 891820485338775620) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 918834384642424872) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 9371981940512506298464) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139051561) (lf 909801898499457032) (lf 57731139051561) (lf 57731139051561)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 918834388870463542) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1130511268944838682) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 7305766418486741418004) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1026937272601968724) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 9150611983537613340730) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 138003608961118) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 882795693897973796) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 7379535382582227583000) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505150469) (lf 9371972922318135263308) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 693629116385280008) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 122052770775128) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 918844280247222312) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 1130493675550572552) (lf 110514207752328) (lf 110514207752328)) (node (lf 893035) (lf 7231790286609372577804) (lf 893035) (lf 893035)) (lf 3539307))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035937872303685672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 138001058430984) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 8191020978444014092300) (lf 1941709) (lf 1941709))) (node (node (lf 7379382255801213173892) (lf 1026920779659116598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 450611) (lf 8043735279319965663286) (lf 450611) (lf 450611)) (node (lf 14295916691) (lf 137999044902938) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 882786897804951572) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 1116994970223198266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1130512370872401982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 6494019617145101828134) (lf 3260681) (lf 3260681))) (node (node (lf 6241345549) (lf 8486340027006813945880) (lf 6241345549) (lf 6241345549)) (node (lf 125907571876035) (lf 9372062994310682837068) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 7010501413119470108680) (lf 57731139018789) (lf 57731139018789)) (lf 3260741))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 1117009263874179112) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 738667312957390860) (lf 44535388921925) (lf 44535388921925)) (node (lf 1949932) (lf 738667311682322444) (lf 1949932) (lf 1949932))) (node (node (lf 112709673787525) (lf 1035930175722176523) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1130534359360454692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007707) (lf 82470352125974) (lf 1007707) (lf 1007707))) (node (node (lf 954846693886673028) (lf 123154362876000) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292335) (lf 9150539933640156676168) (lf 12819292335) (lf 12819292335)) (node (lf 761941) (lf 1130525565549002822) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 1071947978162110502) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 8043735262827291246616) (lf 1826975) (lf 1826975)) (node (lf 8412634141899923931268) (lf 1035944469642133588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 900803497686532120) (lf 4630683653) (lf 4630683653)) (node (lf 3288637453) (lf 1144039658134208552) (lf 3288637453) (lf 3288637453)) (node (lf 1695823) (lf 1130496974890811412) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 101164465717260) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 900822187169611834) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830006422) (lf 1130500274902138922) (lf 135254830006422) (lf 135254830006422)) (node (lf 1941693) (lf 909828290133966874) (lf 1941693) (lf 1941693))) (node (node (lf 12282224791) (lf 1117019159478976523) (lf 12282224791) (lf 12282224791)) (node (lf 1548473) (lf 9371972920119112007752) (lf 1548473) (lf 1548473)) (node (lf 15101321435) (lf 138004682096728) (lf 15101321435) (lf 15101321435)) (node (lf 3375405) (lf 108864000032838) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 1026904285038542872) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 9150621008329054142554) (lf 15503843527) (lf 15503843527)) (node (lf 1108012517094375590) (lf 7305793433487435923464) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539291))) (node (node (node (lf 581639) (lf 123154631229480) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 7527172402059630149686) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 137998776270870) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 828755799856988180) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 1035940073541779532) (lf 5436219409) (lf 5436219409)) (node (lf 32439015923739) (lf 8412697184591615311930) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189211) (lf 138000521166896) (lf 52233044189211) (lf 52233044189211)) (node (lf 1148555360443547838) (lf 7010528450110397169700) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101715094446217) (lf 1008889885857480728) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161600707) (lf 981896876067078220) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 828744803935240200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 999906875724726340) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 100062672109608) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930564976683) (lf 74773770731528) (lf 59930564976683) (lf 59930564976683)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 954875276826345512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 1130512367248523272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 6272568601973985820684) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1138699) (lf 100064887128118) (lf 1138699) (lf 1138699)) (node (lf 3959840787) (lf 954863183674900534) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 134702523777060) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8191264177221939052564) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1008926172358901850) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148527) (lf 8043699260418551283784) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1130525565012131902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 792724800862027814) (lf 3211535) (lf 3211535))) (node (node (lf 1279072873453092876) (lf 7527172385566955733016) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747322053) (lf 981901274113589332) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134568224772871192612) (lf 6494001586253917896712) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 1035947767908483112) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947140) (lf 1130512367516958732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1933488) (lf 747674510937079820) (lf 1933488) (lf 1933488))) (node (node (lf 112159850864778) (lf 1116994971498381370) (lf 112159850864778) (lf 112159850864778)) (node (lf 65425170161703) (lf 9371972910223507357750) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653250196) (lf 101166210834470) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056379) (lf 828752501724708890) (lf 2056379) (lf 2056379))) (node (node (lf 116558434312324) (lf 1144037459715145824) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114325151) (lf 8486484168583169130568) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 138002265997386) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 101166478983210) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 954846691000483864) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1144030862041235540) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 828759097586614280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1008889888743620632) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264657915916) (lf 136347495776296) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 7449747535) (lf 137998642053140) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7453376395475658784780) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 8265060181606887161914) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 1130512369530224682) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975227999) (lf 855768597501820954) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 48929945346069) (lf 1144040758518464614) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 1117002666804592712) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 5534653800828964536328) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 12348883024) (lf 3522861) (lf 3522861))) (node (node (lf 6644129827) (lf 9150620972045170425880) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964805) (lf 9372063002007264231514) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 882780300735184904) (lf 57731273498697) (lf 57731273498697)) (lf 3277151))) (node (node (node (lf 1630343) (lf 9060565032) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 8412616117599299239990) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1130534358420930582) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 8191120062033862934548) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187977) (lf 1117004866834595916) (lf 1187977) (lf 1187977)) (node (lf 11585104749883086422042) (lf 9371927876426256826426) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 138001461477438) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 3959676955) (lf 1116976278524985368) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 8486511192379956658252) (lf 1613893) (lf 1613893)) (node (lf 15101313244) (lf 675614716802023432) (lf 15101313244) (lf 15101313244)) (node (lf 3440955) (lf 8781560015069509140550) (lf 3440955) (lf 3440955))) (node (node (lf 827429) (lf 918836583665713192) (lf 827429) (lf 827429)) (node (lf 48933703852041) (lf 9372063007504822370404) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 5682263784414951669772) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1035940071326973992) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1130525561388253192) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 6493947545257412608012) (lf 17114718439) (lf 17114718439))) (node (node (lf 614411) (lf 900822189384204346) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 8412697182392592056374) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1130512369127571492) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 6051225692985136201750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 1035947770391609434) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 918844282260521032) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321755) (lf 1130512371275055172) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 8486403077401597247512) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 8486511196778003169364) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497435301) (lf 7453232278088559411208) (lf 130307497435301) (lf 130307497435301)) (lf 3195211))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 102266058326154) (lf 1026943867054456872) (lf 102266058326154) (lf 102266058326154)) (node (lf 100344827939109294114897932) (lf 134699570495500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 765688908372852748) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 918844280247222283) (lf 385055) (lf 385055)) (node (lf 11437512780695877238806) (lf 1144014369366818870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716423) (lf 1130512369261789222) (lf 16577716423) (lf 16577716423)) (node (lf 208915397443676) (lf 6494019610548032061466) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10256632912558071889926) (lf 1035953267949748324) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200551833759) (lf 8412724213885960978504) (lf 140200551833759) (lf 140200551833759)) (node (lf 1008927827197329612) (lf 16845045840) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162407) (lf 909820590197129258) (lf 3162407) (lf 3162407))) (node (node (lf 15100797081) (lf 9150566928849641881624) (lf 15100797081) (lf 15100797081)) (node (lf 12027736546106405347334) (lf 1008926170412744794) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 127008828350631) (lf 101164197216264) (lf 127008828350631) (lf 127008828350631)) (lf 3227993))) (node (node (node (lf 13221601413) (lf 102263909990440) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 7527109351664846848054) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1130494776001740822) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 1117002668079775816) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 9371864826031473524794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1130525563669954602) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 6272640672762163413028) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 1144050653854679160) (lf 10268893333) (lf 10268893333)) (node (lf 5570617411) (lf 8265096220299510841420) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 6051198663690790535176) (lf 14967070927) (lf 14967070927)) (node (lf 3375413) (lf 882809986475393086) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 9372062965723380514840) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 9371972933313251541088) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273269289) (lf 8191246156226359771144) (lf 57731273269289) (lf 57731273269289)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 900819990092513334) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 9371846809433940754486) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632368042000) (lf 1130500273828397082) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800631) (lf 891813891221798932) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 9150593969139103825978) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 16845832272) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 101166076461092) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 8043600154838469885976) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 6272586614173472079880) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 111056580640842) (lf 3244351) (lf 3244351))) (node (node (lf 125355399856260) (lf 1035930175722176552) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490503876) (lf 134700107522068) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613)) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1008922871206674472) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300426) (lf 666609718919331852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718383) (lf 7010501415318493364236) (lf 17114718383) (lf 17114718383))) (node (node (lf 1663115) (lf 981886982677020730) (lf 1663115) (lf 1663115)) (node (lf 20669939748) (lf 9371927874227233570870) (lf 20669939748) (lf 20669939748)) (node (lf 12544200348022960848916) (lf 134701180977188) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712106168) (lf 828753600967917590) (lf 16712106168) (lf 16712106168))) (node (node (lf 696341) (lf 1144034161448697946) (lf 696341) (lf 696341)) (node (lf 12819325111) (lf 8265096218100487585864) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 1130534361507938372) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 101166210678822) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 8265060162915189489688) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 6494019600652427411464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 116557561364487) (lf 4630585349) (lf 4630585349)) (node (lf 7315267627) (lf 1144037459110920232) (lf 7315267627) (lf 7315267627)) (node (lf 1062962225558880396) (lf 1130488178797658132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 792710506137124876) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 954873077803057163) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 8043681238323460374586) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830104774) (lf 1130525563401519142) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007277) (lf 8191120065332397817882) (lf 2007277) (lf 2007277))) (node (node (lf 10268893331) (lf 1144039658738401380) (lf 10268893331) (lf 10268893331)) (node (lf 12819308721) (lf 9371954905720602493000) (lf 12819308721) (lf 12819308721)) (node (lf 12913153249393756454942) (lf 138004682096720) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 104465953521726) (lf 3309863) (lf 3309863))) (node (node (lf 1843353) (lf 1008889886529028120) (lf 1843353) (lf 1843353)) (node (lf 127007486189767) (lf 1026940568922259546) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 7305766411889671651336) (lf 135805189808295) (lf 135805189808295)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 116557292929064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 8412553067204515938358) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1130507970141470742) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 738671708655091732) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 981896878281670732) (lf 1140957193) (lf 1140957193)) (node (lf 16711622809) (lf 954865382698156090) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210304249880) (lf 1130507971886301232) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310257855) (lf 747687705076613156) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416393367) (lf 900803493189976088) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 666607517547266056) (lf 17114587343) (lf 17114587343)) (node (lf 3506485) (lf 909834882237677636) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 954863182198259752) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1117015860944126048) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 74772696924168) (lf 66527500509225) (lf 66527500509225)) (lf 3375461))) (node (node (node (lf 79791760605869319544422404) (lf 954863185889493046) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1369121227842846736) (lf 8412634131997808754742) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12470404363979179180050) (lf 1130512368456482842) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2040055) (lf 855765298966937620) (lf 2040055) (lf 2040055))) (node (node (lf 3422773267) (lf 1035944471588290644) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 9371972912422530613306) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 16443179112) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 999889283538616356) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621706) (lf 7822257240352062128152) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 97926090784102505085681668) (lf 1035940071595622476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363)) (lf 3547567)) (node (node (lf 56628540153895) (lf 954873077803057192) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490503816) (lf 1130494775062216712) (lf 13490503816) (lf 13490503816)) (node (lf 7315693645) (lf 7305577262904345001996) (lf 7315693645) (lf 7315693645)) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p37808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13740a88a2514122fec25383972089444e38a80bca21f31ec82c8c5e94771abc4fc82891476443c150911702be444a88bc6af10e21ab46299115834205fa51dd10f0d56294435789f90d421d5c419876b21f2279c3b0877f103a21c435d86490d5a196c16d82d9149e25b4337869709aa136c26e8a251476282425484a703720e5c0bf8fe918a5444e08c896ca22306ac0bf510f98ba443682c8c788f57209c3d5510b85120a82884c239199542ce03286af20b608048598c74a20f0cfc63c510585120a7a881c1ab067144060d0905ea1ff15cc87ec5cd1f3541660d49058a1f704140c050f985160c4c17550f781d64262418c833106240b287acc750bd63202879c0ef02ba0212878cc1717f543be2338562a1db1aac35781af057e0ce284bc0e9212d41d60829074a1d707440f850e9844e321a829c0c30192414a873c27d21cb1ae431750e380d606bc15f8148a19f0a24867507b817a41ec3a150e1903a1a5286fc0e9010943763568cd11fd6333a86dc75104fd43663578234a1af204439d50d590221c12608c6ad18223fac60750d380c604d2868c6ad08aa116465c8feb196d428603190a0a19f0a7c80d82eaa19b20cc3b550cb8d5a3fac69150c9853e431e81586949fb701347ed50c58d5e1aac32e8651034a0d041698338a18732e42d68d20a08f0a9c82d4f9f8c8a1adc7cf88088db7411c36d50c1a08e40b237fc6ff1062407a85fcd23097234e2834c64520d21f7a85ec8210e85427603290b0815b015c05650978132425a37bc45508b23482379c793017a1bdc38b46ed8e6e1cfc37686f30e021e4484e50bb8e2202f2378c0bd0e1a1c4437686f10e021e3484ed09d00f942e605e83b30e2242de408878ca16b01940338cb6a167071411c50b18396080a857c5ad215b0d541dc50ab805e08e282cc09b20b142a67f58d26800701e40018132988b0214026804f1889429e35c862aa14b013404250a390221c72850c0bd0e221bc438e813a8eab1bcc3aa509f832a0664634509d800e0eca84dc093012a31d284cc09920a51c6640f8718a12f012c05450958bd613b4518507980c641e2849c07920ab02f482a8700a12309dc847c06d057a082a394c8010e5141ae8358736a11b0654099508b84ee0b4a844c81f0e6d421e0348084a10b20843935083903e1e22840c44b00ce066483fc0bd0e221bc43c683b0a0fb02f4393907b90421c3a83cc0fd20ef02f438886f10e3a04d283ac1ab208541ce02a80a8a0e3040c0a4506f8e3e200439e506d826601e438c906b903e1c02834c8331011419e35781fb813a07ea7e5c09f1f954196379873ea0c720d43fac8270fe9418639f80bd0de61c5282cc6af0d5a41620fdc273046907ce0f9801d03f5417e35786ad20bb026c0bf505b8396080282cc10b0305415e05e875120ab207c386505380a602a2828c6ad08ae114c827cd2b1fd634d2826c0c3018a0ce2825c1d10415022e034808aa093007c01981f0a08f20c437f882390461ada822c0ef0109410e35786ad2083026c0c1503f8d72189a7c6c66f1f1940f632d86510792118c261503b8c2e1b9281cc68d05b2050c14982d08ed319ac1c78535094d1bf637e8768a037406c3b5503783b607743325035893a1ec434b86fb8df6206a819c5230ad140c60a182d2a05f05cc0c5502d8cde407a3b3c7670ed540ae40a9029904e1d62813c68d0d3540967e68034a04719dc36d476390661d8a810c7ab104e1f5a80fc6a30db54076418901b90661d5a7e7c2a10eb71adc7e7875aa0330a1c0ff82b2901b203432250178e621eb640c87ac8e4b1bec392501580b207d2809c33f0c591ef641987bc8ecf20cc409469b8cce1a6a37cc6f90ece0ad2808c6af06060c1414b8232a01f401c332500d8e62402e40c875aa0130a0c14080daa00f00bc0188582a00b078413a8232a00709cc118500184e208ca7ffc5350c120e6c21d47d9902e20643ec4ffd8cd2166436284a69ff7006c01883a49ff307540e983069fef0c0c1838ff5813a074c13982329fe7074c1184ff1864a0c0a7f7c4b9096204527f6c06901e202127d5c3651f553fae04f845d06ca108a7f4c1571fcf040c0924fe5941e2d7c2ed8b589fc73f8c6ef83d71ba93f8e6ec8de107b6374a7f0c737103e1d42183c6af060d3f7e06380d7038537661f683d51bb13f567ea84c49fbb01bc34483c89fb701a40778163010d3f663c78fd790021c7a7eac1a70d0a158a7e9c0cd01a600d27e8c6b70fc63f3e40c88289f9b07540eb866489831a24260806f08ba0f227e5c45f08453f260b281249f8f19fc34d4fc58c4e18bc1378fc388ce036a7e0c53308813efe329865f09853ef622484729f7703bc0d1815d03853ee6077806902d202123e4c81f0f913ede0ab8103024d3ed629984448d3f199c34f4fb38d561abc5844fb180d203c40444faf88de3eb63c4881f0f413eae04f845d08353ea632884c2898f131c32a84c0982f30442768c169f4f19cc26d86969f4b146c35384070bf63e8e2788fa18d6e1ef47cfc83310453e7613a82349f371a542c58f99902a1f8641387e09f2f1adc3a6880710553e5629986ca9f271a9c28d840709ed3e462de8f7e9f1f145c2794f8d8d2a1b647c5c8131f1320cc4184f87822605f27c2c5df09ae1a627c1c6730d2d3e06242848700693dfe0ec82710425) (ReplayFast.packedGroup 6 0x64c38a911d0342426c06a86ab0c46168c89d83df034e335c12f80bd0e2e1e4c03083b6a27f1ab43d287a710221df43c68717076602f41a7835504be108c668513ba1ca06941a58cee839f43543d241cd839e0734898c6031f3d44be355913aa25b097c1728011002605d4205822ca1b300cc10546f1875e194432d81a3034e1322158c0610de10aae15882ab1f3d42ce7f58d308def1bdc69584511a6942a638680bc8e2b068c38a5073a13631d40e5873ea0c3114c6964c6d87b211d2630cc6104ca099c6594c61998a098c68a4c5da15234c261ec6d509da1512614c2af05523e7a51dc5eb15d51c560d38a3b0342064c06a80c900c21abc6298c5718d2024c614912d0e2a316411c81d318aa085c61e8c6f04ca317439f80df225d31762d48c6c987b28ec0d08c53034e31a406480d70d5e035438a8c590472315c0e98c55042e44b461480930326018435586230b46318439f826318b91cfe83082028e2b28ec0d38c69225a315c61481a118a6024c0c980d701aa0184355825d187a31bc31185a320e6080c39f87d30e2a02f4630c0e518cd30f651d8c57034e31a489681a118a6035435686ab187a319427685eb179a1b5462ed0c518bd30f661481a118a6024c06b80c900c21ab47f5841f0846318c2128031003e0d3c1af85ad18c200fc1e983b30f121e2c40f88210f021bbc1bf8015092203e461e8c5d02ca049a839c21f18d930a606a80c90d5e07140e5823918b128ee6149073055a04c432e8651061a0b5c89890b31476069c35790d919ae0b944ec50d981aa032486c50b384c6068406a80c9227e42cc39f87d30e2a1c240d0819300c2320c64380e5089a0fc405e800100f944c60d38a3b2281324e6649119192541ce6149147226206848a38c7b185204c432e865105ae451467780c301aa0324357834b19be08d4665823d047630b48398c949fc33f8413f514781aa04c4862480b904e202c3225145a21203f40c98061228a450c100514581ae035406486bb0d5a1ae4357825d199608e48938033185a108c68584411a1210a44ee51438e7e1f4c390813aa283087c6a4513f834e321251dc539026228ea614c0d501921abc6148cab846a32a2614cc291956322e1a58cb09853030c064823d047630a48398c8aa20f441c63b407980c2085c01e8078a213035406486af038a072c8844ca799ba4464653513d81ae0354355845108aa349c6a5913b8b7a188a89cc26719b944de88e86b90c5216f46678ce11a0e097c071827ea0db1b5430a400380c2000c3e9873f0402003c002906c8007018438487210005414622d9050a26b446466d513390021de2898c21f1a2544be8938c22a25b1ab4229845718ca3fac6314cdf99be0ab462d512b84de188a88cc1d322311e1640887849f9301647e451298206438a3c9c77d0f25449e04c90d8a24b0154891c1d303e1448638780bca23f09bc313511d813a21ba88cc6af222f027411b509183a242425decbbd080e2dda825c619207d30fe880875893ab09a411c486f8d5e27523b6c8270ed91d668728759187e21bc034804d01e2058c042486f97f6441c0bf865d0ca221bc1a582d090df1d6461f8157020621bc88b8c73042e412a88bc17f058231e2825cc7100b204923acc17f0eb20b6463c476b813203b483947598eb22fec63c886f0ed607a463849d583b209c411c476b8ed63ee23acc17f18f20b6c43786ab0d5e412c4ea898913a61d64413881522361754112821f139a31c463982090ed607c23acc28910de1d6488ac1e9053d412e0a68c5305820d2c639821b18ed1dae08b86bb0c92196c02e84ad0d7b046408f89ae82ff1aec35e91010d561dac0bf9115062630fc324904aa22b1aec35e9101187e192432d811f09522a3a87dc26b041543a634a90e18d6e20544138824a097196c254811f175d4116328865b097d1af635686af0d7a223604d90fa8d7b05fc18686bd208a22344a9c165069922360bf904502c62fec0ab8c53022e1dac4468c7905be412a446c6ab12a60c4c446504b8ed621bc35590e1156e2ad414482a10ec21dfc40e911b044a087c638904b18e543863b5817f10de1aac145831305620ab45fa8c730542412c3b08c710efe0894870504590de43a45fd8069009a4112874cc79069643a463b50a58186033c85251118d76192432d84a8a21f1a5c40a88270eb241d608b82a0a06b11ec26a851920691bee37d87b0a09709ac8254fa98fb215a23b5c76b18f20d2c872476b8d5e22ac356911482ff1dac83a910f18f61ab435788ab02fe04c432d81ad1f5141d6357876b115641d488886af0d76192432d8c3f023e12a456f5075a0ea445a3b5d11910de192432c86a10d720a24175876b10661d5c14f81e503da166c555511b8cde1a523dfc8270f7d446688d91190d4244743b25119851619dc35082b5026244648118835223b209c3b690f8a2231ab43579110a2370a2c43786a105d61dac41987570c92196435586b9053e07940f6859b17d9446629c8a3b8ca2196c261486f90de28ec63d9117868231e251dc6ad10e21abc88a486f947604c435789f90d5a1aac52888710cba1944186831313ce0b4416c82db0696293c88a886e902f206440b486f8d5e27e414486ab14a219bc3508c7710de1a5c40a88270eb21db414f823b05dd21be4b68a3b10de1aec324865b09aa)) (q (ReplayFast.packedGroup 6 0x2f438787111042204439387430f1a1cec8968fe11a4e44bc65f91551a913f860308ca187b20eca378c6af09d7027411a417189ce34c469c80cd018e1194693835507b21bc4687817119ae13ac876909e8e2b3f8482d44eb87b2139c69880e50126018438a844909d52b5e698844901ca024c030878d10221c4405e871584aa0d0c67441718d5e34e4072809300c221bc11c8cbf038a074c6508217007a01f4380881f0dd605c400a46f189ce119469383d9018e033422480e5012601840cb835b19ae097c275c0bd0e1a207c3d08471084a109c2148d1d015a30d21adc0610d5e21bc11c8cbf03a6098c1ad8ca089cf2b5c13d825301b2032c27686ad09ce45446848d0b08460d3c38a44e795ae09e4137825301b2032c27384eb09da06640b9809300c21ab437890811fd6107c2118425069e0d7c8988cbb19ca348c68c821b01c6115c01f83d306b30d6405e51318332024c03080e5089a1c5405e8d170e1a0f9487ac81f0f4211c2840c0610d4234b46718cb901ca11340e5821b017a1cfc3878711104220443a1873b045a08042fe857718511bc656b827501a213b40cc86f095af0aac35d86ad0d7243d456b809f21012b5e56b84ed1a120d0c87250f595ae13b4328865b08ca118487a84c895af0aac35d86ad0d722b5c04f84612103107c211802722b52b5e840825f227a13b40cc81730126018435591571a5a039422680bd0e1a1c4440f88110f421e3439d8ad70c46168c8a68d21225e32e415681cb040d2b5e69680e515ad4206276819901261ab48409131013e11840138422a27b01ac0b982ab0d761ab435c913104be44f404f8461083e108c8adc0db06be11148acc0ed0c5d44f62768199012601843558d2d01ca113405e871110221e3439d913d0c46168c8a68d21225e32e46999155843e42c28a6c44d00c20f641db513d812613b469680e50332018422680bd0e1a207c3d08ad7819a031c2328d2107b22b5a618c01107612b5e35d86b915ae02a4057805708752b5e696844d0d761aac35c86af088230c40528ad70a7611ba898c4ed0332024c84090d90de31bc486e50818d5e34b4668844d013a21bc11c86cf038a074c84050eda1da33f287acd0904f643b467a50d98d5e027413a823900661ab42308422a10301843558d211a5a32e464c846501ca113413182170c46168c39f46f188ae13b404982ab0d761ab435c86cf013e118420f842300660d3c1af84450de203ac38a80db1a2b09d466946cf80c21abc6688d2d013a21bc13a80e50d9d331e2e386228e2b024c07283d921011bc6357825304b2036c11c80ed198d1b3e11c83d91972074c1318c9906b702f410b803d06b31c4486a807c8557068415580e519060aac072871501ae035435686af034a069c37890cb06b20c641ad86cf1a1e34c46a582e514751b3e1ad83590556039437890cb034a1ab435586af0d9e2bac5778d150daa453268ac71501aa035c15580e50de20c6469f46cf834a0aac072835b05ca342a1adc7150556039488e8cd286b31bc415580e5219634b427682ab01ca069c69c4319a25e348a155c7150342035c06a86ad06320aac63f8feb225e43d2155c31903421c5488e909b0326035c06a80610556068c0d281a7227244f405e870f0e26208440087270e861e5c3e79155225e1ab48aa8feb0d421aac8ac8d150da203f40ba82e505ce343c68485eb227e10445e6835906b614a436791309a2b31bc86c8d14a2b3332c86e8cd7187a33728aacc63199e341c86cc0fd1f670b940ba4717889e432a368cc5f18ca44b489f45e98e2e02f2155c31903421c5488e909b0326035c06a80cf0192018435681a3034a069c8a89139229e44f405e870f0e26208440087270e861e5c3bc85e921b23fac8aa915705ca1a8428e86d11a6213ac36a8fb305560c72368c51d05ca1a8435586af0bd613bc89681cd961208b420786d10399455e63484ed18c945566a584ed209d436688e914f05ca1ab46958d2709da1b54690831d08460a9c86c45e983421c5488e909b01aa035c18c81a52272064c03081a7227a02f4386881f0f420324356912f1a52349c69183f109da11c42f48d20a2a731bc22a8c64a27344e412f82611a0e44bc68a5139a23a332c667912f2271452e89c914aa27b035c06a86ad22a64144693913d2165454e8978d27089a348a827c6ad209d45463568d071a1e3fac2768d08a29f43742768cd6a29b17ac6844319863240fa8a5cccb04c234528a4c6d50a89451e06b80c301921aec35686b9015202bc00f8057084610ea8a2c6d5063917a6212841e855717942f482aaa283053409a50f58e2a44740d08c89987e43d4644513f8bd6104a89cc25f227144ee22c844b1a7d0c661d790e50e2a44740d080d7019201c435d86490d5a196435c86af0632115c228844b1a72334c6418d3d1a5a06cc1ef841f0846342c1af82e507f6166468c84451586161c3b58c9c8633035c35580d50c46168c38a81a1223a426c0c980c900c21ab489d831919b634f412f83d9017a44fc3888471102210943c6841f07660d546994319a276035c35580d50c46168c0d08715223a426c0c980c900c20f7c89f9141076e426c0c980d701921ab435586af0f1a1e3c40888010e221c7c05e825f18ea334c0d1847118b2109407e841f0276334418c830f09da2bba8a0c06101ae) (q (ReplayFast.packedGroup 6 0x3f40a881350e3e20043a2800314ca34d42278d2c94cb09e4897400398ca111c12f830d0556197432886ab0d5e32e416b81cb055a08b443a8a650006183c10d8d350ea2338a673c171046e0d5c89e82e50892102435686ab0556111c2b185390d5e06fc4c48cc702a234da3a8c6590ca21aac1378623224e171a1abc23704be065c0b8809300c202f438787111042204439387430f2e1c741ab8751039a348425c8c6501fa04d40a88d2e8ea30d5c11b825f0126065c03080bd0e22204438e870d103e1e843a8830d02e22b5c6378cf518aa339c65a8d210972319267ac6ad0d560aac2b1856504f244bc3118cf519c234a4113913698df018463780fd026a05446a34cf584d60c64897847507e234a2673c6ad02e21aac1558ad70ac6159411b825f0126065c03080bd0e22204438e870f10421d0c386881f0f420b9429c8c55039608b42038cb51f7a331e85f8c6698df34ac25c8c6e996b065c049909e98db018435586230b4643b469e4ad788c6119c6954357846e097c049819700c202f438888110f1a1c3c41087970e861c9c17281710a721a8456b81cd18b60d5c1d84c5b87b234b21abc7430126004c1ab822d0a3a17947d141cd85ca097c0cb80930d421aac35784ef09d244b42f581cc95af1ae4317823704be024c0cb8061017a1c3440f87a102e20aac35686ab15ae09ac62d8d3508ce158c696856518d9316e11b825f0126065c03080bd0e2220443c6870f10421d0c3938171225a1bdc4374ad7875e05c432c86510d562b5c69a846718af09bc6634ad7846e097c049819700c202f438888110f1a1c3c41087430e4e05c489686f710de09bc69f486f80c21aac38b83b90b46188c69f471788ce34fa37bc06118ad08de0cb8171012608dc20186f710de436489d8717209d21be20190dd0896334a37bc6ad08be027c211835f069e009c0198feb061a018435786f710de436411c8c6104d202f43868711103e2044380878d15ae316c8ae8cb698b701841d883b907a616b465a46f78d5a1aac155845f0ac6159404f842306be0d3c20f8425080643746668c5b07a61e2440f87a108de334a11bc6f7046e113c22a8d2c846f1bdc133819702e2024c03080bd0e2220443c6871d046e44746688cbd19bf333c25c8c5901fa04d40a88cd4997b44741aa8c5b80c2334c62bc3d9076108de37b81711a2a44c47d68171032e099c0498061017a1c44408871d046e31560308cb70972315c07e813502a232f211bc09d04ce018405e871110221c7418686af0de203448ae84b918b6086c11b871110221cec386881f0e02018401981c503a6080c10085a3055a40f462a83cb19e9316e0308cdf19ce316c0a88138a2bb027438888110e761c3440f870104ce0aac03086af19c2086c11b802f038a074c1008c97054e0ab403c8c63029605228aac0eb01b53eb61338093032e018405e871110221cec3c683af1f5a32e48618ce30436080c00983b89f5b024c03080bd0e2220443c683551f5a0ec41ec8cba9f5b0d5403080bd0e2220443c68faca263027435782690469449e23190af81e6036a68ac2670126065c03080bd0e2220443c68cd11952345466784b9224d345603090ae8def05c468a830d0cba19443578cdd1a6a02744378cc522621bdc20484b905ae31bc156817314c144c666e809d10de33141868c61032e024c03080bd0e2220443c691311a5612e484f8c6ea2630d5489883d91a7d44c603083b0994f1c44408873b0e1a207c3808cdd013a21bc662830d18c20aac03086af194e09a410b81c700f208e4100814b004a00bc15382ad029231ba68ac19701260aac35686ab08ce158c2b29131223a09e48978ccf22aa345466d878907be207c3d0847519a5456e1568002a2ab44f469084491a4544f6228844b1a5944c615590a721c9449e84f8c589a2b1aac23380610d9e0d541dc83b10b460f6468a8622a14f1aac233819701261964328826f0c46171c03784b901e6036c04e8cd11952334c62c82630892427e07e8779855a4282273d09f0126065c17290a70d5a3fac8938d4b1a4e11641308061017a1c3440f871110221e34898806d0e2620043bc870f10421d0c3d0826b1a72139c7f085a3041a08440e282a7045a183418e44e7813e1ab41a784e6a263352c693845900c232fc2d683b6a24f1ab47f58d2707b234e284fc0e51a712c062e585ad1601420613491269f5b16b41dc4d499a16347619f8cf699eb00f403e4ced8b5a32ea674c0e301ca342c1a18ce498530cfc6794ad780c233146958ced1a3e086c01f83d300f9139e210842508e108fe1a58cf482e340fc35684e702e2027c7f58461083e108c6938425069e0d7c68e803f07a634e4049806101ca112c11f825304de09e413d8ce9197e343c10d819706b108fe22580e50d56188c2d184711f5a3f820b8c4e71a6213a42778173012601843508d3901ca11240b8825304de09e413d827519d232fc6878cd70436072c0cb80bd0e1e1c4441088110e861cec116905b047e17b4614417189ce34e407282ab00c21aac35781710de2335c56b80b7032e427c687833906860a9c1648ce9197e1c5610d871495af1aac31185a309ce34c422480e5012601848408d0f15ae3284693912f197e352412e81cb21db087c39f4ca1889201841aa8ca0a1031aac31185a308920394049806104be) (ReplayFast.packedGroup 6 0x11342248c5c8a830d6c234800305561ab435586af18723184652806f0a8232fc66286d515de247c1728ca904d242ba2a0c6ad1fd6024c0cb8061017a1c3c410879700061aac357854107de30d461d82e515de325c6a34c3b8e2620043e7870f10421e5c0cb8003012630ec6534c358126065c03080bd0e2620043e7870f10421c9c001801102ea0b9468d8ca68a831ab47f5870f10421e5c00180930d561abc649854105ca2bbc61a8c97a27e325a61ac34b1a0515063568feb0e2620043e7870f10421e5c0cb80030126329c61a86d50a82159c8988cd4994b1ab435586af1a4e34ac36a8aef05ca44c46674c3980061ab435586af026a09bc311806f1fd6168c3788ca51872330c65483f105ca0f0455f4c39832e000c04982ab00c21ab43578263017a1c3c41087971a3e0fc46998cdb081a10a41728c39113e03b406d4d1f9a32087c1a58d009a33018405e870d103e1c0403e80050e7d32960cb809300c2001c6528cc307e232a468c825f0179346615580610e1a207c38087a100f611d40a585651a2f03cc0e14ca58026065c049806104c602f439f870f043e085c4108d33194a1c9c3a1912d22690d6e234835b1a0e119481f4c978daa34c261dc6bb0d5a1aac35c8c350daa1504235840d16d643748408440986b34c466b840d210210a461a435b88d201840018d17088e024c0cb8c61017a30ec64b871310021f3c68c835b07de065c2238d1ba292350261dc70f10421d0c39381970126413c653912d187534660cb8447197e4524662435b99260d6a61dc70f10421e5c22380c7019a000c049904f081a109421384291a3e02b461d435b8d5a3fac38988010f9e1c3c410879700061abc1ad8ca705ca0ef455f435b832e111c06c80cd0006024c8a4835b1a6244fc66b4c938e1e2084393870d103e1c040cb800301260184003801100fa05d410b82e50696324a64bc0030d5a1aac3578d27196e34ac36a8aef05ca333c88c8c97042e28d268bc197088e036406680930d5e11842328d21196e098c05e870f10421c9c3a18797195610348968ce9846a333a655c0c7019a109421384291a2e02b46174789832e024c0308007225a01f466782172232325a234c09300c20ebc22583d908d204d46308cab1a1e06643c44cab875e11a409a8c6107b2112c0498061032e1e2605e871110221e341a7c3af07620edc1a7835519c2430c69a446988d2343c6598199207e112c001809300c2118468483550f1232842d58d128f131e2c3c6882110221e5c388840d017a10a412e86cf985a4204665446988960ebc0498061032e1b3c6308469017a1c44408878d0e1a207c3d08701018e03341ec844b0556018435683b1069e001c210807b084a052c237856503851b3e230819701b203341ec844b012601843578171017a097c1318caa82e30184387871110422044393878d076203e60cb8003012600441aa817505ca1b3a001c00319d2439407c80031a9103e600180f90f1205c4614d03f0d7229946838c290c5d05c60b8903e99ef341c25c8c5f1a1a03f40ca815120ed05c60b8800301f2439467ac6ad0d560aac35d86b9026a09bc0378feb224e188c04c83c1068630b42208d131a1210a41f888b88f131e248724ced817a1c34388881f10221c043c6807b000e0ec2673c34f06aa33846964b0184f22c023c4c0030f123522671c2c906711e263c4826b05561ab40b886ab01f2158c2b2806107b240fc580c44b0d56188c2d18b0098af11641d7806118ae0d3c1aa8ce12186316c1db4ce18d5a108e04f842298af11640308ced07712c063a283b68f130ebc07c8751826a40fa3a2c789103e1c163d084748dd70f640308355076111de357823519a103e60b8807188ce40fa001c1710556000c06e80e301be039467281cd05ca30cc04c807100ea08dc8658075061a14e432e86510d5e348c69690bf198e32ec03782d7055a1d4453085eb1a7d01d62318d2280e3000c06f80e5186602640718ce5039a0b9406e82ab00e21ab432c86510d5e0ebc03a8237026a03e469f85cb083e32ec21c85ad0dd60fe4562423780da09ac06d407582e2117c03a40f9875e04d46968d3f0bd603e20e6cc332102334a09ac6590ca21aac62b40758006039406f80e3016a05c403087171a5a339461983552102334c17285eb026a20843c583b10d5e01d44fc41358e4e1d0c3cb81cc81f30ebc32c86510d5e2c0465d400382e20aac35686ab0006117c2b1813501f208dc1ab90e4846f027c356817108be108c1af8feb1a2e1aac15585630aca009c20f8425196e08dc3a88ce12196086c01f806107ca01f438288110f4a11da11bc6ad1fd6100c827844f1a4503e609a86ad02e21aac155800308be158c11b86b908b2112c69f80f906ae18ba07cc09f0d5a117c211835f069e00c401382ab0ea203e2375c3dd07a6346a07cc25f01260aac0308cbb19ca34640e5821b007e0f4c03e8701103e1bac39b801520b603e407e82a7189e319c0a4815b19ed04d635681710d560aac001845f0ac6159404f842306be0d3c20f84251fd608dc12f81970126018405e870d0e22207c40887a10f1a04d468b90cb0def0f942374357813e1ab4211835f004e107c35c826b01b603b47da413580c21bdc1d883d31a31000e11b82e5032e05c4049806106ae111c89e8ce71a4201bc25c8c651a5e)))) (q (q (ReplayFast.packedGroup 6 0x18346968ae91fd6117c0b785ca81ff01c407280df01c6037400182ab0d5a1abc6728d0b1866073413782e50132227406d846708ca411207cc27b06720a9c030871480eb0b941568a5a80e34394155807104d601d422380f901fe03e4223845108ae05be35686ab1a7234b41ab856281f3111c35686ab0896113c2248c35209e158c53283571a4101d607c8075032e352203ac34300e903fe18c903e80eb03fc07c807104d64474001809300c201d418c9139017a1c44408871d1a1630ec66984e71a7d01d603a816f19a605c46858a3b09cf1ab435586af05ca1b5457741719a7e05be2328d2281ff03e468e80f900e209ac88e800301260aac03086ad0d5603fc0b8914b017a1c3c388882110221e5c3c68d0b02de30c4273856306ae1d1462d8355187221ba0b7c09300c201c488e826b01f203fc0b8914b02de02f20b8c0610d56188c66985a31a16339c69e825f07be42e207fc0f900e24474049806101fe05c48a580bd1a161c3c410879701f205c4038911d0006024c61784e708be1c5c61c8d2c82e3119c69c40ff81f201c488e800300c203fc8a58d0b0126018405e80f902df000c35686ab0d5e15041728aef0daa34fa07fc0930d5a1a8435586af08c234b46858cd306aa097c17280bd15d62bbc38785e70bda1b4c41087270f2e03fc0ba40f980e209ac036800305561ab4357817101f203cc06d816f113d03e60b8807101f20c3461480f900e205c462a903f067e2c0467e4c5581f20ebc03882ab0d5609ac35783390592194432d8539099130ee135911d00da000c15586ad0d561abc51d856318de0d5c61d82e515d6227c2f591271a4130ee0308cde94771ab43578d2719ae352c7f582e5147634c207cc0f9207e05c4038826b223a01b400182ab0d5a1abc5328d07199e0b9444f90ae98631c44408878d0e1e20843cb872700e2447400180930556018435686ab09ce158c1ab83b10e8a00447d944e78006024c6a58cd709ce30e46984b0187b20aac03086ad0d56158c2b28b0081f340fc0b8807104d601b400182ab0d761ab435c80f901e6036c04c809f185a110468483158852237a07cc07104d605c435586230b4601b400180930556018435686af01e6036c04f889f123e03e418a80bc82e305c419f8c31207e11946794c31986240fa61cc355227d30c632d817100e20aac355826b0d5e0ce41648651075e119c264417182e240fa617d11d19ae117c3a2c71110221e3488e8cbd19a1150638988010f9e000c8a48ca682e301c488e80030126018435686a10d561abc233846108ca0d6c0b88d07199e349c69082e504be2bac57780bd0bce17b4369870f10421c9c3a1879702ea44b407fc0ff08190d6e0cb81991a1d05c6049806102e202f41ad854104be33ba2a0c071223a0d6c664417186b611841ec817119dd0d6e232846700e209ac03686510cb6186410882c1099103e638888110f1a1c3c410872719423f8407c8d0880e30d0c038407984ba416a038c0711a1601c400182ab0d5a197432886ab00f2111c1ad85410e8a348c7f584b905ae454c69f90d1055a2a7c3078a9a8e8b116469f435b8d5a0d6c8288d4b08b211548598ca486b7111c35681351fd6418469c4079832e01c400180930556018403c835b0a82318405e871110221e3438e8d3f18ae315403c807106b6065c04980610556000c2a08c61017a1c44408878d1a7e315c29c8cb5198d0d6e00186ad0cb2194435780cd01b2118c233845f0e2e01d465d8d2d0b9616b45e285eb046a345203cc19701260184038807906b6318405e871310021f3c69f8d39032e000c8a4435b84de1bc465d8cd304c6072c6364079832e01c4001809300c21ab435586af019a03641ad8c61017a1c3440f87011a7232ec69f86d515de0b9466991190472327400e802f00f2052c08c8125189d1046577810182ea10342f385ed0da603fe294810101fe3e7a1adc19700e2024c030846108ca34b465d8d2306aa098c05e871110221e341dc834f8b5634f2038c35b082201c4223844b089e112467a904e80e310441ad80930556018435686ab00e2158c67a856518c233dc1ec8745069d1bae3c586d190421e5a208c35b00060aac20884470896113c2248541209d10460cb835b0006024c15580610d5a10442a08c61017a1c3c388882110221c9c3a187970f1a1c741a786eb18de31540378feb097232d43688d1501e62b5e04e826901b51bae35686ab0556000c2a08093032e018405e871110221e341a7870f10421e5c3a187270e1a207c3d087010ac6159465b8d2b1a4a0fbc23784250dd634843c4c09f083d1bae00180930f1210a489f8c2f2102333a1a7c06107b20d3a2a0c6ad0d5e04d4137806f1fd6449c853846985ca227a208c19706b6024c030846308ce117c63080bd0e2220443c68411196e1bac65c44118126065c03080bd0e1e20843cb845f08c6036406680030d5e11a41ec8ad71a4232ac20885eb19d111a6049819700c202f438788210f2e1d0c393870d103e1c04233846308be000c2348d2119561e2420644698126065c03080bd0e2220443c6870f10421c9c001846905ca30c40ba44698126065c03080bd0e2220443c68ca71a2a16b488c82b11942085c64c435b812611a41ad8c350a82343c6598199207e1aac13786230de2168c6898ccb07e2097468f4c358d5a) (ReplayFast.packedGroup 6 0xc5461641838d5a1abc1728875113e22ac44c9157080e0ab465c40758cba194416b80030d5a1abc5ff8bf9181243c403a416f84de197432882d700061aec35686b91802332c6688ca918b201a407882ad016e119406d8099111e2204080c441080e21f205bc6510cb60d5c26440ada07e02b403580030d5609bc07980b7026a188c06d84b9003205bc0808bfa82df03cc035815d0305040600186ad0d5e43c42348c08816f01ac001865d0ca202dc5fd815d06960b3c07cc101029102de233823f016e0d2c67e40b788ca42d422380ad00e2426c27680f910421c3c3c587cb017a02dc29f85651f75040600d90f2816f13b423290b5088e000c6098c0f06aa02dc29f40f989da1194223806b0f2e05bc0ae81011a16341c1aa840d085203e46164101888e1e5c3a1872709da1ab435086ab0d5e0b948968aef02022baa0b7c7970e861c9c27680030d5a1a8435586af17fe30240e582e5225a104411640b788da0ec2056c06b00e2426c0018c0119a232a403280b719ba11540ae80ad02de02f2056ccd119ba115465480650e221c4c40888010f1a1f3c15580ad19ad0aae6688cdd08aa0aac63a416f82de334a18bc159010902b625c8ccf06aa02b41dc42ab987a332a05bc003180203c403586ab04de057405b81350c46036c00c81838782021a05bccd119a61124654806500063004038909b08ce119405b80bd02df038461580f98096437a05bccd1199e0d5463a8cd709da11240018c0121361c3c4108797081a109c2148ccd1856014486f407180e2097c12e8cb280e31c346654003830601c42058183062e060c18c8071000631cc63b906700060d3c05980b700e20aac35586af02de03e463a435788ce04d21a7c2ab20be0aac038835703060d3c18bc319000631cc63b8257062e40fa1a7c2ab20be01c41a7840b85560d5e35586af04ee0ce415e800318f10d3e37882ab069e417c038800318e6095c883434f83060c640018c77190231cc1a7844919050d3e10d80031902025c03882ab00c21aac35780bd20ce1c440b78c75102209ec39d904706710c6603880030556197432886ab0d5e09b419c833f221a0b4a18bc6ad1fd6000c155806108c24364670803106be410c63e8c7718fe31cc63a803f07a6038c10d807d0e02207c39b8319216101c603890e4839b0d5483f41838556417a0b7c003191101c6038903e815b33742d68ca880e3000c155831700060aac2058071039a000c09980ad00e2107a099c6bb0d5a1ae404d8099013e30942208315190102b603682ab201101c600186510cb6119c232813300e202b464141338006119c0b88465088e034c06686f104de0aac03086ad0d5e0d5c63f809504be41640c180bd18c603d40828711189620440a6871d02661bbc1568cb680e3000c233846508c2194432d8071190202b682c84c880e30d3c88e800308ce05c422380d3019a1bc413782ab00c21ab435780ad20b2060c01780f5020a08342d18ca100e21e3c12f880118b2311c38f9140815b0d3c88e800308ce05c422380c7019a1bc463a825f02de1094213842918fa02b4612434f8006119c0b88461088e0334378826f05561ab4357834f1972139c6408263012a1b4a1a7c00308ce05c422380cd04de0aac35686af069e060c01782390de6097c386c26319511bce1aa809707b21bc4030907e869f000c2338171088e1bc4639826300e20c662d58c86839b000c15581cd062f417c63d41cd80060aac20586f1069e000c1558319039a299482f8c7e839b1aac13786f1069e188c2d181cd04be08a40018c3f00c21aec35686b90d5e04d47f586f3013602646398c81190e11042248407043e2264479831720e51bce378834f083f04d4037826f055642ba18cc6ab04de1bc41a786230b46073412f80950006018435683af08960f6409a8b0102e202f418c870d0e22207c40887a10f1a45342388c851a62109404d841e8de3000c15580e50817417c641434f8006119c0b8846508c2111c06980cd039a097c04a82ab00c21ab435780bd0e22204438e834f0dde102c64190590306319c07a81052282313a377c0030556018435686af18fe41640c18c63005e03d40828c4b029a04cc15390fa8817000c15580610d5a1abc18c8c8120b2060c63280f5020a4504626434f839a025412f800308ce05c42238061017a1c3c41086ef08ca1184066840b0de232ec1a78d2c881702540018c3f0556018435686af18fe32dc69081830396102c07a8105002a00ec62546f18006119c0b88461088e033415586ad0d5e0c646408cb90da741640c18c6501ea1de20e6c0030556073488e905f18e915068418700839b0734137800305561aac2a081350c4601bc1d785a30de243746698c751952336c04b84490136098c1f8912702e2347a2a0c1cd04de000c066846108ce11942a0835709ce05c4131834e839b037c07281cc869f025c2238061017a1c44408878d06320d3c856435780060aac35686af18fe0d5c667454180060aac35686af18e60d5c65444e780060aac35686af190233441abd0ab03050c660018c3f080e05ba0b8c19b033e31a482c8c8482df025c1ec806101ff02f487a870c80e3018404b86f31941000e03880e301ca33941a182ab000601c407180df01ca03fc35686590ca21aac3578ce51a1634fc0e682e509ce2bac5778d390bd6)) (q (ReplayFast.packedGroup 6 0x1304261431780ca0c5a37bc0e50ded20861318cb4903f114c85648198d464302408c6a31f19203e3578ff6901b1aa486748098d5243e2403c05903e12016351902290070fbc6ec48018d5e3fc2001c003182d01f6030807c80ff018403f407b80c201ea040c061010117ce35285f28beb1a942fa45f18d4a17c22f7c6a50bdd13d635384f489e31a9c278420180ca08020bac09302e90ed603383b48767019c1d9440f812e103a1d8c06707610ee603383b8876f019c1db420780ca081a101c0650405081603282048277018c09d413780c604da09cc0630271103604b840c845b02541164413812e104a36bc6a30dad0ba635482e889ef1a9c27b44f38d4e13ca3fcc6a71f1d0bbe35482ee85db1aa417642eb8d520baa36cc6a30db11fce3338fc6847f01ac11f408582be02123f6c81910191f8e40c87ec8fbb20643f1478d904e1e323cdc8270f351d2641387488e5f209c39747b790221eda3cac81f21511dfe40f87948eeb1dfc3ba47618efe1d823a7c77f0e9d1cd63bf87348fb71f743ed47c58fba1f123d8c7dd0f611e7e3ee879e8e671f7439947f1900e1fe23cec8070f391f9640387e48deb20cc37a47eb90661fca3bec8330fd511fe3be847e8fab1df440247d38efa1fc23e7c77d0fa91eee3be87ba8f4f1df43d347cb8fa6200a3dcc8010f9d1ea640087b88f0720843c146b7905e1ada3cbc82d0d6d1e3641286b68ef720ac35b477990521ada322c80f0c891bd6404864488ff1ea423f40158dea00523bbc2e5032e097c18d407980ca01e23acc0fd00c642323a8c0e90096421a3a6c06d21f51d16355903a8e870274802473b813a400239bc09d20051c9e04e8ff28837027c20d40b1813202c22cdc6690b351c7e0368f90841701b4105441d813e1072210c09f0841084e0368212841f01b4107420d80da0832108c06d042108c604e82308467027411946e98d561ba2372c6ab0dc90c0e35783028dc71aac37146e78d561b9a254c66b09511436356850c8a1f1ab428745118d5a1442285c6ad0a150f2603783c8829301ac0a4408780d2021a046c069011902ae04c80aa8153026405440af813202ba2ccc6690b31168633485a08b3b19a42ce459f8cd2167a257c66b095d12ae33584aa894f19ac25344ad8cd612b2044c06901111a76333869c86131abc18443058d5e0c12180c6af06011c7604d8f8682fb026c0be417b813605ea0c0c09b0301144e3568512830702740c147178006304238ac15b22511c4e33e869a8e23013c7d8470f80da3dfa386c00318291bce0018c0e8de3000c60546ef8006300a369c00318011b3e0018bfe8d43000c5fe44ef80062fea274c0031811139e0018c1a88ef01ac02590f288db01ac0d1815f029111a60d1806b02ae41c220fc24f08231d74205c8070e990d6e03581a302ba052207cc06b0346057407c43578ac61224288434f8fa61dea18cc6c906990c5e131819705ca416c18e873b10221dda18ac34300e10aae0278fec847f013418b423982de0cfc038423580620eaa0c1c6af13a905be0018c0680e34404038408580da068c160814880e34394038816f01e609ac036865d0ca202141a58182810b0d2c079826b00da197432890f3010a0b440da90fb042200ac82582368307007400c90fb041a0b4482581718346036a0b7c0030696301a09ac3c1098904ce83d822c820302747ce40bd80d2013c04440b789de13a47cf40ad8e2602f2038c07121c901d60278fb880e31abc03a80c901aa01c463d80ad046a3222056cc7304c6019464080970326035c06a80c90d561abc3118c871906168c22480ad2232420411c8c71184a071410c80b6815b3204641844901aa035c35586230b46321c09a809718e6000c5fd8193020203840568c24820331d40e5826300ca000c5fd9073017a08643888c7918e220440278fed0e76058410382ad18a502de070873e80e340fc05b8cb31a12000c604813300ea030c06a80cf01921aec32486590d721abc6858d1300e208a488c908104721b3c64a859b088200742148219011228541fa85871a0901c603880b700ea035406b86ab0c46168c6898d0b196634240018c090266040461680ad8096030c06780c90d761ae405641018892442403280031812024c0c980c3019e038439f8219030a33bc0b48c44816f40fc03a819301ae035406486ab0c46168c0808cb90346319423b82ad01fa098c03281cb016d040603a80d501921abc11a8075034e0402056c0ad0155040632e865102e20b5c09983af00ea451c35d86b9020211040c182e502de0ab464541838d5a334c6548c2b229e10a41568a7a82e3068c03a416f8d5a1abc5308a5b080e295a099c07501ae1d4203ad13100e9040635c86bb08821ab435586af22ae319c6118429159a2dac1898a7a80eb01d481f813318f6066c0b8810118a504ce0cb819506b6317c080c4b906ad02de8a1820680eb01d481f40ad88760fd404440758cba194405682d700061aec35c826f00ea1d6463d8c8117f631cc6298c8300d203c415680b708ca036c04c8101026501d613780ad0d761aac35c816f016e01bc1d784650c4601d48938099078211040c18d091a16344c6168d0d08520fb445c41838d5a1abc172889f11562264203823e80eb09bc32e865105ae1aec35686b900ea03c406d80990882060c68491511a16) (q (ReplayFast.packedGroup 6 0x303e0778c0e9a931a242bf85c2906320c44094d479f321a5269bc06b1a6d35062ba858e9a7f10a42138dfc9a7b43847c14c7d98fa0ec269cce0502a237b269bc06f098d34d623286e29a6703ac7014d3189da1032697c7db0f2d34b62f586129a57027413980da81fb03dc07e8dee9a53018c83b4d2780ba00d2692c57f0d1619924a3c45d128d348e17e87369a4317c467ec30d04520c02674c31f05220c02673c3131f063e2c80f4ccf8ae6162a665c531094d04be082817a825304bc00d8128996b120c3b4494d8906129a4a3c3650791250639a818e926b1f743fb4925854619042c749158c0a18ba1d6c6050d950e8e1d1801f07590bb617687f3128d24061438761053d23a635188d18f621e5a435c79d08691f1e29d85170ad110c6296848309510bb63e3881505da253488d843110d624d23e3c431126a1fd44a085f919691d263d587e10b1218fc24d44318e921f1c40a87bf0862249446888e912020bb44a686a319961e32480cccf0a3a149c48a8d211201334e24184ac91a314a43e3881705da25343518cfd0ef110c63e388150f7e1d243cd843112021cbc28f80930122334a218c2ed129a024c04b80911a46339c67489150a5a12b41b7839507362344474846b0861348e28a85170a4224544748d21890633761cd84ac8f8f337446882ed129a19bc3e3892509ae1a5a68fc5fd0be7208c3f585f29a3b1a342644d158d1a0b4266ec7c7124a1d24176894d0cde1a5c2668901199b0e54420c48109551f1e3a4884111d233743e38d15120214946664d15872a12ba666c8411999340e079856f034e3f12666c8e905da25343518d0319991f1e28a8ccf0f8e1cd46664cdd85da253433788d119ba1a5a677c77b0fe217d21b0c65f0b36166402e8361074933763a484d1120232de2988851890212a2420c7490a66337442088d109a224041cd84ae9083337430485330e9221040478391087612bc48084d510a210041fb85990b42013c1de83bb0afa108c01a8547027e3efa3a3c7eb0e8d1d2667787490a4e2402435c5db10d51d2668a8915090633bc28a82ed129a19bc29488e90e921a542538769073623442ec89348e9333bc29488e90d6a025c0488095102a1d243fa8cb7049e07944a08cb50bea24d42b88d1b8736167a68ac51d19dd344e3b78d0fa016442a686c68d02860b42685c643054133be665811705da253435187970e6633ba684c7330f2d341e1b784a69a0b1a340a184c29a071cd435b8cfd8bf6250267bc3951ff933d614282a099e715f401a4cef812602440c74ce98a7613d2673c093012e11e424184f7122933963e08cdf8f5a127266ec2ed129a335e3378696997f205c24e86350d2d32a62be857b00693296241850a914f122428642ed928232a465f892519be2454295854b19ae1f1c3ba86ab0126025466e8ca50a1a1b8c3748647061a1b2c17688a69953335c3e187f11951337e66b87c70e6a024c048851d0319329666b87c30fe217f46524cdd99ae1f0c3f886550dc6332c6524c9d8a32327266dc61f01b5335e65f89250a9e333c2b74ca98bee32a266ac40b0ee1334e08f818e99a31fc43bd48a785e6229a667c093012e14542958531122a32744804ccd812602440c64cbf997e332e2fe8940997f148c4a086a50d0a025c04a86b710461dd43f585f30c1632fc3724cc98d6e18c434b4cc790460a2486682ee998b1a1419285590dcd330e8708692997f024c04a830d05da0c944534cbd85120bba65dc2751973074c1194cb78c12250449a8cb5812e02546534cb3a1c21a5a655c7c1102e1a5a652c097012a182c6524ca9812e025430289351282329e2ba85f4994b17cc4a04c9d88f613da64cc27305fa440a64bc0650f2242dc83290bb0016080a64ac09922a9324e00d81f0991714bc2884c8980ae02aa643c2e5063932163c4842306be3ed2641c3b30a8201f240fc063103e3f6409d4c818cd207da63fc03f01c6089c1f5807c98fb150403d4c7b809602aa63bc02302f931d62ab84890a1531ce0d4810b02f531c6282871c98df1a143724c6d82b60522634c4890a56151c2854c67820a31960d0817a8b7305ec82e81130a1516ce2d985b90cc9318e2c186648eef0ab43bb43698a9e15ba1b3c36906ce1992630c793076104ce04a825f05ca04ca62fd06b0405317653283a498b70d243654c598902129a62bc61d0dc531563ad82a298a70d143654c4f8d0a153c3734c4d87de01ec38587a708e9312e0d88148988f145c3bc4c4582c20aaa0b8c06b02e130fe19180da986706cc6194c3d89021da261dc351076130e602e83a4986b095c2d48610986709ec7e14c3185120ba2617c7010e32300a616d0cd104530ae1ae83a4985307e401983a6984b1b1c3174c238a6a1b2a60dcfcd03f1305e8358078982b1194609c35d0791304637a8756981f013c8434c0b8d0a1b8a604c1af180f040c0a44c03832a03f48694c018ae63e6a5ffc27b08ca036a5fed0d70f492fee7e8858e97f300bc0fc4b018f7a13c2532c36306c2199252dc6850a9e1b8a52bc7010e32434a51dc29f13ab0acc3b18756913b146c3c6486f81de20ce0b1804d210d20be39e8fd7027520b60ad812490571a3416b48298d1a0b3a16ad0a302750b36166865705a9209e07e813a904b116c836473f80ca1cfa36dc6a30db51bb603386ec8983) (ReplayFast.packedGroup 6 0x3a7470f90731132029470682ad1c3538ce42b809f0132006401586050c0e22ac45281f5113207ac05284071c41385e05288ec9097212475481191095383e80591049b3f1fcc6bc883f1c1e385c6cf801906960d047dc8e6902e6218c296852b20a221844338e33099a392a6cfc02b003207c46cf80cb0056082c04e8ed706963b8c10e8eea9b3f032c015820b013a3ac46cf8d8d04420d2c7834d9f813a0d2c6cf4eb180323ee274ec09d06823a72755c3131021385e1a58e16926f24dc43485cd10d924de2ea85db126d25064a086b69d3308ac28a86a9111e40f4339852d0a5614bc81d88ed1c7b180c6594e178132006401583411c2e0b9471e81f11c3d385e00c802b1ddd383e41f87f31af241ac00c802b06960d047dc8e0f1cd2385c7558c8120ed39a6065802b0416027404d8e991d623adc75d8d77055a39a2707ce0f037e0b826cfc217042a367a734c21b10a938ce04c809d1cd206147194e3d848208ec71e5077868e1b2c00c802b0c0a07d2707c3470682032c015820b20ee423470750778d522154442904f0a4607a4715c75b2209383e00c802b03e2026404e8e9d20fe19a4365860920ee02947158e0f055a38ca846c22b10e207a4846509b82e6237a846c88f207a19cc754903b0d2e420640a902922093bbe70b81f11d55385e04c809b048208ec70b4e1f9c3e08f4777507f83d207bc434507b845630b283bc1e910b941ce04f8099088141c62ba858aa0db027c04d854b0a1d41ae06580c9013e1aac19c8070a0cf026404e809b02e602947558e170476385265fc51f099a1e5c3bc87b1197d3b9e2fe88ec9d3b3b9c74e82ad1dad3c2e23d849c9d53027c04d852d1d513b0663488809093046408f88489af320fc45788931af205cc48d8f0b0a5a2424145809f0136047c15087571f123ff424489590a260c4c7604f0b915e20fc6bc81731e15408e2ba822b080e17d2761c49d1d6b0a84756c7610f653aae04c809d0136384c755823d1d593aa624185109af335e481188729af3224c065802b01363a5c105887303d235e274bc0191ce700ac0f84d799d520ab474b483f8196032401481491d8620fc75a8e7306723ff46bc82df10e6246c0b9902383d220326bcc0cb01923b0c41f8eb51ce60ce47fe86850d3e224c48d828b0a3a05cc17587730f8a35e431a867909e6252429c86170dc535e67618eb5107e032434f88930516032c73983391ffa35e448d4f0ba08a246a760c53910093ad676180c90052052441f8ec11d6a05cc1868e6d11260c4c4ac86851e161b92616c6a9185a0bba785c60b11260a2c3a2894912a215dc2fe822b05de17c43f887709d8b08ac4a84ec1805203240a48ffd1cda224c18989589d6b246c736c2df0d3d20fe76180c9005220fc736814908d23ad47628ec1013a026c0af8eb89d8b05cc8114ec18456417a75ac30d013a026c3428ffd0e8a3ad442a888b111e22042ea822b02e63b0275ac02b01961a14186874504263ff404e8eb505ca05cc4318f0b122d3ad601580cb0d0a0c343a282131d8a250c04d88710baa07fc75a4ec58052027404d846d1d8941863f885f0a0bf223c1898954a047416c8118e4aa0b7247c1898880a047027c634852d20460c4c49884cd121941662bc8664a0ab006401581f699a333442f84f0b8baa07fc7854ec584563ae2736c0c901963b0c41f8e7306723b14736503d82e62462736c2891ffa145409886a90f1a1adc3b2877505d605cc73688809ffb027c04d8fc3891215642894ecf8d521e32762cec30262413c1458673056a1d94814876d053e090c1744e7388d200a42368099013639ca736c6730569396e3548fc29af304c482d483f819200a48228ec3029204c423488511af22204145883f061a06fc81e8e478ce6417a41fc0c90052411444088510292391c189891f189e244481e883f1c97026404e82e51c6e06147364e478132391c0df903d1cfe06147254e4781363b3c0df903c9af303240148149037e35e237cc6f9106d35e6014846910a23b0c04c809b08da35e48118e469af300a4428846d20c219cc14581730262416441fc09b00520d6c23680c910a205240a5809f0132023c1868313061e0c447fe84cd09ae20fc48686850dce12e46bc8ec71c32396c762803b01be01ec2289054a00b0c348025061813623e40b9811f1cb5417e15a86970dfb1bf440e505b82e6416617586f90edd414601480190259413e2fe888ea08f0a247e75045813e026c821c4890a2140f647a84cd122140ee48284cd1251408e43f84cd1109401604e809b1d963cbc1728f3c8df71bec24e50038fda20da66fccdf0ef14006468849a9ffb026404d8e469fef147435b4ec39fee032401481490d3e22bc43a88570ce6026404d81bf08d2228c72385231d853fde01480c902be0522761c4d7099a225c44d843110820e3c44f839511321a9c45285db0bfe43a2739cec31c8606147394e479cf23b2c0c28e469fe709c40ec820c9fe30fac112858714093fb61358fb09fc32884507837713fd3f1e814878d04920a927e1c5fd0456208c86682e89f7b077c0f086649f67025412a91129f6307441064fad8b5a0eda7cec41d08463e6629788a69f23025c22987949f1f089c78f4f8d84c6067c85d45438ace150a7c3c1ab05fa05ea7bfc6750db1376607981a501b5352e07981a701b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5a879c68321e544fe0698027225d44f60118017024944ee1aa840ca0f3065483c4c77819e31da89cc685220544de40a9135a0520a7a898c1ed220944be303841ca25b01bc0348d6107ae356a641c013000a320a894c6050b31449e1c087830e05447608e84a0a23301bc03584c4a21b304414f51099c1a0a7a87ac0d3019e01bc03590f50ac5441e33f910380de01ac87dc481098943e6441892303fe219287ac489098920be41782069b6308546d850f380de01b430b85c8a1e30f7c7494d83843a360a876c1192215437e756910aa1bb01b4035833305220b5a86cc67b0d393bb610d82171dd9434600983b8a19f01bc03690cb8af2171a861c06d00d60cac16650c1803a082a85fc7070f1e0f641d8800700f542e612b873e8ddb1bb410150b586a20f3c1d850b3838e42c61328202810f012c0748086a15b3f4c1e450ab88ca0f22671c27719c542a606380c50dc2188a853c439213f0d7c20d50418d0e1b92282c5052081426e81b820aa11b13b40ba507b833e099c8a24827832a209a83bc0eb015141ce245836d0cc941b600e8124a0d70974103505f80b60ffc1d3505b833604ea63ac52f082e31d2828c0e90111413e1d080590b3d40f6230836d083940ee3bd87f10bdd408e3f887c2a02f1fac3ab4ce9861633a2802c4030bdd3e9e08c811f13553e16036820d0056036a796c8150fc21622783c0a51c213bbe357830b0d953b9e30b8ee38d061b8a76bc6710d253b262408ec78d1a1992762c04d011524963d787b30fca1d844924ec38aea1622760c68d09853af631a86371d853aee343832b0dcd3ae6244850b128e132275bc1a51a553ac633786929d4315e42cc4e9b8f3e1f9a74cc603014a1dec3ce84369ccf1a3425f4e438a2e14ec2784e19870e0e6401a4e118322405c24f4235803608d262fc057016131067848f170bd63c82616c57911370f042e348758ef2402c14f424598be01f2047c08f048a22bc43a8c41107e215c44d808f048a22bc43a8857019600ac105833b107e032404c824d113202947088e491c5a17542ed82ad115222947218605067221fe30b8626861f135c2918cb2811f0cec34f830f011e0cec12688f1014a3b1404c809d1c610c3e187828b011e091443f892d12a23aa448d85170bfa08ac754891b02e630b270bc6790aee3e7a43fc08f048a242443f892d0a3e0c3c04f80990c0e1104297891b02e6385c4a84d2f861a1d163418744920b0c3437248ed8626396a43fc08f048a254418888f1125a2424476822b0d5221fc052824e91db023c0f4887290ff147c7cb487d8bf6408a425c5731f3d15ae015820a861f023c449824586761a7a051cd2f0ad1023e19d809f011e028c44282451d8221fc293904f0d5205cc35b8735061e09362998e68848b3aa44408173013a026c2b58eb8814720fc19d808f01463aa412289110a6209343018e691dcd09367548531049a39a470f424d8d521adc3b0910b037e212a122c0cb01320274015809b0a3a05cc14586a91d72386474d82450d6e1dd417582ad04163aca051c08f0676028c126887d11f223b42948e6911b923b611585fd0516396c616831302e6243483688f490fb08ac2fe828b013200a400c809d0a4e30b443e8e31030a399c0df812690fb0a2c2fe822b0a4e30b40b98e5b062624c47fe8910849b023c49489050676028c04f80990136149c73488ed0c06029470c903d20da143c4aa905f0499028e19d808f10fa14ac2998e99051608ac2fe85150d52396c35b8c2d061a1d3c051909a9d33023c19d887d0a6614ac476903d1d6121f628a887d0a5e24440b989291c2f0a2c2fe907a90fb0cec47180a50132027404d8e311d32386240cc7b109350c463018ee6811f1aa404e809b0a463adc047904f10fe1adc7548735110205cc24083111d7a15ae115888e8623148c26b88790ed20c3e43e80a50319023e75b833b107e023a126c5391031023e29186a9011e180435b8775051619cc2b2824d1d520c3c81e82eb200a135c70b430f8d52180441187eb051608ac2ba8e5b185a17c418681730c1631bc82d424d8d52180435b874f1046027c04d8905045615d472d8c2d0dea0c340b9847911ea322c28888dd01470c64052827d0499023e33985230aca1aa404f8099011e027404d8ebb0f2e1e343ed88151f4e1a5c26b8e170516148c1158e5b1d723a847188f2d06220c3c05190790892114c2b54e178132026c81d88d31d52120481e87691c2e386275dc09f013217dc30185fd1dce24e448285350736110a75bc33b0a46133475b87b109221aa404c80290032047c096849d0c6a1a5c6fc8fc710293ade354881b0f2e3e0c8274eb1813e026404d8e191d8e10a47644e9d823a392a734c60720e5392e1508e338ec2207434b4e21a0160a8270fc5290a3a237a709c58b1c1b1f943ae4d9f850e04641504d79850e0a8219dc7f31af241ac41f80cb0056367c43a820b1882215c19d889b9146148c44d88150f1a320635288aa913719cc7c18f850d2a133444b85d5113622a424081358d1204d2620c5fd11550cee04f833b20a2226c1a38c4118d2227a620cc4110ae00640158e330d9614cc44c80a503e207a404f80990136384c71084ed0ada3892620c019005619a4640907f023e310219dc85701320064015866b1d5214c444f8e330d960cec1a281f103d2) (ReplayFast.packedGroup 6 0xd7c2cc524983c2074c2cd5247884647f62308626995719bc2668cab1c8520de8fe8836a48b123401a5243899a134459d52418cbe194c25f501d9af2407436c523f87223a8291ec2d1247706a4085817ca473133465952378d2e475e40a90290f56475a91acead093948ce35191f4a463205434a522f97ea2f2c351922a99cb390c23d84cd19c946ae8d587f6a1e31e343bc8815201643c434a51dfa3be1272916c8d1093d48ae7d08e42a453082c2e252278cfa1702912d00b0549488e3ab829ea4430dac01886670d5e19fc26490730522052290fc57719dd3a2674488149c8711ec721521d8d0a315a90dc0350532486624686649ab719ec62b48039ab6200a90bd1df093d485632f84c8a42712340a28d1ca423197c0a28114a41f123408a520d8a76457a905c60b0c4d03fe07380fea4131b9c32386caa40f11843155205899a128280dc6670d951f663ec8698997b32f480d9104906320c434b4d5d9aba3e0a901cbf517c22adc2669201850e047c8ae8f8290731fc441c86d8a3ff0e441fd51fd902e446a8fdc6b719de1d8432082a0a3f31fb43fb51f78342036a8fac78d102a446a8f9c5d317a133be3528ceea3e31a8c8f7c78d102a3ac28f6c4cb099a2d128f5c4cb099a2d3a8f4c66f1f35479e40a8692a3cb047c15251e3a01a0a928f0c11f0942477e75682a4917b0bcc45e51dd83b209c411851db8cf61b9a8ecc2690c5d475635285f923a9475e685849c998f1aa466351d58aea33ba4a0c11f1281474e351866f1965474687086988be71a942f94f078a4e3c1a708c5271c213a662948e9899cf19dc6734133832e04ca8cec6052339473e2308f9c9e5b173479650bf81ca42fa8e6c4891a09472e073827e9f1b01947c64543889a150a40fc19d103d321e12f8c86a31b17e48c6508d83324232764c66b1d913eb622c8fac9bb309b46ec51c98c0e18ba8bfc44922fd1c9e0d68726981b32dc6064d418bf23502671c1af19c520061858800a38f034403580270d5a034c211806d218a01c2282c1ad0a090bc613982f099031aa4640505180964142638c1ad18e147163c4841d0906470e1af84aca383007400f91bf8466036420e51bd8b5a1bb28ddc50d0cc60c1a8dcc6c50add46de06280c7236b08cc019841ca3671aa43bd51b18cae0c028d7c1ef049d46b608b82a4a357205c34a51a983a2082a8d3c291059d46962a3856ea347399c23451a1865641028cfc5d103d618046674ced84d6084263ecced0002003463e519d8d8a181c42883a2a337074410751998cc2171a8cbc0e30dd9320e33182d28ddb320c376519588ce06cc3708562a0d7072c83551938d0a12242ac84bea3231564453518f80b204b28c6c37b1a813f8e29884a8934f14744d34d5b9ab63f8a401cd5b1bc2200c6f34f4d823e2c826adcf4d1ab5462e1bd837913f914160898504a31341bc09c4c7b838e098c10040e981d231ea093c04d020605640935187890614328c2c1ad025d40be28e902ea307199453291818b0200d28bfc353084e10328bec33922f70c2c183473b83b21cea8bcc01f024931b608182bb18d945de34485c0a2eb09ac106405780ae02a28b0c3e1085a010c070844b06a242d43c590b70f061e941bf84cf08dd45562ff85889e5b19c42b98f2d0d29202e2b985cd0d2a20543f0880b0d621622858c5ad2161450e28c847b093544f619f862ea2731b5c7c586969b7f071c8aa4d6b822e32da393c50702f90bc617887269aa707c42cf4c778a5e05f2179d13d05e53036035806f098e034c06784312272158a2e4c0f721a50c760ce90d285e7458417942f78a5e1102179c06900de17246d9806f00d23754034806f00d635ac1e580cf0182009c00b814f18ee1244265849709a2371c1d282f30a66070c16f892a85e7450c034806f181a1bcc365806900de01ac6b580f700da365406980d1019e008c8ba90d30e361c8485e834f20ca354c6bd817b05e60b8c17b8dbf1b4e098c156831d039608b410386cd0c1a168c3118dda9aa701a40378017018206140548d5298ef01a4037811722ee31dc6a980c1002e02a263bc06900de31dc0c28d7aa2ef01bc0358431098e151c3f988f709ae241a179c0cf00460bca8bac06900de01ac6b580cf0046066c0ca8dbf1af60bce179817aa2e7197c25651718bfa32ca8b7c535095d45b634484c8a2d714fc3e7872288e717a43d38472a2d31d8415251678cae13228b1c69522bb40ac150513d80de01a47a68fe3227a0f546f04f4d87ba3d3289ec06f00d23f8c6f34f4d87b20f7c7bd45c9a2ba458c1ee83d90b9244f47a6516583961cfa2c8c60103de0a947068590a2c745748b0c06f1ab5427612e909ca2bb172489e915ca2bf20c488d513d82ca44f28aec06f00d236cc6dc83d51b6d455e215840ca2ab085485c51538902332a8a8c67b0d35437634390dc9e1714647854e339c66442a8a1c027002e0ea430483a4a1e318dc1504d5d902a40a46bc4d5b9ab60fbc1f88f749ab73dc41f98f728b93357403780690b92356a6aecd5d07b243c2896d14312413576034912d1ab9453e85b83b8a29b15d42fc858aa29715e42cd4db18cbe194c2624d9b9b62366a744d0290549172674583f31d1117162e486530b89452629a8850a28f008c00b812c875b19a41d651458902337629a8cdca2871a2486751418cde)) (q (ReplayFast.packedGroup 6 0x310e0f78ab7a26e3e0a24cc697102a1f848148d4109320a92552c66f22e11d1e2ba85f91a820dbc22286270c5e0284305827d0bde1d1c12849bf89fe4b9c08f85270a5e26fc5528c4303de18044808bf5156e2ad2552c11f0a4e14bc62181ef0c022a949648bf498871abc95f8bea954b07cc15287610d6e324462182dd025126fe29792ed137e15bc29392af0d1e047c9018aa50d4635e4300875aa5df1cec8d349bf823e149c29792af246e13542b791cd137d4bb608f85270a5e48dc266856f17a54b861858eef0382193c0dc900901b618ac19092e0a5cf149c20192e7237e4bb4352811f0a4e100c2fe87790ef6402c3f88d79155a2abc8fd871315514bb6352811f0a4e17f435b873525d74ae40b6818aa5d307a415252e789fe149c20192e7237e14bc2b792e8a5cf1a9408f852725ce17e43bc900b102e1eb415282a10c8618dc24f85870d294b9e27f852f0ade4b9a974c6a5023e149c91b84cd154235e42fe875aa5cf047c29392af246e13548e689baa5cb3bbc326850d02ee40248e452e389a217648f852e184ea0c0296fd1bb02ee402431552db8d124b361e084be89ff17cc27f528f8a521a9481d87790c16402c371867b25a22a4287ec1ef0cf243f2904c5fd0d4a2d645cf8a8b0a52029433c87970f3e4b7c21a4e9b886a3a6c2c74941814a4b322f9c30b24111406338928e89ff13fc28a928509fe149c2948b61254a1454280890116bd14065ac81ef0aea1ad4347866f1fca3e6a27fd2b1128213fc5ae80a5175e2e840f786030d461adc3a785f304a113fe958894109fe100c93f92e10bfa1a9496d877b0fe247ec8df830b0d5e2e8c5cf901b0cfa140434e913d06094b862fe92db0cde4b6296ecb5925a229e296cc6a50f2e1e7c35b874f25ba029421a92d925bf0dbc3c6881519661a541f383f716414b763478b5903de3f9493c52db8d4a17f435b874f16c22e9405292d983de40ec96bc25125ab182c969c27d0c594b460f792cf850e0a7a67ac37b0bf61e5c3bc91d50f3e1f7421a82412319250695884ff19ea100c4a052cd83de0dec946843505461e7431e877a9283497408f92cb014a4b3435186b70f2e25043b0879f02da35e421a837b15560a4418386c9114d4b3608f8bed03de0dec94682a4a59749745bc8b8503de4b2635192c7a2d21ada67ad2b119e94b163528b87170217f4961c77b0fe247ea67ac4ff19e94afe185901a99eb17f408f86a50d6e1d8495f92c30d92140467a8306a5871a942fe811f258602944a0816d061646ea961c6a50bfa1dec3f886b70ec2100c95d91fb256e4b065bd871316ed4aee35285fd0d6e1d8495d52bf8d4a17f435b87610e6a047c6bc92bf0d9214041838291256e29fc0528190a57f17f435292b3014a4a5694a8940a5671adc3b0856f25654af69578bd6a5772df495bc1ef05494ace08f92af054a07bc5b652b1a49647f420e52858cd23bba8fdc5770c1a17ba8dfd20b2075354e13e862a89ff100c11491bf1aa613fc8fd86b50a524a945ac8ca703de1ff43a785f3049547ee29384fe9203199c77744ff89fe46fc6a9822923f61cec114927f080624028fdcbaf16ba2e8492e81ef2561240635291d516b2487c68f8b9f0c161712474c9010d6d17ce13e862e89ff46fc6a991c1045204b42f988e9061649fc35792b3203613fc8234bf7970a2a0c0f78ab78d460a1c62a48e98452100c352811f0bfa47ea2f9d27f080617cc92e811f256e2fdc2958501250a0dec9468d7925722a9455b88e924094ae61858291063e0c0a942c68f250a48da5fbceef0c9a2fdc28686b702da1cd40c552b7a4ba2fb45bc86a3014a4ad635b873503214976300860316f117ce08f82290d4a47542fe879719de17cc3d8863f0aee182c24e84cd24ba14ac2b751d9a3b208ca959cbf517062fac0f7860325631a8c0528f979f2e093a8dfc02f006246fa924c0a50f2e1e7c21a4d53a3824924019836d06be354a924c41d24923f4a957c4cd25054ab629392ab8a4614a45ab52a980aa02aa953c52916bd4a962948b5ca5473834151529b8fce1fa43b087b125360a8a950c4cd246d3b5e2e68ed6a53f122468e529d8cde13343528cb2a537190c24f52998bf617e45bd5297a0561a4a91cc66f24714a560b688a6a527123c0bc850ca52307b466752098d5e0c9490486e70a02200632b8800a51f173434a528d8ebe1d843d886b70c76127a945c5ff1e594a2619992878d0e1b9a942cb83099a2dc2941c11f246d487e2fd921e91a3234425052379d7a48da940c6af0522349293fc36508ba107293ec3f700a20ffa93dc4610c4546c68d886e6a2cf459c18352798d4a15d42fc92779fa2162a89bc287226d40ee35285750bf240ea93ac57924e71a2433251a3a346131a931c6ab24c549c60638422a4df442c150828714bd49b62ef85d3148149ae7448696a4d340ac34c51c3813e00d409291c2a4cf499459b84dd1375499626b84db1329498e3428664a4c3041409248d585e6235292fc67f1cda3fac81384bf098e122c246842301ae0522929c031003e04aa013c02724a549765e88689097e197c8bb5035823a40d2653c5f9194d496e0a184c6a4b3176c512525782da327292ac5db14a1494e0698422a4a30db421150478cfe12fa618c6a9208d1d9e3b38c30a49f1ec43f3524da21640ac88d524b86da) (q (ReplayFast.packedGroup 6 0x2ec45d18b5f0a3640ec30692291751227623085fd0806036467480d706161a9444e817d060e0a1432b8ce51a8e14743bc900b053e0a840f781bf1f4d227667480c7015607e47128673050e118467480d9080633d42fe86a5113a351c7f2851b0ef2402c14f8efb83de4aca712ca8b152629e45438a8903de14ec77f8efb085a389244ec5fd0d4a1a5440a90291a8e227496e4d4797162e4c6a38b8c995714ec6554fa18a3a148c5c44e43a49610826a3c66f0bf217348d591fa9a3f0a441844cfd8bf2351c7614cf58d123392655d1fb20c648aa17dc81905f520ee300878c9033063441d47e790321f9a4a0c4610f1120ee18583250dd246c4230861f1282108a2f9cfd11d850bee0c68feb05f61b1c30387890842036401982330be60dac01880d719d206fc0be814922cd17ce0c682fb0be6181c21087891fd6035c91045f3831a0bec303849d08420d7c30285f71fd6100c2f99001247248bc5ef8bd325c60fdc59d45f3880606347f582fb0bee1b1c30286070f1210841af803301b208cc92b86a5093a32ac67485f321fe3e847218cf516e517ce2ba86a5093a19bc2f9847b107633d47cf828714f917ce24e929d0be62d8a672c20b0b9532ae67e849d1a3e32ac67252578806495a910ce6d244148e6351927b177e2f2c5db8601247146fe3b091bea003497493d8bcd17da2fd45f08b850d4e11ec2669000a45f32ac917527b8a32147c5db500186f6400292fc20b0b8d491e41a922aa45b17f43cb522b8c1a19d436b520788f640027d0c5f90d4a3e8267ecbc10a3248aa41dc47b0aea19bc3528e430a761f043e187c50fda1fc441d8285194e33f481651bf8c6e0a7a68fc49d0bfa347c91590ff8be62da268fd1d307ee13442668b2a99cb474c1fb84d1166d127628c85250a3e2d8a17dc18d09fe0bec0c6925f093925060198232893b047c2938403093a1a8c6728d1f0f12108492e80d900661de4119900b259633a46bc89411555339687f8ce517d5127608f8527179a2fb424e8bf50d4e11ec68f8601248e2f8287fc6a303de18049634ce5977e33945e9449d8a4e2f345f68b850d4e11ec08f85ff06f648b217dc18d05f6347c24e84ff21fe149c20191bf0fe648aa87fc6a50a4e100c2fe88230fd6189c305903b0bde2fbc2bb871317d1127668f84ff0939347e185809f0a6643fc77780d901ae481c327834320220c040be802f0465127608f86a50a4e100c2fe87791046402c3d687eb1af24adc313860b1a3e17bc114863f19d2127492cc4cd1541495e08f86a50a4e17f43bc882320161ef46bc92b7155e2f0c92b92b8a48f133466f522b8d4a2f545e085fd245548260f79278a377149c95e42fb831a0bea87fc423003e32140e080a89dc307fc7704c91a23e49ea27fd24b248d0bee8fe878885bf195c33085c085b714cc2b7418d880613fc2fb86bf0d8a1814303927f19220634773928905f60b6c5d08ba7151e2eb40f7867921fd0b6e16d8b5f251e2e8a16dcee724120b6c294903b0c161b8c33692d885b72d6c53c86792501063664884ff0c0e181436386c50bee0b6c5d78b5d254a1a8c0528ba103de1dec3cb840b0e66093c11491bb02da0632128c40b0fe2094496a85ee85b7496435284ff0c0e324430285f708060b7c0f792b503de181c2fb8b5f05b629e414392bb23724aaa95dc6a510e90b7e3528ba516b22e8c29487791046402c3f591fb173e19f434e82db05be2a2c7d38d78a56707a45105259992213fc35286c50c0e18142fb840324b207bc95992b58a5202943bd903b08164b5a959d27f08062d843379280a52b1fdc3ee8ccea5034b642b792aaa4b349fc2018ba516b219bc29492d8992313fc303927f232632428dbc607227e1b1c04f86e92362118430f91b701b50bee357867b23b6356c371841d207a0dac28682fb0cc947061438a84992313fc2018c910c0e181436285f70a4e470408f81ef12824b245c24941823e149c4a051c18a4e2de45f680a50d464a5275aceb50941324664884ff0bee029408f85250d4a4ad2679c7330321324627f86070c0a1b142fb8c9119e607bc08f85270d4a4b1a679c5270d4a100c3bd87f123f64acc9604c918c0e181408f852725750b6e1488ce9063e1a0416d873b059d26fe00e874c8be714943528cf48a131a2c357809f257233a428491c11f7a4a0401a44ff8be613fa3a3c2870cf21bd227fc4ff0a5e4a143a3430f8bfa0c3a480c5a10b360e7c67948f78a462e5a3a3c9bf09fe14bc20b88f7013e24040f7874712064b823a3c4030bfa15d43a387df0fd62a9690585ee920323ec97048f789fe14bc48084ff0a5e26fc9768417013e2a9429188f725c92a962978417013e100c5528c9125be2eb2648c6a30a5e100c6488ba1173218040f78eef09b61adc32689af1a0a1d849678a8e99231a8c2fe86b70ef61d3c3f287f123f649640f792790bb6324292ccb9f172a3bbc26b864d0c8e4b345904aa5954a2e845d6860124b247c2552c52f082e027c2018aa525bf2e8c48391d520760c2c114860b25bd2a963518aa4992317f451081ef20763504305836f192218b2978ce0d05494bb65d78ba5173a07bc291927925da24045d852ed8bb628a288fd11f0c5d44ae895862ea5cf0a44901c68b05a526fe27f852f250a26fa8b8c4891ccd416634690589923111413e80a104a1) (ReplayFast.packedGroup 6 0x4162955cb0d0a422c7a89ac6a5226933266648761053e18f431b8cb296e317f43018b70a5334a642e985d513fd4a4e9499256a53b133426884d513254a6659185df14454a563398671151921d60f48874a527133c2698b3ca51f2e7426b8b28a5032e7426d89b2954f2a9c2658a74a4f72a242688a6ca4af27044cd84cb136121161798844a40b147c902524b852e0c02559c66f0ce619c4559523f813602741824297852e0a6401a5229860a0c0c04e8657245120064009220a4731a9c3528bca99932074664522f84d208ca914c32520220c1413a86e4a44f0c043a18664a4430c943734f9390461ef47c9520987360d7c20e52078cde392a8eac6690d5e0a5c2be8664970b17f43018b849a17342c2794d218aee18346908f7ea38717f43018b82a3831a348d3507588f2190c83a51838c1248fa83ad075095944fe7e681f0a26b1a8c3538bcca20f0a441998300a08f07a49674f9b8d4e481a74dc68323053a263578035052e460a712cce9063e4bba710c119054932ae1af842097ef3884318863d1c952dce88d8a1d9f362054320913490d718dc88446399d121a62013d13f004e1084019878906d600c406b8feb061605f46ad818d8cae12fa013c18d0cd614b4435818d004e44fc29684830a1a05dc3358eef1c4a17dc0b68403143a14b4241850d02ee19ac7778e250c0a17dc93f816d0806148c218811716e618e4351879716f31ccc0c54b7396f2399c5fb463997da02940f78b73022e12b41b784351d361e7431c877a96e7063c398873520161adc31e82a295031cc439a900b0d6e18f41504a1d97c22dc43518a1c929b18142d047698c0223a217ac6af1501009e013818d05ea3fac87e842106d6411a17ac18d0906009c17a927f208d0bd60c68027090614b4286866b0d5e181c36582f50ed24a4c2e5839d090619ac04f9107129a19f48c1494d8906251c82345cb8a5a2532284c26b0c51009e0c6802706db14c42b740278a1244fc3c4921d004d0946128851b0a2e2dca128cbb90a422da2013c509227e009c21080310f12035c0be91b709fe4a6401980d904660db42308feb08060c2c67485cb1956094496248e983de23a2655cbc117de2f546558be6a3731a2c2c08664a36f148c28e8bb882ab01dc0aa513fa1fa06327d4c73b0601339632f86551f51172e6ad86570b96339439d82770609356e183830304e608ca013c509004e063487e8421006600c400f836b1ab614c40df91c29ab743f4721878908c2108401980d904660d7c1b6836b0062035c1858feb02fa4ae418382850cae33946ad8461227e459e3628626a27f17f435284ad022e3f3a6adc5fd152615d46ad50fd8cd6181c29a8eee9f5308242e54d5b8a3a148c54a90fd17692e9e1f683e707b63d625b7cfa90d2d2a061488ec8943b14a45d3486ba3723bba284c18d143a14b4949866b1dde17dc30384830a1a05dc712886b150244fc20181ef04a215d429684830d4a19ac2018779258a2db428491c096db402c3ee82a316da163a435ca81090614b43358eef0c0e18142fb86a508062dec05284a70ef60dbc4354a818cd614b4777860723722d6a50ecb6f031a2874335852d1dde181c302913f0bee120c286816d25261a94201877b0d6e1e7439a8819150214246ad82512412176c4ee4d5b9ab629fa540c6a50cd63bbc2fb877b0fe247ec35b87350f3a1de480586070c0a459c8ea822919d2094454048198ef2402c40c8d7895034b4454051679ab62dda50ec4830a5a14340bb866b1dde389430386050bee05b4352840322ce100c12892090bb62872128c6a50ef615d405281ef04a1459e5d38b7c96df0634241852d0a1a05dc3358eef1c4a181c302913f0bee4a4c8b38b6ea357045c6bc51678a5a15ba5b7c5230a522dbc5ba4e25864a46da5b7ca930a4614a40f7866b0806459c5b7850914fa0a1c14f875d0fca38928b3c5cd252a47ea710ccb30ef218dc71050ff8c0a3a82831c36f022e3b7277fc1e9146d3b769788d40974f1e5c05287330f3e2e9a712c52d0906129c1b781ef1a81356e0528ba7886a063c5b6c36f022e12b25adc5290a462dca549c5230a522db244ec68b2305206608b84a885f714b4241805d00b212b20c6c18d1032063421082fb09ff181492542fb85f613fc5ae8603031a2e3c28d842106da0dac3538ba103de2a4c5d6889d11d22a3a549c4ff05f62d74301818d08422e3c28d835f0d4e3fac3bc88170a022e9c7738baf22360fdc2ec8b2489ff389427f82fb031a1e2421084610066007c80081f91fd61e24210803106d60d7c230836d244e227406c803304260fdc18590011dfe356c06b809f08062a4c76e8b5b20c60c340be90109dbb43fc76e8b9f144617745914edd8d4a4b0a5adcb8d0a362d6a549cba516c22a4c5948bab14520ddc0f781ff1db943fe35290ff258648245cf50638c1a47ec8318f7ea1ff48245d250018c0a189a77fc5fb0bf22d6244ec6670d5e0a44340866489ff063444e860509fd32ae2fe8caa9c871814721489d913a38960c688199032009c7f5809f19ea1184211803300620db4712830b01aa0c8413a817d060938963038623046633a431782830e9a389432b85c69c4b0c2c06d8d4784660c8c1804cf58c0e189a44ec81905f606347f584030f12108406c8461006600c400f836d06be08cc674889d1722)))) (q (q (ReplayFast.packedGroup 6 0xe5475053d383663bbc19c53d184ea3ef4119537f8b7a4d6285fc44b217d472e12d91ca990f065c643533b8bf24cea838c5f920e14cae29a932a9f43149c7d04ec38bf23b0a68dc6091a35385e295937e96131a8c58448258d4a385a05bc6a7016d10fe1338824887b10fc362843ca79f0f9401f807aa79b024c83c53cb8a361de29e4c53106d14f1e302887ea78b047c88553c38d8e18aa9e0c05b074940be817900da01a442a9dfc1c1065d4ef608c8e4a99b7187466d53bb83820cbc627524384de352a197c32f065a036a895d12b0c4d3a8e2a38e79a4862c9426b8b98829b39e46dc814d1d454ee629d8804a76f014404544438132027c22153b5928e10ea9d9c145098a4dc426153b1828a0b4a9d7d35b24314eb60a18d052757198c68a5177878e18648bb53a98c3618b29d3c2790c514e9632a865702294e8e2bd838d0b314e8628c852511bd3e6e2d0859b0af60e92427c5191f35211e42784d709b6211a427c84f09ba23229cfc68d09894aae330865305a116ee2dd8664a4f711ec24f4f05a556147c2928b109e031a2c2e34aa7a4f62a9a77ccef91e023c129cec42100e14e6e2be8b56a5ef1a3497b539983e207448184cc78456331a9cbc8bd05e6133446353938456092a9bfc547114d439e77b8e4904823cc280bc22b26ca3d9e80b85f09eaf0e6c2224b098d521a945844ad38c0617f45694f29813602741834ef19ece3d5a774c09f26fd38fe35693929c6f38dc7948e3f04823bc271bcee90476091c71b4ee99c4608f47744f018daa3c02377d0e70ddd3d9e7b386d51ed54e562ef85d314994e4e9ad8ec6a72309a42754ec789123b1a9c7c3570a1d4e3611582e8a7174a6426684d116724e262ea8a02a70f074c88b52ff8cc2075497f5385a5720b829c1c1a9021605229c0c22b1979324e0178c92a6ff0d7c01a5367a6ce2b042688adaa6cf13349b3536d9b5e18aa670cce100e149ee93d84d726d94df63018a12a6f707a47725379828640c468a937784ee08329bac94725be12fa9b9c27b0c454dc623183c8a6df4b7c288536d94d229b42668a74a6d7282c51e846b14354da6345935b0cc93bb65a685d51419085610a8d851dda3b6a9b3c4d715794d960f49104a6c728a48a18a34a6c32fd41158b0aa6bf0f5c1f88db2a4331a3490c535d956632ca9adc29326b536be06280c70c45085610a8daea6b70a5401a485985e621629acc27904194d5e9ab899109b62c7a9abc4d5099a264a7c5c66f1f1544e63379138a5f7175452852939e363bd410b8db8a4af4a4c92b92fb17351e762fd879c842b088410a8d90a6a336ec79d821b1e3d4d3e346848d052a1992947d351269e4a3a9aad1950ac606c441550318d1a40c2571d10515c54d4e0a182cc954f2a9c548535196a62ec42658be2a69f13442668b3e9b5f3c347768dae98fb019c63e534d80b604aa083c107021219929a2d3451e1a087c6d7534b90ca17544915349a102446a7e0c46b1f814d1e2a8814709914d1610e82271b213f061ba84cb1ec520de41b9140987f0c8461f44159f82321420a8fcaa6874d0c26884d513314d0e59284dd135d341e3398d06a68311ec28c92f4a67f1a242e14c4b898a312c25f533d87fe49f48434b7383de2dca99dc5750bdd4ce61998c4ea66f1a2c2e14baf8d461a945d7533186f64cc299ac54f1dcd4cce1928c4ea62b4c548a152f5a5ea208a3d1c6d10f454cc61bc8b18a65f154c37446ff8a721bfa951c5770be1491e3c69246a04707bc9518d4089eb17bc81184f49f271a9428d8f9290d721ac2c5532d8d1219948c0c57f23014cae303838f08754c662fc86a503de1de480587dd26314ca60f78492a64f176c51f5325871212b2614c05d185113ce32184f2a21b180499248318cde20c2683c1ef0c02443423c81ef050e0a7c3ae87e51a0e163a884c36f22123502992c1ef261e1de2371c5390dc54c3e3ee900b054a0a7c08b8641261e12b2991c5f71ddd4c8602e8c1aa63f0f041fb531d8912322a98dc60708893b7607384708933176c4ef44958b9a176c51c44938932124c24a8edca633350424b82a4a62f4bd43ab4c1198220a8a98ad24f1a812c0658087dea6273bfc9674fa985223ea48d3510d850e4432988c51f023a4b1a987c36f0b1d20e641c9070a61b181c80d50718aea17c2706c1ed1c1917ce35285f29c1b4b3c7069070a61707bc984d10920e14c1e35386a5177d41863bd857520c1327664e9305a04617ba981d00b24bb4b3c0f48a04a31b17f492e4fd18d4a3f448c653018986131423185629c9b0dd47b18f610852393284dc27921354bfe2cc92fd80ba07c2913c6af244d48b6352922c9f171a5c7c586d8a5f7136459352f988be1e2297bc48b0cc94bd63de84f2a5e707a451a42dd85ba1a72977c73b25db0af418052e5848210d2971c78d106a1b5a914c32524514b8635186a517e94b7e22f841ca5bb15e496246e38c161b8a96cc61d0c4d226e344889aa5af09e410552d587820ffa968c2871f9d4b360e9922ea59715e42ce52c985b23432962c3c122ed4b0629c86e6a57b18148a552bb83ca2d5e302859a893b12745ab47af8d0a48823cec47b080e132c1ba846b093610bc3ce87ae96bb180c2fe8b5ca56f050c41551c1863e470295ac01d00660e925abcb570a42145c5aa4b5796ae146c5c450598cd2) (q (ReplayFast.packedGroup 6 0x1636360836888ff11fc00a429d8ae619c434a880b102a0a743f0858c8b1341a42c4540588963ebe7d788caa807066c2e453cf81ca4f3a2f9c5f90be5315e2af8c56a3db2e8c8f68bd4a7ff13449ff5401966e47b459051198d7e189c88f91190c8e19347e280db08ca12fa9ffc4d7172923f688c88fca7fb182c8a053fb972e136c4d653f983de27224dec4cd09aa26f2424c66b10914466323864d22314fde794883ea7eb1afc3138d0388ca0ffa47ec6c10d7e23f2483cedf0c4d23f6681862e90c3191c32583c10b82193425f8467098a06c42e386bf0c364fdc43048fb8c3618a242fc11f10bd2186035866b01b615ac0a1884890bf19a432586470cce19ac35f864d10be218447e8ba311f617542ef8b9f16424fd49fc48618c96191c333866b0d7e19342e885db0bba2ea4483890927f62c9a42fc6690c96191c333866b0d7e193442f8a2110c2289c2ec85cd13fe288c9fdc3c127f313142e084bf0362119c30d80db27ef18bc07883fea7eb19a43358b2107822e7a9f9c3c7098d3dfe0738f7ea7e31a2c16b44f58bf6101c28d84f4a7df0a249f6c22b05dd4fae0f6934899db28746768628a7d33c7c75282ad1e7d4f9e0d381a110010bfe17f8c71244d4f962938fce8a0707ac8a6436b86d6140c2115243a30a142a482c60b1209479e0f7886a9b37366c26892428e931d248f34f5f880e10847af53e3858a082a8cbd19710a14f861e085c0a7bf0cac3a253dd83da21aa9edc0ef03854ebe29a839b094d490e25389a89e1f4ebc01a4edf88ce490a6cdc4d1090226a22b0c6850ac21b9a37ec3130ce617541a386fd22350d1e0ff83469b173b7c6cd8d8a9dbf3b7c10d82171de53b7e76f82211e1d4f6607182271e4d2dce337860116e54f5e0da832b208206ec66d534b89024b06346814309894a2e33586ad0a5a1b2a91bc53b228148c6295817ca38f33841af8070905b1204428882d094d34162408d049603146423d857506f645542038b00a37b32dc298919780b6129a8c3c31305160ba28aec14302d5451e30485a0a27f11648de5127807e0d4c2159127225b037c03e4f6f84ea08c2792c5270f193c8e7b78f230b4e3c927b7c5ab0b523dba887c04f227d43e60f7893c8ad715ac06d50f3844e0202876c03d00f543ae108820d058640da86ec02f0249433e0838124905b040c02d882c9baf375c2768dd0a187117c84f50b389ca05f282bc35508a20eca80fc03900f5400e0bd8f2d80363cb27f3c28b05d53dfe12d905723953cb601883a69e4f095413f4e7d809e07c2731c1d904e2082a717c04d1fcd3476026812a981b2f445cf84cd17cd17862d490b30e821f4c2f04c01801a004c39f4b6f86be4b7a15bc06300ca0ada50ec2790421255e2a4856e929714b48c8486b929618cc435494b943a1a524a2c671180124fe08f893b8a4e48da499c44908e124be26d926a92570f04344857921fe4af41cc90eb0b8d249e29180a2924715fc1e285c68daf19c430686d69243400c80f441b88be106a487c6630cae130a485caf106262a82481c535088923fe24684c491df017477448e78b5a16a47a348e584ae465a37cc6770df220121acc06106b123860ce85c8919f115c85a48cb88a20d541d848c782161c9a09dc19d027522d62969186915b0c3496048a181c601f2448c51f254122261449206910f443c218487b823e35e233fc28905d50d1e14582b281a705b440440d1872a44a2067c0d1068e19fc3468891050e204434289570d46034c06788d5187a34dc60688ef0ac6045c29085cb072a24ec2ff8fce868f034434286890d1a195440880d3019e0bcc1a3894b1112233c3518c3d1a6e239c2b185210b9614b41ca89330bfe20621a3c65501a221ec1a388778a6a129a1a3c0d10d1a1a1443d82f3068e21dc46c8811116a148435182f30ca61954301881911d21b142cc88ca90f70bcc342834711b21a8c34688771022195443d88b50a42221c40c84a51819221e30188b490f70dbc179839b11961804796434790221a1434680d3019e30f469b8c0d0ac6045c2e5836f072a0d1c143887b11ca4574280487b8a5a1954290928b127e1a8c3018818868f21ec945888681a334dc29c86890cda204406888a1068e23fa450cd370d0a14e433683471216217c2ea88370c1a240a1a3c51f099a2dba068c0d30d0a033c69b85630cfe204406089070a3e451c0e1867f0d1a2244143868512ae1a8c34489451a6e191c32b91c700d601a40b58341068e047c7e780d10bee0c0c27e86ca81a322444ab80d1019e01bc03688ad0672442c18987571cc639f47c485ad1efd220e29384a090cb1aa414486f4909b14b4285481190ca20443f9892a8df71bec34948119022248c338934b2462220c81487e105e6231c408934b12460304037806d00d2005c8cf892123fe2384055884d21f2029471748838fc220444918883233e2482441c8112696248c338869510263e243fa82f3118e01bc03491ff11c224bc49180d301a201bc036806b124e188c2bb860d245617ec2f78f270a72101c87c8d1d0912243a408c8110bb644b2408c06f00da1714879860b125e249c88d8811102a0c343fa90c311063aac450830b0d1201b403785c50c16171c867866112420c041149070a18701bc036806b0d163c0433082d6909b430c86e82d9114243b442653d58c0a) (ReplayFast.packedGroup 6 0x27404d8d89064a45f432b856a9163087c11382251db100860108873044a087c45888af01364ae46c4832511260c344ac82870cee28ea458c87312a200841128227111f17f49c98e0f0e951a7685b88ca831b0a447944021831a409c010894912a200ac065820d031a02fc00c809d01364ae4457822b0d3a421c16c88730032027401581f126f50086010888b9d2e4af234ecda70b563632324c019013a00ac04d86051b0e023c19e830709f307c4330859a831b361c27c818d011e02fc00c9087005600640f880cb042603341928e6d26e6224c4a88959129221cc0f4860d1dc106366c3808f064a13e46c380cb0192027404d917d031a195c4a4856b86821a7227ccd870042032c015820b0196032404e809b2196222c341917c831b032c06686230056084c6ca85ab09f100860c687f3127a502c4a480cd0196032401080bf013a026c2b585c50c2e1924445c65723311e666f885871bf907d6458891f20ce23ca0c6c18d03ea1a0405f801905ba421a0fac1f503191bce6bd890883eb24f405f8019013a00ac04d8873210e254495c82d9115e07d40f5869b84563b92209c18505450cee04e809b0666347a0c6c33b031a104c813894888270cec20985d1204e21ca209d02712790d5e6c18d7e8677063419d8357082519f606580cd0c4513e606580cd0c4613e2324d17d1b0d13e6065802b0426027c6cb809d09f236742d389428827104c2d587f31291104e065802b042600640fc8d7f0d3643e21abc6850cae032c01582130192027404d917d06120d5c447894312aa22ac2d583131b250d5e41f80cb0056084c066809d0c460d5c20984f90b56222c4a78313115113e66c685eb1b39104e6d185eb1b890d5e065802b0426027c6e08d6d1b2e3c8c156888a831b032c064809d01361bcc6c0818d0cae1a2c8be418d86ae19f40c68131242a3604065802b0b8e4f8c2e38d810de61e621abc09f013650243798d811916104c75486ad019a032c0648021017e027c04d83570c921b2427c852f0d12032c064809d0136353c330917d1e52409c49e890911e22544457837b045636926a7c0cb0056171c9f186649917027c04d852b0a22195432f86630b8e1e666e883ff0d3a24f443985dd11ad104e754809f005a006404d931d075506362d1833b031a104c33e8ea909ca027c6b6835508a202646a7802d0032026c24483b919161e2c1d586d122ae35a233ec4130de6033406485630fe61a2487d824d0f31104e37980cd019200b434484b30826158c3f9891b0cfa09343cc84a720be21423ccc909127a0cec0168019075623c41fe837b11ae0f6c6e6467d8a6614c433e89508827027c04c802d0032026c7548e1719160eac34d83fd121224b447888d7099639320c6cd810de6027c04e809b031a35dc6d48d651b5a13b46b1418d88261bcc6c080cb0192027404d87991ae245f4331818c9ae3027c15f8db48f331bcc6c0833b0f32358e06580c9013e00a404e809b1ac645f40a48e6d0cc6144c48d4d63813e026c34582bf05923c0432f85130d3a246a3ccc35508a2168c06580c9013a00ac04d868907721e44832879922fa198492f4799854e0b248358d7509da3662209c33b1ae2027c6b683550136358c22b84ed0132353c2d1879908261034212842b0e26375c6b4479988ae453c3cc4d818fe636026c3cd89011d36063798959127a006404e802b013636f468f88af10e607dc0f68d871ae60b946c04dbd927a006401588931b1222bc43981f7062607b46c34d89813a026c6c446f38de61d126c4c30b06091bce37990d912a2027c04e8da11b6a185c2f58dbc8de7185c065802b211e171233ec909127a027c016801911e20eac1bd84071b910cee6c4833b0cfa185c379467d8cfa25426e8c0cb0192027404d82bd22f91bce04e8da7013e37446ed85eb12a119f604f8dd1127a1bcc12683ff11e2375c46b83771b8d0cee33e869d204e19f4065809d0056026c10585c70cc245ec19d4d899b121fcca06c93d281717444394dd7805a006447883ab080e35ee754891a8de724f437980cd0192027c0168019013635ec1ab85630a5e3aa447883ab12120dec6e34d7b813635ec04f8dd71236502624485129b2b376c2d48d949b1321b40658019005608346ca821903ee3622480c6091201501e019803105354f763048598a2e714d41cd91731a35479e35285fb0a521e32706c5f91c19459e291852715b5438635a8eff8bb64f7269dc6ab0d952b9628e852315c934462ac8c0a99fb148c3c64ceba2ce15ba324c6c10c920d5c04d80da98d70c94195808e90bf193c3618f29011d0a7642f8cff06960a72424c5ff10d50a7614e8169109233f40a5885f183231ac675803b01c601ec380871928060d04688484999fa0a7442f83cb109205a460c83ef1a7533c607b81369093045c0b580ef10920224647805119e2125c4304efb89720fe26cdc673218e4b3a67ec29d02be217c67f49af83de3bfa4a2c641053d2186334866b1df5212633481f2853b046414e86670cd6163608f89b0853b217c870811f109219ac4b181ed0d820a741b7858d135a21844c884d711fa366a2c6c66b128a17e44d7429d8cd6258c0f6858d135a19c414e86432191163633588611322135c4d4858d136619bc67e89aea1c319a43358fa68a8315044655069a1c21402405c60123cd))) (q (ReplayFast.packedGroup 6 0x3e0c55748a5889a1a6a44fd35b1a2921d60a0816a90e3051c760486d8d4e1aa457548639a7e3a0a42ec85d1d1a10ac701485d885a109c700485b97be133c5d641dd806607745ab83aa853b0a7467c485780b604b242ac05302591f5e132821f1a311f064ff84cd14051a6e0728c4c853b0a7462446818bb62802130c2611a59004600883b0844b089477b8f1f042e36ea112c225043e08646c242259db608946c84649a68a4d4227ec1ad09fa417227cd2ff03e510ce088817a86af362c21988b106ad10ce6c58223044a08646c742dd8d020b72217c05101110c161f18f7083ef17ec7c94021886607dc3028305011e0b640108019013a00ac0f892bd10da250c45481e90d350c1600c802b060900860fb8605003200ac010830589f21bca010c1f70042175443883050ba6216c324885d080e17ec2bb842f126e215a0fcc48124e507de2198305004207dc21786010bb61a9c00c809d005607bc0fc88710fae1f04674869b10ad1f5e16c87c191d22152217c4e5113d07de18286a709ca10cc00c809d005607dc434893920fe10bc452808f04560b64772442f927217f4379889f050a21d2182c02900320c1409680211d522a947548305022e1f0446f889f12321a942fd842f03ca4b1a217c6051d52008495e85a1122e0e544aa4305885e3aa44318c8b1242027c04d84890a2614e482286c51ffa0c44754802111ba1f5c2668305121a33f441a920b228123761888ea9125223e447186a511e91f5e754856911ba1f5c35183050e5e2fdc47943059d521a8c6408305121923d66848bf691bb028c290851f11b9218e04d809f263910be010842f11ea244c32488c50bbe218a47ac95900411f06010809f08864cac48985d9118910be70f842f086600841888cb7122223d460f86a319021f0448f4c1f922234f405188810a72341247ac02109ae23144208395154910be46f809911ea10bc08f8311014a2fdc60f8d0897ef029408f8190954b244c4acc5db10c525562e988c4860b0c9404f809d01360c1418486c90cc614424a4c11f27c9110e3048442926f08ac67748ab8456027c04c809d0136029471a8e15080e05cc45549218a4e14a429188dd049a23e244fc5230a3a387c12689108ff704645fb44438a6a0e6c22147c1864a36223d6c6a70d52227a219c0c9017e10cc0e145ed89b6474a21ac43511c6145c46f44358a36148448844338866008421a85ed0bbe176443445ed804223342ed885a886b10cc00c8435017e421c96a4435926e0082219c0cd003200ac3028435011e10cc0f8914b225510d66c483430c5d10ce30286690d563aec2b68c5b122910be9d088f50a362372016c5391d7500860108433019202fc0e140218fe62544010802d0fe617b4362842f11e210cc4968ea91236145c2fd84070f5a21041b78395127a15d455285fb0ff61e7c21a47ad804200b42f684a502c61002016c7f3004217b421788f11d52246c219892d013e0264016809b11ae11ac4a884071da23ddc72883e7030a3d7c2528e8c8bdb10cc3f980211d52246c49685ed0a7214ec4ac8685090221446828469098517b63f98021086610bc4788951125a3aa448d85171d52246c20385fb0d4e1e5c7d2879f08f2129c1b78435814a10d22f3c39518b110be01085351cd100863f98433004224242f385ed085e0084066802d0f5a1fcc0108649078224f4a0589488f5b3b9c1e4442f92a224b428f809f005a00a400c802b11e217ec605860b0f8242b44a48ffd0aee246c23d8407112617bc3fb87fb0f5a1e7c217851f013e02642b38e53085a126a217c51f085e3ddc1b78497080221bc74647c191e224b43e08ffd12351f0628f879d12a917b63f985e712a21a943558433125a242428f8021005a00ac29c85ed129212dc2588ffd0aee246c23d8921193a23c4203889309e216943e087ed050a189c35f860518c5327621987f3125a242428f85e70bda3ff448d847b19ea24863f98021005a3ff448d8951129215dc00c802b005242b429c860b112623c4324940c9127101c2fd930509e1192604f8099072210f22f6c5e7278e1fcc4a88433125a00842f6893d1212027c0168019013a0f0446b83a909960de47b58f350bd63d822f6c6170bcf1fcc219809f0136179c2f68539281117b63f98951004210cc2f386490a5e17b2324c6ad019a032404f809b271d17b649689590d46242428f88f10bf617b41e09247129117b64788909125a00b400c88d7074a3f022f3c951125a256448480cd0192246c2b1853b08f6179c7d288f08bcf242423d853b0d46027c04d86070c9232742f688af02e63b4c2f393408bdb1a8c484809f0052006404e809b031a0c14183812d11260c34142811f0cee24842f68e8e993b02640148019013a026c75f8e39030a04b4737464988f6027c04c86c91f4a110447844338fe6093447886490865322e04d8e168de70c2c79446498a4a146c37944338c92093447889510042026c1e08e1711ae246c20385fb014a48b43cf843307c610d251dc32b189d25561e088d68c9328ec4a488730ba22554324893c9477026c0668e171236252443985d1049a254449e88f10aee17ec20386052256189c19d93c90c1622bc48481731939255606680cb0c5e18b436283690c4515ae01c85e3225a1f4c3854437814a10da010c021204e023c06480cb204e) (q (ReplayFast.packedGroup 6 0x168c0498e0907be1d4c15842cb805e083212fc02f0415097612e8253005e082c12e825f1c16099c30a425f84ba094c07a802f11f2119423384611c0637fc7038e0104be084c1538c63059637b409d8fd911950b2e017825d04a6097c1098c21183a043c16582c91bf64f443e5425f91f211946ff84611c020d542338e071c06097405d80f50062006c0118029184230742d18e0907ae0ecc3c5908504be0b8c14b908d0b76044c6f7425f91f218842d184611c02119c70384651bfe097412980f5005e03f41188df504be37ec19c8ce3054e207c6f648f984ba094c0118029005e03f406d88f9046237d412f8dfb19f2359247cc02904a6008c12e8031003600bc6108c1d052e123410685bb8b6a16ea47ac73b06110976129802f1be60974452c2331be922860cf846d057e37ea417c56711491ffe1498ce523711f2e12f8df48e6f086c45046139c06076e1f88e0881fb380c07e844d0e6d03f6701819301f9069610f8e08832703943cc40fd8f3203f40ed8df304c606946fd40fd83b637cc70286131c12087c07e8001032509961e68c3a81fb076c6f9821f034e381c1f980810e02435438c8f8d01fa37ea0c9c61303b637cc03281932126024c6f781a903561f2a122c21f04ca09123e5c9591bf506be362862e81c7038c3cc40fd832606bc0d580fd1bd91e6603a8d4c83b7068c0ed4759889a380a0edc07503b518566228dfa83b737b46a6861303b510fe1f98e0883b706946fd81a71c0e06846f780d503b6083410586150b460a9c70587590e421f2c21f41db834a37ec0d08def0f32076c0ec8df506120b940da895c81fb03f486947d191ea421a3ccc0751c12353411380f981f237e230ace050e6e4dfc6ff80d50416115c30a81471bd918560c980d5041a082c9bf85a3054e37fc704813907b61c8c3c983b68c27068c69c400d801a37d41dc85a31fe5184673180951be91156153820a85f301bc01080db1a5609dc1368df51be637dc04a81cb08aa038c85c82f907e2380a2f0c0f31bed05c6079817084c3112c3d290b7216901d603a8c811bfd03e61a58df680eb098403a8c4901f10986704807500d203bc1308e07034e008423180db04f208dc31642619bda18542f085a300ea18446fd8e0b0daa066c70282610fa2150a130c0751fe637d430a8e0b08b618446fd86d50f96184c22e82611c01184e3e5834f00ea3fcc6fa86151c16116c3088dfb0daa099c689820f054e41ec11586128c2b01d42328d1326fd178670580750c2237ec6f6819b1c0a116c03a86111bf61b5413386150ffe1ee42a1c5431c0501d66f98e0901de01d470587991bee322c155808d210e37c41e58051043217823cccc8b190237fc704821d01de023460783cb07ea37c42f0c7990bc101d66f98c9d190237fc03a8c8b181e3422308cdf904ee0af48608fb880eb11940778069013a3adc13a8dfb01b605c413181a11bda37bc15688270e42419403a81c71a9e080222ac0210b5616a46ff8bff1c1503fe172817481cf382c22780e70b46094c06c83c108aa37b4031819b08e637cc1388df51f661f2c30886150bd61b547008e0701fe3faa239c19b00c60ab423990bb2142435c007820688e70024005882e88ab0f1447c40ff878a115425c8ded25be168c2838def08e637dc702809504a6109407f8e0288e7094c135826d1be637ec0e582ad1ae903fe0ca806301ce03fc23984d9279935d6103906f104d1156705845908b611546ff8e071c0238141e0927f1fd645242a385590e264a3c3078ea3169e2f7c2658bac99f303cc67c4d719c06112c22689a91bfd35b64888df88e1f420c622871f0e1e37fc2d18d69926e0eda6b2cdf9212237c26b1c5a91c11353e10c8e089a7f01a407880da9a5b025412f90ba9a4f29946934d238b56382268fc23b1be934660778d331a9a318c110803d19dd345619f8df89a2700ac0e880ef03b2342411b801d01de06d48434d099bea37c467cc23b1bed33be072807c993b0d2c6fc4c8181de0ebc64083f7011a322e0b48df8990301447dc8df898c70f547024c4d84ea11848da4c49858237e24dfc9bf01110dae22f836a988b0af46fc4c3587ea10ba60fc09522c92fde10e8e088faf16b422c90b721ae0ecc00990b08fab039c132821b07b244fa39bc1a71c0d14f62838fea85f302cc2d4821d213a1d043ea82f90bd614f470042f9986a0bc62278e02838b095c39f8dbf038a072c6f88df505e2348c39b82f91ab509162d482450fad14f610e8e03044637fc7f58bf70a7a37ea5fbc19f032e381c2838dee8a7b380c1118dff04ae14f46f7819503322a966f689a98972381a29ec5a90172141c703819d1bda042c7c38df5213a1d043d387d508ea14f430a42458002002c12249599bda34e48ad475388da37e22d3c2211be1088e2d391cb044e088c6a680759bf201d46f845a78b4e0f5c2258753216e0eda4aace0507b638224a1cdf902c224e66a6893787ba3812494c6e126e5244e2258e0288db11b40858def032e0d046fd4911867e37ea486ce09043237c46228df891f3099c22783c90972168c7038e050daa067c30a85430f721ffa47ac1611bf123ce2d6835108b20ee233fcd130cfd23a64748dcd07b23d8a474c3cd07a6377a436c6a510d9238e92b9357253a137426b89a891bf135426d8b9491bb12c425b90369163) (ReplayFast.packedGroup 6 0x140b680b504f21f2c6f681950126018c12e80ad1fae05c441340b5a74a0b7c2e0865f0229001605a8df300ca37b40c98004816b01d46a680b5000a0a9c0328ded00c600bc3a68e63041638246fb8df504ee038c1138dfb03363ecc3aa8f26816b02d43cc40b99c06113470340b580ca02e469c80b48173111c00282a7005200bc07e80b9018a3824113821f1bee08dc6f940b98416069205ac0b9016a184c04040b9817201946f680f514ad06960d28df283270ab40bacdfb026f0d046fc400580ca37b412e80f5000a111c231845d1c0e3804701819d012e064c85040059c0600c40e683c90b46019412e81931c0a01d46a68205026e34e41f78df70e423f5c0ba90650e0e37cc03d8005040d08167028065026e3f5c69c83ef0e0e072a0e6c065079607347eb870700ea35341028df302ea37dc69c81ca816702cc6fe41cb81c643cc7044175805e072c1358174840b01d46a681cd1fae1c1c39090650796097410e82051bee02d40e54205879609740d2820500f9087610d8737040b001410041cd80ea353409bc0651bda03d469c8136839701946f6806304ba03d40e5826d04d237ec6fa819b012a0b543e590ba8397008c01480fd215d05d61788e0b0b7a08320b8c02f08a9057e12e80f5005e4284087c2a7041d03fe14a920e816f3534059cc7f1c1101ce395834f0eed019612e80f50062042c6f78093016e02cc0398e0b04de09ec13a82791bee37ec6fa8df301c60b9403280ff1bfe12e470391cf1c024234229907c81ff02dc0398e0b04f237cc07f82751bea072c12e801b018a09bc6fb810f1a46080a087c21b0fa2353207fc0b700e6382c13c8df300ca042c6f7827b1bf609d46fa82e504de37dc07180b301b2024c12e80f500621ce486b9085055242ea039c0b701fe37dc134826b1bea37cc087873900e6168c84e890d034a3532039c10f0e7202dc07f8df704d637cc032810b1bde09b46fd82691bea0b940e5810d061202cc049825d0b7e44840b88dff0b5a42c44868df91a9a01cc0af898682e302dc07f8df704d637cc0858def04da37ec1348df505ca0434184860b1fde1ba47038e090daa16a4582410f821637bc05b80ff1bee09b46fd82691bea0b941358df3039602cc06c825d01ea00c485e9085045a05d42f5821c81ff043c086802f1842307407f8df302e237fc2db8145041d05c607f8df301c605c46a681cd1bf2042c6f7810d021e097401782c10562083a0e6c2271c1105c605b80c500361f4207fcbf701c603fc703845b02e21e620e2d0d1216105c60598613048a382207fc5bf01c61e640598065021637bc049825d217612e46ff89370fad02ce05b80d9018a042c6f7825d004600a40598199032e381c6fd8c3300ea376413b8e0b1a9a37dc6f9821b097237fc49b913e816f042c6f782af1bfe02dc0cc89a8816f00a401180fd039a036c69982051c1605c46fb844f01fe037405b8dfb04be37cc0858def012607141028e0b04be358c6f942af840a382c07f8029004603f40e680db04be37cc12e80dd00ea34cc631913f1a99081615780ff0052008c07e81cd01b6037405b8dfb04be37cc087810d021609740188c21183a4dcc2d185b31bfe382415f8e011272108c20e912f09f610949e98e03054e112c1eb847117fa081215fc0ff0052008c07e81cd01b6037412f8df304ba114403a8d3318c61bb46a642af8052008c07e81cd01b6037405b8dfb04be37cc032810b1bde024c087825d00621b343708e07033224e4700845309da02b43dc854481ff00a40e6825f1be603fc70441cd816e37ec12f8df3039a2fdc68a8df6839b1f2c1578df5021637bc08781cd1bfe118c22e84651c0e144c70090951c150736701825f1be61f2c1578df5088e01940858def0126097415f8e0b08ce11847038e010332318c0e642bf8396111c0858def04ba42c42d68741183e1e4c0cc83b31c0e0d5422f8e00855f02dc6fd82af1bf20afc23642af855e117c017802704610ece2238c6307650abe0858def01260974223825f1be601940568729055e382c85d90b701ea00bc700823105c6423470384631bfe16b41aa895507650abe07a802f08ce11847038e010ea6423205bc10b1bde03d4017854311e61ca405b846708c22ffc70340b791e61ca42a187cb021637bc12f8df3021e0434014802f1842307405b85a30b6637fc70480ff114a065c12e80f500620b9460f82a982ea114410ec4e50267108c70040ff81fa087410f8df71a7e353205bc8f30e52042c6f7819701ea00c40178c0f016e38041198fcb1bea139407f40b78062150c60787cb021637bc0cb825f1be60194086810f103e23cc899872901ea00bc6108c1d0466188c6fa86cd0dba072c1728c870cca04cc0ba82af055215c42fe80b6981f042c6f78031021e23cc39480f5005e381c49c8bff9c02423417288a49273108c20e852f0a19207e40f8e0708a6473c70048f9922637fa479c7cb021637bc0cb825f1be60194049825d1ae202b240fce03089612e46ff45438a861f2e0c98e028a87382c0858def032e097c6f98065012609742df80ad21761ee485b813f0a8637fc4798fad1bfa0f2c9db89388a87042c6f781970972381c70286d50a8516fe086810b08b611647038fef1bfd097e624825e8b6f16dc2df86648ea70b8c11842b1983a30842dd8e0b08b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c0038ded03fa37ec06e800501fa1a3441082d71bde0a440bd4007804603cc70280751a9a10fc0038dff0972381c70280751a9a37dc0428df30046037403187a51c0611342b38474800f37dc0428df304ae01d46a6821b000e1c04841908912aa348c10180130769001e03a8d4d1bee02146f9821b0046037400280fd000e05240a589430101001e03a8d4d1bee02146f9821b0046037406080bf000a308460e82a70d1a001c70384b31c0a0f74032807d010237c401f81151f9a349c6fe400784ae01d46a6821b0046115c6998c6301b208740038c610e81021600280851bf1008e07f8dff01c6008c23180f51c0d008e0738dfb01c602e407f8dff00de01d46a680f9012637cc10d80fd004637b40ca819d1bde381c04d8c33021e382a011ce03017203fc6ff80931be603e403a8d4d0972381470383ef0ace018c3d2802281cf038c07f81331bfd038e70180b901fe37fc03780f9012637cc12b80751a9a086c07180fd02be37d404e80e71bfa00fc1f2813906b21c2404b87551c02117406d82752396382a073c15f1bea027470180b901fe37fc03780f9012637cc12b80751a9a038c03080fd06ba04ec85d80971c02117469580db1bf609d470580e7012637cc6b182ec8277057c6fa809d1c0603fc6ff806f01f203f409d8171079234ac06d8dfb04ea039a0b8c0751a9a018407c80e3012637cc12b80ff1bfe1174700821b08c6381c7c890da82bf380c05c80ff1bfe03e40498df304ae01d46a6821b01c6018404a8c1f2176168c86a81391bfa0d7409d90ab1efe382a09dc0751a9a03e40498df30796018a09cc03f07ca33ba099c19b033e2a9208ac00501fa052c0a482bb1bf1043e17c8e088173380c3ac8e0701f2024c6f9825701c601d46a6821b017200346fd80ff1bfe01bc22784491c16380404f8c32817303fc6ff84b9017103fe70180f9012637cc12b80751a9a086c07183d90896348c3764093812609e496980f88127024c70140f581ea37e2049c06d01f209f407e8e090042036c0498e0901f209f407f8dff0b7a18b207fc5a300ea353407c82231c1611847008ca10f221d549ec873b1be903d6450819d1bd903661ec8cee816b40dc10640ad80a2421a049cdf7041a07440ec8d1f1be101ce07e846300e609ac0798f8480e738141f78c21183a37dc25c88dd1bda34e40e587010e32083c10682a704ee04e40cd8dfa80cb00f406e807d04421782031c21b04ae038c00280fd21aa435c040821d029634e415381488047038c23a400d9bda066c4ac4005806200146ff80731bde0034223845708a2381c70085070845003670180051bfe018c6f98c630052008c0328e0b001a381c76f8df7012601d46a68d2311c9024e0328e0b00c637cc0068e07004600a403a8edf1a9a086c6fb4065812637dc0328ded00c637cc3e5825d000a37fc2d680b4812700146ff80631be601d46a687d51c05018e03a8d4d015a168c0328ded00c6024c1358df701c609741388df5012a09dc6fd819b217642dc0028d691bfd02b6049826b1bee038c0328ded04ee37ec0cd82711bea02540af40939c0600146ff80651bda03d401780751a9a0f6416585a3076e1e3c7eb820b054e416c30a400d805e024c6f9800d04ee11540498df3001a01946f6819d00e637bc12e80f50f96428404a8df505fa4772006cdfb000a37fc07a80651bda02b409d87230f26428c0498df3033a018c12e87cb214234b400640ad812637cc1538065000a14e40398def022600bc8b6820e81271f2c0028dff015a382c2d680931bee01946f6825d016b11cc6b640ad812637dc0328ded033a097407a826f0f9602b408790a0815b01cc6f78031005e025404b8df5015a3802049c79901c601946f6819d000a37fc12e821b1a46024a056c461046205e42114093992e30041dc4073800a37fc0328ded00c609740498195015a37cc0998df7022a038c2d180731c0e115c83c85e902961e4c1db83b90796004c1a8873f1bfa086c9db8d4c80e700146ff891301fe382c06c8dfb0dc200a40998df700e6008c07e806502da00c400d80b5054e0ce414b920e816b024c0328ded032a04cc6fb80e30169036609980d91bed04ce07f8e0b004600a407e826f0f9642bc07f8e0b00ca37b40ca8093000a37fc031825d088e11842f48e011c061e4c099411581fe382c0328ded032a024c0028dff00c609746fb80e302e217a43c9811508c23804701813386aa318c1d8411580ca37b407e80ff1c1637dc0398115015a37cc1568dfb1252381c014802301b6038c0ca825d0126018c0b885e90f9e00c46d786cd0a8a1394276813282e301946f680ad1be604541568dfb1bee01cc07f8e0b000a37fc011802901fa111c22b80db2152381a08ac0051bfe244c6fb80e30229036607180ad1be601946f68821000a23e2039c0e301fe382c0568df300ca37b40ca80051bfe03d401880d904f609d46fd8df5055a0b9403982a9022903fe3e580051bfe11640568df30b5a01946f681950126018c12e91130bd241943c980ff1bee2fdc0e240ff80ca37b40568df301fe043e6fc82ad122103fe00281711bfd02b601780ad01fe038c8ba8df681ff05b405680ff005e043c08a40ff800a37fc032802f08b2382c13c80ff042505c622c811580ca37b40498195016b03d412e90a0815b00146ff891300ca) (ReplayFast.packedGroup 6 0x19c434a43b9873643fa1dbc78d106a4ff431643b58aaa070466d40bb81763dc21d9c2fb18350d8e08f888286b3047c293818a86a31a24262434f90520522086c10d05350d063018cfc86730e4489442f9920e18ba178c4831d521ab43358cb70a8e385c63491bd020a34dc1af84c108d231cc8d18291113a251a176cc93231d0b562628103189509de14482a2816b0b441698277016904e62b98138845b08b437342cb89022144253805b074e00c41b1835f06ba12fc26281b102b6438c0a48c6d00e23b22161c31f0522343215fc67321d10aee192822d24410ac62ac91cc822b050c824811526b64e62157d35320724d6214bc77b0d6e1f943b08296855318040f787e120520a5e4a2858a84ff19bc497427986de045c81142718c1a4a8a136ceff13d909a600585c284bf120c987425d85b240c212dc661052a0a4c70c912884b303d42c1900720d90956197856119b509161c89146846f173433890c8845b0d3476f86e4844f40b441a876d0f7e13cc17540ff88be03fa111c17b030206b42854221844228547f0822106ea2812110d18b1fc1087e08f81191359087607580ae8427149c8f04207888a14bc211843c840b056c38a85610291080e2298d3083b7490c82141d9820a06840be41cd80a602aa0e5ca0d0bb62d1a0e2c60316d106962668cc2832b0bf42824193809e022a0bac1b30e8905c69188d3a82bf181c7ca414d8bf2418209dd2b919d20c7c0858ff305ad04e61bd9154826f1aac24088512696129c0918121078a4d6c74d410f81f228ac07c810f0ce22ed409c8601026d04e607c810f0ce22ed477f8137a78e2eca07cc10f01f2296a087c0f90cde18dc3198bbb021e2f0c51a85db03da0a7c3ae87e50b1617fc67a8b6a826715fc1e285c0822b0164027816a821f04cc33781150ce62a7c3388bc90af228d4334891f123a19b42e083c707822cd42ef810f1ea204dc87f410f8cde19c45e483c1166a0f1c1e2891f0ce62a7c48e866d09a2043c5c9805d026e12049ad8d010b6d04ce3378671257a2f2208ac66f0ce22f242bc933e821f134408784811725043e2688ccb172503e633780f9177619bc30586711792186c30c8bcd022a4af487f805d03ca15e4334891f0ce62a7c48e86370cda18cc0878133053e1d743f881372196248c9ad81390bfa17c41158aef0d5e0bd47448c5d09620b6a09cc145243243149f841378572082484891c7026d04ce30283c10c5e432c96a82c11a7e1544263410f8cde28d43388bc9179a045495e90ff00ba15e4334891f0ce62a7c48e866d021e1a442ef8b3507820e1c8658cfb26d24d6c104848d1a4d043e337867117922f3408a92bd21fe01742bc8669123e19cc54f891d0cda340408782090b7a04cc09bd2191a4d04ce3318291052a0b149a38aef1ede05ec79f8f3105ca3b32087c66f123e19c45e48673153e247433690cb12464d6c08741158cde2f0c3378a350bf218dc2ed81ed2611043e337867117920f0459a8673153e40c44dc84dd1ea103e630b80f881ff0d7c21140fd8e764fc207cc671176a2f1433886731532153c9448ae9189e0c349e48b8d0c6e149c72d40f5806245e2073c9bd27f500160028e411c4e08ec71d40e38d8e0d3206ec1a127b503660a680d91cae054c6b340d982a2053c6ac40c19bca37a436a8dc2817723a41f28dd480cb01b403240b9851217e40f793ef0456104c8d740b7850e4ef2059c481275d0216293811f21be128203ec603249101d630180a50a523e5a039c38f22dd018e329865519ed00f63ad9046804708ac8c3400fa64e2f5a006c5270a462e6a005c6610ca60b3a004c44d033e1e52003c10502f900160028f2b04823bca002c247047a3baa000c001004603cc6fb82591bf609546fa825b1c16095c6f980bb00ea3534002870f0e01001601180f31bee00146ff800104b237ec12b8df31a323592002c00104b237ec12a8df504b6382c12b8df3188a1c7a000c0070046037403a8d4d0002001469980091be600340ba4005993a37dc03a8d4d043637cc64e8df7000201d46a680050b4d00264898dff00ea3534226844f1c0e382c2de8072800b074401180c5041a0bc47018e0b089616f46ff4001826e008c2f0800100ea35340028221043602146f881d11be5001601180dd00ea353403080071bda37ec0cd80052176435c85180091be60ab4049800f20b5002600080751a9a002401e8df103a2008c062820a801300040038ded1bf6066c03a8d4d00c2008c06e80050f2a1c040628d33235201f46f84005800237ec0038ded004603140608005012a025c0058df51c0200246f881d311de37f404280630e02422404991a91be5024e1568200810b008c06280751a9a086c1058df280c7008c03a8d4d027234ca004c001000e37b46fd80751a9a08840048df3055a214a004c611000337ec0318df3010a024c6fe8e03000a02546fa81d9012e380401180c111de37c40048001054e001c6f68c9d1bee01f4380871920b501f603a8d4d0442008c06e81db00f9024e01185e10046037403a8d4d01261c243aa8e09044e09fa049c075016d02160038ded0336008c06e80751a9a01843ca87011c06327404280b31bed02160038ded033601d46a6802301ba030405f80051842307464e8df71bf20ae416180651be200f411081db06b101960e88d2680c7)) (q (ReplayFast.packedGroup 6 0x46841868a6f051631fa2f7c4070bf611ec5a281770aee19c42f7860b234229bc14586450fe208ac2fa45ef880e17ec28d8177112617bc29c87f71d761fb41458a6e926b4cd459d48d9880e24d2427cac315922afc55e837b0a4a17fc5638407109e236481d4b018fda14e41458ebb14d10b9e2ba817711aa3e7c30582e702991b8e203837b16021b8c49a48d98c16296c9b348d582ee069452d8b10918739b44ca48598ce243a20bbc6a302ee1a945a84801964e4cc45a246e9823e2c9a0bbc6a702ee1a9459841778ab205da32ac11f161905de3d7885882e348843238655064a1ba418591b1100205e40bb852b0a1605c43038c4c917b1a1445393831d7122567738ac490b31aa43528ac6909b156426148118a5a26b2331c6071f690bce3538fa2819f0e2443b406f84124cda00bc7f3002d01b608b916280d71f7464540179906005a034c6631099005e42c8c83002e2352012c673016d005e01280cf029601b403482e1002e0892012cc83019e0094037806b09024e7a012c2f3117a13543468ca5112a20440128c4f11b219bc422c11d1c65009626a82f3061a0cac46c866f106214e4012903511852046346806f00da01ac69b84c521ea198c65040cf990621140df80cf1906204445e851f272e4a0a067c0cf037e320c4224ca580da01ac148831f05ad0096037806b253d005e00b802503e1328619582d6993b14b46694c978bf643a2645c6a7279526a614389a8990f0a1c3538fce8b0717fc2c14c8380de01a41ff47e98fbe1fa4866874f0ec202e2640c4830e390aee1858325247e0aea32ec65d19022f9c2ee8b4a9903175c2e88b448cbb282c52285cf1495195e338867313c9171e33086570cba198c2e3909b05bd31fe72d8b4298db19a435791d52435318e342855f098931862be81d10b350cde19b856084ab09541978c6e926b3b0c3acc935267505a60b4875898bb01340444c5781c618a2625c93f17411d661e385bd00d218b4078826b011200646a585bd0c5a1d641a193ac98931afc3134c45813647da61dc0a5000120e61d483a50c12452a32dc0ef01110c161e88304879b3da47ba83cd1ef50d8e1b1811f1071025e34684c51b62196c3318c3a812b025404880971c6930ee97b8f0e9847074473e4c218fa212aa60fc1350916491260ec4c70912158a084c109231d306e0d3856e90af463c42b859e96171a8c3548b0a855b149c08f92c68127066c15691890125303e7df933e980342043494bff8cd6308a5fec32517ef0c2c1804737804e1cda48ec91d1f7d2ed60f78e2a971b14a4589405180a20eaa5c4c48909852dae29392a6960b3f646014ae9a51a0a82552c9e113d213344ef477783de08da375c7770dd6232a54cd3bf01c5141629984418c5e1104076805689fb14148c284fd0951015e220805708752966300860316f5295e30089bf8bfa2faa4dec1e522091fe6230909e8f7f4ebc32f8d1a89933ab478541818302417491d81130062035c1e484c885d71db43df82eb0c861fe20aac4d902a926b608b885092af12044ab49a98ce6458a4acd2972215157e342835d0abe0f224abc4a7269634141ae937092ab1204428934b0fa20d74253494781de02f2088c11120ba06ac68649438ce2175434a493982e62e2249bc119130524be29d82269253154443849238cc2484248fc10f22c524769b88db0914305cc08f88a0922705cc98b910a844f05cc28e82268f7b032c9ad87bc9223047c52c490d823e23ca483c90702b6059c6b749079cb205846af48f99ff6215a3dec68d2116227a396c51d03161cc4396900b0f7a342a479d0df1e15163608c858c8faf1f5c65b48ef8a462bda474c5231739239633080b4886710cc807817a91c30a240f687148983122426048dd8be22882452c9f50bf227e2450d00d06b11306260850a8df314e409886f8913b151c16d44fb891215648c8868509f5034e0698e16910721ec56e48539e5a12b2067c0cf2205130624488a718e61302426c657098920e675682a2904346ec5d2481f968a17c459b47d5823e1f523ebcc671c2d0ba67f382e9180641bc84e455f8abe34d23eac3132039088e1118510822304440c047d18242048c01a47cba47e404209dc2950275081608182048127098c04941f98cd607e23dcc5fd27251e762ed93ea8f3314ac4ab4791889e3b7210dc21b1f1d1dde228913a84cb112c13240f98aca03e2099c68902651d6607889be8eab14d4992475382b238ba3a4c0df203d1cfe01c912c8e731a24491414f829e238239bc52d19491cae3428c568e5312048de47218cb219449f0471f8bf220e238ac5f926111c3e23393548e1317fc7e846fb8bfa4c2a376c601235d1b563568ec68c2b0c2c91446138a321e72308c293237117c629392ae8bd7176493645e9a2d617222f0c481109a05f22dfc059204916b6092812900b6172a19ec33d0d9516a62838fca8b4f195464140bb817623a41ee83d5079e372a05dc0bb0b4e0fa41f08dd28b4f3d641f78dc6817702ec7ad45838a420dec26687488aff136c3ec90328a8b28942ed8ba08a871564296919324fe32921a3c679068d13ee63984c289e708347f6857d0b3511ce141891488db0a0c317446982da144222dc123072e12aa0f1c20903c5116628e817325e911562bc8d1a888f0f043448481097d10fe08d86fa8827) (q (ReplayFast.packedGroup 6 0x5c687e853102e218549f3871d02fa001c429428d82ee41a4538426d919a180446681770fce09b43bb82a71d760b9c29188230ef61de4866840b20160a342ac80b916610a3615382e70a46225c2d8828c85cf2b041738b3b0ae617340f787e90b151dde13687e7119a00540bb889f0eee148c3b4890c88d3100c234490d82ee29ac241852d22191dde595877714d9227e0bb8abf14aa224c241852d10310a36560897d09b60a323bbc89f0eed09b613688cd0a3a2432406c1770ed11dde14581ef0eee34bc406490d82ee2ed23bbc777167109b613688cd919a24062fe8b42919b2b0c466801502ee1f9c59b8523104643344598901165a120c2d8852d103229ba480c17327de2d0a459cb370a46265445987fa81d703ac95448f3968a1f9c3008ac902ee2cf429186b70ec244c450548d98bee00543558bff06e200542fb86ab17fe2c4c2fd8b4291ab148c87448c986de045c42048bf82e62cb245ec5d5168122ee1159070916f15d4683422d8d0e0b6411647eb823243c23efc7df0fd641c2459cb4524ca2cda44fc16d129522562918a6c9127148c560487d8a3a2afa427c5290a462c42425c2890df5207e195808f065d1f9e9e480148a9706b42ac854a8fc707042c44015802a1ebe19286850f5e31bc2b08559064a362418582f90d7e185417f817d05322ff23e2c2830f891f4614182558e5609523e2c3730b124cba2a5cc7102fa0a6491341718a9605c23e1c0ed015d005e00b8c44812f005c04b42bb802e0aea3dec01718411e4e00b8c1e8efb005c6364747802e25522dfc0170b7d1ba600b87d08dc7005c54c466d802e1ef208ac01702290ed600b83b4845b005c11642f9802e0be209bc017026d096e00b825a8cc7005c8c04645802e4cb212ac01704a918d600b8d268c67005c44f45ef802e4da22dcc017195116c600b93d68b4b005c925432f802e0cba2c4c01719b5160e00b8ede8a1f005c77444f7802e38fa27ac017187d13c600b935a89d7005c744448f802e240223ec0171c31116600b8ad6882b005c6ec43b1802e32521bec01718650dce00b90088563005c7e240db802e036a01ac017006909ce00b8f80805b18040f782ac802b0054016867b0cce1aac158852f091215648ed8ee704e6144c93f9192856313ec00a4273835605ec2478432805b0054016814d8a5e13ea016c273002a05dc0168b21161a14a45928d110c1608ac0a6402d802a149c1b9881f0ab23b9c0bb83710ef2205c0168801169e19742f9402d82ee00b4158938b057d00b676b8b151672281c2ed802c86e7005429584fa86e317fc2fc8b1686d316e428742b191c60ac4553432d8ab23aea139c7f304e509de295836884e72af4561801502ee2b24139827715824d9c28f920114aa0cac56387450bf22b142e68671034909de297854b04ed09ce00a8ac315922af455d82730a9614ac13bcee71d7606fc45e427395824d9c01682378bb627b2016c52506f6160c31986350fce455200ac0150c0e00b4813887f046e2c844ff8a69164617447068b24846f08dc00a802d204e09dc1394237846e2af213bc60710fe22845358a01165e17447068b3084e722845964237805a0054303817715862afc4f6887f08f62b1411b902714a908de0f68573050e1d1c911402d805a2c7455e8b21164e05cc0f78289046e20346978b22805b005c00a8607005a1cac13b84cd11ae09ca13bc01700921cac30388c904e711b412a41c7a6ce2b22016c17704ee3e840168b2d166618043bc88171dae2cbc30b91a11f0629aa016c273038e09cc13b8fa108f60cb4300802c84ef00541398371165a07bc293811f05120d8c13b836f0ebe198c39980a10321071e5a286e903de071a1b8c90d04e50cb67a688f285cf2ce49ef8a6c84e72b0c564860104d900b60bb8273005a1162139c1770ef2116440b85391dae3b9c5388b490aea0df2118c2311ede09cc372428f8a66181c16d841501d641dc02b801f1f950a360bb8779124e205c29c8ed71129071e2648276809314cc1b44015a2a2071c5868b0f08f62c4c55d8177002a3b9c29c8b170bf2116200acb1908f6146458988b7116605dc58a85730b9a19c458b85f924f217cc3cb882310962354173804906e61f143be828f051a182c00a84f70b5e1e4c46541c78746213c2f781c70c2e3b9c3a291a1061a4be41968b31163a29ac2928370865b1d1418686172342146c1968b2514d20dc61458e5a865b146c773853908f60cb45a7840709e21f0c3f8887c865b0dec3a2832d06e2176c2758a09080e08ac799437d851619cc3f643718c2e468434186e314e619cc2c18934838f005c2f781c7118a2c745998b2f0b9a19c42c18b2b0e564eea0e3c5ef0a3616245928b271646173433881c7234229a41458c6f061a396a0e3cb250aea101c45d88bf0bfe182c46c933b06e20df43fb87dd0fc6333c2d785b1038e169423e80150f260ec422b817309e9169628d81771602224a2c4c17708f616245a78b4b0aea1914336860b0b4a468453a828b23f221f2336c575080e146c0bb8893267614e43fb8ebb14ea0a2c33c87ec8c8b15d423d837b02ee3b0c37187df0cda1a1c37a828b14e916262fa847b0b121a14371458986f617fc0bb8b490ae619c42c4858305162cec51d8a728beb176c2e68a068bdf2cb4590851b168617bc5a086170e8a) (ReplayFast.packedGroup 6 0xf1c158905f0d8a129a0d7c051025e12049ef868b004222d498084bf028a0f1c0928373035e465a30dcf050ef116f602883b7025111069a68d1d07f50ede1e0848125aa1d4c1a840ff80420dcc47d80da80a301443038021223e18bc31382830c32036c0dc80510c0e447c31782830042189c30c80db0652182c07f93df0d160edc0e587c1227214e40a3890f098e16f416b43b780a2181c317828301fb0f0499e405188820144148831f076e151c07e43b7804e31a41cb40518882463407f93df0d1e0084584861b0a721c84028854d0aa2072c1b983b68c37008467581c10372186430d4bfd804218b45dac1b906e52b1e0528b7c888311048c680ff27be4ab498f81cb0f82474a4cac5d9132921c66399408801f2b1c007811f197d1c8629385291fc9140606180c70ac5110607f83a307824b54077933c81ff03fc420439785220c7c07e40ff88621c8407f83970c0e14d422043978e420e5c8c6853927be072c3518851233a145428086268e430e5c3458021090212fc438919d078e2c7a1cbc84100420e141cb84f1088e10c45da8721157f07041a1837d0c591c868ca8721157d2ed61c78431218600841c2839709e201c455fc3c103f22afc6d840fda57233a491d80fc966325c42ed89ca963f0dcc3174b118cd6199435d84a8960319ac35684830cc92b5e11c86ee8d830e5c360840084e719ac13985ee95970e5c200804d095d1b0602684aa84d31a2c134450b8a161b043324ac79452176c5d24abf878200840a2927d0cc52a668c691d291fb1afc31742c783824cf2028c02107820ffc1fb88fd24fa22fc0288235210e00cc39c848b01e2025c87282c70c8925f601080db01e618b247ac2e90bb228542928a20873b14d424282730dd20e74257437191ea0dc45a1494b80be198a49ac5d913e9244e32f84b10b81072e0e585df0bb2291a060cef101823fc477c48f586e217ec58943a78e520e9a2dac5bd0b6a0d440a382c70daa43ba3e0c68f119a50042ed87c091e706bc2b748cd8bbe17642688a20917f008430388a785f20b6a1d3c3a722a5227632f84b51e01224e2df84ac8c37186c06d43b389060eca43ec3850069208e2948cb290133aec23391a0900b0a4418f923d25711fb6354883a8f3b051404b46db8a8e45c2340c51d122517961c286e88a031e343058835228113d61048f00845b0cac11643b38cd61ab41d944c1899a288221fc6a30d4a2fb2175c6a515f50ba6293852916190ad627a85a48567135421f422782ee1b6a069c01502ee071c5a98b4514ea2b240698b3d0a46089c11b8b33124e1804411423786264ee429d817305d620d2113c1c714ea2b24593828b168a05dc4a485f9169d034e564801516a62d1406982270fae2cca113c51d02e620243b98733196e045c0c540d3964e089c599887b0eae43340694227851619dc0bb817308f620243b787ed0aea2d3a0e3c8f5126a071c113823705660ad43ce81770c0223ca159c313166e24bc15a8b2c846f05dc56188930ed1089e47a8935038e08dc1598227056b249c21887572355089e113831306da14e4340915e844f0c4c11342b386261f5c5968227844e14e41b64237958608dc3eb887c846f0acc40a823722350ace0bb878d0bf22b1a0e3c93511ea17940e382e928022aec14583130ce613044a58765102a20d415a82b30a02201436c813103fa227459144c185160c4c33984cd09821d9440a8835056a0acc28088050db204c40fe8b39113b14e446644c1a0524f12174c1c7114e0ba445985290a4e227458642e985160c4c33982e9117e2c74295894b0eca205441a82b30a02201436c81fd164614e43058d490981252e76785f9164922fe1898177044e23cc29c85ff05b62c32174c17709aa2a6414583130ce61d9440a82b50566446c28085db05d21dd430086b6914f2c8445f88090ede402c43d41c7957a071c26a81bf12f9179649a88f519ae20544a583131f16229c2f289951577149c2918b1e932b05dc41d45e58eda461c0bb8b211e4a17945a148a799ae20543b6880902da339c29c8995157614ac4534abb82ee22cc41d4995a05221ec590494b91ea24d466b8815205221ec55e493591ea19cc00a8177168e24d44a58b3f0a4626542fc8b50929700545658cb712961f5c08b8b350a3a062c398900b1af124d600a8673165224d494786971532205249ac01516522d1c49a84d5037e267249acb290ce62a6440a89350d252a66814887a932b24d487448bf82da385c45f49558d8a18a24a5c16d02e6385c59a49358bb628323cec79d140123d600a8a7714de23d452a484589aa211238fc22b0e3d249e1898f89219a201429c8fe702da22d2479c1730a3a23ca486c11f22c523d63ce89da91e7208c866880891b329a426a89748db719dc3c686db0eca20d429c82b3056a1b640fe8131119b182c60748b38a4e147458e489f9f7a445a429c291036206b43f3c8f505ad05c691d82d6802b454400a866b02e22d143f383250e8a18545a7828d14ea282c32e8e0c851b0c9418586871d760a348d047e782e223ca3bbc2830c5509b6296851082e30054335826d06160c940b886871d76468495c828d85fe33a20b8c26d002a43f418588d9064a1d140b88777109e20341464777802a09b487e8171109e0c2c46c83251b1205dc3bc900b116608b4173d25d14dd)))) (q (q (ReplayFast.packedGroup 6 0xc3418f8515117a23ec2ea8b39165e24bc56248298266003c3028828923b4e8c01085990cbe15f43de438b8cc20e2a47dc6a313fa281c50485ad140122f62ef85d3097e27dc4978a2e913b00842d0859b074216e2414c2d90b7a17d633085f48ff7064c9db85a08dcf1b9c2ea85df132d1b9e4af85d312d50b3e167820d26b20a0462b438b8ca60b420ebc38b225101960eb800f0266019430ec34b1229186e648862680cb003c05986050d1e238c34686690042186c0a2861d0326412497f870d0dce0194414875386862452373c6050c3a00842cc85b900aa081c8fe843c8c3b00842d0838b091d186e34685c105a217d697f859a86a31c4448a42d185a60d4416845eda6ee4d647f68c568bcb15f437441d7801e04cc0eb45c18af624722ded37918c240c22dac26b21d512fe2ef85d314710e7e9ca8eec83af075c1cf838b05b2050c302802109e218cc818835198c24dda0ebc2d90c0a451c2cc81d70cc24de2099c68f001e43fc95e805d0af21a2c3028669004209b41a88133274612042f791c706522c7a099c68b0cd20e941b0873902660f142da84be86a31a2c2bc826d21fe4af402e839b07160d4447185bd03261c322dec02121fe4af402e838b09e219a42bc868b0c0a41649a78065113a0b4c89e93f086a3008427882d902863434336832906a116ee2aa86e6871333d430383890a0903a662f80e9080116b62fd84072585142e67a8607192214121fec5d923e50f0e61183fc8713182c8024367977a2f9216fd007269d0b1e21885e50b950abe114807484eb26ec26689aa835314ac36540c1818217342ed849509b625aa060c21309b609a204bc4cd07123032028c5cd0bb612542668a22801f025c6748051027a3fcc16f800f018206a423282c6835301440078097018206e413a400f8352003c04b8ce9257201443a182910d5e09d4233846108ca484c346817d0912142a13acce904ea4ae4010837311fa0a34311400f80a2025c6748ff305be18b431382810d8a181c119801d005e0494428800e8353014404b831f19d23fcc14892b9035220aa007c05123420bac351809719d23fcc16f82af077e180c00742df85220c7c95b42598a522d6204bc09700a2008409e81bf05be19ac298836d05f21ae412c42df812e01440df802105be0d9c1da8eba86cf22fc17581af04260efc1b384d5173e0e262ea8a2086cf14a4193c66f0d4638f20d7c5cd0bb61804511896b09aa06ba175c36707850b7e04b80c18c5a0a0406041af8b9a176c4b58a170a521fea060c6270d8a15bc60d854d12f9028e35482ea812f028c028813d0182025c0d7866b00421aac30e833706e618bc3628258835f014409e8c3d018206bc1e183bf042609a426d8521153109a616f8a36842725a42ea89c4835f17342ed849506ce18041c485ed12d5028e02880c1035e025c01082690c3a0cdc75d83730a7215648e4886d1f421e2410e918d02520abc7d383bf10ba028c4d7821317290b2e9b28a2c84d3014406081af012e182c01082af04d23e9c1e191c919ae0a041418815102640a47c482cb246e148c19380db18ea4a845c543278c0e035c89542af8b9a176c24a85f1144509a613486010c060efa060c09701820c9c194835108ca119c92d40c1812e014416c82ae812f030404b4487916a117c0ed4441877a4cf21e1ca470baa2fa21dfcb770baa285204bc09700a246843138607027a2c2436286b90bee31241df82598d1a21445658259219d0efe028800e812f0144316813d050231240da809706a10e9e54983898b9a176c2948a16812f00841de8143207249f404b43678b9a176c52642df8baa2f42165c9af092a44145784269a55a06bc00791d30c6218f49de8b30801f4ab40d791d3001d06be07385d50b9a237c4b4413d8bd617d42f588bd140901be49a89ec80a30144037832706520d4430c80c1868618b2037c051037e014416c806f035e0a0c1408021018206d406d40c18d1607cc02882d927be008430c862704d2181c10e82cb03961f041d180c10b824aac0ab813c8183118c0b480c0827b4aac09e815d12950b2e34583bf0b824aac0ae83fe80df01440da866b00a21a2c01082df064e0d4430c904b0c4e0b2c09181210cc6170c03785c1058a0d9c3744351804206ec06d42df80a20b643458021035e0dcc30c826904120d440ab86e905a20f0c16f435180a2008416c81af06e6186431382cb8d8a2142110cc9d200622d20d7cc25069901460d7812900a106be0d78531183606bc110823580422afc1b642218442008467a91c90c320dca110c05101ea06bc1d380f50a6219ac010836d159607047f492df024a13c499e93f100e2121c2db41af835e014495c81050b5a0e5a0d7c1af00a204a430386270c3218bc14180ff0652008429a822120a61112110c5350cd61a2c02d84a30712471c2788c530b760b3a0d7c05127be2c2408b918d046a072c33781af0f821a5c40a88170f56186c2ef85d9044228dc9028a20835f08d434581af0652051c240866b27be463406b8b0900a2045c01080f519c20d4416586c50a2a189c7e782850b650b2e2409197059618ca0edc4830a5a076a11ac051035e42941e083b707f608d422041af80a206bc094426d8c320f1c2e041af890201442de93df025e03d40d792df0ea609b42b1475381ea12047628021018e) (q (ReplayFast.packedGroup 6 0x35721b1d35f1b6e0f7c7a243238dd2214205bc0b704db01bc87f83a1257a008430285790cd61a24240891504da1c4490492ff192616fc32241cb8a3a2d9205bc5d9016e0fb41f385df039622fc168ca43142a1a9474c41cb89ae17642ef8a36816f17642ef81cb0ce6290c35285fd1a7a02dc2918969037e28da0e5c5d90395092e094800080df01bc95e81e5278e1814334800f04960b445948a69164a0c8c9678a68864717f40bb87570ec2433435b80230a2a3bbc55e42d180de4af487f805d0af20c8c125806f257a43fc02e93c70af2003c82481f105a2074499f860b06c61a4426688bf167e29b43ea8ac086c701bc95e90ff049605dc0f2836f001e2adc1b1424b80de17a42e185df00de4af49e3800f04950d462fe8cc684974e1c0f28a2906a2277c51289f10cde0c4c01185fd04560a2c3b887750da6396c205883d0a2a092c36c83ad04fa182c9e145c38bbe13442e145e9a57a43fc02e8579064718143348eef0616324c89192ff2092203c5fb82d1064631da2e2c52b04450d8e1b185270b89170e03792bd21fe18142e1805d06161abc33480211926448c97f8645060e2fdc24481ab83561c721b1c36314c117162fe85c506c70a241b145c5922223422e1c06f21fe0dbc9e3800f0b8601bc95e81e5156d170e58489e70bfa149c08f88d0893b003c4ed406f80de00542ec849d09a2135c99a8b94893b01bc00a85d9001e21fc30b93350bee181c688849d260e34f45458aab154229fc3098a96844f19cc143811d09aa392a10cc2871291072e00789e30bbe29ba096cd5d155d024e26e84d1135501be0e5809300de0e8c113866f0d46003c10c812d19ae176c40a8a6f0a3340a48234227917e1f0210cc5df0bb222f45108a43050e17f44a4409383960c3404941c98cc6170a049c66f0d46003c04981c9025a176c5908a6f09aa047414392068393177c2ec88cd117a28841438e9c812719bc351800f012623343e088bf231a04b42ed8b2114de2c4c1438525044d04b645e8a0513fe282499487688127003c0498cd7102a40a409685db208e29ba096c8bd18862812049c66f0d46177c2ec88bd1442290c14385fd1c96391c69e8f8b1062067428f85190c1e17a2037c1f30396024c351800f00de23343e0934311b222fc2fe82e9050e3f3c3b48fa680df003c34782e100de0c2c1a68283011a24a2049c1cb12a6257c096866f0d46003c010806f06162fdc73185c511f6335c40a90290fea252c3208093126a17642ed8601132a24bc504838911e9024e0a58e5f1d0a39fc73281c91fe2086404989068b8b18641e385c480df003c34781c70bbe176403788bd14860c4c115876719ad254e4a9895f837e1f024a9c1cb050a19bc3518cd72056252e72589350bb2176c300894913fd24d67a685df117a21ec510492f8bb22aec4ca48fb87860d3245ec00f13b617644f1412d822e19bc45e812d11f524a677a8db91fe23d02096c30b17ee0c0c0828953050208cc00e812c91f7003c34781c70bbe2334719806e917b0a1408b866f0d461a3c45e88bf231a1c847e748bd8f82392a1e1c1b506e501961e190ca801f019400780210ff70cdc395833508e6036a30fc48d07150cd619a861f208109ce1c682728db70e6c9ee465198d249fc36d45ed8d461a945f9454d8a52283a1b0c6a514a109ce2bc83a104e50196007806506c217b4220c651037e11021b0c065001e0d8430286270c5e14c433481bf05061fec2a6865108c208e462d470d80360e84386889c8a9b181430c854d01fd1f9e08181050fcd224e4fe85d5162920a62fe8b488e1b4e8c33480210b32197c32c8653112518761c581248a9b120449445058d4a17f43c644f78bbe174c74c8a1686c3003c032860509ee142c1b080330a090d86007860500ca13dc28583610c4e42ac895854d1ccd141600f81f11f3513de95e9049257a1814317876b21fe0174346857904da19a401082d109ee321428241b398b214b40d984c28b7b2f742ea8a3e80cb16f4032861d0883031c2204509841a4d6428446e78c0a00842d0939b08f91876007861d0ca3181489541b383664c022dec00f0c3a019416c86050042096c2de463597561754514461d801e01942f6c6051d420e6495e868b03e2318461645bf84722452289cb71099a2d721cfc3390ca6196432f82452306181433486272256443c23291fe87171a349d9433d96724abc59142d18c0a44a461c859a859f4b7c0134065801e1874032413389e23b22032c00f0266019441486e7067a0b4430287fb073e0e2c32f86610ca615f4167830d05920c7c2898c930206089421884a9117a145447d4513801e15f432986610cb2197c30286690042227431a85be87171814894859b07424bfc64981250d1a120458842d18c0a4e8c3fd8669004203641c5904f225213c425282d1122a194462d433d801e1874032833d256a4bf4032833d256a003c09988290dce24bc3028361255a1fec1cf859b0cc2194c2bd82cf061a0b2418f822518e64dd428988bd11f50cf6007813300ca20a4373892f0c0a0d843fd86690b32253433086530af615f416785ed063e31cc18686530d1e238c38692ad073e4dd42898537117a0cf432488fa8a27144c2ab912a925f18143fd812901b116fe00786052746008444e92ff0cd2166432c857d0b7216fc16782fb095a) (ReplayFast.packedGroup 6 0x148c02881f70ce60c3c65986a5149217345214235812e472401087d0842717f45bf40fb88fa44a204bc04501fa025c22080fd01f60baa0d7cba509aa272a07dc04501fa025c0df850b231a03a4351800f0d1e03ec17081af056e1c8410986b70ec2367a07dc36d00420be436381c10a62306c0df8235001e1a3c99e82e108c60dcc1a64097812e01140d580fb01fa0baa07dc09701fa011427b8c3d01f606ae0688395199a15f4403894c81f71a8c13485d3231a1e3441a80fb06ce0dbc0d585d50b9a290c1688567245506ae8c686a30ef2402c0d588111af10d9e8c686a30ef2402c8d5884083571a8c0d585db077e0d9c03e41ab8d461da452040fba31a06ac07d44f78a0a011404b8395129a03442be800f01fa2acc27b85c30a2a16f22e1c6050e1a07c2282c04501fa025c27b85d3001e2acc2de41f7a31a07da27bc6070c364caa230c6a5175e13345f041e7975613345ee409781fa11840f38461012e0c2c35780fd008a01441d68515073e14dc28281e50d46003c34785c30baa13dc55245c389ee1252282cb5727361b9c33081791ab5125655184cd1519118607e849508c24ab45c2800f15664d7428292fb0bd911860228607239244ac31382eb08c2170a24ac00f01fa2acc24a92ad0b7b474c34885d50a0a180c50c4495812e0c2c07e86072392447c89586270506119c23084650c16015c2978f8b061a1f2c91d84c684eb237c13a41e78b7a133431a4097808a079c07e80510c0a44ac31383bd08ce0ffc7dd84c680a30144347809704d1079e07e81e709291a46301850516fd12569568b09001e2acc34b88150f1a4ab45ae92af16e109a624a826883cf03f40078ab3008a181c8e4862722560a0c305846100ae145429781e70b8709141c8876b0879079e17581e70b86474a322c1410269184e291852914f9183e293852916c1176629385231511174e54985db0b8f14a42918a128a8b17f43008aaa84db17f45f641e784da003c34780fb03ce17f42a28cb30bb62a922e1c673001e1a5c7c5881306263e2445285db121648dc573454d8c7e163a2a2caaf154213348e944f7a59e1d8455b85130d6d0ad618582b4897f18042fe8ba081fb011449580fc893b149c2948a788933149c2a644058d1230b207fc5fd143103f607f8045080a176c24c8a93037e070407e4499987a22fc249c5230a4e2e52202c045080a124c293851d0a5228845168cb51429124e0228499093a19cc28a86b303de22dc249854c893b14a450c4499917e30f423fc5270a46287a202c045001e149c29481e7187a277207fc0ff231a01142fe8601117e30f45e992af17410ade0f9800f080a176c0f482b714fd10164f189dd03de0ade0528e1c83ef0adc02240ff83ee03fc23f84050ef21da48058d9f12d103fe07f81f7093211fe2ed803d0d521a9423f826c8933011424c8405050e003c3bc900b0542045c888866b004212041e0845b026a171c09f8644893312645218a190a8a0a1c08f837b15d112663528779201621ec3b48a20880b1aa4352826d080a27e223fcafb080b0c943a2430f8ce6176c65986a5189507de07f804501f60adc0d5c6a50d6e1dd43a787790fba402c007830f03ce06ac2ed81e914fe01d414f82a5220a08a43218285022e297c218830b152e0c1c0b681f683571a944f189dd03de15d405c8075053e163c15289d904520a141b7811706160c1c18084ab0b9606aa187c6a5001e0c3c0f482ac861f4c644f142b783e6003c07482b703d2332215bc9e313ba07bc0528e2281ff01148e4828301fe03f2136c6a30d4a495421f40ff8c0e33d430c91c9050606d407f41e7801e126454540fb801e2aac2ed89e6812b17f4539406f8a8e0db2022c4bf008a14a4187806f1125011625f85d904da0114298849d061e02dc0bb87791032402c32f92bb259d0116187847f0baa282418784bf109e127414380b704da176430293a308fe19c40bb849100de1e343bc8fcf104a1d94805811701f611e415b92cf086212ac0f2804508420dbc62f8b57113a15f48ec809509ee05dc3cb879f03ce1014972921e89ef046419e898e893b0c3c23f85d5093912fe25f85d888ff0c3c0bb826d00de003c5388b4910520a1c23f860509ee2c542948fcf022e04642188997165e2474203836f00f913de007806f04da0c3c5a484bf08ff29c40bb8b4108fe145445b430f84da01bc2ec830f0c1e170c1f683e70ba6177c52486a509ed170e037826d0bb20c3c2e1860f0ce6174c2ef806f1492285c35285fd1045183e302839b23923ed43b5894c861f01bc2e18673061d141634b8505102912fe059826c861f174c2ef84bf14921a9418745c38ba6177c00789e4867b04fc2e0426d80de4a642e1817700de0cf430785d504da282414388bf129217ec4fe460f8b860cf40bb806f001e29c45a48287117e25242fd8b14867b170c037833c8bd3149c08f8eb48bb301bc09e45c380de4a64037800f0bbe174c268920113c911fe538880d16811016203840508fd0cf694c8abb255e4e2419e426d801e276c2ea8a7080df09b403741c783b610c205bc5fd0c062c5a037c5c300de003c05b868f038e43f42df81770bb22e342f445d9816e170c037800f0d1e071c87e85db0bb214a44fe45e98eb6411c2ecc1770ed228122e1c00f016e29bc2ed88bc8b7f180448043df9ad6))) (q (ReplayFast.packedGroup 6 0x1a5440a82bf09ae05dc53242bfa6fa2a943c640ff808a03fc15f84af14fa180c2fe8a82857f19cc94b904681ff011495e86570d26205407f89dd23ce279a07fc4af008a4af432b8693102a03fc8148d79022e1e6c30285c7057e28bc35386a90d4a0d041b78aa5086e284452089ee886f11ac21b4aa58d521a9c51589f314830c2c9454613954618c433886730c262902551c695102a40a482391150c2618f48744a7d8d3240ac53e4a9989ae02da546d0c7208d29f60f490470c2633221a0cc9d146103fe9be86b1068203fa532ca03068227f215fd1d1057e278426b89da895f025c48a8a650a6203c4046842f095e0222538c5b916ad299648a81bf0c0a19a4298868f05c229860b78c5a895f048c25747e383721f8a526c0f5025d152e2a58c6e949349a443d4a41857e2a8c26b8a709473402c6cf4a2f82ee213c8e84a2d83d2366a507c603141d22de077842e856b133445b422f845e0ad24becff325d9254e0578daf12f90ce64a9833894472e148e845058a0a2ca426a899c8fab02dc2688b5c8397446c409866f0d46072c8c690e88397072c3ea8235124e07da50bc66f0d46446c8748815107627de3018a1481cf039c8e84859813a008404c800481cf216407349e590de0ffa4efc9b7080e26924ecc0a5143526ce4b4857f146d1f7e3ef914c9357356c46f871c85170a2c9f649058456396c482851e934f182c6374495892a4742118c6ab1f7a08c224ac49521d12656294851d16d107ae0f59276931f045c8a2497d8f8618aa07dc5b901f5081e30292d9040d25562c4837312a9257e06b817a92a72d7430185fd22862d9a390c5230e41252e2918bde926b1224931492f8a4e2eb2495c52317a90bce23d82f28b8b14a45c0422184423cb42e24801918a2002494c0a516bd0d9e2228053015210ec06392508673330c34983390a4e0d9c40a49078c02241a474c52711d1125633886730929247629684fa922717fc35b490d8c06322a483c60316f9240e35186a7179d24063018b6491ef356c46f8006871f181c1c7890291eb148c4e048df81aa351a46cc6230c5508866558b6f044247123b8c2bf0ee12336a0093ff23d90f3635192e2860b0c145d388cd1eca0f547ae4305860a0f32469c60111a50c161828f6307ae3d6a466c3e1079e3dca462c8c5119a2e8a469c60316b12346293851d172123361ba837916f523161bb837916bd22be11588ae83531ab40d448bd8a3a148c5b148b9a706302418144618d46118245bc4d5138522ce3548afe915712d416943a987520f8a44bcc151005208e35d86ad0d7201c48e388229127224c261481f8bfa330a1d4c81f07511f7626887dd112d229e2bd90aa914b0d747ee489d89da37721f9c80318560f8e44e83e307e60f9c1f68dca90c721744318e80913b0f8c44e83e907c2378244ecdcf07de3d9244bd2330a09224e06b8c06910f129c362859e909b21344b784d712cd213626e84d914790f8e426888707c60f946f348879bbe0fac7bd48538c0a15f42cf43d987b236420a8cf1b02a23a7a1eccf1507b23c62426cf691ec60fc46e6483d85020cfc1198bf69063016c1d4482991a622e444b88ab1189209676d8e2d04823c22411c4450f11207e1ae88029033031406a81c28eb31d648a6436386c636ec7a783d91e8d203e50d840714652036115851e8feb3d2479085ab1ea91f764d384dd116504ce2dc813286cf479c1b347d58a522b423e8c5270a3a2e2a331c4830e1a0d7c28845ef9a4a198c2f747c18d521de203ec36f00f91e7e28e8a948f33110c8b98d1b0242048c2dc4777822e33323b8d259151513de29384f68ed31224342884c8ecf1aa415f47658c7e127a384c6730e110bc661e82f122a51d562fe91d08e9f148487444359d5210d2390c51d17650e761ce93ae8cbb1a9432e470d89064dbc45a4709850e2432373c5fb24651b8e0f692ce8db315e40fc46b39f96009a0d2c5fd03491a4600a8b28861308cc184465d8bfa33f22e0c5790b8118d6303877686630cc442946258d12244a247c325103d04f609e865c83bb07440ee41d783ae123a163cea9058d186e00a8b4683af15ec0eb45ed890a1d5217fc2fd05fd147e3528cd0826f19ac09b407d8a5201f20d2c51f034913ce13584f283bb00740ee45d38d5238aa2e1c5250e11169691f85a48b7b04644bc44878c12166a097c1db083a035c09784868757299402d83aa8443035c11045618cca299425193c08a17181c12688a68a0b134426e89b289ef148c5cc4441961247421dfc51d152d0ace02286a90c6218ec3528adf056626221d3c52916f90e4620292d725b90e162e58cb50f32071c1c2841c839714a40e543678a3a2d521b0c52711ed0ce629392a4861f14b42f342eb8a462a82168c529142907de2948a7e83571a8c1b040fd974217c45e940c18a52268204bc3951299014633986711551011602880972792011407e809700a206ac01081f701820ade0dd825483ef011407e8051187a0e9c0fb82d10ce618f444382b685a30e9c8c68d3d03ed0ade35386a5260e17345e242698ac216246374051812e0144010825988e60952103c605048a0e4419c91c90ed615ec10342358a4e0962028c051012e09a4007868f037e0b8411a42698aa6487211ac021046a1b8c3128bfc846b00845da862e80a303f411a918d04d2) (q (ReplayFast.packedGroup 6 0x78e03892ad012a19a410781e30af2452c2fb821505661aa20f1c095008a0ba4257939b066a08cc0f142e9841e01c49568095008a19a43028b572736002c3308341107a1272107c071255a01140fa914b1a8a17dc8e841f5812a0b64005c60516ae4e6c284800a80e300140388094820318342bb880c80e328ec30292bd08e6189c2e3912a800b0ba404a807110123aec8d0868706561aac00286690d1e181495e8101050625345ab84f3085e157c33087430016083c40182d719d20d14629928b105206c44aa4101a57a1814174809500e21aac00280450cd21a3c0b881f50202211c24e85430302038c4368515088107d695e88e305b207d2174c095147601c210fc4d70691038e240838d0716071a038c0e30c0a4af4140807101ae188c3134071812a087c002831905d24af40c085150d7601c40978b090d1a12044238171008a4c040a281c70883210408b90f0869313744e141c787420e34099412f838e10c42e5835f025d0c661748095043e4af416c860506920b64682934b12ae0c6423186c90653032419488fa85d3087c04a82e90a624af40c042e9a57a187210fc005012a011434787d502020ba44714101812a050c07fc5c116ad038e0718005012a03fc10f884700e2120408081810d8a126a080c5790202221a038c68d0d5e0a4418580710db2126210fc0ff012a038c2208cb70e52454c10f812500520402220c531257206e46408fe3232e498207fc09501c606d40df80ff06334d2c307927f038d05c654c8b7081ff0b6407f40e38d1e0254002817106324ab473c88e326ce0b640a182890b82396c18680e30b350c6604a80050faa01140df82e98ca2141491987dd05d105c6148831f19d24ae439d81712592238a0b8c68d0ca205c2002d2bd000906a6083885680e31abc148830b063e3ea43298ec8800b001404a860500e20cac5ab84f30696002a038c319000a0a0c046860503520254022866900e20d241a0851514c10d061a0844080e31814334833f068a4a2c721913500e21b2c28a86130c5219bc51146298682330a309c3450d1a12621a0d26906810c6604a82d90c264e6c18c42c385b20b0a309c095035218740da862886930c2c18f8ce925724a2c19cc73b062f48ec16641e39e723c0c1208e548353025400281a903c618149cd82810b3e08341a1800a835306a404a8005256a078c18b8283050208341a181c303460b3218cc32b23424d6418c431783c64ad40028095050208341a1935283c70d2c00241a99ff6078c632800501e60d2c1a18349256a0dbc9c887c3012a0a9c02286690c0a0a040d4842f041a21b419c8f2f1e7a209494983171d950c660058b5683c7001404a8ce9245e4ad44294005a57a0012080d3b70af219a437782730202078a0fdca4d1939078e14981e282031a2c0fd873b222e040444f81df0ffe12d49f8421585221b541cb4005800a025410a86130cae0cac18c81808caf184c32b86050935195e04a8005043e184e10a8005012a184c04a81b5000a1874314c9570a5a183a30ec53112ad184e195831912ad183e240868d02864c0224cc2d905220c7c95c897d02e214b40c04215812a1264302866905b2127410a81010c5506062408851232e060224ed2b9051a126e40c8fdf11b1126604a82d9043e00121a0cad30bfa180c9b28a18843f32dc3948481030303d430e40ff86160c7c1a64005812a001407f8180842b087471b41f5a7364de43308b56830318149cd91171c6e317c2d040ff8d1a4ae4674830b063e0a447d4873b05b20b5c91d848923aa017e40c8232800b18143348095000a167c33086530cb2197c07f80b5028a00142cf86590ca619a432f80950cc203fc05a814300bd03fe10a80050cd202542cf866101fe0b64094805f0ca6248c82e85510301017e10a80050cd202542cf866101fe28ec094859f0af615f4022895326da023402f803512420c448f881f4842b194404a40ff86160c7c0d4834d061625f407f40058c0a02540228a3b26da322410a86290e86001210ac095147618143289135256a0dbc02283410672183c0df93b7043e19c434988150f564d8c10a8479a6b218aa1a0c095147618144a986690ca21a3495a836f008a0b649db86ef06820a4488b8e36868344d4332847906820ce4307821f0ce21a4c40a90290f564d8c24d81e915c5087e10f870917550ce63378eb1102a1eac19c4341861626aa107c8e311f20b648ae40ff85220c7c95c923b1055025607f8045257a025494a820f093a29e454786a5192d083e95e80ff012a4a54022820f151a1262107c0ff0c0a4af49cd820f012a2d7402292330682181423992d90cad0d064a98a2916c20d045d544af88e632244a640e994ce17ec53940958f8a133426880ff086e1274022868f012a48cc4ee8473095e03a444282550c25277655385bb14ed025604a84af16e11f1607f8437093a4a0a3cdc11f0e133af48eb86928d5301148e844afa57a18143178b5708e6447c31386530b8e188c2478d87095d195e2478d8704d1184e9198b75147e02940f48e268b8f11940df933c8b77296c999808f0fc512be2dd87c4886f0114384434183fe07a40528e1a81ff025c07f42bf93fa479c50440ff857e12bc07f8045257a0d0426b80b70c250d0695e82bf01fe12bc0228b710c250afe25780ff008a181495e86570b8e) (ReplayFast.packedGroup 6 0xaac305837511e22e0427487b30fde3c2c26983cf07ce26940db81bd0b122e0c5c385770cea16ba369cb9116d20dd459944a1855609bc2b7852b0a2a0db43698b911666047c27487b30942134c0df89b68da70db4155856f05b61b4c0df858c8da7079428a84e90f6649ec367c2a50ebe1ccc494819089d307948b443a390022f045d1834588f6047c90b42ab84de15bc295836d05b60aac3f98801068a2dec5e08ba308f6047c783434585b60db42b7826f05561fcc1a288010a5613a42ee81ed074513a65138a33023e11ec4ec8e10868b2d14505817716322c9c2ff81ed05590aae137856f0d8a4af44a6859b182a4902137c1bf0ade0aac27486c50c5e09bc20080f303720d1484344e988ca0fda155c2ab018e119499e42ab8ade1b1431782db18be0aac13780f30372036c22c834b0042439a155c8f301e613a402e81bf05560ffc1378465037239cc06d4041807201046b044e991e610040df82aa87a3007486e420b83e6060c65141fda5d225ba0c1c1ef02ff07a45224033803e208c0bf8ad7003e00c401984030a1e1c5c37883d109cd05fe00f882302de007c41186af0066082c367817f03fa20a20bfc01f104600cc872833f030613a436982e5045605fa105c6b90e9a4e9c10541fd83fa1ce2414ca5513da07fc56248238d561abc8288089018e413441148258d6e46fc8744659899e1962406c5fd202d1ffe08c902e8fd717f41158f6722151f9e0229232890f121c00247b9808a47a2208c1e90f7210449b247dd8bf647ea116c6530cc208b495547d58c0a4ac23e2c96f18022572086c1d502191f0e5a58b530c1a2d3a1fdd27f07f5141602291f486332d4c28283188f7f42ac31347bd8a360ba2386c6690e191eae115898a8f474d243b3c1e50ecd1e7e0f287978ce64b3c3b0881d0ee3011434a4767848a028a259c4b309763f3225bc4b709623f323a7c4570f4645fa22bc449084e1bda008c7192106115c008831c8633186c5a88b2906324c5459a4319802a186c18c8b1a8e87237c0be8d5a8e1b18247ca406780c2019c6d943d39cee35641e98e748e131efc00246a9a2e60012348d0c7054919b645789508cc70e641c3866308f902d634684f1016a00d2331c1450bda19b410646598f8e408478545ed8d1a17b232bcc930b71075e054801b00aa075a328c3951995191e293851d0a522e8c5e08cb516f518ce4d281290b1a02bc61d40e78f2e1ec498884cf223a079407345e58c0a034466693a30bc90e761ce857d0db504062fe810083eb1ab42e581f501c518ae3cc80048c531a8c3538bc28c47047c5d243a390020e8c77e4621823e2eb230fc11f175118762918a3c80e30c7c038868b1009184e08f8a268c23120430887468bdb0a549d845c781ea17b22ddc1470c650da62a4841706d116d617c836c887714d421d45b18a5222f22d6c14323420cac81c935327564dfc960448b891600d22aec8b702d5150e61e853512ad144e06a80d70c4513ce18f91a6856b0ad494044af8aba1884771449f83e6028a0f5c60103d51276022880a88d311a4653449b86160c9491f86af02be191c91083b50dc909360dc824d0a66181c31a862b00ae105c1b944998a461e7a242c4ad00b22fe409244618146079442444418d4622ca219c9a915410e9e1bd849e831f045c0b9818e871726ec6cf8aa0870b3f1c0c84349a1e218c431e9162868b006406d43198b0a0c621a0c52d0cc50cf6296870c866b00c430f40cf890a033a18bc6ad1fd60c5217fd10108650ba635285ac836712040d9429985321f9a146c579067909ce14692b8845b16d416b40a3808a028a0fdc77123a106360f68d9a818313443cd40a39016030400281fb04e6063475d8539014621a42d889b281472a4c8c680a321d21adc31b87612229063675d91a10d0e0c2c0c68ce9257208b417f866b02523e9c6284273800a07ec54980c105d20c5c13989f50ece278a18bc00515260c5c3398a7f03d2297c30185d2862f00148c68aa285d31a3c110c3251b121a1412a82bb03760b820fdc0c1147616ec06041f78a62120c1c28a4d044207ea060c0c103ee0b46007880a8553003c5b941f7800a03040fb83a7158e291c0f48907001e08746138e1d05b21fac4e541f781820014007911b102a40a433786a303ee463415490e905a207a46b582a483ef0d0488d8815205219bc351823521d2234c0f491e483970eec27840c1808a0014060880b03960ba418b41cb866a446c40a902903ee446c40a90290cde1a8c301874f135e4b3c55040c1839600140df80c1062d0d0650a8a210a4a285a0e5c80b0396001419aca2d155d0c661bd83770d21072e0e5800522362054351831921c220ea18cd11b102a40a411a923311a6180c43d8a7e862f202c52342e9946e28542908a1685532a4c3c641f7a08e29fa060c2732236205415480c08397072c3008efe839714c43358005037e072c99180c1a2362054814923303ee367c06042b39946330410b8c1884e718044fb4215a80e41ca107c52b234907d633486ad1d52120c2e5861104e502d60a280b483c712043de40e786de253204ac6590b3d00163a980048017197c32c88e4800b001404b800a80e333a495c8ff3062d002e95e8071012a039c19685370d5619a4302847304aa002c629885881cf01c40f181f508c24ab4022851301cd))))) (q (q (q (ReplayFast.packedGroup 6 0x55c0e1404380863c640a58e9f048e3f6c6c84247801242fc7eb81539806076475940439e363c641ea844b075e052c00480f31d52010c74f84c70ab6155c06d82531fb636440728c7d279a066c7598f1106424612021c0430b95054678d8f1907aa052c24880091326137c0ac87a9217e36420a5c3cb1e363c64248800901e63c7c010814b187a0734716815107761ba40a987a90e0e1d2411ec1631b21054e0048cad1962137c2708567014612dc78e415182c60ffa0a5cc3d02960e5478f8f1901e61a7c99e80f3191238b400483c106ea26844d285cd1345052e78d8f1900123c4c20085cb07ee3eac78b8427133e159c78e81a727b503766018eb280a70f6c78f40099e3200240a587510012364406e8e6102a2014c7f440dd82a63642004c00901ba05446c8400980123c4c0a580f30159086e2148fae81bb38b40d1814b01ba301c73093830761037671680dd1cc217b48e08c65076103760048f130087016c7f44009829603cc00483cb07ca02346c840099c5a10b41b7804301ba00241a1821a80130d0c78883e31b22018421680e108e21e8411e81b907c603840488373048e3c8413387950012066c0cb8f1d1d3e3acc2a4923a848f160c020423d8296364468b81a302a1086e788809b013a027c6c48eb31e1210f4172889881bb010c7868e2d01ba10b43d282470f2208f476d82791e410376786821b1b21010e71683d70032013c0268edb1cc23c7c2c38043048e3c32021c42d00860f8c06e87850706125c78d40dd885a03840a587a508de06142b280dd1d650f5e0a583d687c7113c2268f210b063c721ebc0f3210d0ec60c28eb282a7054c78d43a583b21394283917f1e2d0e3e2248f168437435410d4375885249fc78b40f381e63c3406180c5018e0ec471680c5048e08f476d8cb91e11086e10d873e86c30fb478f435987ae3c7a1a2c3eb1e3d0aae123823d1db609e665d8f088383318496b400d801a182c67a92ac801b07041558493093a003413c88e90bb23e8435692ad0a2a13dc1a291670c0e4afa1a2c67706261c7a155d2ad0c1219a428a8eef22ce09e447481c10bb213dc011876f2016411c23f42798a2a3e84356827909260eb4185851509f63e8213cc1c10bb20a1c956860710fe0d8427b86fb0ba211fa0e0d2ad1f420aac24986ad0a2a0704986827900190aae7d086ad0a2a07041d64279a1c211fa0e0c2790616459c23f828906c244543b0881d1286070213cc30b04f24f7c4744279a2ce409c006800f269207a423f41c1a04e0032084c0c90b7501ae15581c1170243f4581806b01420e3c0848be717e204f4425410983822e0403580a10c0e0aac29a8f5680d70aac0e08b8100d602cc5f3406b855607045c090fd160601ac5588109178e05cc5f8822b0516335437641098c0214d40848bf0838307043528bf08383180c13c8bdb0a461d6c03581c115610aae5f885fd0d4a09e45ed806b0c3e2ac429192d084f301ac558828705562f9c30081ef17e21a941a28bf105562f9c0358ab1050e32dc13c9152868b2ea430f852718a90bbe151929b0ebe163c3d88764855706fc1558bc70cd2273c08c82ef0a661824777902f16050bbe0358ab1139e367c80582ab178e24345c042ab97e20aac581822b00d62ac41438e1702da06fc17789cf14721dba155cbf10bfa1a94356806b15620c2c38685c505550c66301877885571de480581c1a08e292a084c22b050e120c2ba81ef16da1dbc3fb8469051503ae28e85d280d72fc40358b030bfa08ac07581e9149503ae2e98cbd220a061c20f406b8d1a33a4148831f14963fcc27982d703d20b644e792b902da0464152875f0e660d640c58ba90a2a20b202ecfa7093a1632020c34505560b6c2b7806b01461b141b6911f038201040dc805d01b611941ba8109234501760148021231e3a52020c56f0a560b6c4a0806b00ba0114020405d8ade1b1402e834500d609bc23280eb21fe229c2cc40eb8ade1b140e0911f02ee0b6c05181e50d1e14ac28a836d002a41541b880db036e141418c404185b60db42b7852b04de01ac051894701d60d14155805d0aca01040df81288083000474388631d223a4c6b080411d162c3c58b840922c21a6a02ec34505560b6c2b7806b014603ac13789470a560db42b288f900ba1fe41d2800106ba0dd40228e8b1d223a4c6b08041089610a434d84d516190dd60228e94868b09bc16d806b0146251c1b6834500ba0fca1a2c2db04de01ac051894707c50aae137836d0556047c46042ab85b60db42b7826f0caa01ac15585fb008a1f8c28a811f24662ca2174c11f163901ae3f9806a8557047c59241bd912e0f8a035c2ab03ca09bc2b7852b0a2a0db416d81bd0b0a20040358b69068a2d7a035c36d05b609bc0de858510020aac0f2856f0a5614541ba811f0bfe2e4403582e88747047c54843758bfe24941ba83a70c7e4a6c2c74375a5e20ba66a08bac837b0db415581e504de15bc295851505b60e8c250836f21fe1b4c1ba858d0c3e06dc08f81bd12122d7c2c4862105d22ec21bac2ab03ca15bc28a836d05b61b3c16d836d0ade14ac13784a10da60dbc87f82ab03ca14541ba8b19169613a43fe84d302520a943af8733032202843ea885c89a70b6c58c88d7036e06f42c48b4f16a6101c3ee437585b60db42b7852b04de1284369836f21fe) (ReplayFast.packedGroup 6 0x3c5c0038e6100123c6401f8fbb1b220f6401d80e5012100fe78c8f1500223c5c2b2803f212e38b4070842906b2501201fcf1900223c5c78a84511b220f640088f17000e3984004803b01ca00fc03d8f130e161e9c23784250852317c716405380c23a7c0088f171e2a020402988ca8103001c73080f700223c5c1aa8451001203cc656878b0f1e1b447eb840f19e20c746019403054e3c747598f1101360df4620819519320bf436f823080c33c6421280111e2e10a42138e2d18be3c4a025c0d51e323644072806101e6012c788819b27520f8c22c8d2d1e11012e13d84150c5900460088e2d01ba012c0408f1d1e36001c730800901e602ac21c8f191e260f842b3849709be001c73087b50e32053c08240dd8102037478e410588ee3a7a040c0111c5a020421c8f131e32109407980a9000e398478d8497008e0f84004804b00aa364476d93cf0e061e0c0f783828103020400f92de8103004471680f3015500460038e610762004406e8f1d0a0e364478d80811e2a0f740d3845f01be3c6438e88c71faa042c74f40818022037478e80810a7a3aca040c007030a3982008c01108ba001c7308f19030a3acc0828e9f010214f478e408181c21134040411386ca11747ee81130e4e2e240be411386ca11747ee81130a7a130a0a5c0f31869004678d8f151e320f540084127829e3f6446740119e2a3c6c0038e6100123c6407081851d66041474f810b024e3c742b38010824f141c22f8c711fa9042e004856500223c74283872700623f2a008c44b00221c12082c1a1118e3eec08592310add037678d80071cc2364401d8009105e3c62048c54100f5020604880071cc2002407980f7033a34a41298016808724543888b56807f4f3c0e78456800f0204021803f22a6001c74f810301023c4c78d81271b220fa40a5403f800e3a7c0408f131e36010c2b280090e0e1ea48a981271b220fa42718081000e3a7c02181531e2a454c25c8103231e0b6c051400781023c4c0048007020a3acc0a881c31b2200fc61780dc82a302047898f1b07ce3c7a003c0811e263c6c079800707960fa40a84007800e3acc78d80430aca00240798c030e463f5c3dd870709be12440e6814b8012052a003c0811e26001c78e81d90b9604a40b18d911e3211340ab40078102010c0d6872718e2001c78b8ccb09ca04a40408f13008615940b18f190e9e36420a9c04302a602048a94153831238b40cc81531d3d066609883af01023c4c0218009098e151c2a880071d66092478c41899e323c6c0408f13079e010c2b2844b048e0384130846e80a7014c78d40819e32020478a8f1b001203cc1ea81890f4a435410d8f17033238b43a481cd906636420ccc439039906260408f150332062478d83d50896010c2b281c31b220394237842507fe4f020e1c0f31065062678d83d508960d7c9298f1704361e9411e80430aca03940c481c308dd086e78d83d50d39066678a8f1b07aa112c021856501e606641af80cf1e2e322471680e10435066625184911e2a3c6c1ea844b0086159400484df0f6a1edc84187a511963c5c8d1854708be106c85384251c5a03842374081810236441fa8fda81033c640408e2d00723c6c02185650012066421284291e2e3eac34d844d0a8e3c720ccc0091e360fbc3a4870b0f4e037c021856508de113c2248f211e2e027c15583e31e19020678d80091e3206646c880e507de06243d290d521da020476d876b0c91066602d80f307ea02220c4cf1901e6073478d80430aca03941f7818882af010c2b2800902ad06262128439071e11ba0a9c10310a903766c8800900fe1d240c4404380860374789805b1f6e054c0108f1e82a73a7c0cc89e502a5066678c8199089e0f8c7908f0d055643dc71641c3885238b20ccc1991e3a069c06e8f1300b63c640a9800901e60d741fa84631e3e364401080e501b6094c9e68eb3020a319c117803483333c642268f1b0ace14e406e8f1300b6054c0218fb71d3e08fc0e181991b21070e1e581c2847f067400487190f92300c29f8eb309ca07620e1c0e5089a159c382419987ea131a0abd3cf0e161e9c12386f681bb3c6406e8f1d089a3c6c2b3800901e6055c74f8199033a3acc0ec81a109ca070c29f81630f9a364486a93ce8333037478e8f1b1e32055c74f844d0ace00240cc8c0304921c8c78a87cf0a7e13942768feb1e2d055e07981570346070a06ec86f01e6054c1b7823f1d3e3c640048d91279e1c0438c877f074a037211fc23f1df509265828264848f03cc212842d039a38b20c4ce2d0c921dac1124153822e010c34f8f1b195e054c07982ed21323b6c1248e2c82a7238c0068fcf25a20a148188aa682a331746c8414b8e9221547164043822e00242488f191e36052c0a88e9f048e099c6c880e50086137c3da87a90e321c1c601874921da478c0c4404380863c540a9835d094a128c78c82671b22039478d814b02a23a7c123800901e632b465885671e3a118c0d393711fba09e47598c031fae1c1c3a490ed1c5a3b6c04c84b70646070a13cc05b01360414275918482a7099c6c88f1902a23a7c0048f130b964f3c380871902a5099e0a580f318b9091e07983e107de3c4c6c8805b0111054678d8f1906c23c6c78c80431e2a052c00484b91e3a159c0ab899280873c6c78c80f3008605442b38f1d034e)) (q (ReplayFast.packedGroup 6 0x1cc09b82d115e104de08e902715ee003c9ea809715e60794338869080e70474451807315e2179449b4073a04e2bdc0078117023a01cc2308ace823b042c08e800d007e4d9c941411d93e607a43f98af7158227cc2ef813702962bcc3388693102a40a41528117023a1fcc57b8ac113e6177c09b814b15e619c4349881515ea45148f38ace82971fcc57b8ac113e6177c09b8699102a40a43f98af7023a15e407381e502961a2c56089f30bbe0a7c1428b0115ca4f1c1dc815195f22b3c3738af482971fcc0a58af6826f042c56084dd130604dc0a5ca5d023a02cc09dc79f000904de08e80b3000a079424086691146003c34681432696170409b86bb1d923f349a78285038e0a7c0f18761078a20742098af2826f07d4682868d09021d1c8cb8957005e0a4c0e881370e1e072208ec11d15e104e657b85d5145a297208ec49d02171fcc57b410583da27ca07bc13915e103ce0f6896e81cf346c00240e5804e1aca070c9df13a5037e1b991c881bb15dc40640418c0a19a4020856d05f218bc04f831518b5032e48b88eb1152146c2e940418c0a010431340bf8af6167a056c529063102ae05289a4814f029c98d40a99a422faa013c52f004e181c94281f2812319a493a407983a64762008c011000d019e0f481ef13c5015e0f781e9148d009e303852f00ce015c01384190b5201e477740818306323a01bc1ef006d01fe0c18ef680f31b0c327830680cf015c03c806680f7149c3cd40798a0e009a033c60700ae47640f081df004e0dac03386070d5a189c37086dd06061b0c332406780ae181c20c802723b2078439d84170c5e44ac44d81e103be007429786ad0ab6116407681f910724c6a02bc60705ee14bc303915900ad018629c8f9880ab16341254053888a02a4938843a809714cc80d403f80962e5401f849d173500fe50f804b172a180401f8b9d0d460034813803d1511012e3f9803f173a00345cd804b001e48cc2fe8b9880972e6c544804b0f3e4af2025ca1f17362a245cb8039128500fe5cc8a1f007e2e6c02281e900960a2488287150eae2e5486693c7271a2e5c186804f8aee269c406404b943e00fc56d83250c2a1d140258a891d761a1c198813b0ab205f2025c2a7044100fe5cc902715120a1c8238757219a00fc145938d061a476c2ac8938807f19ec3338adb06164884192854b0c2900e628c8814806f07a44b44013949e27ec0c19380801300fc202803b00121fcc33483cb054e17b40b78007005600e4009800f209201ac2d58055009e014c7188d511c8a01e40259089006a1c0401b805900fe3334000811d144d015601f803b0d1a074c88b8ff5234d014e01f80090026003c00382a70b0a0f2c0298da100f21d043e985e280a7004c0078585079615aa025c68d03aa22ac7e64013807200fc00382a700120f2c6dd804f002639240258f30807300240b7803f007600ac346866900aa41240f884f11f9a0b4c25a83fe8027013c0048dbb007e101401d802b000e0a9c2c283cb03a644943318e491e8600e439f92cd224e1c043818f3b1e9642243c182570402004c1c0842507f5013e0278147028600fc0048649005617b412d8343069d013e01f802b0d1a096c169404b982e1cfa015c019005607c401d403f807600241e581d1007e168c1e08391054e019c025809b013a026404f80211c9236ec7988f4b1e8e3b3406f905708a21e3c85b8fd7104e3a941648f3f032e34b2025c669007e15e401d81d1072200240b7934f08fa43fa01fc03b23363ec406581d10cc644a401d81d11fda164c23c403ba57a00ec0048605009500ee01f8b570afa25341c38605257a091400280090fe61cac20e850906ae00ec19b8373008f0274010895111e23ff448d833b080e19b479b403b96ae1984239803b04a900fe12280050fe6286c04b8a270a4a25341cc8b5710e616e452792bd00d615c401f804714a5012e3138d03225500fe4a6839916ae1fcc122800510e616e404b8a27149e194c32f8605007e189c2a78040808f183433a8a1b0bf61ef41e6851f146614e411587d5281205e44fd403f947a286c29285fb0d4a039c4b7813f0ed2130c519880f0a720bca004c03f129a2d5c1fa83991b6200242dc813f210e03c448a4009807e25345ab83f51b62181404e802901320084004816121cd00fe0278e73200218146498c23080a013c2dc912907ea11cc843803f04aa144c158835b098d00fe16c811480771bcc0474017805200bc3ce401191ce1fd2004c5a10b360e6405680bf0b71001e0308009008e364400b83cb000e398401d8f1901ca01ec38587a7002224cc78b4017808e364400b8f13068a005c78980111e2e00fc2138f18807f00240038017108239847898f1b092e2644023816b027e21d40088f17007e3c7422983531b2200ec1bf87810efe103410184e502fa3aca01fc0171e26011c6c8803f000e398400484b9096205ac78d84ab092e0fa44c840179e323c7c0038e61008e364401d803f00223c5c004844901ca0fc403d870b0f4e005c74f84b908ea3c742b38f1a802f00240238d911e3e0fc40038e610076039403d87010e324354010803f06ba03cc2e48c03033a3acc78e846326e2012c00b4047807e052c78d8f1900223c5c0038e6100123c4c023835307c2109c24b837f0f0e1ea478f804509c100fe0298f150022) (q (ReplayFast.packedGroup 6 0x32dc2c642038ba24a42100c1e912dd07e62fe827083eb010404f41eb85724bba0f0c1e50c55039627f80e483bf0c7c674830b259a32e41a682d91031062e16c85ac83031d145ec4165a21604ea0a8c4c7114a130a05acc690a8e49fc8d1405b80b600a2018c65b02dd00a60928165028a123409a8151025219ac1ca81450d1a23fc01490e505bd00a624681450062006c014802f062e4d3c05a833f045905960a881450062006c346808b031620c479688ff02ca051434682950cd623fc2468535030216dc16b85b30036022c809848d052a17b40b785b6831719a40a8801b0116051414a868d02520e6c47f85c10ac2059618b86ee82a300c4014802f0dd20594649815082cb062c0b285ec83170514014802f00361e4c14a937725910546018801b10720cd2065c5fd0a3d027e3fd8047a04e0cac0238443004218140ef8e970b36198496488e30315011e18886050c4e185c8138ffd0676027c02381510f5a008400281e521d219c406541df80561fea032c6b71f9e1d8414482a503d227ea004c68d0cd20f0403284050af24b7400b8153001211f415c82bd0582032436a84c70e8a43ba0eec5730ba207aa0ecc49d04e907561de88ff091613120e8c6a3007906ce638919724c212a207ac1b301ea04a41e493710902224a0d9c1b30251073e29281ed039b17fc1bd82ee83931454253800c838f107411140cf8d4a2092029c535019e45141cd86090246172c02941c3a21601ca0d9c48105a906b635b8bfb0ec225120cdd10500e5056e7538f5102b63a520c6c28713aa35e20c5c0991caa027479c80291ea2062c74a82411f923c0a0c5c09b1daa02640c28e5482771fcc036c13b130a01b44c6898b131206340208072827712744c5406d931601b44c2818b008a21ac2fc898880db262c036819b000a079440b900b02760a7c4b98637033b003c34a419b902e04ec4b9800f0d2a1a6433889870166460c4bf84d1031104ee339819880db262c0cd813b008201cc4b982870ce601b42f8897e80db01b48a2413b833625cc09d898a8337066c196898083371a9c02080730a2e1de42fe89888333205c3b841978ae61b8c0f685d11c2506362fe80450d4a19bc46a418993321fcc0c4418b83da00d20c4c99b008a05dc01a8189133a00549e38041132e264c33885fd11a90626022911b102a19744c98041004617e42ba81ed0f7100d63f9803512dd05e60f786010ba500d601a849d12d100d60208034814f1a9c15640358fe6259c4b78189006a2134059810b12c201146668521022e25bc4b685fb069100d60c4896f031a25c40cb8815205205e401a895b05c22adc0f2804501ce066432982ba806b25bc0c4818d12e2065c40a902902f2210c0078199006a07940c5896f0312065c40a9029032900d61998687000a039c8b9839b0a6a171c2be8299006a029c134419992de25743e28e3303ca045c35441798ce619c44ad896b0af2039c17a8178832f1a5c34c8673001e256a0c6c96f0cde06244b38cd710263e240c68005008a11548b9896b022e25b436b89590a7625740138964832b46b48a2418d92de335c40a81e5205206241528117228a062e4b091e712d906264b789630be2259a0bcc9bd12b9058e2648d7881cb039416740178036005a08dc11b0cb1055e29283a68017194c00541538b0213d20a8c4350019038e1ca80e28297454c0d9400b8c96002a032c065259504e608f847b02e61a04456867e826f0b647a8411d8232148c0c540338d5a00cc9ce410b8fe603de50580f70146079408589ed220a402c4fe8a09008a17ec9a485d3191628342908a0104ee280a085ca0b01ee028c0858a0d008a0c2c0f28d9b13b6468465d91068217282c0228a0b2236205407b82be820b0104011406d808a01b207bca0b008a282c0828a0d002a4f1c0208a07140619c42f8869513fe205440990fd0a6a0e6c81480f6820b282c337911b102a204c81481050046010450185f113fe43f429a839b01ef27b483a80f6820b202c50540f7a20a21940f2857101cd03a60f492248097008c02587f312ea010453689db14ee29d408c81e904fd012e0118a77008229b443c8e6d14ea22542f88a69073a05dc0748504804704148138a6f24ba04740bb875f20161ec43bc810500462b0c185810b16421abc2fb8371004e012c7a68b2d166e03dc7854105823a042c30d8177168a19bc0828761103a446c34b88cd117e0dc435b410585ce04742df8104823b042c2938b208217008c56190fd021629bc813849f1689042e0118ac3168643f4589861b054e042c5a2821d0e2602945a08a0503e618340ff81e91c52287470d410b8c36008c56190fd06e205dc5c68504820b186c0bb90270a0a2d12011c105204e29bc0118b42820b0b8c30d8b4501a6003c9a4924d03ca045c05191491e99008e30d802326061dba07bc4cf1185030600680c1007d021e04393b7088901ce08e89f301ee1fcc57b810515e201cc9ea803e80e703dc4f987f315ee041457890ff0af204748c1807309220e440ee889a820b01cc52e85db031903de4f9807315e61fcc09c40738216003c039880b15e101ce07b800f00e6003408e9183278e054207bc00f15e619c434a88150fc201cc01f811d026e079407b8245020a2bc207bcacf000a03da09bc00f0d2a2054814807323ca00fa039d02715ee) (ReplayFast.packedGroup 6 0x44e00f808f01161f8c605408b83ce007c24e811300a200540458697102e17ac098810d093a2a5c2a281a08263007c24e801503ce044c0458d9b03ca028c4d481170be24524959408b893a01441fe808a8227005434786ab24ce233426b868509020ff40ae80a310ee45242af8c63022e04c410281590225022e5508693102a40a4989401f9012003c0f3849f0402007c0458365182641dc21e408b803e00540fe82d90b8e022c1d44201802a079c404800f079207f416c8201276e0c12100c0151012079c1e4880283fb00641b141f786e618b20f3c87f0c0e127a0eecd9f14bd073e0498cb724cd05f63728635065d04362ac810d02fa127a0e3c0450a8a292425f417d8c0e3aec662817c821b19a41968cc51a221da42ac88710252001481e810d126905be022800d0eaa1af2058c52d0906412464980b112be0cf2019c16f067e00ca0d4c4d709962e4209dc00f027506863538c4681df07bc077419d9f9e190c66f418797be223c0394185817a10bc2ce41818b72166a0bec08f08da09520bdcc0115a647420bac0270145054e00b8815001e1e3491986a70011045661e849e813f135c01f401782d2003c34c819d0ce218dc00b832b27be027c08a84db031606743388637001e273437d89c4822b060437d8bd0802f003c34c911b02ea05ec00b8153022a087c0c484db167d005e0bd8175001e1a640ce867122360f2c00b8bdd09b627445a6894f0bc905ee0ba800f0d320674338911b02f6135c0be8017093a2fa20bec49d004505ee24e8bd682a724c426b88da802f12043358447078204d40a98017028e05ec0668ea90ac505ee24086c110fa4c7a0bac00f0d320674338911b0d1e4a3c15a81e702860f0409a815324b6122431290ef019249f43c941698a16010424f411585b20454384415d8cd63f3499090150955056e4fd849d13e9053e3048f5682670bec099413b904a18c431e90c8825333140a641278cd206a2014ccb70e5200a2089cf471b760f740ad410f86f607b42ff81cf0c82190c2c7924f02ad03e618584f9060103ce5f78bd5046e2bf2077c601052d033e0ba8ee6809b00240268047019e1fcc5e081ef0c0e2da45e580ef03de2f2c362885120c63162077c5c31721033e004804d008e00543f9891b178221fc06785b5187a0944035923903ba28ca067c0ed10fe01ac5e585f9247200343bd87e5040628ca046c5fd05122412023c041011a0964023808e811b181496c8473091e362412a404d819e01340778b2b01e61c2404640f3809a4f1c59786710cd207943cb8a6b001e09cc04440cf809a01140778207014616c40f280f312320c4406740f384b201360778015093a2ecc2f88b8b187a011405181e50b622d945df9307009903be020801501db296c2a7826e81c317c408f891e81972edc2f88b8e81131a5440a902901120a944c780c481131a5440a9029220a022456c40c5808a1a5440a9029220a2bac8f38acc811b2c7417488908037061c127400980121fcc5e74009801212745e1400980362cd4979804501122e4c3bb92f3008a366c54f801b166a0a943b0881d0d2a19c407c80091791022608f85f1054a043c863404d8bf6209200dc01b146a1fcc5e785df0d3220543f0804d178607b48a68bcc809b28d43f98bcf0bbe006c34c88152052013404481e5259d02260268a350fe62f3c2ef801b0d322054814800500f6367c5c987991371013651a87f3179e177c00d804d00f61c245c9404d8fe62f3c00d81e5011226e40268bc90ce204649354089946a1fcc5e785df00361a6440a902903ca44145778a9f05b201c2026ca9f0af228d43f98bcf0bbe006c34c88152052121c0f2910515de013417a8b92809b28d43f98bcf0bbe01ec00dca350fe62f3c26885df09ae2e4c5dd8cb722a6045c1b7859100822f0a00cc0ef011a0224217804d1e8639ec00c8f5300363d1c7a8812702ba3a9200dc0191ea60224026801b085e02348288f431cf63d44724815d1d4a053c38d86d1030a3b340d0817d022613947a5842b06a6114c206401981120134217801f0036006404690511cf63d0c7248185034e3b347a8817b02fa1c9c2728c9d1e9610ac0628f47079e1baa062c1a70d3e0574231937101b631a40b492e706424fa455340b983da2faa058d0491926071a055c055138202ac4d2852113a61a9418c900b016208a43d58ce912f6411c4b740b1815626944e986a5040201d2055c0b100aa274c05589d721fa02e44e483b911ea01ac2bb860d0f56032a05cc9d30bf202c487e813b00aa1a9447a877b0d6e102c3b08775017102ae05889d30c0e43f409d80c513924fe43f4914d10fe01ac61e80aa818b171c87e891d0e56108c7ff40b193a617f42c68055001a1a9435b876103f902ae2e7818880ab088410d80f301c202ac0fb858d025218cc02a80c5018e02c40768789003a39c472e8233047639aa0fbc21b01e603844d289d30d4a01f48a940f38082272407980411392086c4d289d30b8626c40fb85470e6d086e4e9822300da1abc185870d139215d42fc821b27f20a943ae87f10711088e10d822113a60b8c3d5822d045e09dc4eb822304621d743ab840b0fe243340fc93ef00d6061c22a86ed139108c610d910a845f086c4e989b702e614749f78b790ee508b64d885270447274c2fe8c30844301040f9421b822e)))) (q (q (ReplayFast.packedGroup 6 0x314142830b19d2074c64987428103005c40a902905520b2c57340718aca012c00d801f001200bc0388153001a16c487e808905521c82038c04b003600bc00b88150d6a01c404080890bfa2bac3f68bbe8113012c00d801f001219bc017800f0112079404580a281031594025801b0bfa032a038c02f009b1a34148831f25720c2c402923b25de0b5a025d027005d00de33a8ebd00d6132c8c180148037001c017803700d6006c6748273179608a40048a3300e207e40f482d90fee02ac8058e20803700dc035802f15da006c5e081f5008200248db8101179500de017839715da00dc0208bc1003718040f791050eba1d5c20590cd179608ac9f7801b0ba500de57691b7006e05e45e0403795da4af40f28bcb0bfa174a017c0370fe6012c0178a9d17822e441438081177202dc143804d0d4625242fc8bca816f06a41bc85e881031fcc5c8811f153a0a1c04081ef05461d743f2914d179502065c8811f0c0207bc151875d0ebe1f943d88057117e2da202bc37b0a9a055a017c04b006e007c24e8629152e2e2c14385f1129203845d988bf005d012e01b804b093a2a5c0408bb3008a015a040c04b006e127454b8045135204640df89b480af007c004866f0c52366c88d88d5102a00bc121876d21fa461c573404b806e1fcc5e087f3153a0a1c0f7804b22a644245e5404b8fe62a748db81ef0c0228cc967875d0fca012c366804d0bba140c5e5404b920600f201bc7f3006e2a741438041236e012c02b804721fa002457688ed1795015e02587f31722015c4818a9d050e25242fe8bca80af2e4408f891b0d0a4f1c5e587af00d62bb42bb872b02fa182c3f5404b8fe601048db8a9d038a011c481803d146500de00f8009006e028c0f2804b0f2e01042d88881152a29ec19384d709b600542f289768097010405181e5003e002433786a3008a366c5438a95034a2a6a01bc01f001219bc3518041073e0054022804b1b36446c0f480371029012e0228499152a2a6c26b881e806f28c4020865d145500be300890080470dec5fd4007800e23f2010c11f1515001e1a5800719fe003c334866703e60202003c66903e6199c0038cff191e01140c140078506217c140864b000e45dc06d86670cd6193417081b70c8a00540108045013e350a010c66903e6199c0c18021193600541f68c9e804319a4333820a800f19a4003809d0132008482a8ca319b2090461b40078046001c07891188047001c078825501ae1afc89540078cd2193c333828303e6001c00f825503060274379866d1919001e333866903e6001c0c1834b191d001e011802f000e19a40f9800f1946008c01780070cd2015c430802f001e306400782a700463304334803709aa19bc10b804b106e3e2c0cf826318f61cf489988450635012e3058c48800f199c33481f30cd60b846028c8f000e060c0338037042e12741138a20805f008c33486670cd607cc0178015027a0acc6518183093a0174510402f805e217c9fa83c2805f193c12e802384d60844106801d005e0d2c327866b053a04ac1a18d0c802b1fcc00a8023093a0412011c0eb004602dc00680150096005c40a9029109e451408b80d30549012e0758023016e0054022804b0ce61a5440a9029001a213c8d59144816f0054075817701ee005c40a90290f1a02dc2fe8023167617c40858b2503d2065207bc015008a012c3398695102a40a40ec40eb893a0052025c01f0095034e0f480f6802b03ac00a92b902da0c7c0698b3300e248ec16c8189023204e459e872d0a7214ec9438b52827303ac00a8ce904522d3c085831f0522010499c873b00464fc40f687c3027a1f7a00ac1390046180453a80d3166605dc00a8b190a36079a00ac13900462d3c2ba81ef14ea0a1c00a8b530cee03ac0698b3302ee43f4593847b023e304209cca7501a62ccc0208b3d0a2e05dc5a785fd03cd03ae56480d3166603ac0208b3d0a2e05cc1a88b4e81d7034c59980230c0207bc07540d382ee034c0208b3d0a4604e453a8287029a009c58c86031f9e252408b8431164d053609c8a7501a6010459e852302ee053458c860303cf1d6c0ecc287222a03da0a6cac9027229d414380d300822cf4291814d16a623b45a7413981a6010459e8523021607a409c8ac90ba617f45a7413982ee009c67482af1631034e01181ef0c0205dc0168b27090614b4886930f01a6148c29487f715922cf458c824d0c1622ec5a740d381a6008c0f78601004e33a458c8b4f045202942e1824f164e097c3a540d3804607bc0bb8a7501a6009c58c8529259e1d84489412983b2007c34287f30c42293c0878b8302522f2c09c87af160d076600f87f31759068601f93c500e5066e441891082771ac409d4113893a00340fd409f89a2027a086c5fd138d01fe0f9807e81cf3de47be84ed1da9022e30480e70a6a1aa41cd836680bb134403d401f808e007a028c7d90ad1007e04587af021a1b3400f83cb009a1a9c0288017102a40a409885170f1a17c40cd84be80a3044c04581e7008a1ebc24e80510336127434781d900ba1a4c40a902924dd044e089819b822a007a089c08b008a1ebc08686cd003e0f2c02686a7001a044c00b8815205204c43c684bf099a01ea098c9af0335044e3d7808f056d022e076801f8116007c24d849e803f022c00f808f0226154c2aa83b503ed) (q (ReplayFast.packedGroup 6 0x6bc0df80b70152024c0438143036a01a403f92030b4e243c09a853900a2005203fc1b50152024c043800f026e082416281430d1a027c03f8015019a4fcc1e3846703aa020c1fc903f02d60e4c05e40698286003c96493ad00d23d44231807e816f0b6404340a98126003400f8087002e205439780a90a72473400486a7093a208429d803f023e0e12054c093003e021c24e800d002e206c3ed88131f122054814868f016e15a40548c0d174a1b5c07e40b7807e26bc8f240a9899a15a2028c00d001e027c02880c08127007c04381430d1a341424081a726023aa405483b30a86028a043c1bf010e022e08a8020810f021c24e808b010e17c4022849d2566366a043c49d154210dc01f407f803e027c00a81350782307202ac3411939013635692f90471002e0058ba3023e149c4df804d01e1002e0f9817f148a01fc0268afd01560464885900b001614c44df80b717de1a8c3bc80ad0c8e2dec00a860700aa01dc0438d5680ff06fc005c00b0156013457e892b0232295c618400b80fe2ab405b804d01e600242448afd17de0c4c33b800b012614b4218811701ed024e00a80b7009a2bf45f78ba3119a047c04280f70a5e231203fc00b05b2024c09e807e8127024c05b804d15fa0a245f786a3127a02a45d18a57129102a6356852d0189024e16c868d009a2bf40048111114205cc63c8ba3090205740bf8eae801702a40a1800b078204d46d884890175002e05482d90286002c04980bb80120b640268afd127a05cc4508111174631e4240934b08b6072c764409382860b64005806b0d1a013457e80b717de2e24049853905260b1c5d193c50eae3e249158bea815302dc0268afd17de2ab433b831301e60024054806b148a07fc06b818c8153013457e80b717de2ab4189828909124b6c37c8134809b013405b80270151013605b8bef0d46002406180ab0a3a01345ea811b017603ac5d1404d818602ac08c86af061602c45bd80a5001214740268aad1b3e036e679875e81870b0c5568009016e2fbc351851d14ae036a05bcbeb0f5e2bf405b80090a3a05cc1a840b7927a0954061872b0d0a1aac2448559198a0cb477380b71f86001c7ce40a9841e24ac5f786a3015202ac52c80bb82324b4454092eb155902a6107892b17de1a8c0548ba3023e296416180ba815314b42418b7b041e24ac5f786a30d5a10c48cb811702422fac52c91e70ef620d43f880a881774b4455640a986161a8c49e92d11f9e2ab414280bb015201aa082c60700cd015602a8c3d002a2914762807702fe07cc6c282e107a204141788008820b13940828291061623da082c4e515fa22340b98d72820314cc03840f78cfe442c0b687570dfe1432078cc3115f903ae87e8a5881c313643e340db807a291206bc117023e10c45d140d3956a2c1c1898bf48197059c7624007800e0852063c007096503160038610817b001c1d540bb800e17ba05bc00705fd02c6003815e8127001c36a4089800e041a040c00718a501c60038eee80df001c7de406d800e3f32033c0070d95012e96392d100cd009663081f08033008400a80410032011400f809f0d320034025807b004a2ebc3aa8a248097011406040398a5e0022012c93f102a00e432e8a8e8033008430285f5003215e4022804309ce1b6200cc0210c0a4e8c02380150e121efc0128019017a165405d401980421814023870900f24e8c3df804503ca2acc02080150db618bc13e801901f202c458485b102f6135c0398171246628fc2088be080330cfc00c8f50804b0a0c9b640198042005400c8362804300540108025093a024c00f8081102a40a47d3893b00950096010849d002a009426e81cf12f2045c02289a8804b009424e801f00da35ac096406d804a01b40108cd7102a0f7c814849d003e18a403783bf0f1901be00385310bee3bbc2de926e804b1274010806d0012499c00f8081102a40a41c5801f093a020440d87db0f8e0092036c49d0042007c037926701022054814806d221604b46ae89791542297c13f81e502e901b60108071004201bc00f849d24ce020440a802700d9020666b88b080db1274010806f24ce007c814802500da204c66b406d8d1e01b42de8927004901b60ee806c80e3120c29680a318521212010c1bf003e127404080710042127c2978851022e3574557854505d6011421f91ee810301c4010849d093e005426b8431022e011417884328043005401081bf013d00860108071093e01140e3801f093a009c22086730d262054814926f0336188c755860b049a044a010c49d1516008449d4071893a005404081bf013e01c4044808b951600844484089802a007c24e8081037e208404f80710fa2002429d86291a7a44e42fb920a810306fc24f8535002a214408b8009093a007c87e808109ae01cc5eb890b02e619fa040d0fd022e127400f8d5d155e222452f4025955e00944e54071893a2a84900803e809735e45454019802a0114020809f0e1202f40c980c7003e120400c816102ce10c4420850102a100be1c683a109e1006e0728ffe801301c4040802f0096006c00b8817003e002435180ad16c60aa45d988152052003c1cf8a2b002a4d9406090fd00e5020602080890096006c00f8009010200ba044c00701121abc185815e811300bc025801b002e2054814801f001219bc05181e5053e) (ReplayFast.packedGroup 6 0x2b82015c00513f500860028a1a803f00144f44017800a289a003c005002e2c1c00c800b14ae07bc00f800700121f5c0028017160e006452b800b03de007c00380090a5644143af87b10eba1f944a88bad0c42015c5c181b906d2037a003c0050032002c0f78017160e44143b08a57000e4b847fb401f800a252c2e94019800a00648e1801f175a005c5838289000e4b844a440198082001400f8621002e2c1c0038bf517be006455a80d30cee08dc00484890a5e03da00cc005002e007c5d6862117be001c304892f00322c1c5fa82d90d1a050c450803700120e7c35684890a5e00548f580f7010a0c341b781bb255643fc0c28127276a0f4a00fc0050032005c4a8801f008217945ef801501660014583800725c22e0c8e180a508d61adc74c873506de04bc420818f0011007e002852900a62e0a00cc005002e2c1c00280ab00320a2408c82a10ebe1ccc020894b0ffe30c40c8800923860284296814e80330014144811905421d7c3ed8733175a24bc0208bdf10b6228408e8c31206600240b680612385005e002801717be0104002801903e6002c0f4801717be0c2c35780b11706029400f81bf06da14c410e81b3270a387200fc005175a18840874019800a293a00bc005002e33a495c831f04521cec00c82d9059a48ec5278005000e4b840f48075004e2e0a00cc005002e4ae40b680ab0232047452780e90e61005e0028017175a2ad4143800725c200648e189488033001400b8bad0c422ad400392e1004e0024016816300160e7c8f54017800a2ad452780050aca252c00392e1007a43f48e14007808e001452780b900161aac4a88129001e1ebc58391050eba1d5c3f290cd040601ac9ef86831dce1d1430b8ab5061a3f9c0b68173001214b424184af0a2205f400392de801f295c002c0190056008400f800f19d2005c00d8004802f0bec891400f8056007c00c801710361c9440a902902d200840078035000a0914354862b002a045c0b28155038500d60158ea90d5a00640108c93209204ca00fc0090032147401581690042007c0598034803300840158019187a00141ca803f011e21041ca912900b2195a015c021008a15e4015860500324b140e08404808b011400f802b010e0082022c01f00a22c240158169001a0114007805d00e617f424a4073801a2c24559804500e62b4c24a4073808a43a45c286030dfa2a0a02ecb09001a011424a860304250146015803f8042007c3028087000a01e43a980f88057008400b8815205205a4006801f001e4d940f4813b054a005c40a800d006a0e7c00a809f005605bc67492b9063e009c16c8338805700ac3c64035802e2054814800503ca077c8828b0915a61e32015c04500ba17f456f4021893e00ac01f8035003e30f40288020805700fc01a801f008a48cc8c68535005601cc4d6918d008a446c40a9029054a0a3c4d740738012463461e8021002a14d4022911b10361f6c24e8565241a0384186810d269621442a1860f078a048c16c81088057011401f9233006a463424e802700562044926403f806a120400f849d0a2a148c294851d001201cc01f8a93016a214201fc04522362054814803505e200fa039cb7d05e22f5a028c017102e127421f826d0ef100fe0138130806b011400f849d007e003c01a85272466014403d4035808a12745d2911b006a48ca01fc03f093a17f407e403f8a16463201ac49d0fa21ab411a8515102a40a49b280b715b900ae2fe8afa801f007c01f8045001e06ac52885fd0cba235440a8673002e27aa007c66f00fe00fc045800f000a079401580150032135c00b881b0fb617c49358a0f102201ca015c07f001e022c0158035061e283a01ac5f1007d00ae022803f001214ec045800f062217dc03f802b0aca15fc01a85e50a6e01c2007c6cd00fe003c1cf8014801f01fc366800f2236206c3ed803f0056135c041400f801e021a045c03f0a461f9a03fc045093a022c4f1801f148e01fc05181e5226e446a045c49d012601fe24e807f003e291a03fc07f0116335a03fc03f093a135c266807f0029022e015803f093a43f4260881b0fb600ac01f8083804e01ce3e38008805700fc24e802b11ba00ac0398017011501ce24e802b13ea205481491052216079408b9149014500ae01f802b00e6006400b88152052020c32e89f8810744140f28708805700ac041803f19ae20542f8865d1449020e00f803f0be228a2039c02b00e6020c0228699102a40a43b39104810700fc2f889f080e700ac61e8045000a07943bb8638805700fc26b84db002a00d4039802b0bc901ce01f84cd13e2011400f803f099a28a426b87a3002900fe01f80a90106005c40a9029015a02ec0e18073023244140f080348177010405440ad807e02a40418017102a40a402081a0807f02a40418017102a40a40078041015a030401f8015023e0a940f2803a815b020c14886af01521b6405480410106005c40a9029015a028c0f282a5022e219c35780e3108102b600d80a98106127451b80a90a6602b44fa86af016f0c2c08240ad802e2054814849d278a442c6b58a20815312740418093802e205450a91e71485020e24e8093008200844f1849f037e30f40414093803e127451b89e1147e19cc3518199015a284c043c39f0031020e5108227006901fe61e8a2080d322d40044051803e))) (q (ReplayFast.packedGroup 6 0x79435386c907420dbc00784911fa618bc7fc802f04fa02c406b87d5000e037c07380cf00aa00547b6401f818e3f4c053401b8c0a003c95e8b570f7e15f414685c124823f4c0a080a680230264353836f0c0a004495e93b705c233b4112802e8023165402180ab05c2036464981a30291002648a87f3003202cc00f8c590012165c0388595008601640018025071a00cc014808100d61efc01a80108013002400c80fe8013000c01580310246006c081801f0fe6001c013857d0b72026c0044027803e000c015803118b20e340a0812302061204013809b0efa12ec07285e0804f1fcc003801f000600ac0188c59071a048c0ac800b0036040c08b8019090200248ea84bb097a317c0458069014600dc3528026806f101c0528e531aaa005472740098d4a31641c687f309020c8c28780830012101c03e403182064e0c6048c0701aa0f4409283a1061219842cf86c70f95006e00d802b80561b1c001883f0206060401586c707421682017c0c1016d00ae0158003107e040c1d08a708057181400f809500cd007e00c800309021b1436484a5003e00ac44380bf0cc2194c2be8579005e20fc37480f4805f000c45c8f2903c500ae00f8103094a1b24362800300b2166433093f70b71007e00c85c1003d00a600184810d121b64044802a803f1294362859880331fcc0018481187a003c00f8651072a33342f380d1012e18140e481170d92018c330857b0afa079402c80790116023c014814b0b4a0062014c10327ee03ea00fc00f0902007c09a8447036200a465b88510d8a026407080a680530edc00fc7f3001e01ac0018c3d01420014061800b01de1a8c0d688c9009500760f4801e80071fcc0018d052696118c16c81bf0316007462c86c901320ca4053401d8006062c01b81bf1a0a4d2c23182c309fa0b640a180b3072a0e841c6855d25be129401880c9009d000e01b80ab003a0e541cd838d276e00a402b802f010a440427780a3000601343774057801e026c04e888b00fe020c02b867d257201ac074807700bd00be01b8481005e416407140298052007601b860509021a3401b801d0126167c2bc8841003a00dc09280970669025635c80948127324c0f8812500da1aec256401d806e024c01b83a1003a201c42040938742253202fc0071bc636ac3068092806f1fcc01b405b8586017c6744037818600dc29a80a1000a02643538515258e23240d6403790a203c462c82dd00b500c6018803681e3003c06ec00b000a120430081ef261e0372016c11f005903be022819700b903b60ce863b23bd006600c8c54811b001c04680ed00e1008600980af004103b6352800b0bee027c02080eb81864b1a06ec08f0ef1027e6b587f3037e027a067cdeb113a35f2062c00b258d02e600385750bf2003c02e86a300162fea05bce99004102d602986a301dd00561ee801480ef01dc00a40b18bae0052057c5dd002902b62728536814f13942b140a389ca1082004c511001102662968008811b14ac004408789120022042c6ad00110186007839e80a319e480c40478132011a027d0430ac50126007912a808f075c0574037818a255a013d2d100e9002e0058037004e02dc24180b5196d009e005803705e21474004400b808e00dc0058007014602b401b85750a4e009c016824d0c162032023c527002d00de0238087010a0034003848319ba045c01b86b5004e0ee405881db00d6100c8fd8d0f0fed011e0428087004e0014042800d016202e461e80150bba23840034037801e148c028401386ee0052007c7af001e07d43d7800f204e00143d780370012029c02480070186021c93c800500d617440ad8173002500de2ac87af1d76003a01ac1bd002900ae036829a801f1fcc007401985120a1c01a400f814e01ac0038577003200ac61e8047027a0014061800f1c2603aa015c0a700d615dc024800d0d0a00dc046802a806f029c03580190c0e07a42fe8037006a0374447860b1aa500de053806b032e011c0024019814e01ac0308021006e01d4823875d0eae1f943b1919f068e0014186804f0031018602380c3000a17fc053806b0092033c3ae900b0fca333c2e88061005614843e040cf800a03b437180ce81db00142ff80a700d615cc076858b0fca0124030802b0a4246ca076c0a700d6174407640eb81d603b6882802a81d73834067d1050069029e30b862d0e8a31ac067872b06e5012602493c922a2010400280eb03de454413b807b000e17e4053800881d7454413b8009000e101c8a8800700820014076933514b600540f7806b0c16173c3ac4055884a100c203800903b60152074c46b0029038630c862681bf037c29a8073007e08dc01640df80a601d411b803680170104002c0050015035e002818681a700141d140cd800a184a055c00501550196002806480270014009406b800a01aa061c00503050306002936a817b001449440bb800a276205cc0050c3902de00289948163001447740ad800a2342054c0051615028e0028b6a8143001452c409f800a1632049c00526c1023e00292e0811700148e14087800a46da042c00516b5020e00288f080ff0014496407b800a2d7a03ac005150901ce0028a9080c3001451e405d800a294a02bc00510e5014e0028b8680a300145f14045800a2ae201fc005176100de0028ad4806b0014531402d800a) (q (ReplayFast.packedGroup 4 0x7c362800b01d6021c00e80030d5e0054185801308e617d401d804701220794176807900d60a9400083010eae02ec186876300a1007e007808e8013000c005800f0d5e00541858013002e0864351800900ba4a3c0f480ec802f00fc0e88016803b000c35780150616004c00c830b0d5e041401c801d0016321a00ec6a70016006e01e80cc803317f400340138016034c039801b00ea041401c847b003218040028061154e48d40094019801e011435180190ef1006e00780450d460c6400cd00b00250056357868d05220c2c95c8ce91c4a0c7c0f582d7028a051c8598087011a01bc02d4013803a0a92008c11f00f5002608f803e8007002400785350fe6000c06e40098fe6006400180090022001405780c30171004601080048013000c0f987f30006030c00c8ef7001214d4303914901961a84040862e80131fcc001800f000a00640058009002602d2004c00b000a17cc0034003801221041d08009228a32dc00c87f30006214400880150d1200640048cb70c0a4e8c428809900361aec240806d03e1005600488510032451465b860527460e8404c80030fe6004400d8595008600540b5834b0c5d005600c8009196e18149d183a110a2026400187f3228a004400d86bb001e04fc0a0801f00920264859860527461efc03585950086) (ReplayFast.packedGroup 3 0x7f300060004002800f011e0004003800d00320192002c0cd000e07a400240078002003c04f8041018602a400c80c4800b003400c85d30059000600080050c0e0402002c0010082001400780150006027c04686a7001201d403d80531af20a1c23d86770eae1bd42ba80068013010435380a1000a002c00181ef00121904143802300e5002600281ef013e002c00181cd054602f406d4001803a022c00e80030d5e00541858013001e002c00b8001075a001c047800501864b1c2e180108003000c35780150616004c005801f0036007400180ad0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37808 : (runProg 6 (evenMask 217) (s37808,get4 s37808 0) p37808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h22 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u86 := (R u22 Z1076 22)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5130 u84 84),Z938,Z938⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5984,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z6895,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨Z166,Z4340,Z166,Z166⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5459,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6272,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),Z7146,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4571,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1495,(R Z5577 u117 117),Z1495,Z1495⟩,⟨Z2330,(R (R Z6564 u28 28) u116 116),Z2330,Z2330⟩,⟨Z3351,(R Z7561 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u78 78),Z4818,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6794,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R Z5151 u84 84),Z982,Z982⟩,⟨(R Z1922 u117 117),Z6032,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2868,Z6953,Z2868,Z2868⟩⟩,⟨⟨Z247,Z4394,Z247,Z247⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5488,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2162 u58 58),Z6392,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3124,(R Z7228 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z470,Z4650,Z470,Z470⟩,⟨(R u96 Z1581 96),Z5666,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2362 62),Z6632,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4853,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1758,(R Z5775 u117 117),Z1758,Z1758⟩,⟨(R Z2612 u116 116),(R Z6819 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3955,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1082 22),(R Z5178 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1974 u104 104),Z6114,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6990 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4476,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,Z5525,Z1375,Z1375⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6442 u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3205 126),(R Z7341 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4695 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5693,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2425,(R Z6692 u108 108),Z2425,Z2425⟩,⟨Z3506,(R (R Z7744 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4887,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u107 Z1799 107),Z5826,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u116 116),Z6850,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5427 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6204,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4526,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5549,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2266 u43 43),Z6508,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3257,Z7500,Z3257,Z3257⟩⟩,⟨⟨Z580,(R Z4757 u84 84),Z580,Z580⟩,⟨(R u65 Z1694 65),Z5716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2446 107),(R Z6746 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3570,(R Z7804 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R Z5095 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5849 u117 117),Z1829,Z1829⟩,⟨(R Z2689 u56 56),(R (R Z6876 u104 104) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R Z5134 u84 84) u117 117),Z958,Z958⟩,⟨Z1885,Z5996,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z6899 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4350,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5466,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6292,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7154 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4584,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,(R Z5583 u117 117),Z1499,Z1499⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4822 u117 117),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1743,Z5761,Z1743,Z1743⟩,⟨(R Z2581 u58 58),Z6799,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5156 u84 84),Z1023,Z1023⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6958,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4404,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨(R Z2185 u108 108),Z6404,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7307,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4660 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1585 96),Z5671,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6648 u116 116),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3446,(R Z7639 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),Z4861,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨Z2620,Z6823,Z2620,Z2620⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1095 22),(R (R Z5183 u84 84) u117 117),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4488,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z6456 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3209 126),(R (R Z7357 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z540,Z4704,Z540,Z540⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5698 u117 117),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2429,(R Z6704 u116 116),Z2429,Z2429⟩,⟨Z3528,(R Z7753 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z819 1),Z4892,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,Z5831,Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z6857,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),Z5444,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u104 104),Z6224,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7109,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4535,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),Z5561,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2304,Z6524,Z2304,Z2304⟩,⟨(R Z3261 u128 128),(R Z7508 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4762 u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u65 Z1701 65),Z5730,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6756,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3579,(R (R Z7813 u108 108) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R Z5100 u84 84),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1833,Z5856,Z1833,Z1833⟩,⟨Z2732,(R Z6880 u108 108),Z2732,Z2732⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z5140 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,Z6008,Z1895,Z1895⟩,⟨(R Z2848 u56 56),(R Z6907 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z6363 u28 28),Z2136,Z2136⟩,⟨Z3079,(R Z7161 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1565,Z5656,Z1565,Z1565⟩,⟨Z2346,(R Z6594 u116 116),Z2346,Z2346⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4839,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1750,Z5766,Z1750,Z1750⟩,⟨(R Z2586 u58 58),(R Z6808 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R (R Z5168 u84 84) u117 117),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1946,Z6080,Z1946,Z1946⟩,⟨(R u57 Z2938 57),(R Z6972 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4420,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z6412 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3181 62),Z7320,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,Z4672,Z493,Z493⟩,⟨Z1591,(R Z5683 u117 117),Z1591,Z1591⟩,⟨(R u126 Z2386 126),Z6664,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R (R Z7650 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),Z4866,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u43 43),Z5788,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2635,(R Z6837 u116 116),Z2635,Z2635⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z5189 u84 84) u117 117),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u7 Z1990 7),(R Z6162 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z7022 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4495,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1390,Z5536,Z1390,Z1390⟩,⟨Z2256,Z6472,Z2256,Z2256⟩,⟨Z3229,(R Z7383 u104 104),Z3229,Z3229⟩⟩,⟨⟨Z555,(R Z4716 u117 117),Z555,Z555⟩,⟨(R u1 Z1663 1),(R Z5704 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),(R Z6721 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),Z4897,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z5838,Z1821,Z1821⟩,⟨Z2670,Z6863,Z2670,Z2670⟩,Z3755⟩⟩,⟨⟨⟨Z141,(R (R Z4176 u84 84) u117 117),Z141,Z141⟩,⟨(R u71 Z1167 71),Z5449,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),Z6240,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),Z7122,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1475,Z5566,Z1475,Z1475⟩,⟨Z2316,(R Z6538 u28 28),Z2316,Z2316⟩,⟨Z3322,(R Z7518 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z606 14),(R Z4767 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1718,(R Z5734 u117 117),Z1718,Z1718⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3594,(R (R Z7823 u104 104) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5105 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1837,(R Z5864 u117 117),Z1837,Z1837⟩,⟨Z2741,Z6887,Z2741,Z2741⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R (R Z5144 u84 84) u117 117),Z974,Z974⟩,⟨Z1902,(R Z6022 u116 116),Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R Z6922 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4380,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),Z5483,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z6380,Z2154,Z2154⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7176,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4636 u117 117),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1571,Z5661,Z1571,Z1571⟩,⟨(R u62 Z2354 62),(R Z6612 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,(R (R Z7592 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z5770 u117 117),Z1754,Z1754⟩,⟨(R Z2607 u116 116),Z6815,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),(R Z5173 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,(R Z6096 u116 116),Z1957,Z1957⟩,⟨(R u57 Z2942 57),Z6979,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4472,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z6428,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3197 126),(R Z7333 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4680 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1605,Z5688,Z1605,Z1605⟩,⟨Z2401,(R Z6680 u104 104),Z2401,Z2401⟩,⟨Z3500,(R (R Z7683 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4882,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R Z1791 u43 43),Z5821,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2656,(R (R Z6844 u28 28) u108 108),Z2656,Z2656⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4142 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5421,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6188,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),(R Z7049 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4510,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1426 96),Z5543,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2260,(R Z6486 u116 116),Z2260,Z2260⟩,⟨(R Z3233 u64 64),Z7490,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z574,Z4732,Z574,Z574⟩,⟨(R u1 Z1677 1),Z5711,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2439 107),(R Z6738 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3564,(R Z7798 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R Z5088 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5843 u117 117),Z1825,Z1825⟩,⟨Z2680,(R Z6867 u116 116),Z2680,Z2680⟩,Z3760⟩⟩,⟨⟨⟨Z162,Z4324,Z162,Z162⟩,⟨(R u71 Z1174 71),Z5454,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z5571,Z1484,Z1484⟩,⟨Z2322,(R (R Z6554 u28 28) u108 108),Z2322,Z2322⟩,⟨Z3333,(R Z7535 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z644,Z4807,Z644,Z644⟩,⟨Z1726,(R Z5739 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z6769 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R (R Z7838 u108 108) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5111 u84 84) u117 117),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5964,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 Z2777 62),(R Z6891 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5131 u84 84),Z940,Z940⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u62 (R u22 Z2792 22) 62),(R Z6896 u104 104),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨Z182,Z4342,Z182,Z182⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5460 u117 117),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 Z2115 121),(R Z6276 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z7147 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4574 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,Z5579,Z1496,Z1496⟩,⟨Z2332,(R Z6568 u28 28),Z2332,Z2332⟩,⟨Z3352,(R (R Z7562 u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z651,Z4819,Z651,Z651⟩,⟨Z1738,(R Z5748 u117 117),Z1738,Z1738⟩,⟨(R Z2556 u117 117),Z6795,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R Z5152 u84 84),Z983,Z983⟩,⟨(R Z1923 u117 117),Z6036,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2877 u117 117),(R Z6955 u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4396,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5489,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2171,(R Z6394 u116 116),Z2171,Z2171⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z481,Z4654,Z481,Z481⟩,⟨(R u96 Z1582 96),Z5667,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6636 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3430,Z7612,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4854,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨Z2613,Z6820,Z2613,Z2613⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1083 22),(R (R Z5179 u84 84) u117 117),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1975,Z6115,Z1975,Z1975⟩,⟨(R u57 Z2947 57),(R Z6992 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4482,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,Z5526,Z1376,Z1376⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6444 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3206 126),(R Z7353 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4696 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5694 u117 117),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2426 u43 43),(R (R Z6694 u108 108) u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3519,(R (R Z7746 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4888,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1803,Z5827,Z1803,Z1803⟩,⟨(R Z2661 u116 116),(R Z6852 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5429,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6208,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7098,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4528,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨(R Z2267 u43 43),Z6512,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3258 u128 128),Z7501,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4758 u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1695 65),Z5725,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,Z6748,Z2451,Z2451⟩,⟨Z3572,(R (R Z7808 u104 104) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z859,(R Z5096 u84 84),Z859,Z859⟩,⟨Z1830,Z5852,Z1830,Z1830⟩,⟨(R Z2692 u56 56),(R Z6877 u104 104),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z5136 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,Z6000,Z1888,Z1888⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨(R Z191 u84 84),Z4352,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 Z1248 57),Z5467,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6352,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7156 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4586,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5586,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2342,(R Z6584 u104 104),Z2342,Z2342⟩,⟨Z3359,(R Z7576 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4824,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1744,Z5762,Z1744,Z1744⟩,⟨(R Z2582 u58 58),(R Z6804 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1032 22),(R Z5165 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6959,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4408 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,(R Z5495 u117 117),Z1353,Z1353⟩,⟨(R Z2186 u108 108),Z6408,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7308,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4666,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u96 Z1586 96),Z5680,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2377 126),Z6652,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7641 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),Z4862,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5782,Z1763,Z1763⟩,⟨Z2623,(R Z6824 u104 104),Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z5185 u84 84),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u7 Z1984 7),Z6144,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z7005 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4490,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1387,Z5531,Z1387,Z1387⟩,⟨Z2253,Z6460,Z2253,Z2253⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7358 u28 28) u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z546,Z4706,Z546,Z546⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5700,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2430,Z6708,Z2430,Z2430⟩,⟨Z3530,(R (R Z7757 u28 28) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z823 1),Z4893,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5833 u117 117),Z1818,Z1818⟩,⟨Z2665,(R Z6858 u104 104),Z2665,Z2665⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5446,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z6226 u116 116),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7112,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4536,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1470 u30 30),(R Z5562 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2308,(R Z6526 u116 116),Z2308,Z2308⟩,⟨Z3317,(R Z7510 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z596 u108 108),(R Z4763 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),Z5731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6757,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3589,(R Z7814 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u22 Z877 22),(R Z5101 u84 84),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1834,(R Z5858 u117 117),Z1834,Z1834⟩,⟨Z2735,(R Z6881 u116 116),Z2735,Z2735⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z5141 u84 84),Z969,Z969⟩,⟨Z1897,(R Z6012 u104 104),Z1897,Z1897⟩,⟨(R Z2849 u56 56),Z6918,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5472,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,(R Z6364 u28 28),Z2147,Z2147⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7165 u104 104) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,Z5657,Z1566,Z1566⟩,⟨Z2347,(R Z6596 u116 116),Z2347,Z2347⟩,⟨Z3386,(R Z7589 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z705,Z4842,Z705,Z705⟩,⟨Z1751,Z5767,Z1751,Z1751⟩,⟨Z2593,Z6809,Z2593,Z2593⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5170 u84 84),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1948,(R Z6084 u104 104),Z1948,Z1948⟩,⟨(R u57 Z2939 57),Z6973,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4469,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z5502,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2228 107),Z6416,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3182 62),(R Z7322 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z514,Z4674,Z514,Z514⟩,⟨Z1592,Z5685,Z1592,Z1592⟩,⟨(R u126 Z2388 126),(R Z6668 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7661,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),Z4867,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨Z2651,(R Z6841 u28 28),Z2651,Z2651⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4131 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5192 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6172,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7023 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4500 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1391,(R Z5538 u117 117),Z1391,Z1391⟩,⟨Z2257,(R Z6476 u104 104),Z2257,Z2257⟩,⟨Z3230,Z7385,Z3230,Z3230⟩⟩,⟨⟨Z561,(R Z4718 u117 117),Z561,Z561⟩,⟨(R u1 Z1666 1),Z5707,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,Z6724,Z2435,Z2435⟩,⟨Z3547,(R (R Z7766 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z4899 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z5839 u117 117),Z1822,Z1822⟩,⟨Z2674,(R Z6864 u104 104),Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨Z158,(R Z4184 u84 84),Z158,Z158⟩,⟨(R u71 Z1169 71),(R Z5450 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),Z6244,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),(R Z7128 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4552,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1476,Z5567,Z1476,Z1476⟩,⟨Z2318,(R Z6544 u28 28),Z2318,Z2318⟩,⟨Z3326,(R Z7520 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z609 14),Z4799,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1720,Z5736,Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6765,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R (R Z7825 u104 104) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5108 u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1838,(R Z5865 u117 117),Z1838,Z1838⟩,⟨Z2743,Z6888,Z2743,Z2743⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R Z5146 u84 84),Z976,Z976⟩,⟨Z1919,(R Z6024 u116 116),Z1919,Z1919⟩,⟨(R u120 Z2858 120),Z6946,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4384,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1282 u90 90),(R Z5484 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2157 u58 58),(R Z6382 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7178 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),Z4644,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1574 u32 32),Z5662,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2356 62),(R Z6616 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,(R (R Z7593 u28 28) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z4847,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R Z2608 u116 116),(R Z6816 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1077 22),(R (R Z5174 u84 84) u117 117),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1971 u104 104),Z6100,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2943 57),(R Z6980 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4473,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨(R u107 Z2234 107),(R Z6432 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3198 126),Z7334,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4686,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1633 96),(R Z5689 u117 117),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2404,(R (R Z6682 u104 104) u116 116),Z2404,Z2404⟩,⟨Z3501,(R (R Z7695 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4883,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u107 Z1793 107),Z5822,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2657,(R (R Z6846 u28 28) u116 116),Z2657,Z2657⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4144 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5423,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6192,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R Z7058 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4512,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1427 96),Z5544,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2261,(R Z6488 u116 116),Z2261,Z2261⟩,⟨(R Z3234 u64 64),(R Z7491 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z575,(R Z4753 u84 84),Z575,Z575⟩,⟨(R u1 Z1678 1),Z5712,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2440 107),Z6741,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3566,(R Z7799 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R Z5090 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z5845,Z1826,Z1826⟩,⟨Z2681,Z6868,Z2681,Z2681⟩,Z3762⟩⟩,⟨⟨⟨Z163,Z4326,Z163,Z163⟩,⟨(R u71 Z1175 71),Z5456,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),(R (R Z7135 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4566,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1485,(R Z5573 u117 117),Z1485,Z1485⟩,⟨Z2323,(R (R Z6556 u28 28) u108 108),Z2323,Z2323⟩,⟨Z3337,Z7543,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u78 78),Z4811,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5113 u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5968,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u62 Z2780 62),Z6892,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5132 u84 84),Z942,Z942⟩,⟨Z1877,(R Z5990 u28 28),Z1877,Z1877⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6897 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z4344,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1235,Z5462,Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6284,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7148 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4576 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,Z5580,Z1497,Z1497⟩,⟨Z2334,Z6572,Z2334,Z2334⟩,⟨Z3353,(R Z7563 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z657 14),Z4820,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1740,(R Z5749 u117 117),Z1740,Z1740⟩,⟨Z2560,(R Z6796 u28 28),Z2560,Z2560⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R (R Z5153 u84 84) u117 117),Z986,Z986⟩,⟨Z1924,Z6040,Z1924,Z1924⟩,⟨(R u120 Z2908 120),Z6956,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4400,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5490 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,(R Z6396 u116 116),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4655,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1583 96),(R Z5668 u117 117),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2365 62),(R Z6640 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3437,Z7622,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4857,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨Z2618,Z6821,Z2618,Z2618⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1086 22),(R Z5181 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1976 u104 104),Z6116,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6994 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4484,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z5527,Z1378,Z1378⟩,⟨(R (R u107 Z2239 107) u108 108),Z6448,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3207 126),(R Z7355 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4702,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1643 96),Z5696,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2427 u43 43),(R (R Z6695 u108 108) u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3522,(R (R Z7749 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z811,Z4889,Z811,Z811⟩,⟨(R u107 Z1805 107),(R Z5828 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2662 u116 116),Z6855,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5430,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6212,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),(R Z7103 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4530,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,Z5559,Z1461,Z1461⟩,⟨Z2295,(R Z6516 u104 104),Z2295,Z2295⟩,⟨(R Z3259 u128 128),(R Z7502 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4760 u84 84),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u65 Z1698 65),Z5726,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6752,Z2454,Z2454⟩,⟨Z3574,(R (R Z7810 u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z864,(R Z5097 u84 84),Z864,Z864⟩,⟨Z1831,(R Z5853 u117 117),Z1831,Z1831⟩,⟨Z2723,(R Z6878 u108 108),Z2723,Z2723⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R Z5137 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6002,Z1893,Z1893⟩,⟨Z2836,Z6903,Z2836,Z2836⟩⟩,⟨⟨(R Z192 u84 84),(R Z4354 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u57 Z1253 57),Z5468,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6354,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7158 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4588,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨Z2344,(R Z6588 u108 108),Z2344,Z2344⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4825,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1746,Z5763,Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z6806,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z5166 u84 84),Z1049,Z1049⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6961 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z296 u86 86),Z4414,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨Z2187,(R Z6410 u28 28),Z2187,Z2187⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7309,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4668,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1588 96),Z5681,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2380 126),(R Z6656 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,(R Z7646 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),Z4863,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5784 u117 117),Z1764,Z1764⟩,⟨Z2632,Z6826,Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5186 u84 84),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u7 Z1986 7),Z6148,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7012 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4492,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,Z5534,Z1388,Z1388⟩,⟨Z2254,Z6464,Z2254,Z2254⟩,⟨Z3211,(R (R Z7360 u28 28) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z548,Z4707,Z548,Z548⟩,⟨(R (R u96 Z1654 96) u128 128),Z5701,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u107 Z2432 107),Z6713,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R Z4894 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5834 u117 117),Z1819,Z1819⟩,⟨Z2668,(R Z6859 u108 108),Z2668,Z2668⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5447,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,(R Z6228 u116 116),Z2048,Z2048⟩,⟨Z3018,(R Z7114 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4540 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u30 30),Z5564,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,Z6532,Z2310,Z2310⟩,⟨Z3318,(R Z7512 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R Z4764 u84 84) u117 117),Z599,Z599⟩,⟨(R u65 Z1704 65),Z5732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),Z6758,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3591,(R Z7821 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u26 Z879 26),(R Z5103 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1835,(R Z5859 u117 117),Z1835,Z1835⟩,⟨Z2738,Z6884,Z2738,Z2738⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5142 u84 84),Z971,Z971⟩,⟨Z1898,(R Z6016 u108 108),Z1898,Z1898⟩,⟨(R Z2850 u56 56),Z6920,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4374,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5481,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z6368,Z2149,Z2149⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7168 u108 108) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4631,Z436,Z436⟩,⟨Z1568,Z5658,Z1568,Z1568⟩,⟨Z2348,Z6600,Z2348,Z2348⟩,⟨Z3388,(R Z7590 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4843,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨Z2596,Z6811,Z2596,Z2596⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5171 u84 84),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z1949,Z6092,Z1949,Z1949⟩,⟨(R u57 Z2940 57),Z6976,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4470,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R Z5504 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2230 107),Z6420,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3191 62),(R Z7330 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4675,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1597,Z5686,Z1597,Z1597⟩,⟨(R u126 Z2391 126),Z6672,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z7663 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z4877,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R Z1789 u43 43),Z5818,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2652,(R Z6842 u28 28),Z2652,Z2652⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5419,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4506,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,Z5540,Z1392,Z1392⟩,⟨Z2258,(R Z6480 u108 108),Z2258,Z2258⟩,⟨Z3231,(R (R Z7393 u108 108) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4720 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),Z5709,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,Z6725,Z2437,Z2437⟩,⟨Z3550,(R (R Z7768 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R Z4900 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5841,Z1823,Z1823⟩,⟨Z2675,(R Z6865 u108 108),Z2675,Z2675⟩,Z3757⟩⟩,⟨⟨⟨Z160,Z4316,Z160,Z160⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),Z6248,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7129 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4560,Z387,Z387⟩,⟨Z1479,(R Z5568 u117 117),Z1479,Z1479⟩,⟨Z2319,(R Z6548 u28 28),Z2319,Z2319⟩,⟨Z3327,(R (R Z7527 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z625,Z4801,Z625,Z625⟩,⟨Z1723,Z5737,Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6766,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R (R Z7828 u108 108) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5109 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1848,(R Z5871 u117 117),Z1848,Z1848⟩,⟨Z2744,Z6889,Z2744,Z2744⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R Z5147 u84 84),Z977,Z977⟩,⟨(R Z1920 u117 117),Z6030,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2859 120),(R Z6949 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4390,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u26 Z1296 26),Z5486,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2159 u58 58),(R Z6384 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7203,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),Z4646,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1579,Z5664,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6620,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z4848,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨(R Z2610 u116 116),Z6817,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1079 22),(R Z5176 u84 84),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1972 u104 104),Z6104,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2944 57),Z6983,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,Z5522,Z1372,Z1372⟩,⟨(R u107 Z2235 107),(R Z6436 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3199 126),(R Z7339 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z522,Z4688,Z522,Z522⟩,⟨(R u96 Z1634 96),Z5691,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2411,(R (R Z6684 u104 104) u116 116),Z2411,Z2411⟩,⟨Z3503,(R (R Z7737 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z802 80),Z4884,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u107 Z1796 107),Z5823,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,(R Z6847 u28 28),Z2658,Z2658⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4148 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5424,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z6196 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),Z7089,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4516,Z334,Z334⟩,⟨Z1430,Z5545,Z1430,Z1430⟩,⟨Z2262,Z6492,Z2262,Z2262⟩,⟨Z3254,Z7493,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z577 80),(R Z4754 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1689 65),(R Z5713 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z6743 u104 104),Z2441,Z2441⟩,⟨Z3568,(R Z7801 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R Z5091 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5846,Z1827,Z1827⟩,⟨Z2682,(R Z6872 u116 116),Z2682,Z2682⟩,Z3763⟩⟩,⟨⟨⟨Z164,Z4328,Z164,Z164⟩,⟨Z1182,Z5457,Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6264,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7138,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4568,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z5575,Z1487,Z1487⟩,⟨Z2325,(R Z6560 u28 28),Z2325,Z2325⟩,⟨Z3339,(R Z7544 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),Z4814,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1731,Z5742,Z1731,Z1731⟩,⟨(R u121 Z2542 121),(R Z6777 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R (R Z7849 u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z917,(R Z5127 u84 84),Z917,Z917⟩,⟨(R (R Z1868 u108 108) u116 116),Z5976,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6893,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5133 u84 84),Z943,Z943⟩,⟨Z1879,(R Z5992 u28 28),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6898,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z189,Z4346,Z189,Z189⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5465,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2119 121),(R Z6288 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z7150 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,(R Z5582 u117 117),Z1498,Z1498⟩,⟨Z2336,Z6576,Z2336,Z2336⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z661 14),Z4821,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1741,Z5752,Z1741,Z1741⟩,⟨Z2576,Z6797,Z2576,Z2576⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5155 u84 84),Z989,Z989⟩,⟨Z1925,Z6047,Z1925,Z1925⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6957 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z286,Z4403,Z286,Z286⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z6400,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7288 u108 108) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4658 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1584 96),Z5670,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6644,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3443,(R Z7632 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4860,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1761,(R Z5779 u117 117),Z1761,Z1761⟩,⟨Z2619,Z6822,Z2619,Z2619⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1088 22),(R Z5182 u84 84),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R Z5528 u117 117),Z1381,Z1381⟩,⟨(R (R u107 Z2240 107) u108 108),Z6452,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3208 126),(R Z7356 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4703,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5697,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u107 Z2428 107),(R Z6700 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3527,(R (R Z7752 u28 28) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z4890 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),Z5830,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2663 u116 116),Z6856,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4164 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5443,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z6216 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4534,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1464,Z5560,Z1464,Z1464⟩,⟨Z2299,(R Z6520 u108 108),Z2299,Z2299⟩,⟨(R Z3260 u128 128),Z7503,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z586,(R Z4761 u84 84),Z586,Z586⟩,⟨(R u65 Z1700 65),(R Z5728 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6754 u28 28),Z2459,Z2459⟩,⟨Z3575,(R Z7812 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u26 (R u22 Z869 22) 26),(R (R Z5098 u84 84) u117 117),(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨Z2729,(R (R Z6879 u108 108) u116 116),Z2729,Z2729⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z5138 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z6004,Z1894,Z1894⟩,⟨Z2839,Z6905,Z2839,Z2839⟩⟩,⟨⟨Z194,(R Z4356 u117 117),Z194,Z194⟩,⟨(R u57 Z1254 57),(R Z5469 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),(R Z6362 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7160,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4622,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1564,Z5655,Z1564,Z1564⟩,⟨Z2345,Z6592,Z2345,Z2345⟩,⟨Z3384,(R Z7586 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4838,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1749,(R Z5764 u117 117),Z1749,Z1749⟩,⟨(R Z2585 u58 58),Z6807,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,(R Z5167 u84 84),Z1060,Z1060⟩,⟨Z1945,Z6076,Z1945,Z1945⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6969 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4416,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1359,Z5498,Z1359,Z1359⟩,⟨(R Z2188 u108 108),(R Z6411 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4670,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 Z1589 96),Z5682,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2382 126),(R Z6660 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R (R Z7648 u28 28) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),(R Z4864 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5785 u117 117),Z1765,Z1765⟩,⟨Z2634,(R Z6829 u28 28),Z2634,Z2634⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z5188 u84 84) u117 117),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u7 Z1987 7),(R Z6152 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7016,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,Z5535,Z1389,Z1389⟩,⟨Z2255,Z6468,Z2255,Z2255⟩,⟨Z3228,(R Z7366 u108 108),Z3228,Z3228⟩⟩,⟨⟨Z550,Z4708,Z550,Z550⟩,⟨Z1659,(R Z5703 u117 117),Z1659,Z1659⟩,⟨(R u107 Z2433 107),Z6714,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3534,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z830 1),Z4896,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1820,Z5837,Z1820,Z1820⟩,⟨Z2669,(R Z6861 u116 116),Z2669,Z2669⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4174 u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),Z5448,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z6232,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z7115,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4546,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1472 u30 30),Z5565,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,(R Z6536 u28 28),Z2313,Z2313⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z602 14),(R Z4766 u84 84),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6760 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3593,Z7822,Z3593,Z3593⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R Z5104 u84 84),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1836,Z5862,Z1836,Z1836⟩,⟨Z2740,Z6885,Z2740,Z2740⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z5143 u84 84),Z973,Z973⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨(R u120 Z2856 120),Z6921,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4376,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),Z5482,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6376,Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7174,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨Z1569,(R Z5659 u117 117),Z1569,Z1569⟩,⟨(R u62 Z2351 62),Z6604,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4844,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,Z5769,Z1753,Z1753⟩,⟨Z2605,Z6812,Z2605,Z2605⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5172 u84 84),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z1950,(R Z6094 u116 116),Z1950,Z1950⟩,⟨(R u57 Z2941 57),(R Z6978 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4471,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),(R Z5505 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2232 107),Z6424,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7332,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4676,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1598,Z5687,Z1598,Z1598⟩,⟨(R Z2396 u78 78),(R (R Z6676 u104 104) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3498,(R Z7676 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z791 80),Z4881,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1790 u43 43),(R Z5819 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2655,(R (R Z6843 u28 28) u104 104),Z2655,Z2655⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4136 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6184,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4508,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,Z5541,Z1393,Z1393⟩,⟨Z2259,Z6484,Z2259,Z2259⟩,⟨(R Z3232 u64 64),Z7489,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4730,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1674 1),Z5710,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2438 107),Z6734,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3563,(R Z7772 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),Z4903,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,Z5842,Z1824,Z1824⟩,⟨Z2676,Z6866,Z2676,Z2676⟩,Z3759⟩⟩,⟨⟨⟨Z161,Z4322,Z161,Z161⟩,⟨(R u71 Z1172 71),Z5453,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u56 56),Z6252,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3031 57),(R Z7130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4562,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1481,Z5570,Z1481,Z1481⟩,⟨Z2320,(R (R Z6552 u28 28) u104 104),Z2320,Z2320⟩,⟨Z3328,(R (R Z7529 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z641,Z4805,Z641,Z641⟩,⟨Z1724,Z5738,Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6767,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,(R (R Z7833 u104 104) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5110 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5883,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2772,Z6890,Z2772,Z2772⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z5150 u84 84),Z980,Z980⟩,⟨(R Z1921 u117 117),Z6031,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2860 120),Z6950,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5487,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),(R Z6386 u108 108),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7217 u28 28),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4648,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u96 Z1580 96),Z5665,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2360 62),Z6628,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R (R Z7595 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4852,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨Z2611,Z6818,Z2611,Z2611⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3934,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1080 22),(R Z5177 u84 84),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z1973 u104 104),Z6108,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6988 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4475,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,Z5524,Z1373,Z1373⟩,⟨(R (R u107 Z2236 107) u108 108),Z6440,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3204 126),Z7340,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4690,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 Z1637 96),Z5692,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2423 u43 43),(R Z6688 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R (R Z7739 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4885 u117 117),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1797,(R Z5824 u117 117),Z1797,Z1797⟩,⟨Z2659,Z6849,Z2659,Z2659⟩,Z3735⟩⟩,⟨⟨⟨Z87,(R Z4150 u84 84),Z87,Z87⟩,⟨(R u7 Z1143 7),Z5425,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6200,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z7091 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4524,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1439 96),(R Z5547 u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2264 u43 43),Z6500,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3256,(R Z7499 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u80 Z578 80),(R Z4756 u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2444 107),(R Z6744 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3569,(R Z7803 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R Z5092 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5848 u117 117),Z1828,Z1828⟩,⟨Z2686,(R (R Z6874 u104 104) u108 108),Z2686,Z2686⟩,Z3775⟩⟩,⟨⟨⟨Z165,Z4332,Z165,Z165⟩,⟨(R (R Z1207 u32 32) u56 56),Z5458,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2105 u43 43),Z6268,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7141 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4570,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1490,Z5576,Z1490,Z1490⟩,⟨Z2326,(R (R Z6562 u28 28) u116 116),Z2326,Z2326⟩,⟨Z3341,(R Z7558 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z649 u78 78),Z4816,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1734,(R Z5743 u117 117),Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩,⟨⟨Z926,(R Z5128 u84 84),Z926,Z926⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5980,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u62 Z2789 62),Z6894,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37808 ok37808)
