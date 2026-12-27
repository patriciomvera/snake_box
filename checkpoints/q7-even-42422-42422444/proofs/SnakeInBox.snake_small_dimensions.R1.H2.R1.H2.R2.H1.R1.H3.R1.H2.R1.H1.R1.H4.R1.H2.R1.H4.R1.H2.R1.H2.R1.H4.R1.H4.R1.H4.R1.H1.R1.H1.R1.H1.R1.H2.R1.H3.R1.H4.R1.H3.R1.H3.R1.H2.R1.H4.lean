import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s23982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371927886321861476428) (lf 90117) (lf 90117)) (node (lf 8707655931444491223180) (lf 936859785516154954) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12913153249393756454942) (lf 3539301)) (node (node (lf 79791760605869320014209030) (lf 1130514567077117972) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 9076653868811560468630) (lf 15906676941) (lf 112159515033676)) (node (node (lf 1204243) (lf 138001461477438) (lf 1204243) (lf 1204243)) (lf 11953940561512800755716) (lf 2105565) (lf 94565113888808)) (node (node (lf 11208532131) (lf 5682263784414951669772) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 3162411) (lf 8486529189186280128556))) (node (node (node (lf 1597573) (lf 1035947769116541018) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 15504007363) (lf 3408249)) (node (node (lf 81000834017446539126980612) (lf 1130493676758532122) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8523341871) (lf 140203773452495) (lf 139647037456490)) (node (node (lf 84022336846697872777953286) (lf 1130534361642156102) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 15503843527) (lf 9445881521099734106302) (lf 8053653544)) (node (node (lf 125905692565637) (lf 6272586616372495335436) (lf 125905692565637) (lf 125905692565637)) (lf 16040845519) (lf 3473717) (lf 1144014369366540342))) (node (node (node (lf 1409392645) (lf 1130488177992351752) (lf 1409392645) (lf 1409392645)) (lf 11879702701) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 1187979) (lf 1130507971080994852) (lf 1187979) (lf 1187979)) (lf 21475369022) (lf 974931) (lf 105557948629016)) (node (node (lf 981871590588432522) (lf 7231790284410349322248) (lf 981871590588432522) (lf 981871590588432522)) (lf 981897982156300426) (lf 3383707) (lf 1144039658134208552)) (node (node (lf 8486322024707295297670) (lf 7674755343157132083220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1826967) (lf 3547567) (lf 9371981917422762115126))) (node (node (node (lf 7231862348606289805445) (lf 1130493675819008012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 105015777091763) (lf 61030211084363) (lf 9329115176)) (node (node (lf 1140957193) (lf 1130500274902138922) (lf 1140957193) (lf 1140957193)) (lf 4765294659) (lf 17114783927) (lf 125351037239320)) (node (node (lf 10671579287) (lf 7305703361494888349704) (lf 10671579287) (lf 10671579287)) (lf 130305886871749) (lf 3326223) (lf 1144008871808401452)) (node (node (lf 26941055131685) (lf 882806693175001126) (lf 26941055131685) (lf 26941055131685)) (lf 1126021967331803290) (lf 3178833) (lf 1026940568519524424)))) (node (node (node (node (lf 286727) (lf 1026932872340865100) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 7674755369545411149892) (lf 1433647) (lf 1433647)) (lf 140202699612367) (lf 3391851)) (node (node (lf 9664798854) (lf 1130493676490096662) (lf 9664798854) (lf 9664798854)) (lf 1515702) (lf 69826438324327) (lf 1035947770391609434)) (node (node (lf 10134659219) (lf 138003608961118) (lf 10134659219) (lf 10134659219)) (lf 15369609413) (lf 1810621) (lf 918834384642424872)) (node (node (lf 11476983971) (lf 6493920523659648335884) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 3309867) (lf 1035922480349102124))) (node (node (node (lf 1204363) (lf 1144034160576233562) (lf 1204363) (lf 1204363)) (lf 12819226795) (lf 1603340847750594628) (lf 3506553)) (node (node (lf 918813498284261508) (lf 138001058578458) (lf 918813498284261508) (lf 918813498284261508)) (lf 140200686117039) (lf 16040960177) (lf 6442778648)) (node (node (lf 12282159251) (lf 1130525566220091472) (lf 12282159251) (lf 12282159251)) (lf 44535120453641) (lf 2105537) (lf 1026932871938015272)) (node (node (lf 125355399856260) (lf 828759097855049740) (lf 125355399856260) (lf 125355399856260)) (lf 53331750363153) (lf 3522871) (lf 981884780768084022))) (node (node (node (lf 4630683653) (lf 1130500272620437512) (lf 4630683653) (lf 4630683653)) (lf 12953460881) (lf 16577847527) (lf 7113736199)) (node (node (lf 1695889) (lf 1130525563267301412) (lf 1695889) (lf 1695889)) (lf 12953575609) (lf 2023603) (lf 119852807815192)) (node (node (lf 156136825323532) (lf 7231799291609604079624) (lf 156136825323532) (lf 156136825323532)) (lf 44535388921925) (lf 3260681) (lf 7527091331768779194412)) (node (node (lf 26940786647049) (lf 7305793441184017317910) (lf 26940786647049) (lf 26940786647049)) (lf 16577716375) (lf 3162439) (lf 105561169920064))) (node (node (node (lf 581639) (lf 138001058463756) (lf 581639) (lf 581639)) (lf 105015777091735) (lf 13355938164705535475754) (lf 94567329103916)) (node (node (lf 5435957257) (lf 1130512369530224682) (lf 5435957257) (lf 5435957257)) (lf 6644392003) (lf 25233924214) (lf 1144039658134208536)) (node (node (lf 14966579351) (lf 909828288926007304) (lf 14966579351) (lf 14966579351)) (lf 114912724033677) (lf 3277079) (lf 8486421102795223040044)) (node (node (lf 59926403964965) (lf 999900283486847014) (lf 59926403964965) (lf 59926403964965)) (lf 761947) (lf 3359067) (lf 1144034160575987784)))) (node (node (node (node (lf 286739) (lf 1144026463994724428) (lf 286739) (lf 286739)) (lf 7449485359) (lf 193520556818524) (lf 3244399)) (node (node (lf 352267) (lf 138001058545686) (lf 352267) (lf 352267)) (lf 21072691226) (lf 13503516619794991923246) (lf 1144034161180262490)) (node (node (lf 12013723795) (lf 1130514569895690302) (lf 12013723795) (lf 12013723795)) (lf 1026932878448541828) (lf 69826975227967) (lf 100062672109608)) (node (node (lf 15235113123) (lf 7305577262904345001996) (lf 15235113123) (lf 15235113123)) (lf 14027448519) (lf 3522861) (lf 1144008871808794668))) (node (node (node (lf 1597587) (lf 8053932128) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 15369789605) (lf 3375485)) (node (node (lf 139275) (lf 1130514567479771162) (lf 139275) (lf 139275)) (lf 864796144030826654) (lf 16040730801) (lf 8053391384)) (node (node (lf 153933305774088) (lf 6051162634893771505672) (lf 153933305774088) (lf 153933305774088)) (lf 58829979623499) (lf 3227907) (lf 1035947767908483112)) (node (node (lf 88858040197222780681601030) (lf 936849886958714892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027432081) (lf 3522875) (lf 981884782378696758))) (node (node (node (lf 11074084997) (lf 1130512367248523272) (lf 11074084997) (lf 11074084997)) (lf 100067571941522) (lf 16577781927) (lf 94560953106439)) (node (node (lf 1302663) (lf 138001058676774) (lf 1302663) (lf 1302663)) (lf 106115557171377) (lf 137455464104114) (lf 7114129432)) (node (node (lf 6375596059) (lf 6493992579054663139336) (lf 6375596059) (lf 6375596059)) (lf 42336231399437) (lf 3195149) (lf 819749697295401004)) (node (node (lf 7181000739) (lf 7674755344256643710998) (lf 7181000739) (lf 7181000739)) (lf 52232909840411) (lf 3293511) (lf 981890278997311552))) (node (node (node (lf 1630343) (lf 1130517865075179532) (lf 1630343) (lf 1630343)) (lf 105015642841239) (lf 7315742797) (lf 100064887128118)) (node (node (lf 11879456909) (lf 1130534359763107882) (lf 11879456909) (lf 11879456909)) (lf 13624729795) (lf 2089211) (lf 139646433427480)) (node (node (lf 1573022) (lf 7231979435594699227144) (lf 1573022) (lf 1573022)) (lf 8707800064226900869260) (lf 3375389) (lf 981879283209945132)) (node (node (lf 103915728511147) (lf 1071957878195994672) (lf 103915728511147) (lf 103915728511147)) (lf 1810651) (lf 3342687) (lf 1144039658134208584)))) (node (node (node (node (lf 1106053) (lf 1026940568922259546) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 7181492323) (lf 3482023)) (node (node (lf 1400971) (lf 1130514567211335702) (lf 1400971) (lf 1400971)) (lf 4362592311) (lf 16040911055) (lf 125353654681700)) (node (node (lf 204821) (lf 1130534361507938372) (lf 204821) (lf 204821)) (lf 12027736542807803314182) (lf 1720444884026638398) (lf 119852807815208)) (node (node (lf 55528357437477) (lf 8781316788803793485836) (lf 55528357437477) (lf 55528357437477)) (lf 14966972619) (lf 3309873) (lf 981884780365283382))) (node (node (node (lf 872488965) (lf 1144039658134372452) (lf 872488965) (lf 872488965)) (lf 11215841098488869093392) (lf 1892455) (lf 3473789)) (node (node (lf 385055) (lf 1130494776941264932) (lf 385055) (lf 385055)) (lf 9371810785588483047582) (lf 2105521) (lf 94565113888792)) (node (node (lf 6107160603) (lf 7231754255613330292744) (lf 6107160603) (lf 6107160603)) (lf 99740291233317385855918090) (lf 3350935) (lf 125351037239336)) (node (node (lf 819750800901554310) (lf 7305793440084505690132) (lf 819750800901554310) (lf 819750800901554310)) (lf 1613973) (lf 3350935) (lf 1144014369366736950))) (node (node (node (lf 13221601413) (lf 1130534357481406472) (lf 13221601413) (lf 13221601413)) (lf 20669825044) (lf 135805189808295) (lf 100059182333963)) (node (node (lf 1695903) (lf 1130514568285077542) (lf 1695903) (lf 1695903)) (lf 141300197695665) (lf 8523800679) (lf 1026940568519524376)) (node (node (lf 1302683) (lf 828755799051681800) (lf 1302683) (lf 1302683)) (lf 100344827939109294114897932) (lf 3211535) (lf 94564443029548)) (node (node (lf 95669055742090) (lf 828759099465662500) (lf 95669055742090) (lf 95669055742090)) (lf 122610245001371) (lf 3244363) (lf 1144019866924957760))) (node (node (node (lf 40134926082057) (lf 1130494775867523092) (lf 40134926082057) (lf 40134926082057)) (lf 9076653869361651925158) (lf 7315497005) (lf 9329115208)) (node (node (lf 14026940553) (lf 1130514568956166192) (lf 14026940553) (lf 14026940553)) (lf 1613893) (lf 2105595) (lf 981879282806915112)) (node (node (lf 1335331) (lf 7674728314962298044424) (lf 1335331) (lf 1335331)) (lf 1695823) (lf 3227943) (lf 981879284820557868)) (node (node (lf 97318390243469) (lf 891820490707484740) (lf 97318390243469) (lf 97318390243469)) (lf 69825498701915) (lf 3375461) (lf 139646433312840))))) (node (node (node (node (node (lf 155653) (lf 1026932871938179148) (lf 155653) (lf 155653)) (node (lf 8707709976289488486540) (lf 7305793463174249873470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 105785658228184424664121374) (lf 3359079)) (node (node (lf 79174032212100) (lf 1130517865612050452) (lf 79174032212100) (lf 79174032212100)) (lf 12886417590) (lf 15906676909) (lf 112159515148364)) (node (node (lf 1543675923) (lf 138001998348358) (lf 1543675923) (lf 1543675923)) (lf 13758931139) (lf 2105533) (lf 94566053412904)) (node (node (lf 11476967587) (lf 6051198665889813790732) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 3195179) (lf 1026915280154820652))) (node (node (node (lf 1204359) (lf 9371981937213971415130) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 15504007331) (lf 3424633)) (node (node (lf 95117487743109) (lf 1130494776270176282) (lf 95117487743109) (lf 95117487743109)) (lf 8523341855) (lf 140203773452463) (lf 139647305891946)) (node (node (lf 10256524826167014998022) (lf 1130517869235929162) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1035941177349128326) (lf 9445881521099733975230) (lf 139646433034280)) (node (node (lf 94569074278532) (lf 828752500785184780) (lf 94569074278532) (lf 94569074278532)) (lf 8781650092566125297862) (lf 3506485) (lf 8412634131997808754742))) (node (node (node (lf 2483134469) (lf 1130493675550572552) (lf 2483134469) (lf 2483134469)) (lf 12953460911) (lf 16040911075) (lf 3408255)) (node (node (lf 1187975) (lf 1130512369127571492) (lf 1187975) (lf 1187975)) (lf 106115691421873) (lf 203417570787410) (lf 1026926274868150296)) (node (node (lf 1812111373) (lf 7305577260705321746440) (lf 1812111373) (lf 1812111373)) (lf 981896882577490058) (lf 3178761) (lf 126451891093544)) (node (node (lf 26940786663461) (lf 828753600967917590) (lf 26940786663461) (lf 26940786663461)) (lf 2023623) (lf 3178821) (lf 100063612059702))) (node (node (node (lf 73735) (lf 1130494775330652172) (lf 73735) (lf 73735)) (lf 101717107957927) (lf 61030076801099) (lf 918828891312324652)) (node (node (lf 3288473613) (lf 138001058709546) (lf 3288473613) (lf 3288473613)) (lf 5033730115) (lf 2023655) (lf 8053850136)) (node (node (lf 12819095707) (lf 7674638242969750470664) (lf 12819095707) (lf 12819095707)) (lf 112713566560397) (lf 3162391) (lf 8043699245025388494892)) (node (node (lf 26941055131661) (lf 891813892429758502) (lf 26941055131661) (lf 26941055131661)) (lf 1810525) (lf 3211601) (lf 1035947767908483144)))) (node (node (node (node (lf 155659) (lf 1026932873280389196) (lf 155659) (lf 155659)) (lf 3288719403) (lf 17114587343) (lf 3441003)) (node (node (lf 1138699) (lf 1130494776001740822) (lf 1138699) (lf 1138699)) (lf 1573049) (lf 61030076833839) (lf 119856096428122)) (node (node (lf 10403094675) (lf 138004682702958) (lf 10403094675) (lf 10403094675)) (lf 13758931077) (lf 1153058959399813308) (lf 100062001020968)) (node (node (lf 12013854883) (lf 828743704692031500) (lf 12013854883) (lf 12013854883)) (lf 7449731143) (lf 3326251) (lf 9371981911925203976236))) (node (node (node (lf 1335435) (lf 125352379449440) (lf 1335435) (lf 1335435)) (lf 16040452267) (lf 1603340847750594596) (lf 3539321)) (node (node (lf 7527046280383705464964) (lf 1130507970409906202) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 140200686117023) (lf 1958097) (lf 125351036780568)) (node (node (lf 12282224791) (lf 1130534362313244752) (lf 12282224791) (lf 12282224791)) (lf 44535120437257) (lf 3187075) (lf 112157300195368)) (node (node (lf 125355869642884) (lf 882806691430170636) (lf 125355869642884) (lf 125355869642884)) (lf 12396576851988690042896) (lf 3359035) (lf 8412697182392592056374))) (node (node (node (lf 4630814725) (lf 138001058430984) (lf 4630814725) (lf 4630814725)) (lf 864788446912544912) (lf 16040911047) (lf 7113736203)) (node (node (lf 1302667) (lf 1130534359360454692) (lf 1302667) (lf 1302667)) (lf 141300197744825) (lf 2056419) (lf 6443040792)) (node (node (lf 1302559) (lf 7305586267904576503816) (lf 1302559) (lf 1302559)) (lf 51132727140427) (lf 3293449) (lf 8043600165833586163756)) (node (node (lf 1400875) (lf 7453367393773962166294) (lf 1400875) (lf 1400875)) (lf 135254830006422) (lf 3211591) (lf 1144019866924679232))) (node (node (node (lf 1122439) (lf 1130507969470382092) (lf 1122439) (lf 1122439)) (lf 101717107859607) (lf 13355929156955920744490) (lf 1144008872412823596)) (node (node (lf 5436219409) (lf 1130514568553513002) (lf 5436219409) (lf 5436219409)) (lf 13356277955) (lf 25233924214) (lf 126451891093528)) (node (node (lf 14966841503) (lf 936849886690279432) (lf 14966841503) (lf 14966841503)) (lf 121510062301325) (lf 3293463) (lf 918828889097732140)) (node (node (lf 26941055082509) (lf 1071957877524906022) (lf 26941055082509) (lf 26941055082509)) (lf 6510321741) (lf 3244383) (lf 8053850184)))) (node (node (node (node (lf 548883) (lf 1144026463994839116) (lf 548883) (lf 548883)) (lf 3154468903) (lf 193520556802128) (lf 3285391)) (node (node (lf 614411) (lf 1130507970141470742) (lf 614411) (lf 614411)) (lf 21072527386) (lf 13503584176538449985582) (lf 1144034161448697946)) (node (node (lf 12013756563) (lf 1130517868430622782) (lf 12013756563) (lf 12013756563)) (lf 1630279) (lf 69826438225983) (lf 1144014369366392872)) (node (node (lf 1351717) (lf 7453151215494289850380) (lf 1351717) (lf 1351717)) (lf 14966989007) (lf 3178801) (lf 864791188845625398))) (node (node (node (lf 1597603) (lf 139646433427552) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 125909316706469) (lf 3391869)) (node (node (lf 253969) (lf 1130517866014703642) (lf 253969) (lf 253969)) (lf 1144019871287656622) (lf 1941713) (lf 94562832187416)) (node (node (lf 1269787) (lf 6272523563778688778248) (lf 1269787) (lf 1269787)) (lf 58829979639883) (lf 3252619) (lf 119853881704488)) (node (node (lf 88859811084653856798556166) (lf 828753600833699860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912791199888) (lf 3244351) (lf 9371927874227233570870))) (node (node (node (lf 13221568645) (lf 1130514566271811592) (lf 13221568645) (lf 13221568645)) (lf 2523172) (lf 15503777959) (lf 94567060045864)) (node (node (lf 1433735) (lf 1130507971215212582) (lf 1433735) (lf 1433735)) (lf 12953559225) (lf 8523817079) (lf 8053653528)) (node (node (lf 4228112407) (lf 828752500516749320) (lf 4228112407) (lf 4228112407)) (lf 51132727140421) (lf 3244301) (lf 819749698234925100)) (node (node (lf 90068884478223274941366282) (lf 828753601236353050) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 50033349713947) (lf 3342663) (lf 9371927879724791709760))) (node (node (node (lf 1122313) (lf 1130525561656688652) (lf 1122313) (lf 1122313)) (lf 105015642742935) (lf 7315742765) (lf 1144014369366392843)) (node (node (lf 14026940557) (lf 138001058758704) (lf 14026940557) (lf 14026940557)) (lf 15235342531) (lf 2056411) (lf 819749693805658152)) (node (node (lf 12886196368) (lf 7305766411889671651336) (lf 12886196368) (lf 12886196368)) (lf 8707854109071898132620) (lf 3440925) (lf 8412697176895033917484)) (node (node (lf 97318390292621) (lf 7305793455477668479024) (lf 97318390292621) (lf 97318390292621)) (lf 14832853197) (lf 3440993) (lf 126451891093576)))) (node (node (node (node (lf 1138821) (lf 1026940569861783642) (lf 1138821) (lf 1138821)) (lf 7449468967) (lf 15504023779) (lf 3359091)) (node (node (lf 1663115) (lf 1130517865746268182) (lf 1663115) (lf 1663115)) (lf 8523358271) (lf 16040911023) (lf 1144040757645852683)) (node (node (lf 10000416900) (lf 1130514570432561222) (lf 10000416900) (lf 10000416900)) (lf 12027736546106405347334) (lf 140204310257855) (lf 6443040808)) (node (node (lf 6778331173) (lf 7231799293808627335180) (lf 6778331173) (lf 6778331173)) (lf 16040714443) (lf 3375413) (lf 100062001168438))) (node (node (node (lf 1409359877) (lf 139646433427562) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681342992) (lf 65428391780423) (lf 3506557)) (node (node (lf 647199) (lf 1130496975964553252) (lf 647199) (lf 647199)) (lf 1144019320927797406) (lf 1712305) (lf 94566053412888)) (node (node (lf 86871821664394) (lf 7453115184498247565320) (lf 86871821664394) (lf 86871821664394)) (lf 99740291233317385788735498) (lf 3449251) (lf 7114326056)) (node (node (lf 1035923583015338118) (lf 7453367392674450538516) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14765555860) (lf 3408193) (lf 1026920777712959542))) (node (node (node (lf 11074183301) (lf 1130484879725854732) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 9076870067985174806694) (lf 126450682626059)) (node (node (lf 1695919) (lf 1130517866820010022) (lf 1695919) (lf 1695919)) (lf 17248559281) (lf 8523800631) (lf 119853881704472)) (node (node (lf 1302679) (lf 7674611221371986198536) (lf 1302679) (lf 1302679)) (lf 114912724082885) (lf 3244303) (lf 1026915279751938092)) (node (node (lf 94569476931722) (lf 828755801064947750) (lf 94569476931722) (lf 94569476931722)) (lf 1126021967399051466) (lf 3293515) (lf 112156629106760))) (node (node (node (lf 79790579942186610048679940) (lf 1130496974890811412) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 9076653869361651925142) (lf 1941733) (lf 981896878281670732)) (node (node (lf 1450129) (lf 1130517867491098672) (lf 1450129) (lf 1450129)) (lf 55530505183301) (lf 2056429) (lf 94564442800168)) (node (node (lf 2617548835) (lf 7674755336560062316552) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3260711) (lf 1026915279752134700)) (node (node (lf 130304007577741) (lf 909834889216999492) (lf 130304007577741) (lf 130304007577741)) (lf 69825498701855) (lf 3391845) (lf 139646433427528))))) (node (node (node (node (node (lf 286725) (lf 112158239883340) (lf 286725) (lf 286725)) (node (lf 8707709974640019669132) (lf 7674728344649111994430) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12913288357382577569822) (lf 3424615)) (node (node (lf 79174032212100) (lf 1130534358286712852) (lf 79174032212100) (lf 79174032212100)) (lf 12886417590) (lf 15906480301) (lf 119856096346202)) (node (node (lf 1812111379) (lf 138002266783818) (lf 1812111379) (lf 1812111379)) (lf 125907840311491) (lf 1941725) (lf 1144008871808172072)) (node (node (lf 12013838499) (lf 6124985642184786214924) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 3244331) (lf 1026915281094344748))) (node (node (node (lf 1335431) (lf 119854821359706) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 1035953273856082082) (lf 3449251)) (node (node (lf 112711552868493) (lf 1130496975293464602) (lf 112711552868493) (lf 112711552868493)) (lf 96114251527134608588390430) (lf 1144045712428351662) (lf 4832165912)) (node (node (lf 10256632912558071889926) (lf 1130525565817438282) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 44535120453701) (lf 2105599) (lf 981896874993221672)) (node (node (lf 125355869642914) (lf 828753600296828940) (lf 125355869642914) (lf 125355869642914)) (lf 1712209) (lf 3522869) (lf 918834386655871030))) (node (node (node (lf 4630618117) (lf 1130494775062216712) (lf 4630618117) (lf 4630618117)) (lf 12953460909) (lf 15504007367) (lf 3441023)) (node (node (lf 1302673) (lf 1130514568150859812) (lf 1302673) (lf 1302673)) (lf 12953575613) (lf 2056439) (lf 105561169854488)) (node (node (lf 156136825372692) (lf 7453151213295266594824) (lf 156136825372692) (lf 156136825372692)) (lf 981897982089117834) (lf 3211529) (lf 8053932072)) (node (node (lf 22542605918217) (lf 936849887629803542) (lf 22542605918217) (lf 22542605918217)) (lf 1630359) (lf 3195205) (lf 1144014369366818870))) (node (node (node (lf 188423) (lf 1130496974353940492) (lf 188423) (lf 188423)) (lf 101717107957911) (lf 61030076604459) (lf 94567328989228)) (node (node (lf 5435957261) (lf 1130507971483648042) (lf 5435957261) (lf 5435957261)) (lf 5033746499) (lf 16577781943) (lf 125351439925272)) (node (node (lf 14966579355) (lf 882806691161735176) (lf 14966579355) (lf 14966579355)) (lf 121510062301381) (lf 3211543) (lf 918828888426643500)) (node (node (lf 59926672416811) (lf 909828290939273254) (lf 59926672416811) (lf 59926672416811)) (lf 6510321755) (lf 3244369) (lf 119853881704520)))) (node (node (node (node (lf 286731) (lf 9371972922318135263308) (lf 286731) (lf 286731)) (lf 3288719399) (lf 17114587295) (lf 3457387)) (node (node (lf 106507) (lf 1130496975025029142) (lf 106507) (lf 106507)) (lf 4228210715) (lf 69826438324303) (lf 119856096542810)) (node (node (lf 12013707411) (lf 1130511271360757822) (lf 12013707411) (lf 12013707411)) (lf 125907840311429) (lf 2089087) (lf 1026920777309929512)) (node (node (lf 15235080355) (lf 7010429357724455305228) (lf 15235080355) (lf 15235080355)) (lf 7449862223) (lf 3375405) (lf 94566053920812))) (node (node (node (lf 1597579) (lf 1144039658134208608) (lf 1597579) (lf 1597579)) (lf 12819226791) (lf 1603340847750348836) (lf 3187075)) (node (node (lf 918828891648401546) (lf 1130511268944838682) (lf 918828891648401546) (lf 918828891648401546)) (lf 140200551833775) (lf 1958065) (lf 126450682626072)) (node (node (lf 819742003734659206) (lf 1130534363252768862) (lf 819742003734659206) (lf 819742003734659206)) (lf 1477224663142137864) (lf 3195139) (lf 112158239719464)) (node (node (lf 56628540153895) (lf 891813890684928012) (lf 56628540153895) (lf 56628540153895)) (lf 12396644407632502259728) (lf 3391803) (lf 8486484158687564480566))) (node (node (node (lf 9463472261) (lf 1130507969201946632) (lf 9463472261) (lf 9463472261)) (lf 12282388643) (lf 16040911015) (lf 9329000472)) (node (node (lf 1433739) (lf 1130496976098770982) (lf 1433739) (lf 1433739)) (lf 12953575601) (lf 2056371) (lf 125351037042712)) (node (node (lf 2080595991) (lf 7674521149379438624776) (lf 2080595991) (lf 2080595991)) (lf 59928820162635) (lf 3326217) (lf 819749696624312364)) (node (node (lf 7181017131) (lf 7674728322658879438870) (lf 7181017131) (lf 7181017131)) (lf 1794139) (lf 3227975) (lf 918839885153534016))) (node (node (node (lf 1237127) (lf 1130512367516958732) (lf 1237127) (lf 1237127)) (lf 135802102669479) (lf 1941613) (lf 864791188308672523)) (node (node (lf 9731940489) (lf 1130517867088445482) (lf 9731940489) (lf 9731940489)) (lf 13624713411) (lf 25233924214) (lf 8053932056)) (node (node (lf 12886196368) (lf 999900281473581064) (lf 12886196368) (lf 12886196368)) (lf 8707854109071898132676) (lf 3326231) (lf 918828890037256236)) (node (node (lf 11068532857727317475340) (lf 828759099868315690) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 794717) (lf 3277151) (lf 139646433230920)))) (node (node (node (node (lf 548899) (lf 1026940568519573594) (lf 548899) (lf 548899)) (lf 4228243499) (lf 6913040483) (lf 3309935)) (node (node (lf 1155211) (lf 1130511268676403222) (lf 1155211) (lf 1155211)) (lf 12953559213) (lf 13503584176538181550126) (lf 126450683084811)) (node (node (lf 801725406134829203) (lf 1130525565012131902) (lf 801725406134829203) (lf 801725406134829203)) (lf 12027628456416746422278) (lf 1720444884563640382) (lf 981890277923356712)) (node (node (lf 2751766563) (lf 7674512144379207122956) (lf 2751766563) (lf 2751766563)) (lf 16040730831) (lf 3211569) (lf 8043645207327418089526))) (node (node (node (lf 7158066364012550996100) (lf 125352379498596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1450033) (lf 15369543845) (lf 3416479)) (node (node (lf 647185) (lf 1130525562596212762) (lf 647185) (lf 647185)) (lf 1144019871287656606) (lf 1941681) (lf 918828887084204056)) (node (node (lf 253979) (lf 6493884492663606050824) (lf 253979) (lf 253979)) (lf 99739700883462732043010058) (lf 3260675) (lf 119854821228584)) (node (node (lf 88859811120685952419553286) (lf 936849887495585812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1810629) (lf 3277119) (lf 1035927976699232310))) (node (node (node (lf 10000375941) (lf 1130517864806744072) (lf 10000375941) (lf 10000375941)) (lf 2523156) (lf 127008828350631) (lf 94560953106443)) (node (node (lf 1695879) (lf 1130511269750145062) (lf 1695879) (lf 1695879)) (lf 12953559217) (lf 8121147495) (lf 139646433034264)) (node (node (lf 6375596055) (lf 828753600028393480) (lf 6375596055) (lf 6375596055)) (lf 59928820162629) (lf 3326221) (lf 918828887084433452)) (node (node (lf 783720904639398026) (lf 828753601907441700) (lf 783720904639398026) (lf 783720904639398026)) (lf 12765570287955625001034) (lf 3457353) (lf 105561170116672))) (node (node (node (lf 40133852274697) (lf 1130534357749841932) (lf 40133852274697) (lf 40133852274697)) (lf 135802505322647) (lf 7315693645) (lf 112159514787912)) (node (node (lf 1187977) (lf 1130507971886301232) (lf 1187977) (lf 1187977)) (lf 15235375299) (lf 893021) (lf 864785690750451752)) (node (node (lf 12886196368) (lf 7674701293364533772296) (lf 12886196368) (lf 12886196368)) (lf 8707854107422429315212) (lf 3490077) (lf 8486484153190006341676)) (node (node (lf 95119232770189) (lf 7674728336952530599984) (lf 95119232770189) (lf 95119232770189)) (lf 1810637) (lf 3490145) (lf 1144040757645852744)))) (node (node (node (node (lf 1204357) (lf 9371972930014716657754) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 15369789635) (lf 3252619)) (node (node (lf 1155085) (lf 1130525562327777302) (lf 1155085) (lf 1155085)) (lf 69823350956063) (lf 17114718415) (lf 9060679786)) (node (node (lf 1237015) (lf 1130517868967493702) (lf 1237015) (lf 1237015)) (lf 12027736546106338197510) (lf 140203773386943) (lf 126450682888232)) (node (node (lf 6778363941) (lf 7453160222693544607756) (lf 6778363941) (lf 6778363941)) (lf 14966972615) (lf 3391797) (lf 1026920777310076982))) (node (node (node (lf 2483101701) (lf 1130480481410842632) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681310224) (lf 61029808136231) (lf 3539325)) (node (node (lf 647215) (lf 1130500274499485732) (lf 647215) (lf 647215)) (lf 1581121) (lf 1153052362329948336) (lf 1026920777309929496)) (node (node (lf 119857371897994) (lf 7674476113383164837896) (lf 119857371897994) (lf 119857371897994)) (lf 8043708269824413548682) (lf 3482023) (lf 8053850152)) (node (node (lf 1035927981061849222) (lf 7674728321559367811092) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1827015) (lf 3440961) (lf 9371972910223507357750))) (node (node (node (lf 13221666949) (lf 1130485979237498892) (lf 13221666949) (lf 13221666949)) (lf 34638307581975) (lf 1892581) (lf 126453166161960)) (node (node (lf 7600842271574581133446) (lf 1130525563401519142) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 9445602264933595545776) (lf 17114783975) (lf 119854821228568)) (node (node (lf 1564831) (lf 828759097586614280) (lf 1564831) (lf 1564831)) (lf 114912724082829) (lf 3260687) (lf 94565114118188)) (node (node (lf 95668988559498) (lf 828759099599880230) (lf 95668988559498) (lf 95668988559498)) (lf 1126021967399051418) (lf 3342667) (lf 112157300195400))) (node (node (node (lf 79791760533807327459983364) (lf 1130507970007253012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9076626847213796245654) (lf 1941709) (lf 112159514951756)) (node (node (lf 1712273) (lf 1130525564072607792) (lf 1712273) (lf 1712273)) (lf 11953832472922519257092) (lf 2056413) (lf 1026915279751708712)) (node (node (lf 2885984291) (lf 8781587002582412951560) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 3309863) (lf 94565114314796)) (node (node (lf 6936768500368374268044) (lf 936856486981271620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 69825364451407) (lf 3424613) (lf 981896875395989580))))) (node (node (node (node (node (lf 548869) (lf 1144026463994642508) (lf 548869) (lf 548869)) (node (lf 8707709976289488437388) (lf 7674737351848366751806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17114587355) (lf 3359083)) (node (node (lf 9195012228) (lf 1130488178931875862) (lf 9195012228) (lf 9195012228)) (lf 12886417590) (lf 1957999) (lf 1035947770123173978)) (node (node (lf 1812127763) (lf 138002669437008) (lf 1812127763) (lf 1812127763)) (lf 15369543875) (lf 1941693) (lf 100060390408232)) (node (node (lf 15235063971) (lf 6272559594774731063308) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 3260715) (lf 9371972904725949218860))) (node (node (node (lf 1597575) (lf 1144034160576118874) (lf 1597575) (lf 1597575)) (lf 11745452199) (lf 1876069) (lf 3473785)) (node (node (lf 774698310208405636) (lf 1130500273828397082) (lf 774698310208405636) (lf 774698310208405636)) (lf 140200686117047) (lf 1958125) (lf 112155286634520)) (node (node (lf 10256632915856606773254) (lf 1130534361910591562) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 40136939708425) (lf 17249067201) (lf 112156629106728)) (node (node (lf 1026915284114751620) (lf 828755799320117260) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53331750395977) (lf 3424567) (lf 9371864823832450269238))) (node (node (node (lf 2483200005) (lf 1130496974085505032) (lf 2483200005) (lf 2483200005)) (lf 11879686289) (lf 15504007335) (lf 9060024331)) (node (node (lf 1433745) (lf 1130517866685792292) (lf 1433745) (lf 1433745)) (lf 106115691389105) (lf 2023651) (lf 112155286896664)) (node (node (lf 156136825372684) (lf 7674512142180183867400) (lf 156136825372684) (lf 156136825372684)) (lf 1679437) (lf 3227913) (lf 139646433312808)) (node (node (lf 26940786663433) (lf 999900282413105174) (lf 26940786663433) (lf 26940786663433)) (lf 14966907031) (lf 3342661) (lf 981890277923422272))) (node (node (node (lf 319495) (lf 1130500272888872972) (lf 319495) (lf 319495)) (lf 105015777091751) (lf 13355938164705535475786) (lf 94567060668460)) (node (node (lf 3288473609) (lf 1130511270018580522) (lf 3288473609) (lf 3288473609)) (lf 5570650179) (lf 2023607) (lf 125352379449368)) (node (node (lf 12819095703) (lf 891813890416492552) (lf 12819095703) (lf 12819095703)) (lf 130306155323589) (lf 3227927) (lf 8412634126500250615852)) (node (node (lf 24741897609229) (lf 936849888703545382) (lf 24741897609229) (lf 24741897609229)) (lf 6241869901) (lf 3342673) (lf 119854821228616)))) (node (node (node (node (lf 548875) (lf 112158239965260) (lf 548875) (lf 548875)) (lf 4228259887) (lf 1144036915530023070) (lf 3162479)) (node (node (lf 221195) (lf 1130500273559961622) (lf 221195) (lf 221195)) (lf 21072691242) (lf 69826438291535) (lf 1144034160575987719)) (node (node (lf 10403111059) (lf 1130512370872401982) (lf 10403111059) (lf 10403111059)) (lf 15369543813) (lf 69826975227999) (lf 1035927976698888232)) (node (node (lf 12013887651) (lf 7231790286609372577804) (lf 12013887651) (lf 12013887651)) (lf 14027448523) (lf 3457325) (lf 1144008871808679980))) (node (node (node (lf 1335443) (lf 126451891093600) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 15369789637) (lf 3219847)) (node (node (lf 918828891447050372) (lf 1130512368456482842) (lf 918828891447050372) (lf 918828891447050372)) (lf 140200551833759) (lf 17248936113) (lf 7113867288)) (node (node (lf 13745439023113) (lf 5460866824533992112136) (lf 13745439023113) (lf 13745439023113)) (lf 1663051) (lf 3219847) (lf 1144026463994478632)) (node (node (lf 56628540203047) (lf 909828289194442764) (lf 56628540203047) (lf 56628540203047)) (lf 14027448525) (lf 3440955) (lf 981884781439172662))) (node (node (node (lf 10000343173) (lf 1130511267736879112) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 16577781959) (lf 9329115160)) (node (node (lf 1695883) (lf 1130500274633703462) (lf 1695883) (lf 1695883)) (lf 17248559295) (lf 1859763) (lf 126450682888216)) (node (node (lf 4228112411) (lf 6272631650169745866760) (lf 4228112411) (lf 4228112411)) (lf 44535388921869) (lf 3178765) (lf 8412535047308448284716)) (node (node (lf 7181033515) (lf 7674737329858134196246) (lf 7181033515) (lf 7181033515)) (lf 51133398212635) (lf 3260743) (lf 8486484164185122619456))) (node (node (node (lf 1368199) (lf 1130514566540247052) (lf 1368199) (lf 1368199)) (lf 105015642841255) (lf 7315742821) (lf 100064618692662)) (node (node (lf 1187981) (lf 1130525563669954602) (lf 1187981) (lf 1187981)) (lf 15235326147) (lf 3080313) (lf 139646433312792)) (node (node (lf 1294480) (lf 1071957875511640072) (lf 1294480) (lf 1294480)) (lf 8117504253868195217548) (lf 3408153) (lf 9371864818334892130348)) (node (node (lf 97318390292645) (lf 909828291610361904) (lf 97318390292645) (lf 97318390292645)) (lf 761933) (lf 3318163) (lf 125352379449416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854821277786) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449468971) (lf 7181475939) (lf 3342703)) (node (node (lf 1269899) (lf 1130512368188047382) (lf 1269899) (lf 1269899)) (lf 1564735) (lf 17114718439) (lf 9329115232)) (node (node (lf 1220629) (lf 1130534361105285182) (lf 1220629) (lf 1220629)) (lf 98531217785703672605851654) (lf 1720444884563509310) (lf 112155286896680)) (node (node (lf 3020234789) (lf 8191020978444014092300) (lf 3020234789) (lf 3020234789)) (lf 13893198023) (lf 3244337) (lf 864791191127326774))) (node (node (node (lf 1089541) (lf 1144039658134257764) (lf 1089541) (lf 1089541)) (lf 91880723694654925561987088) (lf 1062975421309026468) (lf 3441021)) (node (node (lf 253963) (lf 1130534358689366042) (lf 253963) (lf 253963)) (lf 1144019871287591070) (lf 2105553) (lf 1026915279751708696)) (node (node (lf 745499) (lf 828739306377019400) (lf 745499) (lf 745499)) (lf 99740291179273090748661770) (lf 3318163) (lf 1144034160575987752)) (node (node (lf 88859811120685952352403462) (lf 999900282278887444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1810581) (lf 3309887) (lf 100063611977782))) (node (node (node (lf 11074117765) (lf 1130525561388253192) (lf 11074117765) (lf 11074117765)) (lf 20669825044) (lf 131407143297191) (lf 94567328481320)) (node (node (lf 1433759) (lf 1130512369261789222) (lf 1433759) (lf 1433759)) (lf 12953526449) (lf 8121147447) (lf 112158239719448)) (node (node (lf 6375858207) (lf 6494019600652427411464) (lf 6375858207) (lf 6375858207)) (lf 44535388872717) (lf 3162383) (lf 981879282807144492)) (node (node (lf 783720904639398026) (lf 828755800930730020) (lf 783720904639398026) (lf 783720904639398026)) (lf 12765570287955624935450) (lf 3195211) (lf 1026926276210622528))) (node (node (node (lf 40134926016521) (lf 1130488178797658132) (lf 40134926016521) (lf 40134926016521)) (lf 7010591510958326464662) (lf 7315693613) (lf 9329000520)) (node (node (lf 11879456905) (lf 1130512369932877872) (lf 11879456905) (lf 11879456905)) (lf 1017924579749298371) (lf 25502253148) (lf 918828887084204072)) (node (node (lf 1573008) (lf 7453367386077380771848) (lf 1573008) (lf 1573008)) (lf 8707854109071898083468) (lf 3162407) (lf 981879283881033772)) (node (node (lf 103915728511141) (lf 7674737344151785357360) (lf 103915728511141) (lf 103915728511141)) (lf 1826911) (lf 3514795) (lf 8053932104)))) (node (node (node (node (lf 1335429) (lf 1035947768177016922) (lf 1335429) (lf 1335429)) (lf 11879702699) (lf 15369789603) (lf 3375481)) (node (node (lf 5167751181) (lf 1130534358420930582) (lf 5167751181) (lf 5167751181)) (lf 8523341879) (lf 17114718383) (lf 9329115242)) (node (node (lf 30238650343447) (lf 1130525565549002822) (lf 30238650343447) (lf 30238650343447)) (lf 15503777987) (lf 9445881521099734106334) (lf 7114129448)) (node (node (lf 125905692565667) (lf 7674521151578461880332) (lf 125905692565667) (lf 125905692565667)) (lf 16040714439) (lf 3424565) (lf 100063611781174))) (node (node (node (lf 4630585349) (lf 1130485978969063432) (lf 4630585349) (lf 4630585349)) (lf 11215908654132547092496) (lf 13208400242012121219142) (lf 3359103)) (node (node (lf 81605370723245044590002182) (lf 138001058660388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 175926223028272) (lf 974947) (lf 100062672109592)) (node (node (lf 119857170497674) (lf 6272559592575707807752) (lf 119857170497674) (lf 119857170497674)) (lf 927853687049044106) (lf 3547567) (lf 125352379449384)) (node (node (lf 1035927981531652230) (lf 7674737328758622568468) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 2023647) (lf 3522881) (lf 1035927976967716918))) (node (node (node (lf 13221798021) (lf 1130488178260787212) (lf 13221798021) (lf 13221798021)) (lf 1396180759832092710) (lf 1884388) (lf 9329000488)) (node (node (lf 1187857) (lf 1130534359494672422) (lf 1187857) (lf 1187857)) (lf 1597507) (lf 2089207) (lf 1144034160575987736)) (node (node (lf 1826975) (lf 7231916385199915925512) (lf 1826975) (lf 1826975)) (lf 121509793849541) (lf 3293455) (lf 94566053642284)) (node (node (lf 1417261) (lf 855785095410728998) (lf 1417261) (lf 1417261)) (lf 1126020867820175514) (lf 3457357) (lf 112158239719496))) (node (node (node (lf 79791760605864921497911300) (lf 1130512368053829652) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 9076653869361651826838) (lf 1941677) (lf 1035940073810214988)) (node (node (lf 14027202705) (lf 1130534360165761072) (lf 14027202705) (lf 14027202705)) (lf 97926681079912863791333380) (lf 2056381) (lf 1035922479140667432)) (node (node (lf 2886000675) (lf 5534689831825006821388) (lf 2886000675) (lf 2886000675)) (lf 6376005711) (lf 3326247) (lf 94566053838892)) (node (node (lf 8707709976289488486564) (lf 936857586492899398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 69825364451359) (lf 3457381) (lf 981896877006602316))))))
set_option maxRecDepth 524288 in
private def p23982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x254557806f035613c415b82bb01ba0af4139878b156a077c56181bb159623cc0378453010a2b3c4484ad1817e156c2998567024d2b3e0328379098a2b3c1c983ca959f084455b8acd817e157c11d85998a6e1662565c891029a22a2564ca1709792b1e56288b502aa221a562c14d02a222722c0c007062d002610884f3046e19142c9800900ca01a4295888d112e160452881d308ca2262561c08f0122229255bc0eb01ce215255ac18100ae068a559c22d012a2abc03781ab09fe13ec27884cd03fe2adc0ae82b705760af4133827301de03743c58ab30a82045455a88e3112223cc4548217029a023c1bc80950996019432280eb01ce241c425804d071e0e440558a3d06d20bda560c8a5029a223255ac8f3156a22fa2a0c0950a812ad60f088e28ac718b42b14ab389e208b415d8267156a01345594abf809a029a55ec46507a21cca549c0651525180e3018542957708b40378ab984ce06e255bc01f156b13fc27d822d012a2abc0ff80ef014d2ace45f88f30392212a558c4f10e021c1424486fe955f06240ee4aa788720c72485c4f1058e099c15942b584b60af455541ab83562a5c47f41ab856a06ac27f84fb046a07fc1148a95121529d6106806709e202fc322855b057a14cc159857904b606c215ac15d14ea1e2c45b8aa7035607d4478890b05922a1c44f814d05690cb619685768bab13cc27885d50c8a24ac29e891894eb2a9c0d581f911fe015c53a88df038e28b442c4a7580de08b40c08a7503712ab6116827c955708dc52581b0955318b42bb4aa783562a5c552c4ff09f62a8e1018207013208a454f4aa1840e2a7e0c181dc953b18b42e44a9b817e156c29985cd06292a663178558952f05742788223059a0ada0d5c1ab1215145626684c500da01bc13e8514835706ac54ac4f102ba0b2415b4a93820e2a4605f855b0a662a3e2b38122951b058c53f41ab835628d447880c7019a088c47f81e103c6232c43a8a8980ae029a540c5690c2615ea53dc12100f6158c196c62d0a8506ae540890b058e23fc0ae81ab065a13c40d288cb0386237c53d826705752a060ae84f1056e29ee0d5832d045a088c46f88ff038606944654a3581322a22329c35d06810ad615a8101020e2a02199c09b14690ad603284f105660adc12d8209045a049c46f856b02fe06c40e8c5370af906ae27984c50df229ec0d5816b02c624b445b83d1124e073e52883ca83571c0432b8a8911e2073c0e8832d056a11bc20b86510ca6195427986f909e21c140d58297151a0acc15b825b018e08b411188df11fe06c42bc85330ab60ccc05f80e301ce21d442c8519809a020a199c53d0666146423386430c1318d43044a8d8592242a53dc65709e61be40b3866714f52a2e2be80bf0a6e157a333c4f30ccd2a2611481d89233285c49641ab923222dc0a6889f150e242a0d2c1a5003e06aa543c4f104d20b24159491982961e2e2798789812e04f23b0c0970ccd19ae0bf81b08ccf043c0a04645846e181605f85930c0718b42ab45d589e603ac11b85930a56155c05f837b06fa14ea2a0c055014d14f62798389070a14ee4908a51124d145627880d101a60aea26cc4f10883031406382ba887f06040dc432d865a13c43c8878d052e1d7c29e88590e0611743c4841909b210fc302853b0c8a145221fc43f150e110229ec66709d2021a196c4f1052e283c19684d508ba1e2a274c4fb099601440298436865b0a5c50784f10ec21e3c33584fb09f213a430f86270a8214f430185d508ba1c143c58419087e11045438859065a0e9419284bd123203dc0298084865b216427d84cb12560cb407c82f9010a014421b4a878652071c49584bb11fd2a16010803303452a0e0298a18950329fc45b463f8c7e1504318c63109ed29fe2798a7d812e050253dc137116d283e2698a0e856b13c414b87870f0a134c28a863f0a82187c15a4a7584ce242a15ac4f114e90ace15a80d7056516a629284970a4114fe29f85a889db0a4427685aa94c329842d54a79831606342684a7189a629c4276863e94ef0fb42084a7594ce1e1a539c137028929c6269851694df1884536c6350b3913b62a0861f09d929ae07e817294d3045c12a4a6789a613b2532c1870069298e26d85168b3f167c160853b0b792986320859a94bf095451cc4f71472167a52ec1ad04bd296e1d884bc8bd319042f44a5594aa13422b9c57314b318942cf4a578492090c06e4a55805e00c421241d584520752529c3f509020c241b64a2385e2288a528c09b072e0bc41a24a4f8212046a526c239149715dc3168592949313c429382950a15291e06480d902dd29162e78a438c2615a2520c323147f111422784d0947b033c06a8034947710b42fec4f70bfa28e63128636830f06140c384d0946f026c42b8a3587320d12519c0f502b605b2518c3a101b928be0ad816e945b03d45134177879a13c450b8a2082e305dc0628170945701ac514c0f70109289e0358084944b172431685e09447026c1cb833c9443214c1e88856943f057c0b745bb81360bb42dd4a1d8722286e03882eb0645286603580f90109285e0af8393081d16ee1ad838f06790afe27b82bf0c6618d42dd43d587ce0cc423883d509ee17a450ac6410c61284e31085fb8c6a17ea508c4f70b1e186431c4a0f89d6145430f8a0d8c8218fa505c4d709d9) (q (ReplayFast.packedGroup 6 0x21da26dc25f0b4e1a8427887c50cde1e5c3a2812f11220b5c26d8887114e056c0e3812d114600bc1e081bd089a2d6226dc67109b51a86350867109e604f442046a18d3a097c07a866f09fa2bc4041469d89e616ac328c0970ca119be27886a1053e19ba312c59b04a916ae14488a88b4f13c435f829f0ddd166e2d285c10c56299a2a0c221087d13b60e488a089b713cc09e425f84be13c43e282910b56190430f8a670f85022e04588ce84bf13b426d87450a820a442d585af0c8218942cd85a704a6097c0cd81c50d3a20d414489011096136427480828a83136c27586210c6a16b42a044ed89e220ec26b84ec8c4718943114b638abe02fa3a3c8ab0cce224a3a2c74516c6095209ec15902791d1627887470b4a17043158744961f2c3c12a4b6382321aba448c89116c3199c4544b5f8c6a16b4148474594ce1d125aec1dd11c92d6e15e879696b322dc28988b496af019c33581b115de22923ecc2c711511e5e278879705320a7c3ec479789e21f1414d879696ab24441c38916966f025c59b4b5182c60aea59bc1db03b200bc06b8a7e956305643c5466782c2199a510c09709e6194232ac09709e600ec43e8651821604fa2a0c29f05210ff6077854082ef08d414b84f30996131427884f909f62cdc1fe81ab10d2084451087050df21c0432a86511562123422d870314a2134c25e8b5109da04e450a80e702ed2d4e452846511612d4628a84fd01ea02140278af180a60eea510c23507fa21a459b8a20951b03d404143fd966e2a341fe8a2191a2070c0e388bf1096195e0288a2c87ff288442043fd946a057426284cd09e208c415d8b37151a09f43338ac3169a0adc15e851509e61c1437c86570ca20ffc25280dd0872037c578840f07fa04dc45a43ff86f20e6c1ca83a107fe1914075892912460f4445943ff82720ffc45a4a8d846213c40ae82bb166e145451a8273089a12940dd8379072a0e840178a8d15862b1c27882bb04e60adc15e889100ca238c483820b01d62b325a7c39501b92d36105820d11992b5e03288ef15ae05540934b1d87120e1458e4b4b89e2059c13482ba969303b455f4b4782162a325a2c4a508960f2a580c06d02ce2c0253ac4f1094a0de45664a4d8462083403384f102fe29d41bc84a5087229345764b43871e12f2580c26902592ad622d8a511601123e55a848e82430484083810310ed123e033855d0af602fc24781b69533074c05f8a990b052c5626b8b1090c32c544308864968303b40414b3f80d603e40444b3d89e623ac52888e89677026411481d903ba077c0bc8a7496730af411e4b3782ba2a541648b35818e05b2599c0670cd606d421e88e8959f2b3c3354b318c3a15e2597c10715a12cb6446887b108e2cae09781209653039c071883c964f070c0e38842962b07ac0f188ba95cf03d40b64a878c3a151a431c4f310a62944428408b950e21a4045886309f613e427984f111162c540aa8ac911b9022e045808f0122228c466816315cd218e06f80e7108a01ac4314b1590d2222c58a81ab163e084427882c905662c9612d8ad0964701940914b2188ca236258fc4f3070e0e2c58ec8d914a2235a568c06515a1218e07380e3108a14644314b158202041c58a4b1b8c8216aa58cc2ed06ed2c5e07380e3156e194c41e4b15951a228a589c0d905752c461298b0f94de13aa430c1e110c12c362ce8252961713c426684c502ba2a5413e82ba960f236421e891a8aa318bc2a84a158c0a08e231fc25b0cd5186e27988a3116210f452888ae8987130c27b8a150c35145e31f85168a67024c5858067078e23bc2788151160e02fc322855b057a14cc159857904b606d2585c06d01be039c0718847161314644324b0782ce0f1c47783d102a2024c03381df0a5e02fc06f80e701c6211c55f88648a5f077c049806709e215642ad852f0a66175c2bc81b50366096c00a84d905760cd40668347013e02b44324b058c5e160a567cacf0af12c0e0338aec960323644298aed01ce293257fc5570c5a153a055c05901552afe04a8abe8a5700e429b807f0366150c00a852b0b920c5a329c38f0ca516061c3838b123514e62e980bf0a72158229bc5770afa14ac29b85430ba2160257ec55b017d2bee05f85570ab614ac29985430b9a16062c0807e95f30b8405f83170ab62bde30e85cc95e3059c33384f1056e0aec15e825b047a164c29585570aee02fc0da8af095eb15f42f785d095e7019c03488d695e304e44514aef82f20772576c17f03652bae21e8ae88ca70254279865295d30b9418e4ae794fe08a4572c02f03b92b8e03381b10cd605e4470822903b92b86279838707162b7e47c8a5111ed199e04b8666956702440f180e300112abe528891e90d32abc5528a35156621a44714add8ace048256dc4f309e20e041c688ed142e23ba56bc101020e2a3445248f3915e2944458486991e606ac5578ab3154a08b4278815d0576096c1398ad710d1000e03d800302412b660288a2695af22440378ad7029a041c03280e303c6085c0488ad915b603741bc8ad095b713ec27c80fd09792b6604d866508ca241256bc78b115123ce55988f29573026c1c780dc956708b454a4aaf845a01bc5598181157205745574acb959602fa56ac61d0acd2b4e2b38acf8c3a156a565c55d156b290c0904aaf845a03bc559818100ae) (ReplayFast.packedGroup 6 0xf4423288270a2613a65858892850f0364065806309e629441a08345112e0d1c16f82ed087a225401f832703f30c5c2e4862d0b860bf20e7c0d7019605e40bf81dd1119047626684c5023a073c14381f9052e0a042ea84e88b6f052c3e944e984ba13a42db81070432052c031871502f62dd22eac1cf050e07e412e811d099a131414b828109d216dc10c806301ce1f442ea815f125a023c10c87a70296036406b80cb09e607740ec803303be0d14322838712491756031821904ba13a407387d10b6e023c558814b01ae032c2ea8513071a2dca2eac5d516d2077c0ec47d181b2035c27884a5087219b62b481b48b6f0864558814b01ae032c3398b570aee15e4316861d0b2616cc1528513116e12b445380e7047913a612e82191562052c06c8063038e07143e886731152229c45082d70e8a13a433685b711491f460e281c70e2b035c14688bd0e260b5c09b87948e27238c3a288be83f3073c08e8ab101ae057c3898b1d1156023c38a81c7038a240447a82d703f11c565588b1d1156073c5ae811d099a131414080d702be1c4c1438063168a24045598715122e12b45b580e715311c5655888ab011e2d7408e814b01ae018c279821b071a2c645b58715036615f42f7855f0ba202fc5c780e1122221ac1e88b0d0fa22e4623288e48e2b13cc21e890f14a224441e887149633086c03180e716e12ace55888ab011e2d740a580c501ae032c03182d716d6039c1068a99122e0e3432281df03b223945598a8983c221ac54488c09533083406c80d709e2129421c81b30ad3292c11e41f98296031406b806316ba23d4460824b0e8a07e42568b1903be23944358917042603841c68a98850f04742b484cd098a2c741408901057a0a1a5c7c0d9019613cc5288345121e0b7c1c4831c968b2d74083814b00c62d145bac7d303612d1606c80d7019613f427984fb041a084c10d88f511ca245c0ee8b0d006621ac258834512260dcc488834f0e112c7608e80d716151f4e2be85ef0ad6049a389cb0b122915a60e7811d15621334262829704ba0a042b4867302be1f4c278829b0e251f4e0e381c511fa23243a287a7851a23ba339c15f116915a65ad825d16ea086415e811d1562036406b84c509e20fdc3e985690a262d1445b456989e219cc1fb811d1562052c03184fd09e6131427d83cb14a222c41c283310f4e2c7405f8ad10ab6004430e8579036206dc2b4843906ea28741b94b1d89e6294455880d701ce038407488a710be22cc5868b53096222da3e9c13716e9073e08e8ab101ae13cc26684c511462c2c0af828111a623743e981cf159b0a645ba47d382be237458e80d7023a2c2c46984cd098a0a0455888a3011e052c06c80cb00c613cc5c788cd03ba076401981df068a23641e88795048a233c073820f15991e5627984f10f2a0a7c3e94b8f81ae047458588d315620a3445141cf87a2073c46c4b8d80c6071401e807a97172a1c2cb4b5d81ae032c0bc817f16b92e261de890e970f10e42524b8591e21d1446545699562035c0e381c50ad2229a5c1c1cf11d52e0610a820b11e92dfe06c80d709e20e0c1c3891f125a2df622b84a4963b13cc58e4b7b843a23c245dc797087e22ea553c0d901ae034406584f3122229441a2890f00660b7c55381c0887f035c068843e96f310e40dd4b7781b2035c2788a7b889a1292001c063000617bc2be81b10022001453d400380c6152c2b580028a7b0e3429e4b7589e613c414d87b296e702fc152855d0c2616d258cc74511ca036406b80cb09fa13cc27d81f9095a12ec48b846512220d0458c834496e302fc2ab862d0b2608f25b7c1df04952176586885c96db13cc1c283891132294444b4b6b91ea097444745898bde162245ec8bd11c22a7e04c8a9e8b6f05fc2db82a5051a144c25688b68b6f13c42d985b70c3a17bc2bc855f036e02fc21c838d0a7a08942524b6996d222da3a2c1830e892da614688f096cf0b241454b65843e23325acc1091601174e2dc85d2961b02540f981d895e32bfc05f4abb80ae07d40c181a29453156405f489191c221de14688f48f2f02643384745813207bc0ed46e583022aea35fc1370db11a8e0a1886a8d432a1c2a9454180de150234ecab1024119be31a8b0c8c9b13fc27d8207040a087c0ee464b8b4a170431584ee8b5b18d42d64121824221dc3258841010f01ac02780868c971d1409084f10c961bbc03c87f88c97189437680790fed167631086350b3a0952324c28b04f1161e2f385b90aa915a645081f981e207e412544e981d212ec45942a3812a03c40fc8a8885432a5c45341958c4616f2090c8a90516046415188410242228c0ca866f1141065603587450336070c37288a709d228a2090c64b0c9a192427886ef05462104454813d022e096c3a2826b04ce221c455815302420a842b486130b0e19bc4508195032e074c45286718312089c0ee466f8cde28b2151c13d1152045c3a284f10ce21bbc32586ed054618d42c2c62114cd0a8e031813d04b61d142ce85ad04a60a441498195032e071415082a303a6228c2c2826b0c3a221c2b381208ce304bc443826b05ae228c0e388a68cdf045c27e805f0775180e19388ac8b5708840dc44db89d6097e27b86210c6a18ca09ec4db09e2097c14f86a309e604f42d545a7817e180c03e44db8ce213cc34e84db027a))) (q (ReplayFast.packedGroup 6 0x1fc082832710f20ee446a4b7d85ca018c05f855b0c3a17345be4b9380c610f40e285c295d70874047814f00c602fc2ad861d0b9a23ac4668aeb11d20f1c5c94aeb80c62baa5c2c55b0c3a15e447880990ce2237c14b87150012018c5c2821f038a05ec0ee81b1004a00bc12d825d025a227a5cdc22f14f52e665cb891b06f612ac48e4b9787060df42558922972b083c10c88ce97272c344464b8f89e208ac22584a49707018c46b88e911ee026411581dd038e05e40d94b7f89e613c40048b258742103a05ac4ab01692c3608388c984ba2b422dac92d0b6a085c1c5808f00c605fc464843d0b86071c47e4909843e2c322dac8dd0b6a21a2464c00909e2088c48482b68aef002403184f1013219c41148a3511ba077415d82b703be086c0bc818304b60af446481c5036215dc3168593046e2c925bec43d06392b760f18adc96f702fc2ab862d0bc2156c30e85cd013613cc19483ab068e0c5416f834295bb2b745b9408b81162342013c09b09e6009a5bcc2ed01e20dda013c38f01fe009c1a24b4b857609cc1e549178356245a56bc567001213c415d825b15ae22345a588e296ef13e427d84bc96eb0d1c1d54b73807202822afc0bf0abe17bc30a849495b7039c56d4b6d851a23aa482c0630cd6071c48282c711f128961be80e909e2129421c83ab144a2d725b5c1c70ad12d6e1bd806305ca2d6a5aec06316b70ca418b45698ad219aa484c2c712112c9654b88fc8157077c055486781ce0384433407580ea02fa58ec62d0bc20eaa56dca9711f1079604c81dd004a13fc27d809903b2077406e818303c92a3e03183290635009e01380dc8bd707840bb41e581e6081a08ec0990456077401984f307360d1205ac06311d6248c04c8671045603a40ee832911b2060c10c88c5017e071401e80758ab62a1c03f40099562002407380e101d201d4453885f1166194c2588ada80eb057408e800901ce03a403a828d12261e5c25d889080eb035c06c811d0012039c07481e509da1e5c478815d11ca057c477851302b622340838b1d016a052c03184f309e210142f587e90c3a01d454744ed887e23dc258891c8013047455880d901ae13cc0f28009115e294421f8ada801307940048ab1023a1e5c561814b01b2035c0318b1d02ba057c5a28b25017e15642ae862f0c26160c2eb85ed16ae10fc2798b5714a213c45ad8b5d051a24544888465155e0ce4413801505ce0ba41f7850f09da074a5aec28d122d2d6e4728b3d11de0a1c4784b5791d20a3448745618ac202fa58ec1e5023a05740af8b1d0f2e0a3458c4b45968a085410b890f087e245a5a2c79711ca23a421f8aa6965f2cf41c388f096172a9c5854b2581b2035c2798b250a7a247c5bf8a8a964b10fc258891f06fe247229dc4f30a752c76279890f122a29441e8891096332cf41e888ee9617239410b89168ce70d1433982ed12192bee289840495bb0d1c1a04adb823a1e5c5588ab38d3a2d4c45b4aaf88ca0cea553c21516f52a661fb88bb86261f4626283ca8ce7156c30e85cd05be00cc031832716f20c5a2dac90b1211002608e80090b6a23d45bb88688b6b04743cb800911c22ac414688a689db11e4261443f89e22df20f2c313098a056c0af83ca801304745bb80088243018c57d4009956204743cb8ac30296018c27984f110d222540f287d100120e1c54c400982be04743cb87d11562002428987a70ce50026558811d0f2e056c004888d051a221a004cab1023a1e5c5618869112a052c03180bf0aba184c2da8121054a096c2ab862d0b26150c0ad87d109fe13ec00488bb087e00f40e481ff046e01ec430812f07fa21ea004cab1023a1e5c561814b051a1a740e6843f09da00223e8cab1023a1e5c5b44121823a1e5c43488951562018c3e88b6900c62ac408e88690f2e22543e88ac30296036406584f302422a9c2328a99017e156c30e85cd051a22c45288345115e180e16f82ed0c060c5254cc4f3071a2a62553cac3029613cc26288a515b6056c0af80bf11de157430985ed050e2e0a090cac3029604845ad825b051a2b6c0ad8b2f11192a661c5815f0ba92a2e52889248fa31e5c561814b09e613c40f2c15f1156245c472891502b61f4444980bf020e156431785830bae2a2c23283d106760b9c19c8827002a0ba41f7850f03a607942614a8b82961f4405f855b0c3a17345928aa691e7187456e45818b0224841c18926917f155c05f48959702083c472411d82b60472447cac3114a05fc2e1488b89e60e141c488f29113112c47b485d895a229a3e8c4f3070a0e244888a51121d1c5638a821b043a234a38ac8df0432245a2eacaaf124913a60ef8238850f144c1e88404839f13cc27888e511d6144c1e88822823b057c08e8ab10296035c0658063110e222c44e808f039e2db4143888d03ba00cc0c18889038a13a444f821b0baa170c07380e110ba223a2eac0d901a210e421e8323112d13a608e8ab1110e057c44e80cb01b2035c143888d03ba222c0c18889038a2db40e7808f0296018c27884a5087217542e1821909d1170e54581b2850f04740af889d16da222c0e78ab1110e023c0a580d901ae018c2788213050e227c25284390b8606cc2be85ef0abe02fc2eac0e701d2223c258889a8b87071c256888e850f0474445815f113a2db4558888701ae13cc27882871132) (q (ReplayFast.packedGroup 6 0x24441728bdc920f04843cb86911616023c03180bf11c60a3446ac79711de0e642ad861d0b9a1e5c46a88ea91c70ca43488121011e018c05f855b0c3a17344638a991107220c48048c7811e018c461c0bf051a157430985ed026e2bec5c24883844201bc13581bf08720c6a348c1210f2e0e841cf87cf0d222d5a3e7c14f02a22452348c08f00c61f3c05f869111060854480488382421e5c34888e28f9f1a441cd832917962402348c39f07420484110806f098a12640df826b079502d62ad861d0b9a2d6c5ae80b512211a1e25889068aef15dc4774121952e0482201c2130cd5048e279809917221a2a090c121024612ec4894123826e0024091840309e60de45e0440386f213cc256853d125a0e2c1c38a8b17c9048e0918121173e04dc27984cb098a13c406780db07260e741d08399174a2ecc46d892308b610f440f882308ca0a6c57587cf048a0762091c121026e002427984f1080612b409188dd11b6237c28980ff0d221a4c06e828d16c9048e0a7808f00c6048420184ad0e2a02fc2ae86130bda1a1c091828d00e20024441892911de03fc5834883829e04dc57d4687826e002427984cb098a13c422d8be517b610f43438823051a144c5f088ee8807053c090808f00c6033c06d84ad0e2a02fc2ab862d0a86100c461839111b60a34476874503ba231c00f802f171a046408d88828807053c0478063017e157430985ed026e132c262831308b62f5c0a7808f00c602fc2ad861d0af2036c067813709e613c4091843d10460a3414f851311de2bbc0db4123829e023c0318bdb017d0486201812111a6048c00484f309e2103c09b808f073a0e841cc890f122e244421e82e516b62f745e6c5cb177718bc2eb41218242100e1be838106f612b429d4121824604842568715077a100a583c099043e0372201c4ad011e053c03180bf0ab618742e6840311ae2c341e0889690db026c1a0440380c60ca45834121829e048c0478063073a0e841cc8715017e156c30e85cd0242235c5dd88d88243023c0a78063017e156431785d70aae18b42a78399073a036c067813702420ca45d3891b17a20ce419a8465000e21b2090c08f029e018c05f85590c5e175c2ab862d0a860e841ce8399026e048448d8bd1179e0cd2090c28d011e053c03180bf0ab618742e68b8515d610f43a2812116b607144624123874a04dc047806309e62f345e9887308062454469890f02a201c45288911095a1c5448b80bf0aae15642ad862d0c5e18742a185d70ace2f7416f8013002a2f641918439078a170c4498079024521ce279837f06f61752201cbd3179a04dc00484f309e212b438a8be500e2100c46e88df0a261a4c14688cd043e1c4e07d80dc880713cc528808f029e018c05f871310e60a342ae86130bda156431785d7029e04dc0478403170921ce038808f029e018c05f855b0c3a15e409b84f309e20b7c00a8323087206dc2e1829f00f21b7a389c713051a13cc52885590c5e175c09b808f09e22e1443985130fd11c4e2ab862d0a860024031800700fe0714146871301f62f525f2c4f309e2247c49085130d220a344748be1843e2f825f1c063017e155c316854300fe00142e14be181320764123c24701b92f7e07d816e97a72f3409b808f00c613cc27880cf01b60de45e98915121e0544528839f12221c5448b80bf0aae1564316862f0a9e160c2eb8bdd000e005417382e917be2394232882703a60ce428784790696130a5efc90903b221ac0ef834f01412f76557833511ca0d3c484886a97b313cc528891100c613f427d82df000e0b8c03f890d038a230421a805f05460dcc1884403874a13f427984f109f621cc2898403074e0cd44008b3d12120dca439c92511de0cd4484834f10e52f4e5e68063026e2f4c1bc808f029e1c5405f8bdb1186157430985ed17b2053c1bc8b0d15f60f1444e4bdb851a2e125ecc14f06f22f5e46e8afb11bd2f5616b816c918704dc27984f1123e235c4908513051a23a43a288c3038a1cda5e9c14f06f2036c067808f07360e7c48d88d7043202fc2ab85590c5a18bc2a785d717a20cd4003828d10db23a448481d910da077c0504bd1869e21b4484828d11d12f3e0318007051a01fc47481c50e8a230a5e6c08f00c60df41948bcd095a1c545e8891502a22f3a5e8cbcd095a1c54194837d011e018c0a78bcf817e156c30e85cd160f0c4c18a831b05be0b945df8b07124d2f36064800902dd2f2e031855b0c3a173418a80b5829e023c172828d0169222625589168cdb002403184f104620adc15d84a5057a096c21c844b1112235c0e3866c9793001c18a4bc789e613c450b8912978b09cc15d4bc389e613c450b8a9712252f062788009081d2efe2798bbd81360d1228ac51501b92eee1948063176d2ee605f855b0c3a17341948bb785ca0c525dac2110436233a5d9c393073a24725d8c06f044203725d7c4f309e2285c47d487190e22424476443f845e10fa5d6c3bd175713cc2788a1712392e6e2788b9a9753018c21c85c3038e2222586c14f011e2c325d3c39d074224825d2c393074224aa5d1c4f309e20cbc59e837d142e23b25d0c3bd11d123563cb806305ca23545cfc009173b13cc278840e91ab0e4c4768329062921e61de88d6820b02642ac862f0a5a155c3168543011e018c0ee8179030622e401e81c9002e) (ReplayFast.packedGroup 6 0x12ac47d40ab81560df41c0837b10e62dfc29d42e989e62b7a055c3a5024213e427d80ab0979022e0e3808a85cf023c03180bf0ab618742bc8137038e19140d8825b159902ae055800909e20b9c11882bb05d22e6c13385b485d3048417484ed0cda2d341068b8f11ad13b600484f104620aec12d808f00c60e841cf88d7123e071c1068151167602fc56788e885d323dc1cf8b8f087e19b417488e085cf02ac173879717360e7c5ab42e781560b9c0a7814d0f9e243c1e3889285cf02ac27685470242023c03184f105ce243c4698b8f038e0834472817f1752129406680c7142a077c0f18a8885cf0a34090808f00c602ac276820f017e156c30e85790a8e15a447482e700e2112c195832305d6239a2b4c4f104562e3c25284391705151e09b808f00c6033c06d83a1073e1f3c46b890f0432071c05f85570ab618b430e85930af2285411e81df159a076412d866b11d113b609088f7073e2e3c44840ab874a048427c84fb015612f209ac313098a132c22d84f309e223d446788ff11fa02d6289843d104502ae194813709e613c424380ab052e1fa450787e6815702ac5cd800909e613c405a840f0f9d02d61948121011e018c05a8b81017e155c2ad862d0c3a150c2e68135051a234c0e38bc900fd04d60908876816b048409a80b5172a083446940b5826a02ac194808f00c613c405f82e7023a08ac5c380b485cf023c03180bf0ab618742bc85570c5a164c2a188cd11ca071c03f800503620a6411e4135824223d4470811d026902ae1d2812109f213ec25e80ab01b6002427883a105ce1f3c5e28ac485cf0e8405580db0626002426284f116960e6c090808f00c60b9c5c080bf0ab618742e6832900c62f2c5db891085cf0e6c055879706520b9a055c3a5024213e427d80ab0979123638a8bb5035502ae06d81210012018c27883a1015602e40a887cf11ba23f415b82bb038e0af412d823f0ad223ba11fc0db019e07740ec817903be2aaa055c121047e072c0558b4d05d3084c46740ab847e002427880db01560aec12d82b70736023c03180bf0ab618742bc82e9120a2362174c08f00c62ee211fc0db001213c405582b7057a0e6c06783290242023c03182e903ba07640c181df091a13b410688b9007a072403f85470c3a165c11f44ed81b6048403188cf11f222f4172803d038a01fc2a1862d0b920c52246c0db019e002427882b7057a0ba40ec81df0736018c05f855b0c3a17342bc848d14ea191421c81c716b62362246c00909e2036c15d825b019e233c45e81c515c50ba603188e1119a08340e38b7081570e6c06d80cf06520484047806301560ba40ee8183026a234c47a88c1041a071c01e8074826b0ca4090808f00c62e5409a40ab8736032406783290242023c0318b81017e155c31685e107562f2c1a388d3122223d41a78349038e285443580ab12190ba61cd82e78242023c03188e111ca083c09acbcb017d048609b800909e613c411a812100de1e5c110813506f20b9c34884ed0a7a209c48b82e901fe0374349848d0d15209e29e8bad0f4d1a46173837904420c4c1c482e9004e12c42c042e989e613c4207892885cf0de427984f106fa103c4394135826a0b9c0a78a9717861f3a173ca9705ce04d409082210f2e01bc11a81370012209c276869105d20a3444146919226245c07f80270d220372441c4f309e223c447288ed0a2603fc34980dc904f0d34146868792260e44487434b869624ac1c88920869b23b41c888e886970e541cf891c85cf04d409082210f2e002427882e70576242c139834b0d0e2a645ce834c86970b9c090800909e2088415d8273026a1e5c09b808f00c60d2c0d58a99069a0e4c1cc88ed1246085c41346738ce602fa413c0bf0a1e19ce5dd855886970c4c262834a85cf04d409082210f2e04dc047800900c60b9c2568b0b017e156431785d70ce6209c047806302421e5c2568b0b11850b9e09a81210f2e023c03182e711062c2c05f88c712260e4c48a48c78ab218bc2eb813502421e5c09b808f11aa1e9c1c98399174a143c491488387420e5449442e7826a04841108797026e023c004806305ce2c2c05f85590c5e175c463867391ca244c48b80270a1e2442173c39512260a344764135826a2a5c090867305ce0ba45c489148d23048c48842e98f2e1e9c1468ba085cf023c03182e9024208843398b45017e156431785d70f2e04dc27984f1095a1a444728917121e294417389108ce70ba400484f309e219cc413840f1229209e0908797001213cc278840f0f4d19ce174812104421e5c0378137011e018c27984ad161602fc2ac862f0bae1a4447289170a1e244404d86728d230ba409082210f2e01bc09b8133001213cc27880fb01ba1a4c2898b6885d32a5c17445b5873e240a287c2e5155d0d362da88ee86970e841e542e991060ba40a787cf073a243a174c88302421e5c3488b0b026e023c03184f309e202fc2ac862f0bae238c472890f122e29441ce8911122a0b9e2328bdd104e0ce417382e90a1e0d2c1a684c291c704843cb86911616023c03180bf0aba184c2f68883026e2f6c57d828d11de0e7447448838d22048409b808f00c60ca4471814f029a1f3c48b8893073224441728bdd0bb218742e6888291c704843cb8691161604dc0478063017e238c2ac862f0bae241c48a89170732)))) (q (q (ReplayFast.packedGroup 6 0x13cc0048141005e077408581010cce01dc34e84cd098a0a0429d8399091e15de0a9889f11321194446448f954e03a41bc80770d3a018c2478533012202fc2ad861d0ace19b4031843d113e22142a3c25d1655123e18984c50996116c074837901b6033c03184f10116249c46c8121113222040bf8091091d14ee33388ba891f0974097848f0f8114ce478843d119914ae074837900ee1a7403188b7043a14ac3cb8ac316a60e6405e8b7a8a5701dc45b821d065203a41bc869d114610f42958b53073214ba295c07700c61d1448488a110be0714295452f80ee22dc451843d06261314265845b043a03a41bc806309e202f445a85130d36145605f855b0c3a173454744ed9166199c1e544b18432233219cc43f0f1622ba173c077001203a43c588b283cb2a742a1410580ee002427988ab11ca025c082413580ee002427988af020a23a2090c077001213cc45888eb020b2b940a040bd82a6055c44e8667116902ae05f8b1d0aad022e03180930a722d6a03bc00909e604dc04580df01ce03a405580bd10ce23ec04a865315b604140d5853b11ee0e442a388e108ca01dc399410584620e5454a8514817b2a5c055407780ee1f92055c1370116039c07480bd09e613c40558baf11ea23fc47e85130e6e022c09b84f309e201dc3f440ab8116039c07080e9097602aa05ec08b01d2039c00480bd072a12c443b8104817b022c07480e101ce02ae47d8913051a21c2045c137001204840458379017a04d405581ab10d2079419c838b163e151c59781c70a5d02ae25581210156022c09a82e706f202ec09b808f09e623ec5cd88db038e29340e6873285cf121c14b83790012041444482e6826b04d4146808b09da14f405584f316aa245c48a8a5107162eaa276c4ab09da04d2246cacd0f2904d604584f309e204d429e8339091a0e2c1c38a1709e61752246c4f309e2246219cc08b0a7a02ac279892b12520e2c1c38bab14a2248a0f2cae111fd04d60458123026a2cf41c28b7f11dd04d61c48b97174623ba091c379023a2e3c5cc410591f6238411581e48117048409b813502460ce40d58869091a0414045852f80c601cc27984cb098a13c439b8733091207342328ab50e6104160908123067221a424681ab026a02ac09b808f0266002403184f30996131427882e7020a151c46681c70e6e1ccc244873108b60c4c59e8533158202fc2978a14820b02ac09a812305ce048419c8869091a06ac04780630726041405f81510aed041600484f10246036c15d825b056e0af4055813505ce0e441c98121067221a4246855b0c3a2b5c11f810511ad08fe03181c7047d0b9e476822905cd0ce6091813501560024278823105760ce410585830956096c04788db04e6226c083814d15a1160e09a83390416002427881230ab308c415d825b056e0af40318b6a8673048c1188135015612ac173c00909e20aec12d82b7057a018c47680990ce228d40ee88db03be05e40e3820d1555048e09a80ab024204dc047806309e6166c1738797112a02fc2ac862f0b06175c2da85c90d0e0a344898917121e2944488812308ca2abc19c8015068e074c0ef81e310d603cc05646878b9216d4055859b011e018c09a812105ce1e5c44a80bf0ab218bc2eb85570c5a153c09b84f30d0e244c48b850f1222026c329838f15ba21aa343c28d0b930b9c3cb80ab11da23942da88f10b36023c03181350242225405f855d0c2617b409b84f309e2285c57d87a68b6b02ac17384f1045e172414685b512251726117879709e223b42dac39514f50b9e055859b026a04dc047806309e60b9c38a80bf0ab2156c317861d0bae15e42da85c9051a244c48788d3122e29440e3891115da2abc21c82e3143a2432336cb2111bd17262da80ab0b36023c03182e70e2a02fc2ac862f0bae04d40908137001213cc2e48913121e1a1c46988e514a207940e38911018e19b450e890d05c60cd41a383b28cdb026421c866c8b9316d4055859b011e018c1738715017e157430985ed026e1a2c46f88790b911a2e055859b011e018c1738715017e155c3168593026a04dc27984f1038e1cdc14d823c8b6b02ac2cd808f00c60b9c38a80bf0ab618742bc81350b6a0a344698917038e10f457645b585ce1c54055859b026a023c03185b511a6239448b81c7013210f4336c5c30cd705e40ed81df142916d609b812101560b9c5bb859b011e018c38a80bf0aba184c2f681350b6a237c4668105173e172657d88dc820b036c1c7810505ca23622dac13701560b9c26284cb0626116c2cd808f00c61c5405f855b0c3a15e42ab862d0b2604d40e385b50132285411e81df159a076c12d8179036116d618984f309e223c4599843d053e208a2cdc14f178e1f3a173c2e7095613b6055828d12250b9e25581350156236c47689130432026411581dd03b2053c0bc81df05cd04d60558121026e002427988fb026a13b447f853b11ee0ba41c8854711c2119439987e500f21b6a2b4c59b04a5151e11481e48a7721a446788ff09fe13cc26584c509f60c4c21e845b103e1cc40e2853b039611940e688f90eea194c101453b91c208a445e41358242023c03188f5029e13b447f821d017e157430985ed026a23dc47a88ff029e04dc1de8afb11f904d609084ed015604dc09a8797112104d647d813507262e7a276c1210156) (q (ReplayFast.packedGroup 6 0x71c27982a114a222bc1978141017602cc05c80270d3a018c26584c5056a06ac22d861b039a1bfc5768aa50a6e194c19488b2856b050405980b9004e002427885588543048409a8141016602e401380770012018c27888a3114e071c1508099146a08a40ee81df056e0aec0bc82b4854301dc0a080b30172009c00484f100e6156445241f985d221a20a0c0090f16002401382a105ce04840a0813509e62944013807700c6132c26288a3115e229c0e3820d03f206ac22d838b087a223c32d8b3a828300243c5802702820024173c4f1045a0aec1338077115105060a082a18242039c01380770541050600481410f16009c00484f104120adc03b88a3041a1f644534141824204d4013829700ee229c45888a302820e1c1bd8889116505060e380771162024c013800900c613c405f8b3b0ab601cc452861d046215e431f82ba826b009c03b8009099a13142788223056e0aec1638b6104f904161d08b9a804f01dc01381211155009e0138077020a05043cb813505d20b9c2798a51013601dc00484c506720e8c457433989e6294404d8009098a0d2c19c807700c60d021a5c07700c6199c1a0c8a7158622dc073838b017e156c30e85cd0682180c5df434189f213ec5a142e987362e6a0a0c10500ee0504173c0bd07320d020a0c027172a13cc0828a5101360cbc03b800905ce0ba445788d701ce199c0a081c702160d2a173c027020a13cc528809b0012131417383a38cce0ce60a08031068a0e641e542e7972a07e4197807700c622dc45388a30c360e2c07381c705ce2efc17688ad064e2f8c29b800d03650b9e03b838f073214bc45941f989e6294403b800900c60e6c08e8bbf00620bb453f88ad114e22bc4518ac3007e0c9c07381c700fe150c3168557017e0df425588b2820b041417381050e2a009c0fc812100ee22dc03988a7116222bc4518093070e0ce40a980bd078e221a19cc1c701ce026403b8063017e156c30e8579078a221c12e866b036107e608281f905cf1e5c090807283f3009c082871502420c4c2c0807709e613c427c84fb116e22c445181f9159202f20fcc09300ee229c0738b7c820b01dc004810503f20ce40fc8105004e00243c582e6869b1bd414d87048697225c1a5887e85cf2e5403b88b1115e228c1de8077115e2e3c452869d0126229c0e380e700c602f445a888b05cd07e6004878b03f10d2e12e812f00050d0603b800909e613c420780bc83f3041403b88b11736009c03b88a7001213cc278840f00ee228c0e381f9045622941c18093041e039c34e8063017a0b9e05f85570c5a164c0e6823883f30b9403b869d09e612ac4598329144a0cc438c4135970222544704105804e0e840828667098a0e7c1e5410580ee0e8405e839505ce0e7c1bc8063114e22c445988af041e024c5dc40d585ca2a6a013c0770d3a002403184f3095a009c4558747122e025c0a086550062042c43e812f01aa024410b8465122229441a2890f06f20e3c1cc82e71226245419481550b4d03560138105043e2392013c4ad001213f427984fb004e03543cb82210f1604d403983a501360d041a28b79176103560138077001213cc06a81f9013629441a288af006205020fcc0d5095a009c004878b00ee0024457807300e22f8206ac4ad004e01dc004806309e60354197809b06820d141a3803105be0bb453f88ad116e186c01f8327071607e206ac009095a1c543c580d4824300243c540d58626160403b8063116e228c4588073087a0b943a2831d114217440bd81c50bde15f40d9407380ee2aca013c4ad00ee1a7400484f301b6048424780bd00e61e5c553802706960d34232852b12360e44491402781b603542568797026a199c27980cf001205040178101091e0de418985ab04b60e8c01382e7113623b4276c09115a10e8e25d83a2826b01dc34e8009116622dc0138b5280e701dc090848f017a036c06784ad0d3a00242798715026a0d2c2768667028200bc080810b03ba0d3423280730a572944013891c80e701cc1738391123513b64598391115d123e06d80cf00ee1a7400484f307262e941cc88b312460504232802f03ba23b209ac4c50626048406d8077001204d401384ec826b01dc05e84ad0e2a00243c5837901b6033c03b869d116e228c4588b5301261d1448481dd1142217c0bc80e1172504861bc80db01aa033c25680770012018c27980e9091e04d405e81210f2e2a9c2958667028200bc080810b037614ec1978a51167a225c43f8091025e02fc2d5855b04b623ca29dc3a508a60e8a090c077091e04d405e84ad0e2a048209ac0db019e01dc34e8ba7077a0e6409a846512350486074837901b6033c004806309e614ac3338141005e040408581dd00e60cbc5288b3d11ae225c43f809104ba04bc565407386f201dc34e806300e6024405f855b0c3a159c090846511b222642a388808243018c44f88850a8e237a039c37901b6033c031807302422334446809304ba02fc5698b2c8a5703a41bc80db019e01dc34e806309e622bc45b8a5116a622c43a2890903b2024c450885f03be02fc01e834f15fe0282247c0db01aa033c25680770d3a0024279852b0cce0504017810b03ba2a9c24781bb087214ec1cc8577065203a41bc80db019e018c045812111322204048803b025e169a29dc4ad0a7614aa247c0db019e) (ReplayFast.packedGroup 6 0x59417340279562009a039c0091095009e013879700ee22c45598073115e01a41c180bf114e22ac4548009108203d43cb88a5042a2b0c03786570106228400e8037009a014c0f080bd10be22b444380e306a2054c09a40bf80ee009c3cb84ad156501de03b80270012213407a806f0106013c02686a310f902f6037815b04d604b203bc28d00ed02e6037844d037501de013879700de002442380f50106013c026887b02862192039c39f087d009e03b802700e62acc00480d3108101ce27984f1017d009e03b88b10126009c45588a3172a01cc4538009108213fc27884fb0cae034c45088a503fe070c0f0834c80e722ac05e88a700ce22d44458009108201ac15e86571142070c119807310bd01de01384f309e213e427d80771222048c56480b8824713cc27880b9017f057c59240b991a624541e888f50012213432b88c10386034c47a88c109fe13cc27d88e503fe078437c40778172009c27c84fb09e613c45648076816b0f4c1e784c280ef002403b885301a62db203bc0b5004e002403b80bf10ae034e07a806b0132195c0e78082817f133426283d1091a0a040ad80bf01de05b205fcb35024502d605c8027172a053c0478009057a02d442988d911f22494035865700ce14f446281c3046601cc43740b5804e02e400484f309e201dc0fc80b5108a237403583d10a261a3c03980be816b07e405a8067017e0a1c00483ff10ae144c27984f10e6e2aec59340bf870e02d404c8b95029e023c27f84fb0246034c06380bf0cae081c13c81da846707ac0718644817f00241ff8857165202fc2ae86130bda2bea0fcc0b5057a2e540a7808f00122164496806b0cae14f40fc807310e907e646580e303d60d2a05ac0990012212407a8657016a073e00f804d0c9a076a05ac009144e212203bc0b500ee0a8205ac02709fe02e426684c509f603140ad828103f2073c32b81ff157d01de05c8b69070e13342628077016a0a0414381ce816b0e1c03b80ef012a02e4013823300da037405a8141068a08fa05ac009108e02d41c8823e80ef019c01383a301722e540a7808f03f20a3443280e300ee02fa1d1c28d11c10d2e46f88cb00ce070c3224123813213fc27d8aa103b104861c984bc8173048c27d84ff004e02e404c822b03b207740c1820701de05e40128b9509e203642528439024214640ad8009108a2c9c41f80670366041c12e85b6824713ec27f80270172026411581d903ba060c10380ef004a007c5ca814f011e048c06e8395073e2bcc1a58b41045602640ee818303b2077c0048845156e2c9c50a434b80122d044244121804a007c0048085109102e60a784f10242035c06c84a508720d2c46c88eb02b602e444c434b82420314068815b02be07e41a5851902810d2e06280d10012146442341f9804e0a3427f84fb040613342628281001213cc42388e1119a23bc44683d104ba07e43a5412196da0d040904345809a28621a0c0fd02dd0ce62ae80be85430a344664121804e048427984f1164a08fe11f8287809a01ac5a0423f89fa13ec1b9828d09fe13ec10184f311c2219447788ed07a20d3c3b181f98cae2182090c009051a211a013c009004e032c06b814b024222ac45888411146024c033821903f22acc45b8745121207640ee83871142217c0ef801f00860a1c09a80e5047d0a1e0048841069e08fe50c88b283f308d442e4121804e04840ad84cd098a0a0448082d705050486013815f099a13140908281095a08fc189802701ae032c0fc81dd050e073e00484f309e2211441f885907fe215c12e81ce83f30a3447888cd111a09740fc40b984ba041c10c806702fe02e211fc02702be1f44090c15b004d02d609088ee804f009c00482a11081009e013800905422132013c08f095a009c04c821f03ba00940ec81df12121d140a780b505d20a84004823f10a50ba607f839101b90a860138099043e0a1c0ee423f801221641c3884500ce08fa05ac08f029e12b42c08af3004e026410f81dd004a07640ef89090e8a02d4173828705410b9e07f82b58726037205ac4ad004e026410f81dd016a0a1e07b8286816b1314265845b001213cc278884510b221441ff80b510ad0a86004823f10a50a1e0128279803e020a11fc009108a2154421883d0432010c1a780e5026b2bc40504027801212b45598027051a213448080f717a902e63e981b6804f12b455984cd098a02e4140802709e613c447288eb119a2234478825d070e04d418981f9161a285c004884701ee01ac47680e5161107e627984f111de2c640e7c5130f6504d647884f30996131427888e908b614cc3d687c10f7e0f4c1e7851108c6118426140b9817212b45598141146601b426684c502690506004828d109904d616b8279025a007454640b98012211c07b806d011101de47588f1070e2334033855b0aba187430985cd0bda01dc05c88ee80ef23ac478838700ee2292090c8f109961314474845b0a66073a082c06d010902e61e388e905ca14cc18e4077850e2392039c04d1681009e01382150426234a013c4b111c900260138a97001201dc0fc8026801304840138077001213c411682bb04e61e5c0a08ac7020a01ca03bc1210542026c09a8141016602e40138077001213cc27888a3114e0ad44528229056e0aec0ee82bd04b600cc11f8344856b04d403b88a71146))) (q (q (ReplayFast.packedGroup 6 0x25544f0832713c5226e4ed89e508ca27aa196c32d00fd22661f684da8d4704dc351452389ba148a432c29f10c9225e0f589a6912b22544cf8349133522561a783511399224e41e8410912313dc2d2888e90f711cc43d488f833a094a340c4790d0122362ab862109dd222e2d2862b1415199623886649113025404c820303fa120c43948878b1e168243ac295012a02641228874910b046412a48838ace2d8a440c01b145921fe06580c102dd21f651c82528cdf19bc310487b839a1a8a340c4730d0121e604d809707e20f6a43bc52707bd110e22184d090eb11fc1014873803600ac0d445718ae211a2438c09b012e21be20383e08a7f14fc315486b844e06240dd48678442217a432c473039a18c458d828e90c7063c0c884d090c302441058b6290bf06040dd433b87060b9418e8bcd067521761c382e5087a0c7242cc43d0635215e19f8bbd10ab0fcc1ee485382c604ea428c0fb109f057406e484d81f6057c06e484b942613aa424c34f0692263a423c2fb0662282212fc25f141521161cf851e908703f4077899490830f4419a445788ae070241fc465066d20f62d58558904f03a41bd87d090471194249481f813208a406e47e5845a06e23e9c7d302ba1f6616481728fa70b240ae825b018e0ac23e8c06515211f3e02f843503511f0602f80348f7f10dc2408483015d1ece105817d03c2074a3d3c3970f4d1eb60b18229056116f652c85bc882b105421547a785e204b23cac47b0a151e2e1fc83e508211dd618483ba8ec7139c1e5458d89ce09ea235c5470b5211aa2c1c5830b191d1e18484368e8b042c09d473394b209521ebc3f907ad1cc620f841d00691be61d28412848f09041234695893e03720a3c1470d291bd60ca82c08db7137c1ef45718b52151a0a3c6db09ea023c048814705262c6c2b846db87da023c04886a38c622c6c149469d880e0f7a34dc18303ad051e047808d028d1a4e20b846a8d2308a45a8468f80ce174457b81d115fa00340d9468b81260e1c2db4687812a03bc06e4671803a068a336c059015119ae02d81a883cb0c5c0f2807e856b057c07e82b48b8f01942e38a45024d013602680a88ccf043c0e7465b82c2043c09d4655890a0dd2326c0f700a7014c513464582b204ea320c0e5008a0d5c050462f81f618ba0fdc1fb02e112a6254850a83f703ec1fe805503f602a41fa82da82db03ec0b6463f81ae05b231ec2f309a118ee2e98314865b0cb40d942db85b60b542854639872204b231bc49d0a3d18d60ae816c82cf01b40b380dc8c670b44285462f82b62f52316c16704460b1c13482b08c07084c0bf809100ce2bf459886028c3b085c57e461b81b60eca30cc5270a41185e1fa850a85cf088c0b582e68c2b05ac30a427585c20c5211fc16700da08fa138c27504e2134230ac2311461184e0c381a8802f2c8c5218016896f0e441d944b3896e12cc28542cb85960a2a307c5b70ac2150c2e9807f0c1b001c18a46078a3a0aea012c0250345180e0d8825b056117fe543807e850706c412d82828bef0b8418b45f585920a0a2f8c4df0a3d17be0848088840305340838b2283fb080428381fc8bdb0af415845e789ee16cc16042ef85de1342027c04f144d177e07e83b28af715ec52181268bbb03cc053427f89ce0a0213bc277099209fa2ebc107024d04d604681348b87019c2e145d580e22902045c383011514de03485368b9b024c557450f8126143a2e4c2191619171e1c28ae8810b01c404242e980e20ba22e2c37d16b917060468b7287ff00241ff45bf80b6068a2dcc4f3146d01fe031807e80f7018c03d407d80c601f2040c063010106c603381b08143023405041d38122074a18cc06906310c5e0348316866f024c19b431580d20c5218ec06906390c6e034831a836f019c0db41b380ce06ca0dac0670369049e0328126824b0194092433581260cd219dc0930675155e31a85568a63187429845b78c5a22fa2dac62d0c1d16ce2e085be8b6317042d845a58b8216922c8c5c10b2116ae2fb85f48aeb17dc2ba45a98c3218322d3c6190bbd163e30c85fe8b07190430345818b72185a2bec5b90be115e62dc85e68aef16e42e345678bde18522aec6130bd914b6317852c8ab718bc2e244f78c7a13da2acc63b09ed155e31984f68a8f18e427b45358c6e13da00bc535002d14c629880168a5b14b400b453d84520772201c067080514ee03785aa8a4713c42d441d58132075219ec09b067902be04a80ae837301bc0dc433f81360cfa1a1c09b0685070603781c0837b01bc0de41bb80de06ea0dfc06f037d077604c81dc83af02640eb41d9813207620edc09903b5148627885208a3f13c428f43df89e2148a1eec4f307b90f6e27983de864713cc1ed412d80e20c8a044c06d025901ae03580888153025405440a7812a029a056c095015904ee04b813a827f025c09f43e189e60f82299c32f010514be00488628a570144515451981f22b62288c0531459130e00488588963002442b448f80122152246c00910a5118e0048850887f002442743d3801221221e7c009108d0e8e0048844869b0024421434b801220fa1a2c00910790a86004884084f30024426423f84622d3a119c6190b1d07e614a81fe839f01b40ad812c824712140ff40d3838608e205fcad50b6502f62dc85dc81072a5c0134077812e) (ReplayFast.packedGroup 6 0x7720bbc3d302ee0d1257dc30906ed275e18383ba912f27b444b89d695db026c57645eb87a6009c2f5834c83b3087c0ec4af185ea0cfa577c0db15dd2b0e0628ac295df03241254a3585ea2ef20bbca3502ee078c1e74671805e19c2576c2ed00692bae1a1841d05da10da574c245040d2b964e4893c8bd728d42f54ae188ca074a4fbcbbf004d27d611884a48f232b843c842c185360b024b1c96313ea0c9c4fb4ae38e421cf41d3872c89cb139456f84d092bb00ec03e483d87d620f246ec95d12a623744ea4ae1839a20ea1dfc3bf030d2b7e1268ade9393031c06484a492bb27244ae4adf849e00d256ec39307652b6e1458072939b0fac1d38412939307240e1895484ff139c12784d082d322ec207816904fd25764ee88dd12b920be39e81ad105d10b62168252929327344a4832913912b5e0ce856891cf239c215494189c61344210894086070c0c1dd4ad388ee11bc3c64acf87f21b72566c0eb07552b2e29283de959314942904ac78a4a2312234c41708d12b160cd8a7a9243067453d45bd8b7a09522b7ca6d0add1dae490876a958703641d94ac1873221b255fc38f10d920f61d3883c95770e6419f48278126209a51eca3d06e92ade10f81d690230bb419f478f8f1e11c4239876e8f1f1e3c23c8810956b2ad423884730ed92ad63c68479101d2ace20f841b119d29a653483ba955f061c0d14aab83361c02553c19704a52a8617683428f8b134c26b87c495330fb40a24a9788ee224237dc19d03361bea211c4e50846134254ac19d03361c0a40bc3ed07d2205a098c07902612a4e23987729523065c39c480587de0fb4402480387da0fbc401480787da0fbc4034a8d80be016c1dd42f588f60bd247ec47b10da0d0c1c7839b11fa0bd2545c47f11f9212e1f688c2885311bc4258428951311dc2ab45fd8bfa10a253fc4d509b518fe07d863f049529f60ce8b1494f729ec2d0825294f7105c2c7842a94ef121c25e4a118a8e16a4233492188de248217ac03300420bd2233c4190912119a404c0ff04951dae404847708ea1daa404c78308f22022490c47308e21d9a0f6ca1103d90bd617a82ed124129d602b80a894e711bc4614a7188e211bc4054a618326094a52cc38f073612f220ac19b0829293620b846f148b17f42154a418836138c2684a3989e228e251ecbbd075e0dda51cc4df09a11b6e29286da946f04dc149469388de1a4a519c2f51779182e399860a94630e6c11581dd00662ef23b0c1610ec119be33784ee9457188c277476382521d8a512c1290229286607580aa94270fe45384a0f804206a24cdc29314c2094a37ac6f514150c36186896d834210da494c15901b923f6122893c91b305640b948c389a6136a1acc3ef06b122de07488d89163023446148af81d608f22e3c1550b8d022e074808a8c67010c319485987162162428c22310a10f5e1f283d68c6b03bc31a45cd870e1732287c3830a1d22960c5899a9147017c4b645c182ca24a22dcc16511f9115e1178456828f03842e04009801216e208ec08f09e6024c4588a51115e024445287971146047445b84cb098a051a4d3c527134d249622389248ccb11e433248a78a4a229a504c43d03c927e61d0822b01b9051e21e845b028d271e2b98254937306740f64259822e09624dbc1810371269e15388c4933f08840df461989be18624cdc263037925ee0c081bc8a6f03cc05641e583ca14da45dc3a102d6147420740ed82fe22ea026c0ed009925b60f784350306069a4b3c1650e89253607283810269250e1f48a729283108c01a493d8a5212f2496c44b119924ae07a806a92530e641ec840e924f008408d4925898e132c53c8923844206ea469c43d11a524160bd8904907b20f42094921834610da48fc25b0f59245e24a82c7122d24761f684129237040c591491982aa2c8a012c36b0965006600c8024922f143415c40d181a2008c09d491588e6136a489c3f507752446192894c921f138c1e5463383d60282200c4010afa15b216cc2d90c6524360bf85c2921711dc0ce8259085b221c216490984262c0a483cb31036524160e188d68bd717ac1e745338a661232481c97b06a224f2480c5cf15ee290c57e800b164523fe20b846f085523f61ec8a7c91f70c9c4fe477587ea1dd247cc4ef0c5216ac53b45398a720c7219ac2e5066923de0a68a9291eb066c129459d8b3a13ba479c19d08ee10b2478c8eb12cd167e2cf825483cb005400281e491df0ca419589b891db250c19289408a2f0f9428b48eb86520cac4fc48e98906142a0d7cb8d0a8606bc2db48e7910e094a2bdc57b036d23964b689c7025e26da471ca590be523860f7824a91bf030c068816e91bb071c0e289d891b7005418e48d98a92173c1948315000e01f246bc20d0b8514de29b81b291ab05ec469c21b036517fe2ff85e4919f28f409648cd873e04b2465c45310bd18de2928636918f0bb419e48c589c21482461c21101c62bf2460ca790371175e0a685d6917f01940aa8b62917b0bd426848bb842606da45cc153024d22ce459857e916b074c2c588b38b021242441c883092122b6187805b086d22ae1cd82f5067d22a603781bb00560372453c49709ba147a450c4e709a110a620b842890ef13841538876913f0c8c3d383ca8b4f057440f435988f2027c2a385a706b102be02c80ae913b)) (q (ReplayFast.packedGroup 6 0x2fd45f54bf782ba26325facbdd17e712ac4cc4bf181ce2f1a5f7c86303b92fb60738beb925624ba5f0c92b17c12fa65d6898c97c32f844cc8bdd125d2f865f08189130e05640ae8981051a26325f3c15b12fd2f8606b80b897bb2e8c0ad815902ba25fc4c0898d17ba26145f085c897cb0f144c84bdd80ca2f745f0c0e701d22f144c44bdd82ba263410e815f132e144c1c681591302023c0a585610b02125421c886b17b70a344c34bd9801e261c18e843910d52f5e5a68091130d2f5612d81b897a703a403a4bd181f62622547c439151d1f061108867037e1f044c14a4b895626522bdc999070203ac21c8209078a25fc0328153036e2614113898710c2159c24a851304e506de0a9806504ba002c57e8ad1166200440db400b801600342bd40d381d608241168229130a261c2dc88af1306242452580d2979f02440bf890511ae260c0e38ad9125d2f2e1048221044626144c6817f04ba2f260db8a810bad2e8e1c5838d132209ce1de8996847325fc139898c831b082c0f082388317062c0c6885b174517b6044897e846f082c0f085ed046d2ee60aa815117712f1e25d8988978b12ec4ca4bc38276260210ac091042a2bf23e0c1c5131609ac4c242ef85de1f025e0c4ad13312d76104820b041a08444c3898516ba26620e1c1c302f6083407583a10736265c4c9809306fa01a43d98b2b0ba22bdc0e88afd036205540a8825b177325fc3338980976f26240e480eb042221ac11c81e1130d2ed607a8843125e1ecc0e4803d14512ece163898a975f05740b64a2981d201fa3d9c329064a24bc288898e81a7078406946118b7226140c080eb0c222bdc2b3838b00d20a7421c886b10be261c1168861131a054c4bf81bd0b2b09ac4c5429d86520e2c18d423b88ca082c04887b303c2162c58285810b2a28a4411829d047522d610b88b4975b099c4c54bab85c6014c4c7490d8122243255dc7ad130122be0e181c7130624bc2f0c5b90a3226522dcc5b50cae24ba2dac0eb0436071c1b0c32914110cb61ad88ae862f0d6c4c741d5841a019c2e18a1502f205fc0ef81d5130d0ade4bf83c7132d0006000800d0659053e15b898d029e054c4c085b912fd0ade0a5885b0a3a0b1415b42b986fa0ae430885b515ee178418b8acd05be0d1c55d42b9829608441be84950a1a0ae418b8af70bca2b341a38abb0b8200c44c0814f029a26344bf827301110ae60a5885b05be0b8455d8333131e0fcc1b083d91302053c0a6898d12fe08b4162827305712ea64c58ba7839e043c4c0814f174b17d44c64449887a0b841c5831c8887112422146378a4a037434a81210c6d1dbe23b84750edd2e8e1e184d09417282c3de4ba195be163252ec52514b92d0642489bc93832d044e0835113292d061ab8349132517fe07485ff1681178e1718349168211942f18bbb066d2d061a48b408b0f161c1d54b9f90d6219c1024823842e208a4d0c7d106e2255e009831492a3044c09d494f81f2013a0b9c0f700d5032e06580c110ea05ca33ec4810cf91a160e680950132025c04f8137134119f61fa830906e919ee342867d07ca19ea342c3e707d61a1249ac3ed0bcd24ce2a98af7165524c6499894f1262078449a494f83c6079c4a842578286095a499c933129e07ac4ab4b9d806600c41284b9b88e20fbc2ab4ac588de2b125ccc4f516f925b6241830f12d92e5e10280f101512e5620385f097270fb42ab4b9188ea12fa092c10302492a461b1866c8df71bec548877a96ff11dc5bf4b8f86d219b25c6c1531235271e07489c69717060c59e45fd88de17f25c4c40b0c6d2e1e0ce86e68aef03ac2bb4b85839a0a4a5c1c19b0ad12e060ac8bde92cf259c1914b7f833a12fa137c4d108b629e4116826f03712df60cd84be963b0e8458e4a5d89be10341ef453f853e135c52e853f14cd2dee27f84fb03fe17aa5aac1810cd508de5aa81c9046d2de627983f10a152dde282850904052dce4fb82ed004d2dc614f828e94130e2c5044b6d81c201fa5b5c22b03b92da60cd81970e9d19de232867696ab00f45aa4b658ce2046a5b0c1bf037609b453c41d790c6075a5aec189017108de5c5823696af111c2684b55839201ea5a9cab105412d3e01c807c915f0e3c4084605813e1aea2bbc2110c0a22ba2aac5770aa92d360c4822703712d2e00780150b852d161768aba83f311fc0fc4b43822e189225fcb11097e239a5a0c37b075516a61cc833c88d30fbc461442b882e163c2d4846908552cf602f8aec967720d423a880e80eb018c03a4b3594f206f2599c45314352cbe0aa891a965b026411380dc96570e0c17283148b73043c2dc42c5859e0b142854b2982aa049a593c0f3071e0d74054802106792c961f883dc8ae7039c03f41458ae60512590c4cf098e09f257aca6d0aae0f8c534446988d2064c0e581fe9203133c14048b786fa22da457c211115d11a62378468861b1214186474789021d1a319c0e30c6518d61648634835f019c0d7437180ca24021b7c3710a0a0dba0dac43d10ba2bd40da49c7865600fc03e48f7811e23da251c4dd094614824a1c9c712852c7e08c8b0e8d2b127434a4b1d844a213258cc2ab055203722dec5bd05812c361fc8a6286eb025404d8374961704a413e4b09945a01ca120c47b040a081c21b8241083e0772581c9c909792bfe10282070482) (ReplayFast.packedGroup 6 0x2fb4042897f029a02e40478065079215842be80d5130a0b9c12e898d04b60f1c15889990156181c4cb82bb010a25fc0a680310a1a10141e683d102210f26042897f01aa2614173825d131a096c1e382b1133207544c880ab0712181c4cb42e7878e07544c88023005202ac1e4898917da0b9a1e4c37906fa2f9a1e3c443056303544c2808512fe053404781d5132202e421e838b05620f844c48bed078e0f24497825d11b626321f0c2b103aa264406a8985087a02144bf821f1796261a158c1d5132203544c2843d010a25fc05582b107c22fb4087898904ba08f64c6823d13150f860ea8991071603544c2843d010a25fc0a6808f00ca02e45b1856103a2174c22a8989115e0f8222ac08512fe03544c283c9131609744c681d513220e2c0a680b9011e01945b18567056210f405589168793075422a8990856307544c8838b01aa261421e808512fe053404780b90202096c568810f83aa2644042897f0202008c01480ab01be2fdc06e899507260e3c4cb85c71325035601782b101aa2fb4491898881ab04cc15880d5005e043c17340d583aa2644042802f0716266411780d503810ac601782b1045a2eb40dc42b18792263422682b103aa26444cc845587160b9e042897f011e053408080b915a10ac612d8b4d17b50756042897f0062216c0ea8155029a265c4c0839d022617520eac08512fe11544698985131609744c68457125e0b9c455843904b602e405588db03aa262411ec2c70561075605c8bed05ce22ac21c8457125e071c4868987010a25fc22a825d131a096c0ea823d011e0af455d423d97da075411e800d120e165a46dc223045226244c38bed038e2432469c4531155115e00e8a2c85cf115412d808512fe00bc0558ba31316266422b898504ba263411882c9056103fe042897f004600a405582e701fe26345d8825d130922ae018812d08aa096c042897f005e036c0e0898504ba26342fa898a88ab02144bf80b9020211541bc839d072e0e444cb8993132a05540498bf715a1115622a862d8156210c0b7445584e62fdc018812d087202144bf80b90202216c0aa837f15a2023c0058981130a044c22a45cd8b9a01fa2f0c1c70ae6173600281b08abb2a040764459817204040178ad1021f096c0de40d5849e0452042c10f130203540428443933208c41158bdb13190ce65fb8bc4810b043c4c080d5010a2624111898d043e2f6a088cbbd13250216042898513160444017826b09c606f2042c0d5018e007419c81c7115e24bc042899086732fb41e08997071a0ce21e3cbed087a24142f0898286730ce4033810f1302023c05c8afd15ee2d8c0e883c7132210f41f0c8db11a50f1e06a80db022200c442d85d48673043c11fc98102a204161e0899681ab2f940828999047e00a401180ab01aa037422c89850172037c495884304d31ecc504892e847f0354088803110b608fc2ea8990847f2d5c4c68459130a04141f08998820b00c4087811101aa00a401180ab01ba216c22c898508860f1c06f8b57131a019c4c0808f017208fc28e899702a20ce42ae810510ae264a11fc0ab057609a44c5410582a20f444fa850d080903565ab898d08b22614033810f1302023c05c802901920de41e481050b9a26441f08999047e0e841cd80d513290f8645783e08b9b041422c898507922e9c4c3837901922d5c4c68067021e260404780b9073a0e5c1cf8997132626640a883d10ac202f42e68bab125e071c1f0c98b0c5a2622082cba7130e043c4c0810513220e741cb839f132e0f844c98abd13310416455899508b226141e48ba7130e0de4033810f1302023c05c810513320e841cd80d5932e264c0a887b301a904160bf8379021e260405c801d11a610f42bf890d0ba60544082899705ca2a3e1cc899291570f245d3898706f203245ab898d08b226140878981017200a41c8823f072626444cc8997087a054448643c997ee26544958bf1125d041606485c5020a24ba1e3c3c7132e0e145478992878f216c1e3899106fa26541e4838313250f261d888ab079213425f3c84301b92f8e01180290156037c5fb80dd072a26525f0c1dd130d2d5e0878981005e07745ed44598b2a2f8222ac45508b21342271c85b09c62d5a5f0c02f037102e65f08209005e06e45f080b9133208745f440b997c2082401780b897c32614109898704122e9e01781dc951f0e6c42b499f82ae2e9c134898c92af11944c342e987020e2c1c389951322264c04d82e890cf0e0410e8afc8c5f26340a9862f12fd15ce0e385728a2b14540ab898d17661f06055816c8a2b0ca45fb838b00d2085c04883390b6e158452185430ba62a3c28a843d130a219c4cf898304b600f403f87c112fe255c59445158122085c1c5806917ee1452547c06917ee15842e98a8e95f30c9457c4ae1842e2b821b8c37106292f760e880ec81572fac0558bf5132a2f9c4c880d90656263c50d844b17ba2662055cbf5132a02ac1bf899717ce08661de899081572fd44ca8bf701562f844c2814b125605640ae892f13022634047821917c6071c5ee8bc113112fde0748bea815710e45f3899117ea26545f0898500ce052c06c8bf7025a1e9c1758993012621240554bf797c2261410c8bf697cf2fe45f34bfb864a09d25fccbf5132a0df45f08985125605640ae892f1302263407485c897eb))))) (q (q (q (ReplayFast.packedGroup 6 0x18c11282231332263431788668163112c045c99908ca197a03bcbc7132a262400c8071125624bc0558b0711460e5c4c78993007e0cac2ff4019897601dc4c8816d125624bc055899517ee0ca41be801913262d6c57b85e50116261c04c8bb1130a12b41d589991092086c0f888a3038a260a045c99102da24ac49789950032264c5ad85d103a207540588985042603b40e1808b0273096c5d4897e816326440b6892b125e265400c899316b6172c5dd8077015602c45d88999012e085c28789810272022a0eac01913262644495892f132a0ca403b80ab03aa26140588bb10cee26620eac16d125624bc5ad85cb160a05fc109808b095a262c4cc862f15c2088c5b741c386fa24ac4978bf700c6262c163898d0c5e097410a8b3101d9006603b80ab01362ec44c28995132224ac49784ad1332086c0f881c51306070c122801914ad070e05581748383087c4704077932205b442d81c10a0a14240ea84ad097626644ca81c3130a24945cf81d908a201dc26841c383be0de4495892f043607c40e2898303de261c28a817f038507c6495892f17ee0d820eccb4d0a8208120eacaef05ae262a0e0c99110b6075457784b50381075625a81df02da0de4495892f10b612b425d8999132a12e428581f103ee261c4c1817d0a2a070e45a899708ca2a3a0e0c2d91315062e1948a2882db05b43e04189870e0cac2f1416d82da261421c84ad0976090c1228999132a086c21e899117ee02ac174892b125e018c0c487a7073a264c4cb80931766263428981570ac2160441181d9130d062603880dd005a04b20b6c4390442216c5b0898a829f0884040410f94f206ea080c37d064a17da069c991130a034c4c181c3133216d45f540d3841a01a45fb83790b7226641cd83a11326265c04982e50f662a6c01180ab02aa25fc495892f165617442e981d10a9a034c2e640ff93320e6c4c983a1132e1ecc172809300d22fdc1bc8189130e082c54d8bb901ab05540ab823881a7096c04440b990a62602058c22f089a22a2042c2eb12590206229818b037501de131898a804700c40ea899101aa2604011837907120e0c4cb899307b22ef2011c023005202ac058899701a601dc4cc83a101ba210c07f80d300ee26641ca80b1132e043c0b6898503aa2644042897f00ca02e4011802912562c743d9892f1312183c08085d10ba607442a685e1023e0202080c1d513221ecc03b89990162265c07f892b125e02144bf80b900ca034c08783950c1e129c1d080d5130200c4595831513260b841ec833d131e0d7c0a740ff80ee26640b689850162265c011802912562c7449781c7131101de08080d30162265c01180d5130203fc4c48077132a02144bf816d130a043c05c81d5132210f40db898d005224ac42682cd0f6624bc1cc8aef10b207144c985d11306159c0f789570921040606980b1132e008c06a898101fe262403b899503aa26440b68985021e02e4495826881ff07544c8816d130a02c44cb80d3004600a449582b5125e16d44ca40d382da26140ea8991010a25fc05c81c101fe08f44cc843d036e263411182291312261c45780d3121226542bf85d310ba11244c985bb131d03fe06d816d130a02c44cb81d5132202144bf810101662fdc5f68995131203fc112821f024e26644c3856b087a2f7211ec16d130a02144bf80b9020208c4115898d130e054c12e84ec838305b44c280b1132e03544c0808512fe02e408083d91326024c0e0823d133208c44c68153119108f60e080d5130202c44cb83d913260f340b6898503aa2644042897f017210f40db833b131a119411489868383036c0588997010a25fc08080b317ee2fb44ca898901fe089410f81271332261c2b28bbb038105b60b680d51302044c27141c181aa26040ea8991079a0f64287899282db05b4110898917da02144bf822d131a054c1138987012211620b6c031003a008c014802f10b606e40dd844709c9043e01180290156037c5fb80dd07262652058c02f016226140b6822d17aa02c44c2816d045a02144bf8155017204040878ad101221e5c4c3410f805e043a0b6c0b1130a00bc0b681c117da2624110810f821e10e40dd41c1931a08f40ea8991020202144bf816d165215b42e98ad5016226140aa80d51302044c03280b9005e2b4410a800f130e0c7411384390b1a070211ec1d513220404042897f02da2ca42b685d315aa02c44c2815500ca02e411e8ad1042a2f6211ec85b17da26241108b610872043a0b6c0b1130a096c04281d507ee00bc48781bc81630b9c4c481d5132205b44cc843d067202144bf8155017202ac15880b1001606dc12d823c867302144bf8101043e088c4c3898d04ba157459442b185ce262419c82b082db0b9c4c4808512fe055405c8101015608945f1839515a209744c682cd02d90e56017809117c10b9e00e82e7145a24ba088c43d115e0442173cbed010a25fc0aa81d5132202e401781c7022210f44cc82b101222dac4c342b1810a25fc05c815513160404568825b04ba2e92088c68f16960c7206ac0d5056226640118029015608945f1871305622664042897f029a023c0ea899100ca02e41bc839b072a15844c989950ba6044206ac2b1133202144bf814d011e07544c88065017226245f683c90ac2174c06a839b072a264c4ca811185ca1ecc18a40d59312) (q (ReplayFast.packedGroup 6 0xc62036c0070a862a7400c8989006e2614106892b125e071c5548023132a0df418a80150362096c0e74019800e150c01b8985125624bc194899501160f0400c8996800f008c0558089131200dc4c2825b020a0834495892f038e00041c488430f66062c2f080070c7615fa01bc02301561654044401987122a74000892b125e0c6c194884280030004036899100fe01b45f2400180ee2654037806d1322006401b8985041a24ac49781c717da01c44c7803f065601d4000809308721e9c4c9407180da264417580d1130e026403b899500da264403880190156034c096881f01ba2634115857a81a7006401b8985041a2fb4495892f00c601bc0368991072e264c04981c7142a077c06d80d1130e216c1e181d681a301dc4ca806f00da264400c8037130a0834495892f038e2fb403180ab012224344308afd0872159c543807b131e0bac3d388cd025a264c4cc80db08ca15dc24982bd0536180c4c6407b807e0cac5144077895601b44c8839100e224ac4978019006e26140e38bed015601dc069881f130e035421c8a1d131e00fc06885d9150e2cc403d80b10805034603689910722035421c812d05be03444c98999015601c403b80d3103e261c232806f066e0d1c25b40d581a2264c4cc806d13220e44055807100ee034c40f898708ca00dc4c2806f00320834495892f038e22cc4844077803200dc4c2820d17da03444c9892b125e018c4cc868b0b26071c03b40d3931a054c0ab82b681a301b44c887a7087203444c6806d132201bc00c8bed006e261410681b712fe0bc41c8885b0baa008c055808904ca262a068c06d13220e440378071003200dc4c28bed0156207c4c387a708722f3c040c3c500ff0ef44bf8155132d01be036899100e202ac5d1899900de265c1bf8385132a264c55c849b0f4d01be10c806d810201fc036806f131a02ac3ec898a8163096c01180ab023e17b2036c06d132a24ac497801917da00dc4c2820d038e022c255899903ca0c9c4c781b50161022e21e8bf281030e0c1c48993132e01b44ca8393125624bc0408327062e0eca040c06d132a006401b8985041a24ac49781c717da28245f9407f803200dc4c2820d17da01fc4cc838b022101fe525806d8626006401b8985041a24ac49781c717da02ac2da80d306520df44cc807f130e026411580dd00da25fc04586470101022e0a980d1131901fe01b8985125624bc00c81c70b6a266418980d300fe2634118808b01a225fc0b38097047d034611880ab029a260404b80d101b9022e01b898501220df4495892f0652006410681c717da0206031860e80ff00dc4c2817f01220df4495892f0652006410681c717da018c307837d125624bc1948019006e261410681c700de06c42bf8aa90a8615cc003863a80df054c09c403780322fb4495892f00c600dc104822f044e08b44cc8987131a02440378995070202044c8832900fe260c0c08611011610e424a84910a2611944cb89930f9e0ae457c898e8117006401b822f00de08d4055845f08f624f40ba408180de265401b8227130e08bc4cc80db00322fb4495892f1666114c4c787a70312264a03fc03d039201fc2a58599031901be01b8227130e08bc4cc801910b602044c884530c721e9c179899308ca01bc4bd88a1114a262a037c987046a24ac497898303fa072403740818102022c058c32d1325022e01b8227130e08bc4cc8081071608b44c6801917da24ac4978063011608ec4c1408b83021f3a040c03701b6244c1d9406f83c21c0201bc06f00322fb4495892f00c602ac01b89951572264c049808b132202041c182e5039212ac4c1898b1332217c37289b704d6084421c898d12fe054c29c408b806e265403780ab0722037401684530c71020601b899500de02ac040899707262cb406e89870956022a040c037132a006401180ab0956266404080d502aa17b2040c21117da24ac49780630d16164c03bc0ab04222ce45354037803224ac497885b0102264403b8439089a11442238999042202c401b81c91306262c4db826309a100de5f6892b125e062c01b8007007e00f42e2898f1306174421a81810b3213a40d340b1925624bc2a18a9d053901de0408991003208d4495892f0156217c4c1803d0392062c2a58599176e06ec07f88a88033262400c8077029e261203bcbc7132a262400c80710156070403b838106f626644c982250136037203bc989178226240b68077130e084c5e3899517ee24ac49780630386024457e8b3101da096c0e0801900e2008c05580b11326026c06e8223131a09742f640b1931205b403b898704262f1c4ca8bf7125624bc03180b10387070403b898702fe262c4c4801900e205b405580bb0c5e088c16380dd095a092c04d899903be264c23288b4838301dc4c38213125624bc4c58bc7132a2fdc4c4801902da018c1bc839d072e0e7c4cb8993133202c44cf815512fd02c62328091110501de495892f00ee262c0e2898313120b5c0e04077978e26545fb8989003201c40b680ab131602c4583807706f20e741cb839f1306265c4c9899902f6024c46a821b03a207542e140b193162f1c4ca8bf713120064038816d125624bc03180ab130e02441098909166207440e180b101ba0de41ce8b63132e07564cf88bf12fd02c64c3809b0cba02c44c941c3930e02445fb892b125e) (ReplayFast.packedGroup 6 0xfbc1f687da83db101c0f64395881603721bcc37907270e4c1a7834913550e4e4fd8357135d0346068890306920d5c49d4379936228041a889fc81db137c20580ec80f706d403d40ad81e202b212bc8df04ad099646f826482db237c0b6423f91be08fa10cc8df04310dce46f894080f7237c03d437191be2cf2003c8df000d0d8646f863686bf237c398433d91be2c6219dc8df16390ce646f8aec866b237c56f431b91be169a18cc8df10990c5e46f881e8627237c428424791be091a185c8df0d0d0c0e46f861485df237c52b40dd91be037201ac8df006907b626f81ec85d3121452442e7880e21da170c1dd16d608a429041a7834e160c34942d988ee11bc3ae42b9861e22b41dd42b7859a2eba068c0d112710ad617082fc856311f430b42a589ae2c7a05fc0bf05490a761f883ba816702cc03e42838bf2180458d85910b4a004213ec4d509ae1c3a13dc22903c909ce20e8a85060e10da07fc2af14b901ee07f8b1900f509b61a7814684d311944f74265812e24a20f0c1e11345003e4d0800f06e1000e1a3800281872254061899d06ae2742131c3810759084e02b81a883a705fc10981d284bb0e6c19f4257813227e2121c525097a147c07c8adc847f148458e83de847b07445e68b2a847708ec40584790f0908ee23b84750ed908e6569878508e620d211bc25511c6104a09fc13f0f121d8401880d9025a0f2a037c5090a0e01ba0b2c1650f1104c608c82550ade04c20ecc4df05d60764096422787ee1042112ca2b0b5d087e04a81fc8433033456f84e7155a2e820a2c3e9026e04640a24217888a286a10ac1190b3d05160a28254841704642ce413b92a2295409d41f98c7a175209ac0e3026907de1438511167e0dda08fc11f14cd07c614a817082c7058c4a841ed913e0f0432d83dc83cb13242668bee83b3102c42240d381a60f6a0eac381159907461c18334811714a404541cf86fa2fea0e4c3f5060505de5528176838b03845a741c3848a07e20e0c03916d9065623f8194836f0fc419141b589be2e220d9c0f3171d06c62378a7a82d30e840b441af88e624820d3c4771371065614a8ae8831b10745594189849a108a0c1c401123506060d281a903062dda0bac0ef0cd905b602d8a6480b3016417683630621059e115869a82af055c289855e829f23c44ff4139892e269a08fc1950581006614a8529003104461c08a18821f09ec13e822d021d04161be83aa820312bc25440ff9632297434a40ed8942147a06ac4d5162101b61cc806c81a704ec09f81650645000e1c3800281a325e41a78976818722544e540b9813a078c44b40b781de02b2058c37707e62ef41b740ab85320a7c3e540a9870a2102045c29508fe2de2040c96707b501fe0778055015101ee26f8ac880ef05ac29140718616244a037c37706e601b61768bbc806f00c44934023938a26d4097896a8033091416e4015811a082c0f18a14802311bc0ce8b85039a095c4dc400d88f2027c1f781ec80170dfc0ab85b6800f08c4427400586c62a82001c2e3107d0006001800101f62d744c440038002000c002899110860dfc139400580020df4421400380062614008898b04ce17d2001c01113160b24495892f015600144c1817b0002037c0638011002a002c2a18aa90362096c0068019131208dc4c381b3000e25fc00187ad035e05344c0400d800a260c0bd80150016150c55481b11316004400080df125624bc03180b10b6e0b24006400b800a260c0bd892b125e00f400a8011000e25fc00080df0192262c42180fb00f6062c4c4898f1322020450d843911ae1f4c0054005802a0004061892b125e008c42180370a8601ec4c780050afe07442e9806d0122024c4c38b8b132501b6495892f0002001c4bf884301be22fc4cb83bd13220ca4306818a800b0054000892b125e210c01b854300f6263c02f80050022262c1648282800b24ac497807b131e000406180c1004605e4002803503160bac4c84037802224ac497800712fe262c16480150002037c0318023155200342db814d01710036048808f001a261c4c0891f0361000e003897f0002037c495892f0122023c05b89871302247c0014015800224ac49781c717a100460008bd1002a24ac49780110392071c038898303022612008c00101be24ac4978063000e25fc4c68153006e2bf45988ad500da261412e8077002222e2036c015000e25fc4c68153125624bc031800101be00dc2db854300de263c06389b700da260a01bc015131a001c4bf8001018e030c0118091012600344c38993006e260c0c18b3d131e01c40378543155201dc4db898480ef09740d840718002031c495892f038e06e44c2406f800224ac497807b108500de00a800712fe2634495892f039200dc4c2825d0cb100de5eb8015931a005401b898480db0004064806c806f00dc0478981004602ac09d4037800e25fc0a9800101be031c495892f00c616dc57e854315ee18b400c80371312263c03d81c91306232c42f89910872040201bc00712fe054c495892f00c6000406f85b70a86032406180c10046216c00c89891316098c1368037130601b65da8b33132100de0c082ee803303ec00040158002001c4bf898d01be008c05585c91785001e00080fb17ca262401b8985041a24ac49781c7000e150c54e8aa9003201b404581b3002a))) (q (ReplayFast.packedGroup 6 0xa4c08c86be89cb230c5be845688072e0c51b8724875b034c1d684030ad62dfc5be870488070eb40698ad708061bdc234c76b16f90eb606983ad0f0e1d040cb856b08d221f21d6c0d309ca299c3108a6d075a2a9c19f44e58ece299c31485ab0eb627343bd44a1910e23ca1d6c8030aad0cfe2dc85b485a32e7445e42c7829e15f215cc129021d034e069817084fb132c21b42778912106428a4249861e0c1c20540d381a60914069827d0572034c124806b08f60b1c13b83e300e60b6a163c52908f60b1c1688b7911fa009c28583e304ef09dc26985c284ef136c3258276857312b44d342778b8a1282069c45d04fa034c241829503fe081c13b89a710ee0eb4115815f061509de241859281a709f406985cd054e21dc2a083c10b1a09dc12681ba81a709f423d85290b8e173427882ad054e138443b833f0a12034c13e8b6107820a04267857f05720c1c19a867b0b3d0cfe43b84e1054e0ab4278852916c217241e089010afd034e28484ff067e034c272842f04fd173623d85938a52150452385df0b25172628883b50bd61e522e3c47b14b22bc2250cb1f094117162398479154e1caa2d3c54103b91256351873681ef03dc103427d84fa05c424a8195038609141438b4d0512237213ec45d04fa13ac31085a708ae097c22e827d09d6188453685c5110a1a9a2e2c5c508e21c7c22e827d09d610ac31445c58e161c9c26b84eb0c422e6c39d45a78e122e6c38844958b4e12542778621172611743b285c707de136a24ac5c50929171e26a84d70f6917162778a6f154d169e24a84ef0c4229b4553845d0b4e1da426a85c5161d169e24a84ef0c4229b455384710ea213bc24a862114da2a9c23882a50d71125622e827d08ae136c2d382a5092a1c4219fc037067d171608c86b48437086c4a645c38f1e2232250c4a10d7116ee23a84770e9116e623a84770ded16d637e84790e51060e0aa81828b5f1df4237877a8b4f1284357459f8b0622322cec6dd06621b5a04fc72d013e1c0a2ccc8f90e7114de5388b3a85c313c443182e08947149c15484a28333066452240ad815a14dc25e44b587da12d22b9c3ed106114e64b185730a71165e1f6882a8b2b1a7c33486830d0a1a320c5c78d0bfa1e12053ca3d00aa1774053836d019228ca01ec03d031515ae3b7856a83db0fc40f6456b901a11e43c340d187da1b8a061c56b01a204bc0614593894a12f22c8cb9703fd160e34086650cc516061f483ed0ff915fe23d84368afb026c04a83790ce9152e27e84f309f6009c5b9854a838f071c44d457b886a117a2aec6c90daa0fe4365432986521574193832b140d0ca650289710652280a2bbc8ef137a0c9c4df457386560ca44f9456f91da251a2b5c9c1168226ea2afc47b083e10da2aec973064a25d21b0c36112a9147e4a4851f1222252a257cbd300ea03844d8436193c60ca44f3426985520d820e3c269038e12ba134c9ed04d227c22a5c37710d9150606380d702dd000601d8039000114e64af832512c1147e1958327139d144e247843f064a118a0a7c14f0a2623ec4b545178902185a28ac1cd0ae1144e475832512c9036e06d8b12827b04dc09e440b86be102a287c4e11595141e1f487a889db026404a820489d313245b5827b0a41139628483ba89c721e433d44b587d22052257c96912de11944ac44a9850e193410344a785f217f2250c47308e21ad224dc3f5061229a2206c3ed11190e562068394892b11cc2388748892711cc5c943dd88fa0f72131c0eb04c5038e10587f0802b038c00a41118422044205cc23501710e6608c86bc867f020419f80d90e8a0e62036c02714a201b41e5446d87da1d32234c3ef1019116620685f088230a5423f84110385115e1f783ed0e4d055e1c6815688ab11543a7846f0ea1115623984770f7511462398836889b03bc1014449826e266a222c4450eaa11c43ae444588e611e43ee4443890a185a215c5ab1399108e0798202882710440ff422190d60882156c2ad093e2b1a191c407064508860dd822103fd0f861f0802682d705ac207441194ea080a205c335114110161d883af01b91006238833114210e66592839901030fc404043e18a6605da109c1ff0426080a1e3c12902350eb643b83a1134d0a6619a84d0851f082c05587fb0fde1e7c14787eb07da0a443f3808b05361d7c23b863085230a7c586813716be190a147c0ab0f3e1fbc10587fb0f921fac14f83ad126902ae055829907c2299c310861f0b5a0a7c148829b026e0a3c1e343e18532135c10587f10fda0fb420284da8157082c05583e10802299c310861f0c5616b414d85b3052204dc16087c68803082c200440588de1fe2201c47508d1100637a87ca87c3082c3d0811f0f250a3e14f8a670c4216b42b48a7d051e064c1f0875687e711bc21543e18396070a14cc20b0f420a643ce429b853e283458d8a6307ee0a6c14843df87f2145a14dc13316490a665c1870681570a64055879285330a6414d87a087bb092452d43c981de29d2105c20b0fde149427883c908da11dc23a875f07b61f7a1e4c7eb07da13dc2d288f50e410f1e09b87e08417082c29284f10d9a0f1c359847f079211d436383db83e2185a1e4cb7d0d490f1e5bf86cc8417082c3f787eb07da046452f83ad88de1fda1cfc4df0d3904561f6879a80e304540388034873b) (q (ReplayFast.packedGroup 6 0x3f44f380df020a179457b81ce807b27744ea803d0d4218ca02fc2ed00be10d41dc820b062217041e083bf00e1059e1a3814101de269407e89e7069e27941ab8b4513c1055e1de81418192234409a89e3078607e209ac0c5018e03244f4830b134a055c4f28135018a031c064830b134a03ec4ee8141018a031c06480fd13ce0c2c4d280f512aa0dfc00a80df0b0e051a0abc0fd13ce03ec4ee80c5018e032418589a501ea255400a8157126609b20abc0c70283077c0f5804583c601144ea413581fa279c064834706ae20444f04113868e0d5c12e82ed13c100f64aa88dd007a2752022c69b13b5005609a80fd0192005422580f50089005609a80c911a205040b389e114360bac10b8439147e113c1e289c301ea005407d89dc802b005407789a4802b03f44f389eb042208d44f4815500ca0e0406f80c911a2023445f81570ace277c248827b13b6226c00a8857022623720b3c0fd13ce0cac07a895482830ef409ac0fd01ea0d82075c08513c502960b389da810712ac4f540678782270a022c95513ce0d841958a1b13c1010e55182dc80130ab406e400589fa13cc1a3848303be020c3cb8005033e07bc21a81f50a7a2dac32a83770e2a0cbc52883a50a3214bc579843f16a60f4c1a284c3071601142cd8134800b020c3cb8ab1023a13fc27984cd099613141a3848303be05dc18284a916a60d341d18067000a081c1a2853300860d6c5188009091e130c0a8821a800b1e5c1d18067013213cc1a38005014a0da40f98027091a123c1e9837b01d6083453b84c3125a0c0c23184b105ca02a40a886728107132c18684ff09e6120c0a082050f7e048c0028082828313fc27e8483086a05fc21a84f309e20d1c0ef82a30282194c28c8a17004e10fc5a983cf091a12c4255886905c602a40d583a30bb611940e94141814a120c27e843506ea0db40c8828716a60f3c261839b000e05020c8c483054629da0bfc20309760dda098c7f30e8604c43754177886e13ec26840f987b216a2048c0910c3902f654a80bc81af2b3c37840bd8e7e065c3c240ab88a21e1a001c021005a00cc27880f90156035c1d18177004e123429982b309b2036c29e83cf16f605fc14f8a85000e077c1e784c315c210d42c5843f017a000c0c841778746019c27984f1004200c4019832f14a20ce42978513164e0d1425d84ab011a0f4c0bb84c3162e09e421e8157142e12c206bc4f309e213e427d8797037a1f9429d81b9079e10e413c802707a6296406b822f01220cbc58b84c30a5e01a42078157096102ae0558021097e0a3a07cc4f1050e289c06480f90882152a25fc4f30fce04dc25f40ab804202ac25f8137015613cc27887990fd21c6429f845d0fc512fe26584f109f22d4c25f8a2708ba27220d0c1930ad1035624a845d065e035406987fb0fbe1fcc1f787f708e2284206ac193092a117406a87df07de064c43e84710fed03562b480d50fe900d60d0819f00690006000807c89cb2c44358411389a2061c0898370897f11ec25f84371506193425e44bf8a3214ac25e44958db6101c5604487852a104a242c45d0f4d11e624c845a88eb20843d881ad0e6910061f38400864b073435d4105864a0412236c47f050e03dc0354469818e186a193c9ad126e0c9c4d544578eea034a1c4cb870d750d7e4f1838913d10cd61af84368573139c19a82b90069086609483f3043206ea226c483083e067c21b4413889a104a1f9c4e707e5112627084f1085e112222ac24f144909de239827686bf01841af4449861e0c1c14c442d87da1cf2206c1190d750fce1278b0a839315dc2b74037806e07221eec3ef0b010abe1578404843f026410f429f8066283a09cc1a50271066623b8198827b04f40b841d38b12074a149c1f1088504f609e83dd053e11bc1fa83f3090a292414984d7081a1ee21f9c29f08de2dfc14984d708da2232149c29f08de0a4c275429f827a0f7414f848507ea29243e28b1f0ddd0a7e5bf875115562c5209eca670c4217ec09e88ff03260a7c14a83dd090a18243138529048a070c0ca83f303960294243869315160cbc1d782b10636009a09ec3dd053e299c31085ad027a2c540c981c30853072c5b8413d8a520a540458443027a1eba14fc429084e2b5c20188c308de11542d78777053e284a214ca670c42187c56b84290aae0a6c2364429884e0a6c22a441187da141a201c3e907da1dc21eec3dd075a064c25f846f162a1e921eec3ad03262e421d6c13902e10cfe17d842c84bf2214370418f831e13a2112c52907b904ee558813a80e3072403841d7966e075a0abc21d02ad064612284108273089409c81c304be127c5b581e5032228e212fc19510ea2a2c079807a8273089406983ad04be04e43b5846908ae2dfc53f86fe84bf0eb40698403067e115c12f440388062df212fcb7f04be1bca201c8f5111616ea1d6c22501a60eb443b83f702721664401876b09b613dc26a85a5154e1e021d6c0d310060eb419f825f0e190eb60698803075a135c3d1874f16d211e443e43ad81a61dac40184da852710a431082f915e908962018807044a0eb40e181cb01160a4c23a8b7d09290a4e397880103361122112c403075a034c0e181cb0116207409b82250525100e53386210b5a0eb406981c30396145404584e508ea100a28ac08b14ce18842d68a6d04aa) (ReplayFast.packedGroup 6 0x24c01e8361095627ac02289e902aa246400b85650ada05e45dd85d3066e0c7444d848b0fa2039c07089dd134a07cc55b4045807e26cc081800113ca024c01e800f11a22b741b4836506ce004c4d280e10fa223dc0a989d313be0b1446c4039807e26cc4aa89c3000227944f18383007a00e44f04007807e26cc4e1800113ca278c1c1803d068e001c4f08351134a01344aa8039913a012413a800b8b9e174c521854d0166246a003c9c30072279c1a389e3000e269400580e1007e26cc081800113ca0e0c049803d001e2b744f4815500261f42003c00700730d1c00089e5069e0d244d2817513c1004e25d84ab009d001e0d989e6800300044d28007071e0d742ef400793ce001c4f0803d0072150c4e3801312a900e600389e1153a158c0e7804513c5004e01c800180be0274046803f136600f4007895501c2050c4e98001072e0bc41de83c504ca27a44e18209020605543e8838d125a27aa000c955000e278401f89b3007a278c44e80010a862a742b1827501760d7c48d8066800f004c00389a4808b0ef44f48041807e26cc01e83c50105004e0078a90800f00fc4d9803d000e01141de83c513d2270c0aa891b148615240e2800a800f001c19689e6800f001c005c51112a9001e01f89b3002a0bb44f1805301ca00f401f89b3008201f42a6857906fa150c54e8315002601d44e18161078227a4034808d0136003c333808f0736037400382090016277a047c9e306fa00f401f89b30082039403e854300d202344f5808f13be0874005408f807a00fc4d9804101ca01f42a68579150e234415b827113ba10bc13188b104160fec36a4075807a22dc521837d040224644e989e916ea03e2029c3a50a220d82022c3bd13d2023c1cb800f00a6288c1e680450766279a022c03f136600f4007837f078a270c0c183a901420112029c397001e0d6c1b189e7134a03941bf80a11386014c03a40a1811a00fc4d9803d001e040c0aa87d104120992047c3bd007e26cc4e9808f06c6050c4d2408f964a288a041cb2f138501d61e28360809f27ac10889dc808b19b44d2403f808a279c03a804513ce0ee44f08083007a003c365804f12aa00fc4e385430a8a158c2ad82b505fa0c044f18013084e082c1de86d5078a27a41fd8b231385020e007832b009e255203ac3b913c2045c1a9835514bd011601e800f008a0ee403a84b707662b744f481b7129e22740da855c80eb0114007838f0765011600783b907ea11f40b78171143e05640ae8019164a00dc1fe8a3c807b017c4aa800f007a279c0b7815b138604bc4d9815d02e2150403a89a511a22b0c1a3847d00320edc16d89dd0106051c31980448107003c01e89e702de05744ef817111a2017c4aa815b138604bc4d983b7158611f416d89dd041e287c4f4814b00ea26940708063011a153c2db838d010501d6007816f050e2554031803d13ce06cc4f088d1029605640af815d02b6274c4f489df1386023c09789b303f601fc4ee834706ba039c10789e505c60e1433980a8807b00f4143800f02de056c4e1815d02e200f44aa812f136600641fe4071878a270a01ec0a100e2270c01e807513c1028601e89e1001e014a038c9a502b601c42f789b30cce0052038c9a500e226cc1f98645002901c601e89e100ba293a01ec00f007a0cac0358954807b269402f8071007a0adc050403d807a0d5c07280a503be161c32040a5807a0d5c07283ab0af218fc16a82b713be2554031808d11a22f7c5c0814b13a615840a1821d136627ac1db81008143277c04b809913a60a344ed407180be25544ee89a500e20d5c2a985e5028e18cc0ea81df03c6275405289ea80e327744aa8357011a2bdc54381c111ba01c44d9805b023626cc03180310212042c4e189d3029a04444f5892d039e278a038c12f1386073c1e289e280bf003c035403d87020dfc4f5833b13d100e614389a4801f032406280c7061603ec4d289dd007a26cc007805f002b050c4e9400f801e154c06280c701920c2c4d280f512aa00e403880fd13ce037c320826d014227844f28347118d003e01e89b3018a031c064830b134a03d44aa800f002a2a1c0e2812f13860f1409a89e2807b031406380c90616269407a8955007201c400789e9007a132400a80fd13ce0304468810d0ca2274c0a880eb01de06140b682df0352068c213843503be27841ab86410aaa0bfa077c0c5018e032418589a5011a03d44aa803901f6277407e89e7001e27a41bf801501be23744ea81c1095e07ac2a282110aa227ac13680a102262792075c0fb13ba031406380c90616269407a8955002a03f44f3805b00ba23744ea89e1038207ac350864080e301c40078b2480e300f4062895080bf00f426480c703be078c02f400f801e278407e89e7077a278c06480c5018e0c2c4d2835700e1003e07e89e7001e0e041be80eb13d5017e0eb89da801f00f407e89e7001e0ef41e089e3138603bc07a8955116e290c02f40ef8a2201d64aa812f077226ca02fc20102c6274a007c9df01820324063831913ba083c07789a501ea255401c8063011a00f400a80df077a0f044f189c302a6003c2b08075025e174c46e89b316560614086837113c900f607a80ef134a03f44f3815713c6050400a80c9018a031c06088d10632059c01e807113c2017c21a89e50416103c1e6823c80e3)))) (q (q (ReplayFast.packedGroup 6 0x22ec22d404980e62c04013403583e20f1c005c01f00aa2bfa002c02b000a228401a848303e213b40058129083a102c095841f00e22bfa023c22105960a02005c02b000a2904450803503e2120c005841f09ce0a2c1108075038500d60158005114210cc005841d14820a2c023829d009221d401a404989ce017c22a404780160a2c00281f1076e14a4474400b83e2002c03f8170801707c401580051142107c520841d09ce043c094800b07ea011c15c8049006a09240958483066a01c6051816e808f120c00d80c1019e2204276818d076610cc163400b89ce00ac0028a41021e04a4450848303e2011c1dd800b09da0922023c00503e223a4273802b1482043c094811b00b6011a002c4cb12da2c24265896d000a28b4038400589fa0014279848309ce0d0c57582f115422afc56089d70cae144c1e58b5901a901c6039804396ce009a015c02b099e25b423f8171048a010a015c171099a07c40388443049a00ac23f854103ca06a42c84043849a133427381f1042615045f7402b819613340f880710886093c2678483049210dc1e4804305ae15040154043899e120c065824f099a092421b81f100e2110c1e48245008501c6294817080af091c1034051850e03dc51340298fce0514038400980521124004403f885e09fc1244009810a2b1c2568097007e021424a80a90a1e00a400480a709e210c413f8093006a015c028805b080e0f741fb850d04b605c41e082bd016214e4194851f0392083c0818153017e049a058c071088a030c44987da810b029c22e8009012e11ec29284e109e2021425e8431007609c41e540858a4a00a40da84e1010902a620e82f6814f029c1538170814f138423d8437099e0ab422e80a50a1e0f0414040a58376217c2af4009805203f400440978052002422e847b036a149427084f103b204b40198021083a18f421b81a303e202940c78096814b1494014845d036a04b4019802108f6076420e8437034607c427888e901fe091c15684bd16d60c2c5bb403f855a03fc01f81b5061502862398570807f00a415680ff080a00240da80fb061211ec15684e109e202c41bb836f0a1222f417a802b83ca080a014c67d10e200a422e803f0d2e1a0c41e86788053160c0f888890182006c513809508f600ac57f81b5076600b4014852509c213c4218845d086a12b44678521058e0984268403f89c6034c0c984db09aa00fa04bc4bb0845024e27884e105310246250888e811f072c51b408d840e01440c040878dae05143ff4085862608fa03fc47f0a520914021808700fe01cc30b4083806e029a004c1b501fe002203ec07d03420eb203ec84b08de161424985ad14da020c533862b0b6601f412982c103261b0c0e1808b039628dc36c40838d6e094c033862480fb2d0c3ba40758a7a0a02038c6d10da601c436a84f10416149422e86cf0d96135444c847308e21acc14986c680e3299c2698621023e1b0429486cb17361b1c44c849308de1acc0278069852a001428b406380c60fb435440638d62223403186ab08de1aba031c6b109de188453680630d62139458780678326045c22b406389aa1ab420d8a610089017e0b2813e80bb046454c40538e42014c38b871f08e20eb41f7819310f9014e39080530e46082c22e871d09aa13ac31083f5061229b453440538e42299c3108a6d00a6126c02740538e42134c38d871f08de2262002c4f90009013e07187ef0c4a0464366404d905e1eda024c65708d9011e281805d00aa0902022c74701a501062ce86ec807b00f45428638807f1a2433f83e710f900f631c8a1d05e610da01cc41d086d005e06680cf0949005630286d680270ab4292847d097a0abc462400f835a0002005c4330775001e0df84dd1181000602f8955000e00044f28093007e26cc01e800b13c2003c4f48385002a0cac4f383c51386040c0aa801309761f4407389dc802b003c4f4800b13c200fc4d9805f12aa001c01e8041148615244e3895d13ce039c25d89dc801f0ef4003400b807e26cc02f895500c6001c00089e5012600f4007808513d60e1c00589e701d20ef41e289e91386010408181550aca2b54413886701221544104821113be276c4ee82cd0496077c0f9826d1349002e0038071001e001c5c789a5072200044f2808513d60e1c02f8955001601144f4400b80be2554070803f1366028400a4007800e056c007816e800f001c00089e513c6002c2b28bbb03a20f3400b89e907a2274c0ac8788802f278c00089e505ca0e0c4e1800700720c740058565177607441e68439001e057c00b825713b600ec4ef828d02ca274a01dc3a10a3a27d200bc9e30002279417283831386001c01c831d001615945dd8337083207444f5843b08c2005c05a89d2802f00044f2815f177607441e68788801700044f289e31386001c1728383001600fc4d9810300d2024c01e800f1236049448c8201171a052c12d89e913a6277c56c89d5008e005c19b85d90a6205f44ed831b0d2210243c44017801e025c1818001002d00e601f89b3020600044f282e5070600f400785cb0b9e2eec5218337024a24641008b8d04b627a44e989df012e0c0c00bc89b0f5a1a44167851b05c1002e4e189e30002279401f89b3007a255401d801700162caa00bc039007e26cc4aa803b000e270c081800113ca278c172838300d2) (q (ReplayFast.packedGroup 6 0x20d4022800907d204dc43d80270f09011634c807b018a06d426f84f1080e0b9c453813b10de0b4442b4035907216f408c86e6802b046412a85a30b5615d427a882b028a01740048133044e2152003c171027a00d40048007008a1884536825f000e04f402286290b561e2c00a4035827a001c022862114da00d412a404594ce282a01ac13d000e005401a861f14cd00d61cc829b002b1ef415286e8801305c40048007002a012c022888d000a100c01a8ad7096901160048007002a012c277862109ea001401a80450eee2a2440c404589ea29cc54940358012001c00a84d31622064c02283ac8013013c012805102621de402580351036002400a881704ee209201ac05102621de423b819d04a600d42d040518ef2205c22e8a971035012e0258051027a1eac40a8007002a2c545338053032618840e185ad0851014e3b98007002a134c58a8a67113218840f485ad16e10146025804f90361cd456288248097012c3d880250ef2205c014801510ca2092025c007002a134c012805f08221d2c48a87ae8093012c02b804f0092017c02880050229014602b804f0092012c277862114da0e7402980508093012c0248057009e13bc3108a6d0aae126c222405380a6065c12c877480bf135c27580598c4229b4129806704a9015e025813d09de188c02b8535000a0b6202bc04b1732014a028c3ed0eb1012e3f583ed00921d7c029819710fa11cc3fb404980660014147402b800e05c2008c897002207844d44007800e00940154045890201141fa84570612020a003c007005500f637d82528057117c01e852310fe125c25184dd075a04e454f829508fe09145458423005500f622f887f092e137429380ed0a4e1484112833c806705c4012c005004a00661448018804b00cc1148a9f007a2a2c024844d00660a542418195086e132c012846903b9012621a81b3032900f61448027006608ac00c815d057500ce1228483090e14a4034402982e2001e22e81ed00520c24024842f08ba15ec022800d09e216542248007051200040a28474805311740f680490052127451a800910fe01ec062803d09be13c405b85df05120de40198431030e19c4025403d880a294a014c051134e21fc024845d014a11ec29284df036a116403d82ef044a090c49e80ad007a015c21b80d30051015e2788aae805310c4144802911ba027c1934051934e21fc024845d014a11ec292801d00a2131c29082ab036a01ec17782250512090c056800108620cd40698117128611d2028c9a7003e0074025c25114710126154849f0c31010e2408afa8083203c0e6876c807701dc4534037850e023201ac58f082a1cd200ac82909de188453688850dbd004644b80b903ce2762006c0110dae1b8c376800d0dce105c00a86f1006a1b7402080d707d611c4318846b07aa17a426083d7051a0f7a01ac6e3001a1b9c00886d707d600d4362808b152e1aea00ac03707e20c8c1978014806f00440208015804e00dc0088014806f003401386bb0dda1b9c19281a6801b003401380350d8a003404586dd0dda004436b86f10802010a006c6ed0d760c9400886d700760032008c6ed006a1b1401b86f10a520044373845d01a204c420c848900d21aec19280a080231bb423780350d8a03442a384f7046616942d880110d760a5443e808b048a064c36e808f024500de01a86c507ea0ba435d86ed0c9e00dc3738389050623fa01bc03708ba07b403d81b5177a0ec4529404788e6297a021c45d026100ee0cb86b0806b0af40b84033875a021a015c2ab048a11fc134402789e207c40b885270886137c170847f048a104a005c1f108fe06d402b4005800a117c005800509ce07c4013818700562a342828171048a169c109402b804e001427386130015009e005800509ce132c27e8027005611e40218b55077500ae00584fd000a195c039802b16aa099c5b983ba8057002c27e80270056001401a80310cae00cc27984cb09e213ec27381f108b612b45b5866b04060eec02c816900920f2a01ac03b006a010e27984cb09ce032456c807308f2099c135806c807713f426584e7077600d45aa8478806b13cc27884e713ee2efc0b587630796195c024402789e6002c18f832114a227dc32b80730c6a0f82005c00b000a07c401a84fb09fa0eec013803b040e193456d403b804e0a1c56d402789f60914103828700b201cc1648026806b11fc01a802b1142111c0f8800509ce00ec0ff8245008e010c14b8648808f07c425c844280870eb429b88050bce15643ea87c908561f3201dc1f109da00d401588a1088e062401d8373008607cc57f404383e200ac2738207014614f451782808077139c0948074806b001422f400b88fe07c4005803b008600d4273802b1142001453c8447084900d601a84e700560a0401d88a1164207c41db82cb0a15010e015803b114200d40f8803308420edc28580431642139c01581f1008d010e0f8803b005622842108033044100ee01a81f100a20ee412d834d087e0d2c025806500760b7c510811d0542175c08385650a5a05ec0be83a30f2e0f3a01dc4f309e213e402f80430666009c0b5803b0a660482021c07309e6139c1e58a510085017e1a5807309e6139c12d843900be0f2c528802704ce2d1c1d18533054205ec1e9820d1791017e27984cb09ce0ef4199802704ce) (ReplayFast.packedGroup 5 0xc0088525092e006422e801b08fe019c25e88a715ba03cc0608007007600bc52681930015006e145803b15ce020c008876b034a006429184970092001c26e84f100362374223845304dd006e19f803c8033125c2928b95036a006c22e800700220f742918049046a0a5c01d824705de1dac0418a3b05f6006200dc0490022006c016809b0182033c1d9887100121174031801500ca001c18883a7108d004623e852509e20f6c0084013894e0052008c5230022088c00984970a4a00c41618aef10122e54037403189e21494158401188fa1494278861708fa149424b845d000e00ec25e8015082e0044202806310e6016443c821f0012014c1f28198802311f42928497007612f41d7852307620c5c00a845d000e004c15482ad050a00c456c801103fa2b1401a403188fa149424b82ad0a460aa4142822d007612f41d783b1062e117400981f1034a004446e8034802711f4291803b092e1494278809508ba001c1438031002612f4202836b06ba12cc154822d04520a1400a81c7035e07c401a4031812a148c453822301e20e52012c3a70091006615f805c800700140458009052a0914012852908fe006404384bd046222ec22f84970896126401b850b16a2000c5528bbf006100de14a8037011b012414483b5029d021e12282950a52022c00c80270012036c220816b0766110c5588aa50ca600c614383fe802b00c40b84007800e0052020c00700810036003800c809b001c0264085800e04c2041c007017901fe0038ae280fb001c216407b800e103203bc007031501d6003823880e3001c3c8406d800e2ad2034c007102d019e003880480cb001c3414063800e1a5a02fc0070ed9017600387cc80b3001c3304057800e1dfa029c0070cd101460038812809f001c4194045800e1d4a01ec0070e5900d600387028063001c01a8009106200bc018883b052200143e14035811600c6003878d0062005411c819d000e15cc43e4031800e003408c82550b4616ac2ba88310ae6051452f814900122ad404e83f10df2010a017c007006200bc0ef80288063001c00a80270f1a15cc54b402f804e1e32015c02f003a00c410c4007808a00f401a80070056014a01ec00714ce188453684d3009e00f40288b1f00f900d6015803507da20b401eca670c4229b4003803c80a713bc3118035015614d2003c005000d014601a8aa70f05013e022803509de1884536825502321aaa022c05909dd00d6277862114da19bc0cd82550232018a00ac0350fae003400a81450116002200ac00d0b2e046452f8015047500d601a800d023201143eb8943042a002414b8525073d012e4e68048808b))) (q (q (ReplayFast.packedGroup 4 0x10dc01c841f00520edc51680408053009c00284e7003e008421b841b005205c41dd811b0a521e54169802a805313ec13e40218ce2068c08d818709fa0eea00fc027061e008400f800d02e2001402580291692015402083ba8097001400f8021001a2a3432b85bf00830fd4004801b002a076c0178119008e00c400a893f00822512014c01b061e007c006801503b6012c0148b3f0976018408b8047006224c411b8056808f011c01a4029861e117423d801b005201b4029806100bf045c52f405d802a25f44ad848900e1014e0058052809700341d280290232012a029c17315ca01aa025c06d0036297a013c02707ea00143b58007000a0fd41f185590b56014c02b804b00bd014e1f18890809f242c02b4027804e0014024c01b022e01d452f40278092006c0134049800a0eec17c801b00ed011603d891d0e6617ca020c3310081010e0018170807b00f41ac803480772a5c02f403786560122018c079009100be1e6834280130fc4004402d89e60022014c3f50085009e54b80068037009c0348067002a1dd408b801b09ea11740408085065e182c2334027800e01f456280148037002c1f6804e80330bec024401182320032005c0270016021400a84190052001c041807511cd003e0cb800f0089002e22e800b000e020c0d8802e8017) (ReplayFast.packedGroup 3 0x3c3ba847b006611741dd8015003a13f4144800b077a0f0c2428b35000201341a080090512003449588e5004602dc1fc839300a1007606280d9158601ac04682730259005600783bb0eea00141e28015018a2b0c035808c802b022400e8a2d06820232007c00f00b600cc5b2400f801e00cc036801b00bd003e22e808508f6006c1db8117000a0c242af800d051200cc00a81f7037a011c018800f12a5005e03f803c800b009c002800d003e0c241838511015e005c010802d005e0f8200bc00b01320304067845d00c6019402c801707660214012803100b9008601f8026803f009c23d800509ce009c00f8021001a)) (q (ReplayFast.packedGroup 2 0xd2004c1710012002c489800100060122005c0010036004c00340098002010c003801b00760064008804f12160112000c005001e1dd423d803308ba000421a8511051201cc17c8171076a150416d81bf11ba005a000c45d006611ec005800f0eea00141dd8501003a00041a0808d00d605cc5814001800a) (ReplayFast.packedGroup 1 0x8600040d28005051205c40018001001a002400380831256254c01880370122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23982 : (runProg 6 (evenMask 217) (s23982,get4 s23982 0) p23982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s23982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5731,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1125,(R Z7754 u28 28),Z1125,Z1125⟩,(R Z2423 u43 43),Z3783⟩,⟨⟨Z166,Z6148,Z166,Z166⟩,Z1393,(R u126 Z2815 126),(R Z4540 u117 117)⟩,⟨⟨Z387,(R Z6536 u28 28),Z387,Z387⟩,(R Z1738 u42 42),(R u126 Z3202 126),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u65 Z840 65),Z6885,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),Z3517,Z5298⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5830 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1161 71),(R u121 Z2547 121),Z3859⟩,⟨⟨Z270,Z6240,Z270,Z270⟩,(R u29 Z1568 29),Z2868,(R Z4718 u117 117)⟩,⟨⟨Z514,Z6652,Z514,Z514⟩,(R u107 Z1808 107),Z3259,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z909,Z6920,Z909,Z909⟩,(R u71 Z2023 71),Z3568,(R Z5453 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5968,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u120 Z1212 120),(R Z2635 u52 52),Z3881⟩,⟨⟨(R u71 Z318 71),Z6368,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u57 Z2940 57),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R Z651 u93 93),Z6740,(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1921 u117 117),Z3341,(R Z5182 u84 84)⟩,⟨⟨Z969,Z7158,Z969,Z969⟩,(R u108 (R u107 Z2222 107) 108),Z3620,Z5502⟩⟩,⟨⟨⟨Z87,Z6048,Z87,Z87⟩,Z1368,Z2722,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u7 Z335 7),Z6452,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u1 Z1663 1),(R u121 Z3057 121),(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R u71 Z742 71),Z6832,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1956,Z3390,(R Z5257 u100 100)⟩,⟨⟨Z1077,(R Z7589 u28 28),Z1077,Z1077⟩,(R Z2347 u105 105),Z3689,(R Z5681 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5739 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1129,Z7803,Z1129,Z1129⟩,Z2441,Z3803⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z6180,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z2836,Z4632⟩,⟨⟨(R u65 Z415 65),(R Z6560 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u106 Z1755 106),(R u126 Z3209 126),(R Z5091 u84 84)⟩,⟨⟨(R u65 Z849 65),Z6890,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),Z3524,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5837 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1169 71),(R (R Z2581 u52 52) u58 58),Z3863⟩,⟨⟨(R Z295 u78 78),(R Z6256 u28 28),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1588,(R u120 Z2908 120),(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨(R u107 Z535 107),Z6680,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1825,(R u126 (R u120 Z3305 120) 126),(R Z5142 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6982 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2048,Z3579,(R Z5481 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5988,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1228 120),(R u116 Z2644 116),(R (R Z4033 u76 76) u117 117)⟩,⟨⟨(R u71 Z322 71),Z6392,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u80 Z1638 80),(R u121 Z2957 121),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z6756,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,Z1925,Z3355,Z5211⟩,⟨⟨Z982,Z7265,Z982,Z982⟩,(R u107 Z2234 107),Z3642,(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6064 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1373,(R Z2741 u61 61),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z341 7),Z6468,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1678 1),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4893 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z6842 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1963,Z3427,Z5263⟩,⟨⟨Z1083,(R Z7594 u28 28),Z1083,Z1083⟩,(R u62 (R u14 Z2358 14) 62),Z3733,(R Z5686 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5749 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1139 7),(R (R (R Z2477 u16 16) u44 44) u64 64),Z3821⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6196 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z2848 u56 56),Z4646⟩,⟨⟨(R u65 Z427 65),Z6580,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1761 u100 100),Z3229,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),Z6894,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2010 71),Z3534,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1175 71),(R u116 Z2590 116),Z3873⟩,⟨⟨(R u7 Z302 7),Z6272,(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1600 u93 93),(R u120 Z2914 120),(R (R (R Z4766 u76 76) u84 84) u124 124)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z6717,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,Z1879,Z3321,(R Z5167 u84 84)⟩,⟨⟨Z938,(R Z6996 u28 28),Z938,Z938⟩,(R u120 Z2072 120),Z3596,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6004,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1282 u90 90) u93 93),(R u116 Z2648 116),(R Z4121 u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z6412 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1643,(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u7 Z720 7),Z6795,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1931,Z3373,(R Z5218 u117 117)⟩,⟨⟨(R u29 Z1041 29),Z7278,(R u29 Z1041 29),(R u29 Z1041 29)⟩,Z2310,Z3649,(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1379,(R u62 Z2780 62),(R Z4356 u117 117)⟩,⟨⟨(R u71 Z363 71),Z6492,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1698 65),(R u126 (R u121 Z3151 121) 126),(R (R Z4903 u76 76) u124 124)⟩,⟨⟨(R (R u80 (R (R Z807 u76 76) u78 78) 80) u112 112),Z6848,(R (R u80 (R (R Z807 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z807 u76 76) u78 78) 80) u112 112)⟩,Z1973,Z3451,(R Z5285 u112 112)⟩,⟨⟨Z1104,(R Z7696 u28 28),Z1104,Z1104⟩,(R u126 (R u106 Z2380 106) 126),Z3757,(R Z5697 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5824 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1146 7),(R u57 Z2518 57),Z3830⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6212,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u29 Z1554 29),(R u120 Z2857 120),(R Z4688 u124 124)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z6628,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R Z1789 u43 43),(R (R Z3235 u61 61) u64 64),(R (R Z5130 u84 84) u100 100)⟩,⟨⟨Z877,Z6900,Z877,Z877⟩,(R u71 Z2018 71),Z3550,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5862 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1205 u56 56),Z2613,Z3877⟩,⟨⟨(R u7 Z314 7),Z6352,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1604,(R u120 (R u116 Z2922 116) 120),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u29 Z615 29),Z6723,(R u29 Z615 29),(R u29 Z615 29)⟩,Z1895,Z3328,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R Z964 u84 84),Z7145,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u108 (R u106 Z2177 106) 108),Z3613,(R Z5493 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6028,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2659,(R Z4131 u84 84)⟩,⟨⟨(R u71 Z331 71),Z6428,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1650,(R u57 Z3029 57),(R Z4877 u76 76)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6819 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1950,Z3384,(R (R Z5251 u100 100) u112 112)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z7512 u28 28),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2336,Z3665,(R Z5649 u117 117)⟩⟩,⟨⟨⟨Z161,Z6120,Z161,Z161⟩,Z1389,(R u62 Z2792 62),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u71 Z367 71),Z6512,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1712,(R u126 Z3195 126),(R Z5065 u84 84)⟩,⟨⟨Z811,Z6858,Z811,Z811⟩,Z1977,Z3501,(R Z5290 u124 124)⟩,⟨⟨Z1114,(R Z7741 u28 28),Z1114,Z1114⟩,Z2404,Z3775,(R (R Z5704 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5732 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1126,Z7769,Z1126,Z1126⟩,Z2425,Z3784⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z6152,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u126 Z2816 126),(R Z4548 u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z6544 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u106 Z1743 106),(R u126 Z3203 126),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u65 Z843 65),Z6887,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),Z3519,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5831,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1163 71),(R u121 Z2548 121),Z3860⟩,⟨⟨Z285,Z6244,Z285,Z285⟩,(R u29 Z1569 29),Z2869,(R Z4720 u117 117)⟩,⟨⟨(R Z515 u43 43),Z6656,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1814 u100 100),Z3260,(R (R Z5137 u84 84) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6949 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2024,Z3569,Z5458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5976,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u120 Z1217 120),(R u116 Z2640 116),Z3882⟩,⟨⟨(R u71 Z319 71),Z6376,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1634,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4832 u76 76)⟩,⟨⟨(R u14 Z657 14),Z6741,(R u14 Z657 14),(R u14 Z657 14)⟩,(R Z1922 u117 117),Z3351,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z971,(R Z7217 u28 28),Z971,Z971⟩,(R u108 (R u107 Z2223 107) 108),Z3632,(R (R Z5504 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1369,Z2731,Z4212⟩,⟨⟨(R u7 Z337 7),(R Z6456 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1666 1),(R u121 (R u107 Z3058 107) 121),(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨⟨(R u71 Z745 71),Z6834,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1957,Z3422,Z5260⟩,⟨⟨Z1079,(R Z7590 u28 28),Z1079,Z1079⟩,Z2348,Z3690,(R Z5682 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5741 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1132 7),(R u107 Z2444 107),Z3805⟩,⟨⟨Z194,Z6184,Z194,Z194⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z2838,(R Z4636 u117 117)⟩,⟨⟨(R u65 Z418 65),(R Z6568 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u106 Z1756 106),(R u126 (R Z3210 u122 122) 126),(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z6891 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1996 7),Z3525,Z5306⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5841 u112 112) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1171 71),(R (R Z2582 u52 52) u58 58),Z3864⟩,⟨⟨Z296,Z6260,Z296,Z296⟩,Z1589,(R u120 (R u116 Z2910 116) 120),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u107 Z538 107),Z6688,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1831,Z3318,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6993 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2053 u56 56),Z3589,Z5482⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5992 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1229 u84 84),(R u116 Z2645 116),(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u71 Z324 71),Z6400,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1639,(R u121 Z2958 121),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨Z705,Z6757,Z705,Z705⟩,Z1926,Z3357,Z5214⟩,⟨⟨Z1023,Z7266,Z1023,Z1023⟩,(R u107 (R Z2241 u105 105) 107),Z3644,(R Z5597 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1375,(R Z2744 u61 61),Z4250⟩,⟨⟨(R u7 Z344 7),Z6472,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1689 65),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4896 u76 76) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z6843 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1965,Z3428,(R Z5264 u117 117)⟩,⟨⟨Z1088,(R Z7596 u28 28),Z1088,Z1088⟩,(R u62 Z2362 62),Z3753,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5752 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1141 7),(R (R (R Z2480 u16 16) u44 44) u64 64),Z3823⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z6200,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z2849 u56 56),Z4648⟩,⟨⟨(R u65 Z430 65),Z6584,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1765,Z3231,(R Z5101 u84 84)⟩,⟨⟨Z864,Z6895,Z864,Z864⟩,(R u71 Z2012 71),Z3545,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5852 u112 112) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1177,Z2596,Z3874⟩,⟨⟨(R u7 Z304 7),Z6276,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1601 u93 93),(R u120 (R u116 Z2916 116) 120),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z599,Z6719,Z599,Z599⟩,Z1885,Z3322,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨Z940,(R Z7097 u28 28),Z940,Z940⟩,(R (R Z2078 u100 100) u112 112),Z3609,Z5487⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u116 Z2649 116),(R Z4122 u84 84)⟩,⟨⟨(R u71 Z328 71),Z6416,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u80 Z1644 80),(R u57 Z3019 57),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z6796 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1935,Z3375,(R Z5220 u124 124)⟩,⟨⟨Z1046,(R Z7322 u28 28),Z1046,Z1046⟩,Z2313,Z3651,Z5631⟩⟩,⟨⟨⟨Z141,Z6092,Z141,Z141⟩,Z1384,(R u62 Z2781 62),Z4367⟩,⟨⟨(R u71 Z364 71),(R Z6496 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1701 65),(R u126 (R u121 Z3156 121) 126),(R Z5058 u84 84)⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u112 112),Z6849,(R (R u80 (R Z808 u78 78) 80) u112 112),(R (R u80 (R Z808 u78 78) 80) u112 112)⟩,Z1974,Z3454,Z5286⟩,⟨⟨Z1105,Z7705,Z1105,Z1105⟩,(R u126 Z2382 126),Z3760,(R (R Z5700 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5826 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1148 7),(R u121 Z2535 121),Z3833⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6216,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u29 Z1557 29),(R u120 Z2858 120),Z4707⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z6632,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,(R Z1790 u43 43),Z3256,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨⟨(R u26 Z879 26),Z6909,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u71 Z2019 71),Z3563,(R (R Z5447 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5871 u117 117) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1206 u56 56),Z2630,Z3878⟩,⟨⟨(R u7 Z315 7),Z6356,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1605 u93 93),(R u120 (R u116 Z2923 116) 120),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6725,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,Z1897,Z3333,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨(R Z966 u84 84),Z7146,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3615,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6032,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1341,Z2665,(R Z4171 u84 84)⟩,⟨⟨(R u71 Z332 71),Z6432,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u80 Z1652 80),(R u57 Z3031 57),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6824,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1951,Z3385,(R Z5252 u100 100)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z7568 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R Z2342 u105 105),Z3668,(R (R Z5656 u100 100) u112 112)⟩⟩,⟨⟨⟨Z162,Z6124,Z162,Z162⟩,Z1390,(R u126 (R u120 Z2809 120) 126),Z4524⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6516,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1724,(R u126 Z3197 126),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u1 Z814 1),Z6869,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3503,(R Z5292 u112 112)⟩,⟨⟨Z1118,(R Z7742 u28 28),Z1118,Z1118⟩,Z2411,Z3776,(R (R Z5707 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5736 u112 112) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1127,Z7771,Z1127,Z1127⟩,(R Z2427 u43 43),Z3787⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z6168,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R u126 Z2818 126),(R Z4624 u112 112)⟩,⟨⟨(R u1 Z392 1),(R Z6548 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1744,(R u126 Z3207 126),(R Z5072 u84 84)⟩,⟨⟨(R u65 Z845 65),Z6888,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),Z3521,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5833 u117 117) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1165 71),(R Z2556 u117 117),Z3861⟩,⟨⟨Z289,Z6248,Z289,Z289⟩,Z1578,(R Z2877 u117 117),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R Z517 u43 43),Z6664,(R Z517 u43 43),(R Z517 u43 43)⟩,Z1819,(R u126 (R u120 Z3292 120) 126),(R Z5140 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6961 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2030,Z3570,(R Z5460 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5980,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u120 Z1223 120),(R u116 Z2642 116),Z3883⟩,⟨⟨(R u71 Z320 71),Z6380,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u80 Z1635 80),(R u121 Z2954 121),(R (R Z4836 u76 76) u124 124)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z6742,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,(R Z1923 u117 117),Z3352,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩,⟨⟨Z973,(R Z7252 u28 28),Z973,Z973⟩,(R u108 (R u107 Z2224 107) 108),Z3633,(R Z5505 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1370,Z2735,(R Z4240 u117 117)⟩,⟨⟨(R u7 Z338 7),Z6460,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1672 1),(R u121 Z3059 121),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z6840 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1961,Z3424,(R Z5261 u112 112)⟩,⟨⟨Z1080,(R Z7591 u28 28),Z1080,Z1080⟩,(R u62 Z2351 62),Z3691,(R (R Z5683 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5742,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1135 7),(R u107 Z2446 107),Z3806⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z6188,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u29 Z1461 29),Z2839,(R Z4644 u124 124)⟩,⟨⟨(R u65 Z421 65),Z6572,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1757,Z3211,(R Z5096 u84 84)⟩,⟨⟨(R u65 Z853 65),Z6892,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1997 7),Z3527,(R (R Z5308 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5842 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1172 71),(R (R Z2586 u52 52) u58 58),Z3866⟩,⟨⟨(R Z297 u78 78),Z6264,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1597,(R u120 (R u116 Z2911 116) 120),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R Z540 u76 76),Z6708,(R Z540 u76 76),(R Z540 u76 76)⟩,(R (R Z1844 u44 44) u52 52),Z3319,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z926,(R Z6994 u28 28),Z926,Z926⟩,(R Z2055 u56 56),Z3591,Z5483⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5996,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1276 121),(R u116 Z2646 116),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u71 Z325 71),Z6404,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u80 Z1640 80),(R u121 Z2960 121),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u7 Z716 7),Z6759,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1927,Z3359,(R Z5215 u112 112)⟩,⟨⟨(R u29 Z1032 29),Z7267,(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2295,Z3645,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6076,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1376,Z2772,Z4319⟩,⟨⟨(R u71 Z361 71),Z6476,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1692 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨(R u80 (R (R Z805 u76 76) u78 78) 80),(R Z6845 u28 28),(R u80 (R (R Z805 u76 76) u78 78) 80),(R u80 (R (R Z805 u76 76) u78 78) 80)⟩,Z1971,Z3430,(R Z5266 u124 124)⟩,⟨⟨(R Z1101 u30 30),(R Z7633 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u62 (R u14 Z2364 14) 62),Z3754,(R (R Z5692 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5817 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1143 7),(R u57 Z2509 57),Z3824⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6204,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 Z1541 126),(R Z2850 u56 56),(R Z4655 u112 112)⟩,⟨⟨(R Z436 u105 105),Z6592,(R Z436 u105 105),(R Z436 u105 105)⟩,(R Z1787 u43 43),(R (R Z3233 u61 61) u64 64),(R Z5119 u84 84)⟩,⟨⟨(R u26 Z866 26),Z6896,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u71 Z2013 71),Z3546,Z5435⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5858 u117 117) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1182,(R u116 Z2602 116),Z3875⟩,⟨⟨(R u7 Z306 7),Z6284,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1602 u93 93),(R u120 (R u116 Z2917 116) 120),(R Z4773 u76 76)⟩,⟨⟨(R u29 (R u14 Z602 14) 29),Z6720,(R u29 (R u14 Z602 14) 29),(R u29 (R u14 Z602 14) 29)⟩,Z1893,Z3323,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨Z942,(R Z7132 u28 28),Z942,Z942⟩,(R u108 (R u106 Z2173 106) 108),Z3610,(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6012,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2655,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z329 71),Z6420,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u80 Z1646 80),(R u57 Z3020 57),(R (R Z4848 u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z6808 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1936,Z3380,(R Z5247 u100 100)⟩,⟨⟨(R Z1070 u93 93),(R Z7491 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R Z2316 u61 61),Z3656,(R (R Z5636 u112 112) u124 124)⟩⟩,⟨⟨⟨Z159,Z6100,Z159,Z159⟩,Z1386,(R u62 Z2789 62),(R Z4472 u100 100)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6500,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u65 Z1704 65),(R u62 Z3191 62),(R Z5060 u84 84)⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),Z6851,(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,Z1975,Z3456,Z5287⟩,⟨⟨Z1108,Z7707,Z1108,Z1108⟩,(R u126 (R u106 Z2391 106) 126),Z3762,(R Z5701 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5827,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1149 7),(R u121 Z2541 121),Z3854⟩,⟨⟨Z247,Z6224,Z247,Z247⟩,Z1563,(R u120 Z2859 120),(R (R Z4714 u117 117) u124 124)⟩,⟨⟨Z493,Z6636,Z493,Z493⟩,(R Z1791 u43 43),Z3257,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨(R u26 Z882 26),Z6911,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2021 71),Z3564,(R Z5448 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1207 u56 56),Z2632,Z3879⟩,⟨⟨(R u7 Z316 7),Z6360,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1606,(R u120 Z2928 120),(R Z4807 u76 76)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6726,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,Z1919,Z3335,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨⟨(R Z967 u84 84),Z7147,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u108 (R u107 Z2220 107) 108),Z3616,Z5498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,(R u120 (R u116 Z2693 116) 120),(R Z4172 u84 84)⟩,⟨⟨(R u71 Z333 71),Z6440,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1654,(R u121 Z3055 121),(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6829 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1954,Z3386,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z7578 u28 28),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R Z2344 u105 105),Z3670,(R (R Z5659 u100 100) u117 117)⟩⟩,⟨⟨⟨Z163,Z6136,Z163,Z163⟩,Z1391,(R u126 (R u120 Z2812 120) 126),(R Z4528 u112 112)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6524,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R Z1734 u42 42),(R u126 Z3198 126),(R Z5067 u84 84)⟩,⟨⟨(R u1 Z817 1),Z6877,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1984 7),Z3505,(R (R Z5294 u112 112) u117 117)⟩,⟨⟨Z1123,(R Z7743 u28 28),Z1123,Z1123⟩,Z2415,Z3778,(R Z5725 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5737 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1128,Z7777,Z1128,Z1128⟩,(R u107 Z2439 107),Z3801⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z6172,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),Z2825,Z4630⟩,⟨⟨(R u1 Z398 1),(R Z6552 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u106 Z1746 106),(R u126 Z3208 126),(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u65 Z847 65),Z6889,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),Z3522,Z5302⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5834 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1167 71),Z2560,Z3862⟩,⟨⟨(R Z294 u78 78),Z6252,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1586,(R u120 (R u116 Z2905 116) 120),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R Z519 u43 43),Z6672,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1822,(R u126 Z3294 126),(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z6972 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2041,Z3575,Z5463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u120 Z1224 120),(R u116 Z2643 116),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z321 71),Z6384,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1637,(R u121 Z2955 121),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z6743,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,Z1924,Z3353,(R (R Z5189 u84 84) u117 117)⟩,⟨⟨Z976,(R Z7254 u28 28),Z976,Z976⟩,(R u107 Z2233 107),Z3641,(R Z5590 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1372,(R Z2740 u61 61),(R Z4246 u124 124)⟩,⟨⟨(R u7 Z340 7),Z6464,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1677 1),(R u121 (R u107 Z3060 107) 121),(R (R Z4892 u76 76) u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z6841 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1962,Z3425,Z5262⟩,⟨⟨Z1082,(R Z7592 u28 28),Z1082,Z1082⟩,(R u62 Z2356 62),Z3696,(R (R Z5685 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5748 u117 117) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1137 7),(R Z2451 u112 112),Z3818⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z6192,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z2842,Z4645⟩,⟨⟨(R u65 Z424 65),Z6576,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u106 Z1758 106),Z3228,(R Z5097 u84 84)⟩,⟨⟨(R u65 Z854 65),Z6893,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2007 71),Z3531,(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5845 u112 112) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1174 71),(R u116 Z2589 116),Z3868⟩,⟨⟨(R Z298 u78 78),Z6268,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1598,(R u120 Z2913 120),(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨Z548,Z6713,Z548,Z548⟩,Z1871,Z3320,(R Z5147 u84 84)⟩,⟨⟨Z935,(R Z6995 u28 28),Z935,Z935⟩,(R u120 Z2059 120),Z3593,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6000,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1277 121),(R u116 Z2647 116),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u71 Z326 71),Z6408,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u80 Z1642 80),(R u121 Z2962 121),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u7 Z719 7),Z6794,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1928,Z3372,Z5216⟩,⟨⟨(R u29 Z1038 29),Z7273,(R u29 Z1038 29),(R u29 Z1038 29)⟩,Z2304,Z3647,Z5627⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1378,(R u62 Z2777 62),(R Z4354 u117 117)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6484,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u65 Z1695 65),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R (R u80 (R (R Z806 u76 76) u78 78) 80) u112 112),(R Z6847 u28 28),(R (R u80 (R (R Z806 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z806 u76 76) u78 78) 80) u112 112)⟩,Z1972,Z3433,Z5267⟩,⟨⟨Z1103,(R Z7691 u28 28),Z1103,Z1103⟩,(R u62 (R u14 Z2368 14) 62),Z3756,(R (R Z5696 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5821 u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1145 7),(R u57 Z2512 57),Z3825⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6208,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1553,(R u120 Z2856 120),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z440,Z6600,Z440,Z440⟩,Z1788,(R (R Z3234 u61 61) u64 64),(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R u26 Z875 26),Z6898,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u71 Z2016 71),Z3547,(R Z5439 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5859 u117 117),Z35,Z35⟩,Z1203,(R Z2611 u122 122),Z3876⟩,⟨⟨(R u7 Z308 7),Z6292,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1603 u93 93),(R u120 (R u116 Z2921 116) 120),(R Z4778 u76 76)⟩,⟨⟨(R u29 (R u14 Z609 14) 29),(R Z6721 u28 28),(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,Z1894,Z3326,(R Z5171 u84 84)⟩,⟨⟨Z943,(R Z7134 u28 28),Z943,Z943⟩,(R u108 (R u106 Z2175 106) 108),Z3611,(R (R Z5492 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2658,(R Z4124 u84 84)⟩,⟨⟨(R u71 Z330 71),Z6424,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u80 Z1649 80),(R u57 Z3022 57),(R (R Z4857 u76 76) u124 124)⟩,⟨⟨(R u7 Z725 7),Z6818,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1937,Z3382,(R Z5250 u100 100)⟩,⟨⟨(R Z1072 u117 117),(R Z7502 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2319 u61 61),Z3663,(R Z5641 u124 124)⟩⟩,⟨⟨⟨Z160,Z6108,Z160,Z160⟩,Z1388,(R u62 Z2790 62),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R u71 Z366 71),Z6508,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1706 u105 105),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z5062 u84 84)⟩,⟨⟨(R (R u80 (R (R Z810 u76 76) u78 78) 80) u112 112),Z6857,(R (R u80 (R (R Z810 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z810 u76 76) u78 78) 80) u112 112)⟩,Z1976,Z3498,(R Z5288 u117 117)⟩,⟨⟨Z1113,Z7713,Z1113,Z1113⟩,Z2401,Z3763,(R (R (R Z5703 u100 100) u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5828 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1158 71),(R u121 Z2542 121),Z3858⟩,⟨⟨(R u14 Z267 14),Z6232,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u29 Z1566 29),(R u120 Z2860 120),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨Z499,Z6644,Z499,Z499⟩,(R u107 Z1805 107),Z3258,(R (R (R Z5134 u84 84) u100 100) u117 117)⟩,⟨⟨Z897,Z6912,Z897,Z897⟩,(R u71 Z2022 71),Z3566,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5964,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1208 u56 56),(R Z2634 u52 52),Z3880⟩,⟨⟨(R u7 Z317 7),(R Z6364 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2939 57),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z6736,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R Z1920 u117 117),Z3339,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R Z968 u84 84),Z7153,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u108 (R u107 Z2221 107) 108),Z3619,(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1363 u25 25) u28 28),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z334,Z6448,Z334,Z334⟩,Z1659,(R u121 (R u107 Z3056 107) 121),(R Z4882 u76 76)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6831,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1955,Z3388,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z1076,(R Z7588 u28 28),Z1076,Z1076⟩,(R Z2346 u105 105),Z3675,(R (R Z5661 u100 100) u124 124)⟩⟩,⟨⟨⟨Z164,Z6144,Z164,Z164⟩,Z1392,(R u126 (R u120 Z2813 120) 126),Z4536⟩,⟨⟨(R u71 Z370 71),Z6532,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1735,(R u126 Z3199 126),(R Z5068 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6884,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1986 7),Z3506,(R (R Z5296 u112 112) u124 124)⟩,⟨⟨Z1124,(R Z7749 u28 28),Z1124,Z1124⟩,Z2417,Z3780,(R Z5730 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23982 ok23982)
