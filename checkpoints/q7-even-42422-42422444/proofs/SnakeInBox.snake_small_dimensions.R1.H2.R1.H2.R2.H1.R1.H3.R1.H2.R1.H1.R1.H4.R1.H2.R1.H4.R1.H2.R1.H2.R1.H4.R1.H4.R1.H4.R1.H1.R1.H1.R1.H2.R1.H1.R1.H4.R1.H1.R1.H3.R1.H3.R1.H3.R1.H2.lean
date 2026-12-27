import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s22170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879282807177260) (lf 90117) (lf 90117)) (node (lf 101717107957927) (lf 9150621013826612281444) (lf 101717107957927) (lf 101717107957927)) (lf 9224371956382669815962) (lf 3522871)) (node (node (lf 1812111379) (lf 9150548930943806783542) (lf 1812111379) (lf 1812111379)) (node (lf 117111478853827) (lf 999913474338046032) (lf 117111478853827) (lf 117111478853827)) (lf 7449927751) (lf 3482023)) (node (node (lf 119857237680274) (lf 105560230428736) (lf 119857237680274) (lf 119857237680274)) (node (lf 58829979623499) (lf 936853186433122330) (lf 58829979623499) (lf 58829979623499)) (lf 7584194641) (lf 981890277923356683)) (node (node (lf 1400875) (lf 1035944469373550668) (lf 1400875) (lf 1400875)) (node (lf 990910679573217428) (lf 936856486981271620) (lf 990910679573217428) (lf 990910679573217428)) (lf 1711431637323710524) (lf 8486403079600620503068))) (node (node (node (lf 872488965) (lf 8412697176895033917484) (lf 872488965) (lf 872488965)) (node (lf 2039993) (lf 76973665943564) (lf 2039993) (lf 2039993)) (lf 1826911) (lf 3342661)) (node (node (lf 10182981046450943836164) (lf 981890277923356730) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98530627489893313900199942) (lf 972881982244192264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584145481) (lf 3416479)) (node (node (lf 86321998758028) (lf 981890278997311552) (lf 86321998758028) (lf 86321998758028)) (node (lf 100344827939109294114947084) (lf 8781397866791225835556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 974947) (lf 1117009263874179083)) (node (node (lf 130304007577765) (lf 131948912394316) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 999913479236993104) (lf 119311441649815) (lf 119311441649815)) (lf 3195139) (lf 8855401011470265925660))) (node (node (node (lf 7231862348606289805445) (lf 1080963973643714614) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 175926223011888) (lf 138001058578458) (lf 175926223011888) (lf 175926223011888)) (lf 6376005665) (lf 3375445)) (node (node (lf 14295474325) (lf 136347495530554) (lf 14295474325) (lf 14295474325)) (node (lf 48933703852103) (lf 936849886958714892) (lf 48933703852103) (lf 48933703852103)) (lf 13355938164705535475754) (lf 954848888546885643)) (node (node (lf 3422904355) (lf 109958276939848) (lf 3422904355) (lf 3422904355)) (node (lf 7583965261) (lf 891817190964641830) (lf 7583965261) (lf 7583965261)) (lf 1126035161941164210) (lf 774704901707366428)) (node (node (lf 1450033) (lf 1035944469642133588) (lf 1450033) (lf 1450033)) (lf 66526426882121) (lf 3244301) (lf 9150666010240467468316))) (node (node (node (lf 81000833945388945089052676) (lf 954863182198439990) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14161584323) (lf 936845487368699952) (lf 14161584323) (lf 14161584323)) (lf 15504007331) (lf 3514795)) (node (node (lf 14563844233) (lf 136347495776314) (lf 14563844233) (lf 14563844233)) (node (lf 119310502125765) (lf 828753600967917590) (lf 119310502125765) (lf 119310502125765)) (lf 16175177901) (lf 100062672109579)) (node (node (lf 125905692565637) (lf 8486484168583169130568) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698602707) (lf 999900284157935664) (lf 14698602707) (lf 14698602707)) (lf 16712130743) (lf 963856087936090140)) (node (node (lf 1466531) (lf 9150621006130030886998) (lf 1466531) (lf 1466531)) (lf 1794139) (lf 3375389) (lf 7822284272944942678060)))) (node (node (node (node (lf 548875) (lf 1080958476085723180) (lf 548875) (lf 548875)) (node (lf 9076653869361651925158) (lf 1080990361923174502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241869901) (lf 3473723)) (node (node (lf 10134659219) (lf 9150566945342316298294) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853765) (lf 8781388844198808289288) (lf 117111478853765) (lf 117111478853765)) (lf 61029808136231) (lf 3506547)) (node (node (lf 18143888236557) (lf 8486457142587358347328) (lf 18143888236557) (lf 18143888236557)) (node (lf 1786059) (lf 936845484885409824) (lf 1786059) (lf 1786059)) (lf 141303419363505) (lf 1080969471201902603)) (node (node (lf 1417261) (lf 1035945568885194828) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1071965575314260038) (lf 1761367) (lf 1761367)) (lf 2105581) (lf 981870486714155036))) (node (node (node (lf 4630618117) (lf 1026915280154820652) (lf 4630618117) (lf 4630618117)) (node (lf 1414163272302936090) (lf 792710508083281932) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 778319) (lf 3260743)) (node (node (lf 14295408787) (lf 1116998268757737530) (lf 14295408787) (lf 14295408787)) (node (lf 127008023060679) (lf 6272586616372495335436) (lf 127008023060679) (lf 127008023060679)) (lf 8121098341) (lf 3539325)) (node (node (lf 120956816359564) (lf 1026926275271098432) (lf 120956816359564) (lf 120956816359564)) (node (lf 5436465223) (lf 7969903257133114802212) (lf 5436465223) (lf 5436465223)) (lf 679987) (lf 1035947767908483083)) (node (node (lf 1062944631225090188) (lf 8412679184486756958292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 7969930296323065118788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935) (lf 981870487788011548))) (node (node (node (lf 581639) (lf 7896071254737473241142) (lf 581639) (lf 581639)) (node (lf 106115691389105) (lf 1130534358689366042) (lf 106115691389105) (lf 106115691389105)) (lf 1585318752055656480) (lf 3490133)) (node (node (lf 10256777031044682629126) (lf 1035945568885194810) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4899528713) (lf 1071961174314958860) (lf 4899528713) (lf 4899528713)) (lf 1941613) (lf 1080949679992307723)) (node (node (lf 15235063971) (lf 8412670170690432434248) (lf 15235063971) (lf 15235063971)) (node (lf 1712328) (lf 7453376409769309945894) (lf 1712328) (lf 1712328)) (lf 2023543) (lf 8412490002516081475612)) (node (node (lf 4362477585) (lf 1117009263874359380) (lf 4362477585) (lf 4362477585)) (lf 8120901705) (lf 3244303) (lf 8412535047308448284716))) (node (node (node (lf 11543879812) (lf 1080963973643862070) (lf 11543879812) (lf 11543879812)) (node (lf 15235342531) (lf 138001998397510) (lf 15235342531) (lf 15235342531)) (lf 6778806341) (lf 3457381)) (node (node (lf 118759605059732) (lf 7896107289032050409536) (lf 118759605059732) (lf 118759605059732)) (node (lf 119310502125705) (lf 936849887629803542) (lf 119310502125705) (lf 119310502125705)) (lf 7584211047) (lf 109955995090955)) (node (node (lf 3691307043) (lf 1026930673317609544) (lf 3691307043) (lf 3691307043)) (node (lf 14698569875) (lf 1071961176730878000) (lf 14698569875) (lf 14698569875)) (lf 2039929) (lf 1116978477548388380)) (node (node (lf 12416606373) (lf 8486529214475047567450) (lf 12416606373) (lf 12416606373)) (lf 12765570287955624935450) (lf 3522845) (lf 864785693569187884)))) (node (node (node (node (lf 1204357) (lf 8486457131592242069548) (lf 1204357) (lf 1204357)) (node (lf 12953526455) (lf 16845881461) (lf 12953526455) (lf 12953526455)) (lf 761885) (lf 3375425)) (node (node (lf 10403111059) (lf 9150611981338590085174) (lf 10403111059) (lf 10403111059)) (node (lf 954873085387358340) (lf 8781442887394336833544) (lf 954873085387358340) (lf 954873085387358340)) (lf 1108016365720846534) (lf 3424633)) (node (node (lf 33537319477261) (lf 8043744292016778559552) (lf 33537319477261) (lf 33537319477261)) (node (lf 44535388921869) (lf 122058139484192) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919390896) (lf 109958276907019)) (node (node (lf 24741897609229) (lf 1117012562409111628) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470487) (lf 1071978769453793374) (lf 52232641470487) (lf 52232641470487)) (lf 210014640652382) (lf 1116978477548535836))) (node (node (node (lf 11074084997) (lf 9150620983040286703660) (lf 11074084997) (lf 11074084997)) (node (lf 4094124077) (lf 1130522263121756172) (lf 4094124077) (lf 4094124077)) (lf 14967062742) (lf 3195211)) (node (node (lf 10537312389) (lf 1026930672914726970) (lf 10537312389) (lf 10537312389)) (node (lf 1035945575462789314) (lf 7969732107153134878732) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 827465) (lf 3441023)) (node (node (lf 2080595991) (lf 8855473088855513284672) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 104465954029606) (lf 7449731147) (lf 7449731147)) (lf 2023635) (lf 1035953265466703883)) (node (node (lf 1564849) (lf 9150548947436481200212) (lf 1564849) (lf 1564849)) (node (lf 9076798002144061472918) (lf 7969930299621600002122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567) (lf 1026906484061798428))) (node (node (node (lf 13422895236) (lf 900819986133090358) (lf 13422895236) (lf 13422895236)) (node (lf 140750441922736) (lf 138001058676774) (lf 140750441922736) (lf 140750441922736)) (lf 6913040483) (lf 3391835)) (node (node (lf 118209782145171) (lf 1117012562409111610) (lf 118209782145171) (lf 118209782145171)) (node (lf 5973286981) (lf 855768601528057876) (lf 5973286981) (lf 5973286981)) (lf 7315742765) (lf 963864884028997643)) (node (node (lf 1351717) (lf 9150539933640156676168) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 909831589742592042) (lf 5839167571) (lf 5839167571)) (lf 8121147447) (lf 9150359765465805717532)) (node (node (lf 16174686381) (lf 981902373625217110) (lf 16174686381) (lf 16174686381)) (lf 136903762043081) (lf 3227925) (lf 900814488306401324))) (node (node (node (lf 1140957193) (lf 8486457137089800208438) (lf 1140957193) (lf 1140957193)) (node (lf 55531042021443) (lf 138003206357080) (lf 55531042021443) (lf 55531042021443)) (lf 125909316706469) (lf 3441003)) (node (node (lf 1269787) (lf 900825485704495168) (lf 1269787) (lf 1269787)) (node (lf 119311039013001) (lf 1071961174986047510) (lf 119311039013001) (lf 119311039013001)) (lf 16175194343) (lf 125351036928011)) (node (node (lf 126456052375714) (lf 8855473093253559795784) (lf 126456052375714) (lf 126456052375714)) (node (lf 102762974726248130400632900) (lf 8781623053369664536624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410315055288) (lf 8043645193033766928412)) (node (node (lf 12349489300) (lf 1035947768177016922) (lf 12349489300) (lf 12349489300)) (lf 122610379350171) (lf 3244331) (lf 7822320301741961707564)))) (node (node (node (node (lf 1597587) (lf 8043744281021662281772) (lf 1597587) (lf 1597587)) (node (lf 136902151184567) (lf 138001461084168) (lf 136902151184567) (lf 136902151184567)) (lf 14832853205) (lf 3506497)) (node (node (lf 14161240211) (lf 1116992771199942710) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276696404100) (lf 936849886690279432) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1108016365720617126) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 8855401031261475225664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928820162573) (lf 118760007204896) (lf 59928820162573) (lf 59928820162573)) (lf 974965) (lf 131948912148491)) (node (node (lf 90673421238057828838834188) (lf 1117018059967332428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151126) (lf 999907981678854214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018097) (lf 8855392004271011168284))) (node (node (node (lf 13221601413) (lf 900819985864540214) (lf 13221601413) (lf 13221601413)) (node (lf 4094009373) (lf 138001461198870) (lf 4094009373) (lf 4094009373)) (lf 6376104025) (lf 3457357)) (node (node (lf 14295408773) (lf 116553870311482) (lf 14295408773) (lf 14295408773)) (node (lf 44535120453701) (lf 828755799320117260) (lf 44535120453701) (lf 44535120453701)) (lf 991305) (lf 774704900767711243)) (node (node (lf 4362346525) (lf 954873077803089992) (lf 4362346525) (lf 4362346525)) (node (lf 1712209) (lf 936849888703545382) (lf 1712209) (lf 1712209)) (lf 2056371) (lf 1117019159478976523)) (node (node (lf 1958059) (lf 9150566961834990714964) (lf 1958059) (lf 1958059)) (lf 48934106603593) (lf 3227913) (lf 8855473069064303984668))) (node (node (node (lf 614411) (lf 8412616117599299239990) (lf 614411) (lf 614411)) (node (lf 5033730115) (lf 101166881873968) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3539291)) (node (node (lf 12416376969) (lf 1117018059967332410) (lf 12416376969) (lf 12416376969)) (node (lf 48933703852041) (lf 936849887495585812) (lf 48933703852041) (lf 48933703852041)) (lf 7315693645) (lf 100059450884107)) (node (node (lf 125905692565667) (lf 963880278534307912) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430150867) (lf 7969885246033140170794) (lf 14430150867) (lf 14430150867)) (lf 7986798679) (lf 8855256896282189807644)) (node (node (lf 1466419) (lf 1026938369899003990) (lf 1466419) (lf 1466419)) (lf 14564368585) (lf 3277079) (lf 1080958476085575724))) (node (node (node (lf 5435957257) (lf 8412679167994082541622) (lf 5435957257) (lf 5435957257)) (node (lf 55531042086981) (lf 1130514570432561222) (lf 55531042086981) (lf 55531042086981)) (lf 125909249589412) (lf 3309935)) (node (node (lf 120407060603027) (lf 963875879145537600) (lf 120407060603027) (lf 120407060603027)) (node (lf 972891882211819656) (lf 909828290133966874) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129856946257) (lf 136347495383051)) (node (node (lf 319497) (lf 9150666034429723279432) (lf 319497) (lf 319497)) (node (lf 117112149942421) (lf 118760007991384) (lf 117112149942421) (lf 117112149942421)) (lf 958525) (lf 7822320292945868685340)) (node (node (lf 1499191) (lf 1117012562409242714) (lf 1499191) (lf 1499191)) (lf 9224371956933029675210) (lf 3522861) (lf 8855337969871575646252))))) (node (node (node (node (node (lf 155653) (lf 1026915279751970860) (lf 155653) (lf 155653)) (node (lf 105015642841239) (lf 1080989262411546724) (lf 105015642841239) (lf 105015642841239)) (lf 1810525) (lf 3359035)) (node (node (lf 3422724115) (lf 8412697182392592056374) (lf 3422724115) (lf 3422724115)) (node (lf 125907571876035) (lf 1130534362313244752) (lf 125907571876035) (lf 125907571876035)) (lf 7449927719) (lf 3359091)) (node (node (lf 14631002258) (lf 1116998268757835840) (lf 14631002258) (lf 14631002258)) (node (lf 99739700883462732043010058) (lf 101166210138144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7583965233) (lf 1026926274868150283)) (node (node (lf 58827831877675) (lf 116555346772044) (lf 58827831877675) (lf 58827831877675)) (node (lf 972894631594852500) (lf 972885284000301124) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105595) (lf 8855337961075482624028))) (node (node (node (lf 1409359877) (lf 8486484153190006341676) (lf 1409359877) (lf 1409359877)) (node (lf 16711688377) (lf 137998104789004) (lf 16711688377) (lf 16711688377)) (lf 6376087639) (lf 3162439)) (node (node (lf 1243039678052057092) (lf 1026926274868150330) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 98531217785703672605851654) (lf 6124985642184786214924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 925799) (lf 3441021)) (node (node (lf 120956816408724) (lf 8855419045659984740416) (lf 120956816408724) (lf 120956816408724)) (node (lf 100344827939107644646129676) (lf 828759099465662500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974931) (lf 1035945568885194763)) (node (node (lf 130303739076749) (lf 136347495776332) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 1071971073275052112) (lf 118211661586583) (lf 118211661586583)) (lf 3219847) (lf 9150548916650155622428))) (node (node (node (lf 73735) (lf 1116992771199549494) (lf 73735) (lf 73735)) (node (lf 175926223011872) (lf 138001461231642) (lf 175926223011872) (lf 175926223011872)) (lf 6241853473) (lf 3391829)) (node (node (lf 14295408773) (lf 1035944469373550650) (lf 14295408773) (lf 14295408773)) (node (lf 5436416071) (lf 999900281742016524) (lf 5436416071) (lf 5436416071)) (lf 13355938164705535279146) (lf 1026906483658555403)) (node (node (lf 11208532131) (lf 1080973869248512072) (lf 11208532131) (lf 11208532131)) (node (lf 7583965257) (lf 909831589474156582) (lf 7583965257) (lf 7583965257)) (lf 991349) (lf 7084324429206577840156)) (node (node (lf 4362477613) (lf 8855473099850629562452) (lf 4362477613) (lf 4362477613)) (lf 5973385289) (lf 3326221) (lf 7379517379178834346028))) (node (node (node (lf 95118293049477) (lf 981884780365316150) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235326147) (lf 16845881528) (lf 15235326147) (lf 15235326147)) (lf 1035953273856082082) (lf 3375461)) (node (node (lf 14564139145) (lf 1117024657037197370) (lf 14564139145) (lf 14564139145)) (node (lf 110514274869385) (lf 855780696290361366) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909) (lf 1080963973643681803)) (node (node (lf 15369281669) (lf 8855419050058031251528) (lf 15369281669) (lf 15369281669)) (node (lf 14430134467) (lf 1071957878195994672) (lf 14430134467) (lf 14430134467)) (lf 16577781975) (lf 981870486714007580)) (node (node (lf 1466515) (lf 1080981565830152278) (lf 1466515) (lf 1466515)) (lf 52232909840411) (lf 3391773) (lf 7896071249239915102252)))) (node (node (node (node (lf 286739) (lf 1116987273641558060) (lf 286739) (lf 286739)) (node (lf 9076653869361651925142) (lf 1117019159479009382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869853) (lf 3506491)) (node (node (lf 10403094675) (lf 8486529194683838267446) (lf 10403094675) (lf 10403094675)) (node (lf 125907571875973) (lf 828753600028393480) (lf 125907571875973) (lf 125907571875973)) (lf 127008828350631) (lf 3252619)) (node (node (lf 15944730714125) (lf 954868681233039424) (lf 15944730714125) (lf 15944730714125)) (node (lf 14631395522) (lf 1071953475719790624) (lf 14631395522) (lf 14631395522)) (lf 132507191877809) (lf 1116998268757737483)) (node (node (lf 26941055131685) (lf 1117010363385823308) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 972891881070067792) (lf 52232775721031) (lf 52232775721031)) (lf 2105565) (lf 1026906483658948636))) (node (node (node (lf 4630683653) (lf 9150611975841031946284) (lf 4630683653) (lf 4630683653)) (node (lf 11584825526706189451290) (lf 101164465954828) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 778271) (lf 3293511)) (node (node (lf 10537312403) (lf 109956263641146) (lf 10537312403) (lf 10537312403)) (node (lf 127008023044291) (lf 6493947545257412608012) (lf 127008023044291) (lf 127008023044291)) (lf 925797) (lf 3359103)) (node (node (lf 2214846491) (lf 8855464081656258527296) (lf 2214846491) (lf 2214846491)) (node (lf 7449747535) (lf 828755801064947750) (lf 7449747535) (lf 7449747535)) (lf 13651122103079349665842) (lf 119853881704459)) (node (node (lf 1062946280693858444) (lf 8486466160781729382484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191327264458147414166) (lf 7969903275824812474438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3449251) (lf 8855419025868775440412))) (node (node (node (lf 1122313) (lf 8412580088802280210486) (lf 1122313) (lf 1122313)) (node (lf 106115624272048) (lf 16845881376) (lf 106115624272048) (lf 106115624272048)) (lf 1585318752055590944) (lf 3424599)) (node (node (lf 12282159251) (lf 1117010363385823290) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852101) (lf 7969876222341210996748) (lf 48933703852101) (lf 48933703852101)) (lf 7584194667) (lf 1116978477548142603)) (node (node (lf 12013854883) (lf 8486457146985404858440) (lf 12013854883) (lf 12013854883)) (node (lf 1966289) (lf 8781559997477323096102) (lf 1966289) (lf 1966289)) (lf 991351) (lf 8486276978811053899804)) (node (node (lf 7583834161) (lf 9150666041026793046100) (lf 7583834161) (lf 7583834161)) (lf 119311441764553) (lf 3293455) (lf 8855256905078282829868))) (node (node (node (lf 11544002701) (lf 1116992771199696950) (lf 11544002701) (lf 11544002701)) (node (lf 14161633475) (lf 111063426048074) (lf 14161633475) (lf 14161633475)) (lf 7315693637) (lf 3506533)) (node (node (lf 972878684649324680) (lf 8043681241621995257920) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 119311039013061) (lf 936853186164686870) (lf 119311039013061) (lf 119311039013061)) (lf 7584211023) (lf 5100748811)) (node (node (lf 6912663591) (lf 8855464086054305038408) (lf 6912663591) (lf 6912663591)) (node (lf 8043744303020015894674) (lf 8781532981377116962864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583256) (lf 7379562406379015110684)) (node (node (lf 12013838485) (lf 1026940568922259546) (lf 12013838485) (lf 12013838485)) (lf 12765561280206010400794) (lf 3244321) (lf 8855301941074556616748)))) (node (node (node (node (lf 1335429) (lf 954857686116761644) (lf 1335429) (lf 1335429)) (node (lf 1515703) (lf 1130480481410842632) (lf 1515703) (lf 1515703)) (lf 6241820749) (lf 3408193)) (node (node (lf 12013723795) (lf 8855473083357955145782) (lf 12013723795) (lf 12013723795)) (node (lf 1026930679425286276) (lf 104465953783816) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1108016365720846502) (lf 3449251)) (node (node (lf 33537050976269) (lf 8412679173491640680512) (lf 33537050976269) (lf 33537050976269)) (node (lf 42336231399437) (lf 130854232637472) (lf 42336231399437) (lf 42336231399437)) (lf 9445818464107209818288) (lf 119852807847947)) (node (node (lf 26941055082509) (lf 1035953265466703948) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 936856487383924804) (lf 47834326425623) (lf 47834326425623)) (lf 25636552814) (lf 7896161312436369653788))) (node (node (node (lf 13221568645) (lf 1080958476085968940) (lf 13221568645) (lf 13221568645)) (node (lf 4094124061) (lf 1130488178797658132) (lf 4094124061) (lf 4094124061)) (lf 1827034) (lf 3375437)) (node (node (lf 1286293) (lf 1035937872303685690) (lf 1286293) (lf 1286293)) (node (lf 126458200129735) (lf 828753600296828940) (lf 126458200129735) (lf 126458200129735)) (lf 8121098313) (lf 3473791)) (node (node (lf 6375596059) (lf 9150620994035402981440) (lf 6375596059) (lf 6375596059)) (node (lf 6375989319) (lf 882806693175001126) (lf 6375989319) (lf 6375989319)) (lf 2023603) (lf 1117018059967332363)) (node (node (lf 1958065) (lf 8412697198885266473044) (lf 1958065) (lf 1958065)) (node (lf 9076798001593970114710) (lf 8781650092559614853200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707) (lf 8855464061865049227292))) (node (node (node (lf 106507) (lf 7822320307239519846454) (lf 106507) (lf 106507)) (node (lf 140750441873584) (lf 138001461329958) (lf 140750441873584) (lf 140750441873584)) (lf 7181475939) (lf 3440987)) (node (node (lf 117659959222418) (lf 1035953265466703930) (lf 117659959222418) (lf 117659959222418)) (node (lf 48933166948361) (lf 104463537012756) (lf 48933166948361) (lf 48933166948361)) (lf 7584194661) (lf 981879282806915083)) (node (node (lf 3020201989) (lf 8043744296414825070664) (lf 3020201989) (lf 3020201989)) (node (lf 6107603027) (lf 936853187506864170) (lf 6107603027) (lf 6107603027)) (lf 974951) (lf 7379517370382741323804)) (node (node (lf 16174817457) (lf 8855419057754612645974) (lf 16174817457) (lf 16174817457)) (lf 14564384969) (lf 3162391) (lf 981879282807029804))) (node (node (node (lf 2214731789) (lf 8855392018564662329398) (lf 2214731789) (lf 2214731789)) (node (lf 46734412161093) (lf 138003609010270) (lf 46734412161093) (lf 46734412161093)) (lf 130307497435301) (lf 3457387)) (node (node (lf 32437539397651) (lf 8855337980866691924032) (lf 32437539397651) (lf 32437539397651)) (node (lf 972891882211819716) (lf 104463939665946) (lf 972891882211819716) (lf 972891882211819716)) (lf 16108085478) (lf 126450682773515)) (node (node (lf 3288653861) (lf 9150620998433449492552) (lf 3288653861) (lf 3288653861)) (node (lf 102762974726248130400632852) (lf 107764891713604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905708208312) (lf 8412580074508629049372)) (node (node (lf 101167016476820) (lf 8855473103149164445786) (lf 101167016476820) (lf 101167016476820)) (lf 122610245066907) (lf 3326251) (lf 7896107278036934131756)))) (node (node (node (node (lf 1597603) (lf 8486466138791496826924) (lf 1597603) (lf 1597603)) (node (lf 16711622839) (lf 1130522262853320712) (lf 16711622839) (lf 16711622839)) (lf 14832853149) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 9150666024534118629430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630279) (lf 972878683709308936) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3219847)) (node (node (lf 86322065875085) (lf 9150548936441364922432) (lf 86322065875085) (lf 86322065875085)) (node (lf 59928551661581) (lf 122058542137376) (lf 59928551661581) (lf 59928551661581)) (lf 958563) (lf 136347495530507)) (node (node (lf 90673421238059478307602444) (lf 126450951569484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122610110881991) (lf 972888582937837642) (lf 122610110881991) (lf 122610110881991)) (lf 17249018049) (lf 9150539909450900865052))) (node (node (node (lf 11074183301) (lf 981884780365168694) (lf 11074183301) (lf 11074183301)) (node (lf 12953575607) (lf 137999044313114) (lf 12953575607) (lf 12953575607)) (lf 6376103969) (lf 3490125)) (node (node (lf 1745045) (lf 119852807847994) (lf 1745045) (lf 1745045)) (node (lf 48933166964805) (lf 855777397084340236) (lf 48933166964805) (lf 48933166964805)) (lf 61030211084331) (lf 819740897712504843)) (node (node (lf 10625612834976808796176) (lf 981894675969966152) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7583965263) (lf 972878685722574886) (lf 7583965263) (lf 7583965263)) (lf 1859795) (lf 131948912394251)) (node (node (lf 1564839) (lf 8486529211176512684116) (lf 1564839) (lf 1564839)) (lf 66526426882133) (lf 3260681) (lf 9150620974244193681436))) (node (node (node (lf 1155085) (lf 8486403093894271664182) (lf 1155085) (lf 1155085)) (node (lf 5033746499) (lf 138001058758704) (lf 5033746499) (lf 5033746499)) (lf 15369789635) (lf 3318163)) (node (node (lf 14563860617) (lf 126450951569466) (lf 14563860617) (lf 14563860617)) (node (lf 5436416009) (lf 936853186030469140) (lf 5436416009) (lf 5436416009)) (lf 7315693613) (lf 864791188308672523)) (node (node (lf 15369281699) (lf 8855401035659521736776) (lf 15369281699) (lf 15369281699)) (node (lf 14698586323) (lf 104465954111536) (lf 14698586323) (lf 14698586323)) (lf 7986667575) (lf 9150404801462079504412)) (node (node (lf 3959873587) (lf 8855464093750886432854) (lf 3959873587) (lf 3959873587)) (lf 16711885013) (lf 3162395) (lf 1116987273641410604))) (node (node (node (lf 3288604689) (lf 8486466144289054965814) (lf 3288604689) (lf 3288604689)) (node (lf 55531042021381) (lf 1130534361642156102) (lf 55531042021381) (lf 55531042021381)) (lf 1062975421309026468) (lf 3342703)) (node (node (lf 10470252690) (lf 981890277923455040) (lf 10470252690) (lf 10470252690)) (node (lf 972891882211803272) (lf 936849887898239002) (lf 972891882211803272) (lf 972891882211803272)) (lf 7584211025) (lf 105558217064459)) (node (node (lf 401445) (lf 963886874261880908) (lf 401445) (lf 401445)) (node (lf 121510599237829) (lf 122058542874718) (lf 121510599237829) (lf 121510599237829)) (lf 893021) (lf 7896107269240841109532)) (node (node (lf 1396180759362289702) (lf 9150666044325327929434) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 9224371956933029675162) (lf 3359031) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 548869) (lf 1035922479140929580) (lf 548869) (lf 548869)) (node (lf 100617327796375) (lf 1117018059967381604) (lf 100617327796375) (lf 100617327796375)) (lf 761947) (lf 3391803)) (node (node (lf 5570207763) (lf 981884781439172662) (lf 5570207763) (lf 5570207763)) (node (lf 125908377182403) (lf 1130525566756962392) (lf 125908377182403) (lf 125908377182403)) (lf 6912794663) (lf 3391859)) (node (node (lf 1286173) (lf 7896161332227578953792) (lf 1286173) (lf 1286173)) (node (lf 14631395522) (lf 936839987327189024) (lf 14631395522) (lf 14631395522)) (lf 13577312605488510795824) (lf 1035933474257109003)) (node (node (lf 10994736873683535806474) (lf 1080980466318344268) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990909030104334484) (lf 936857586492899398) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056429) (lf 9150485866255372320796))) (node (node (node (lf 4630585349) (lf 8855419034664868462636) (lf 4630585349) (lf 4630585349)) (node (lf 1414163272303001642) (lf 1130493675819008012) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 778331) (lf 3211591)) (node (node (lf 1243039678521843716) (lf 105560230330426) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 118210990497987) (lf 6493920523659648335884) (lf 118210990497987) (lf 118210990497987)) (lf 991335) (lf 3473789)) (node (node (lf 120956816408716) (lf 9150566950839874437184) (lf 120956816408716) (lf 120956816408716)) (node (lf 100344827939109294114897932) (lf 8781442902787499622436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974899) (lf 1080981565829988363)) (node (node (lf 1062946280693907620) (lf 1117024657037197388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976533143) (lf 999917877283504216) (lf 122609976533143) (lf 122609976533143)) (lf 3252619) (lf 8412697168098940895260))) (node (node (node (lf 188423) (lf 7379562420672666271798) (lf 188423) (lf 188423)) (node (lf 1441187618913386528) (lf 1130512368456482842) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 5973352481) (lf 3424597)) (node (node (lf 1237015) (lf 1117009263874179130) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 891817189219811340) (lf 44535120453641) (lf 44535120453641)) (lf 13355929156955920744490) (lf 1035913683047514123)) (node (node (lf 11476967587) (lf 1117002666804346952) (lf 11476967587) (lf 11476967587)) (node (lf 101553901283135817486237712) (lf 936853187238428710) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958565) (lf 7379472334386467536924)) (node (node (lf 7583703085) (lf 9150621005030519259220) (lf 7583703085) (lf 7583703085)) (lf 8120901717) (lf 3162383) (lf 819749695282135084))) (node (node (node (lf 94568470126724) (lf 1026920777310109750) (lf 94568470126724) (lf 94568470126724)) (node (lf 13624729795) (lf 138004682702958) (lf 13624729795) (lf 13624729795)) (lf 1876069) (lf 3391845)) (node (node (lf 101165137297544) (lf 900825483691229248) (lf 101165137297544) (lf 101165137297544)) (node (lf 119311039013063) (lf 8781442895090918227990) (lf 119311039013063) (lf 119311039013063)) (lf 1957999) (lf 1116992771199516683)) (node (node (lf 1026915284114751620) (lf 9150566955237920948296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134419) (lf 909831590145245232) (lf 14430134419) (lf 14430134419)) (lf 16577781943) (lf 1026906483658801180)) (node (node (lf 12282388643) (lf 1117010363385987158) (lf 12282388643) (lf 12282388643)) (lf 12765570287955625001034) (lf 3473693) (lf 8043645201829859950636)))) (node (node (node (node (lf 548883) (lf 7896161321232462676012) (lf 548883) (lf 548883)) (node (lf 9076626847213796245654) (lf 9150666050922397696102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761941) (lf 3522875)) (node (node (lf 12013707411) (lf 1026920777712959542) (lf 12013707411) (lf 12013707411)) (node (lf 125908377182341) (lf 8781397851398063046664) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191) (lf 3375481)) (node (node (lf 18143888187405) (lf 8855392024062220468288) (lf 18143888187405) (lf 18143888187405)) (node (lf 14631395522) (lf 12752191520) (lf 14631395522) (lf 14631395522)) (lf 1153054011731837136) (lf 109956263641099)) (node (node (lf 26941055131661) (lf 1026940568519524428) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1071971072872398928) (lf 52232775720983) (lf 52232775720983)) (lf 1941725) (lf 1035913683047907356))) (node (node (node (lf 9463472261) (lf 1035922479409578028) (lf 9463472261) (lf 9463472261)) (node (lf 1414162721943142426) (lf 104463000838156) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6376087639) (lf 3342663)) (node (node (lf 117108525670547) (lf 954873077803057210) (lf 117108525670547) (lf 117108525670547)) (node (lf 117661167575234) (lf 855768600991186956) (lf 117661167575234) (lf 117661167575234)) (lf 8121000009) (lf 3383707)) (node (node (lf 2214846487) (lf 9150611986836148224064) (lf 2214846487) (lf 2214846487)) (node (lf 5302214727) (lf 828759099599880230) (lf 5302214727) (lf 5302214727)) (lf 2056439) (lf 1080983764853276683)) (node (node (lf 1450155) (lf 963886875604074580) (lf 1450155) (lf 1450155)) (node (lf 9076798002144061571222) (lf 8781560015069509140550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023) (lf 9150566931048665137180))) (node (node (node (lf 9740205138888510980100) (lf 864791191127326774) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1153027620231119024) (lf 1130496975964553252) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1585317652275527712) (lf 3490135)) (node (node (lf 14429642899) (lf 1026940568519524410) (lf 14429642899) (lf 14429642899)) (node (lf 5436416069) (lf 7969903243938975268876) (lf 5436416069) (lf 5436416069)) (lf 7315742821) (lf 94561892663307)) (node (node (lf 12013887651) (lf 954873079279550536) (lf 12013887651) (lf 12013887651)) (node (lf 16107839688) (lf 8781587019075087368230) (lf 16107839688) (lf 16107839688)) (lf 8121147495) (lf 774704904928591900)) (node (node (lf 62126769446929) (lf 8412697199984778100822) (lf 62126769446929) (lf 62126769446929)) (lf 136903762043093) (lf 3326223) (lf 9150404810258172526636))) (node (node (node (lf 94568470126724) (lf 8043735279319965663286) (lf 94568470126724) (lf 94568470126724)) (node (lf 15235375299) (lf 138002266832970) (lf 15235375299) (lf 15235375299)) (lf 6778560549) (lf 3359083)) (node (node (lf 118759605059720) (lf 8412616123096857378880) (lf 118759605059720) (lf 118759605059720)) (node (lf 114912455598217) (lf 972881983183716374) (lf 114912455598217) (lf 114912455598217)) (lf 7449960551) (lf 116553870163979)) (node (node (lf 127005875298467) (lf 9150611991234194735176) (lf 127005875298467) (lf 127005875298467)) (node (lf 1744981) (lf 8781541988576371720240) (lf 1744981) (lf 1744981)) (lf 140754200477912) (lf 7822284264148849655836)) (node (node (lf 12416491669) (lf 8855464095949909688410) (lf 12416491669) (lf 12416491669)) (lf 12765570287405265141786) (lf 3162411) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597573) (lf 8855392013067104190508) (lf 1597573) (lf 1597573)) (node (lf 16711622839) (lf 1130496974085505032) (lf 16711622839) (lf 16711622839)) (lf 6241820701) (lf 3440961)) (node (node (lf 14161207443) (lf 9150620988537844842550) (lf 14161207443) (lf 14161207443)) (node (lf 8412670170696942895236) (lf 882806691161735176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071983720075411622) (lf 3506553)) (node (node (lf 85837127663781805736280076) (lf 8486466149786613104704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928820162629) (lf 111063425695776) (lf 59928820162629) (lf 59928820162629)) (lf 1153054011731607728) (lf 126450682920971)) (node (node (lf 90673421238059478307651620) (lf 125351439925324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232641372183) (lf 936857586895552582) (lf 52232641372183) (lf 52232641372183)) (lf 25636552798) (lf 8043735265026314502172))) (node (node (node (lf 10000375941) (lf 1116987273641803820) (lf 10000375941) (lf 10000375941)) (node (lf 4362575917) (lf 137998641659924) (lf 4362575917) (lf 4362575917)) (lf 1827030) (lf 3391821)) (node (node (lf 14295474325) (lf 1080973869248479290) (lf 14295474325) (lf 14295474325)) (node (lf 126458200121538) (lf 855775198061051916) (lf 126458200121538) (lf 126458200121538)) (lf 991345) (lf 3506559)) (node (node (lf 6375596055) (lf 1116998268758081600) (lf 6375596055) (lf 6375596055)) (node (lf 7449731143) (lf 891813892429758502) (lf 7449731143) (lf 7449731143)) (lf 2056419) (lf 126450951569419)) (node (node (lf 1400999) (lf 8486484175180238897236) (lf 1400999) (lf 1400999)) (lf 1777753) (lf 3178761) (lf 9150611967044938924060))) (node (node (node (lf 221195) (lf 7896107283534492270646) (lf 221195) (lf 221195)) (node (lf 1597507) (lf 138001461362730) (lf 1597507) (lf 1597507)) (lf 6778806339) (lf 3473755)) (node (node (lf 10134659209) (lf 125351439925306) (lf 10134659209) (lf 10134659209)) (node (lf 4899512329) (lf 828753600833699860) (lf 4899512329) (lf 4899512329)) (lf 7584194637) (lf 1035922479140667403)) (node (node (lf 6778363941) (lf 8412679177889687191624) (lf 6778363941) (lf 6778363941)) (node (lf 6107619411) (lf 972881984525893674) (lf 6107619411) (lf 6107619411)) (lf 974935) (lf 8043600157037493141532)) (node (node (lf 132504104607917) (lf 9150566962934502342742) (lf 132504104607917) (lf 132504104607917)) (lf 16711885015) (lf 3211543) (lf 1026915279751823404))) (node (node (node (lf 5435957261) (lf 9150539923744552026166) (lf 5435957261) (lf 5435957261)) (node (lf 55530505183301) (lf 138004682752110) (lf 55530505183301) (lf 55530505183301)) (lf 129757741859012) (lf 3539307)) (node (node (lf 50031738724379) (lf 9150485886046581620800) (lf 50031738724379) (lf 50031738724379)) (node (lf 936859236700815496) (lf 828753601236353050) (lf 936859236700815496) (lf 936859236700815496)) (lf 1974385) (lf 7114014731)) (node (node (lf 319525) (lf 1080973869248757832) (lf 319525) (lf 319525)) (node (lf 102762974726246480931749908) (lf 108864403341382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140754200232120) (lf 9150449837458353291292)) (node (node (lf 11946721428) (lf 9150621008329054142554) (lf 11946721428) (lf 11946721428)) (lf 122610245001371) (lf 3391789) (lf 8486403088396713525292)))) (node (node (node (node (lf 106663500726404) (lf 8855401020266358947884) (lf 106663500726404) (lf 106663500726404)) (node (lf 1581241) (lf 1130484879725854732) (lf 1581241) (lf 1581241)) (lf 14832803997) (lf 3547567)) (node (node (lf 1220629) (lf 900825483422728250) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 891817188951375880) (lf 56630687899719) (lf 56630687899719)) (lf 8121016421) (lf 3375485)) (node (node (lf 121506572230797) (lf 8412697187890150195264) (lf 121506572230797) (lf 121506572230797)) (node (lf 100344827939109294114947140) (lf 1071971067906097184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958547) (lf 981901273039798283)) (node (node (lf 130303739125901) (lf 1080990361923141708) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610110881943) (lf 999910180702109770) (lf 122610110881943) (lf 122610110881943)) (lf 17248952513) (lf 8043744272225569259548))) (node (node (node (lf 13221666949) (lf 1026920777309962294) (lf 13221666949) (lf 13221666949)) (node (lf 12886466742) (lf 1130494776270176282) (lf 12886466742) (lf 12886466742)) (lf 6376071249) (lf 3539277)) (node (node (lf 10537312389) (lf 125351037075514) (lf 10537312389) (lf 10537312389)) (node (lf 4899528773) (lf 7453250294686092181516) (lf 4899528773) (lf 4899528773)) (lf 61030076604459) (lf 85765799510027)) (node (node (lf 1335331) (lf 1026930672914759752) (lf 1335331) (lf 1335331)) (node (lf 5436448841) (lf 999900283486847014) (lf 5436448841) (lf 5436448841)) (lf 1859763) (lf 136347495776267)) (node (node (lf 1958055) (lf 8855464092651374805076) (lf 1958055) (lf 1958055)) (lf 5973401673) (lf 3178765) (lf 1080949679992946716))) (node (node (node (lf 42334217805837) (lf 8855337975369133785142) (lf 42334217805837) (lf 42334217805837)) (node (lf 13356277955) (lf 104465416757296) (lf 13356277955) (lf 13356277955)) (lf 15369789603) (lf 3408225)) (node (node (lf 14564139159) (lf 1117019159478976570) (lf 14564139159) (lf 14564139159)) (node (lf 5973286921) (lf 855768601662275606) (lf 5973286921) (lf 5973286921)) (lf 7315497005) (lf 963870381587218443)) (node (node (lf 11611185285) (lf 9150548940839411433544) (lf 11611185285) (lf 11611185285)) (node (lf 14295916739) (lf 891813893100847152) (lf 14295916739) (lf 14295916739)) (lf 16712130791) (lf 864776894657544220)) (node (node (lf 3959840787) (lf 9150611998930776129622) (lf 3959840787) (lf 3959840787)) (lf 16711885001) (lf 3195163) (lf 7379562415175108132908))) (node (node (node (lf 5436088337) (lf 963870382929657910) (lf 5436088337) (lf 5436088337)) (node (lf 97926090784102505085681668) (lf 1130522267282505802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 129757741613220) (lf 3408241)) (node (node (lf 119857237680274) (lf 1026926274868248640) (lf 119857237680274) (lf 119857237680274)) (node (lf 1663051) (lf 999900282681540634) (lf 1663051) (lf 1663051)) (lf 7584210993) (lf 954868679756480523)) (node (node (lf 303113) (lf 981901273039798348) (lf 303113) (lf 303113)) (node (lf 121510330671253) (lf 130854635896942) (lf 121510330671253) (lf 121510330671253)) (lf 892989) (lf 8043681221830785957916)) (node (node (lf 1396180759362289686) (lf 1035953265735155812) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 9224371956933029609626) (lf 3408183) (lf 954857684640301100))))) (node (node (node (node (node (lf 155659) (lf 94565114150956) (lf 155659) (lf 155659)) (node (lf 135802505322647) (lf 9150666049822886068324) (lf 135802505322647) (lf 135802505322647)) (lf 6241869909) (lf 3440955)) (node (node (lf 1812127763) (lf 8855419040162426601526) (lf 1812127763) (lf 1812127763)) (node (lf 125908377215173) (lf 828752500516749320) (lf 125908377215173) (lf 125908377215173)) (lf 61029808365639) (lf 3424627)) (node (node (lf 18143888236565) (lf 8412670166292385923136) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663170) (lf 101166881308704) (lf 1663170) (lf 1663170)) (lf 141303419363537) (lf 105560230330379)) (node (node (lf 11544125602) (lf 1117009263874179148) (lf 11544125602) (lf 11544125602)) (node (lf 990910679573102740) (lf 972886383511928902) (lf 990910679573102740) (lf 990910679573102740)) (lf 2056413) (lf 954848888547278876))) (node (node (node (lf 1409392645) (lf 9150566939844758159404) (lf 1409392645) (lf 1409392645)) (node (lf 1414163272303001626) (lf 1130496974353940492) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 778327) (lf 3227975)) (node (node (lf 1220755) (lf 1080969471201902650) (lf 1220755) (lf 1220755)) (node (lf 127007083520195) (lf 855765302456254476) (lf 127007083520195) (lf 127007083520195)) (lf 843849) (lf 3506557)) (node (node (lf 990878240020267148) (lf 8486529200181396406336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436465227) (lf 104465954013220) (lf 5436465227) (lf 5436465227)) (lf 811091) (lf 1117010363385823243)) (node (node (lf 1062946280693907596) (lf 8043744303011894837332) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804116066455) (lf 1071975471321563224) (lf 135804116066455) (lf 135804116066455)) (lf 3260675) (lf 8486484144393913319452))) (node (node (node (lf 319495) (lf 7822284278442500816950) (lf 319495) (lf 319495)) (node (lf 1441187618913386528) (lf 1130514567479771162) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1585318752055656528) (lf 3473749)) (node (node (lf 10256632915856606773254) (lf 1026938369496236090) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933166964745) (lf 909831587729326092) (lf 48933166964745) (lf 48933166964745)) (lf 13355938164155175485482) (lf 85769020735499)) (node (node (lf 12013838499) (lf 7896161336625625464904) (lf 12013838499) (lf 12013838499)) (node (lf 16107839688) (lf 972881984257458214) (lf 16107839688) (lf 16107839688)) (lf 958549) (lf 8043555121041219354652)) (node (node (lf 62126769446957) (lf 1080980466318524500) (lf 62126769446957) (lf 62126769446957)) (lf 66526426865737) (lf 3211535) (lf 8043600165833586163756))) (node (node (node (lf 10470137988) (lf 1035927976699068470) (lf 10470137988) (lf 10470137988)) (node (lf 14161600707) (lf 138001864179780) (lf 14161600707) (lf 14161600707)) (lf 7315693667) (lf 3424613)) (node (node (lf 118757323341960) (lf 7822320312737077985344) (lf 118757323341960) (lf 118757323341960)) (node (lf 114912455614601) (lf 104465953898518) (lf 114912455614601) (lf 114912455614601)) (lf 7584211051) (lf 105557411708939)) (node (node (lf 1368103) (lf 8486529204579442917448) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 936853187909517360) (lf 14698569923) (lf 14698569923)) (lf 16577650871) (lf 1080949679992553500)) (node (node (lf 12282388627) (lf 9150666042126304673878) (lf 12282388627) (lf 12282388627)) (lf 12765570287955625000986) (lf 3490077) (lf 8412580083304722071596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043735273822407524396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 1117024657037197418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761933) (lf 3350935)) (node (node (lf 14161191059) (lf 8855464076158700388406) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276696404162) (lf 828759097586614280) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 135805189808295) (lf 3408249)) (node (node (lf 33537319477269) (lf 9150539929242110165056) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535388921925) (lf 114361557975072) (lf 44535388921925) (lf 44535388921925)) (lf 1153054011731837104) (lf 1035937872303685643)) (node (node (lf 59926672416811) (lf 1080983764853276748) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106488855) (lf 999917876880851032) (lf 48934106488855) (lf 48934106488855)) (lf 140754267504860) (lf 1080949679992700956))) (node (node (node (lf 10000343173) (lf 8855473077860397006892) (lf 10000343173) (lf 10000343173)) (node (lf 4362575931) (lf 138001461116940) (lf 4362575931) (lf 4362575931)) (lf 14967062742) (lf 3162443)) (node (node (lf 14295408787) (lf 963880277192015930) (lf 14295408787) (lf 14295408787)) (node (lf 126457260597442) (lf 104463000141836) (lf 126457260597442) (lf 126457260597442)) (lf 991333) (lf 3408255)) (node (node (lf 6375612447) (lf 1035933474525855808) (lf 6375612447) (lf 6375612447)) (node (lf 6375989323) (lf 8781442903887011250214) (lf 6375989323) (lf 6375989323)) (lf 2023651) (lf 1117012562409111563)) (node (node (lf 1450151) (lf 8855401042256591503444) (lf 1450151) (lf 1450151)) (node (lf 9076770979996205891734) (lf 8781587036667273412678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795) (lf 8486529180390187106332))) (node (node (node (lf 13490004101) (lf 9150449851752004452406) (lf 13490004101) (lf 13490004101)) (node (lf 140750441922744) (lf 101166210785318) (lf 140750441922744) (lf 140750441922744)) (lf 1859683) (lf 3359067)) (node (node (lf 14429905047) (lf 1035947767908483130) (lf 14429905047) (lf 14429905047)) (node (lf 44535120437257) (lf 7969930265536739541004) (lf 44535120437257) (lf 44535120437257)) (lf 7315742797) (lf 864785690750451723)) (node (node (lf 15235113123) (lf 8855392028460266979400) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 104465954062378) (lf 1728595) (lf 1728595)) (lf 8121147479) (lf 8855211860285916020764)) (node (node (lf 12953460909) (lf 8486484176279750525014) (lf 12953460909) (lf 12953460909)) (lf 14564384981) (lf 3195157) (lf 864785690750566444))) (node (node (node (lf 9961593097067841011718) (lf 8412670160794827784246) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1613893) (lf 138002669486160) (lf 1613893) (lf 1613893)) (lf 107598678076771388835266596) (lf 3391851)) (node (node (lf 118759605043336) (lf 8486403099391829803072) (lf 118759605043336) (lf 118759605043336)) (node (lf 119310502109321) (lf 999903580947988502) (lf 119310502109321) (lf 119310502109321)) (lf 13503521126143666995278) (lf 119852807700491)) (node (node (lf 15503646887) (lf 1035937872572366920) (lf 15503646887) (lf 15503646887)) (node (lf 48933972254741) (lf 8191291214212866113584) (lf 48933972254741) (lf 48933972254741)) (lf 140754200477880) (lf 7896071240443822080028)) (node (node (lf 12349489316) (lf 9150612001129799385178) (lf 12349489316) (lf 12349489316)) (lf 122610379350219) (lf 3195179) (lf 900814488574951468)))) (node (node (node (node (lf 1335443) (lf 9150539918246993887276) (lf 1335443) (lf 1335443)) (node (lf 12953526455) (lf 138001058430984) (lf 12953526455) (lf 12953526455)) (lf 6241755165) (lf 3473729)) (node (node (lf 12013756563) (lf 1080963973644107830) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276495052932) (lf 891813890416492552) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1108012517094375590) (lf 3539321)) (node (node (lf 85837127663780156267462668) (lf 963875880487796800) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388872717) (lf 114361960628256) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011597390000) (lf 7114162187)) (node (node (lf 90673421238059478307651596) (lf 1080989262411497548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038939215151174) (lf 972886383914582086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 25636487262) (lf 8412670146501176623132))) (node (node (node (lf 11074117765) (lf 9150666019036560490540) (lf 11074117765) (lf 11074117765)) (node (lf 4362575901) (lf 138001461182484) (lf 4362575901) (lf 4362575901)) (lf 14967062742) (lf 3440973)) (node (node (lf 1220741) (lf 1117002666804314170) (lf 1220741) (lf 1220741)) (node (lf 1646665) (lf 8781397853597086302220) (lf 1646665) (lf 1646665)) (lf 925769) (lf 3539327)) (node (node (lf 35736342732817) (lf 9150666030031676768320) (lf 35736342732817) (lf 35736342732817)) (node (lf 7449862223) (lf 909828290939273254) (lf 7449862223) (lf 7449862223)) (lf 2056403) (lf 1080990361923141643)) (node (node (lf 1564843) (lf 8855419056655101018196) (lf 1564843) (lf 1564843)) (lf 5973401685) (lf 3211529) (lf 1035913683316555804))) (node (node (node (lf 352267) (lf 8043681236124437119030) (lf 352267) (lf 352267)) (node (lf 4765294659) (lf 1130514568553513002) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3490139)) (node (node (lf 14563860629) (lf 1080989262411497530) (lf 14563860629) (lf 14563860629)) (node (lf 5973352521) (lf 8781442893991406600212) (lf 5973352521) (lf 5973352521)) (lf 7584194605) (lf 1116987273641295883)) (node (node (lf 11611185315) (lf 8486466154184659615816) (lf 11611185315) (lf 11611185315)) (node (lf 5839151123) (lf 7969876238833885413418) (lf 5839151123) (lf 5839151123)) (lf 974903) (lf 8412535038512355262492)) (node (node (lf 131954281685164) (lf 8486529212276024311894) (lf 131954281685164) (lf 131954281685164)) (lf 136903762026697) (lf 3227927) (lf 94565114003500))) (node (node (node (lf 2214731785) (lf 8043744286519220420662) (lf 2214731785) (lf 2214731785)) (node (lf 55531042054213) (lf 1130522266879852612) (lf 55531042054213) (lf 55531042054213)) (lf 129757741858980) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 954868679756578880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 972888033719779464) (lf 7674611231267590848538) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211053) (lf 131948912001035)) (node (node (lf 401447) (lf 1117002666804592712) (lf 401447) (lf 401447)) (node (lf 102762974726248130400518164) (lf 114361961480272) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056411) (lf 900805692481929244)) (node (node (lf 12349374612) (lf 1080983764853407834) (lf 12349374612) (lf 12349374612)) (lf 120410684874907) (lf 3457325) (lf 900814490588217388)))) (node (node (node (node (lf 1089541) (lf 9150548925446248644652) (lf 1089541) (lf 1089541)) (node (lf 16711688377) (lf 1130488178260787212) (lf 16711688377) (lf 16711688377)) (lf 121510666338460) (lf 3195205)) (node (node (lf 1243008891726479364) (lf 963875879145439290) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 56630687883331) (lf 936853185225162760) (lf 56630687883331) (lf 56630687883331)) (lf 843877) (lf 3391869)) (node (node (lf 121506572181645) (lf 8486484164185122619456) (lf 121506572181645) (lf 121506572181645)) (node (lf 100344237589254090412032012) (lf 828753601907441700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 958515) (lf 1035944469373550603)) (node (node (lf 97318390243469) (lf 1117019159478976588) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 972891881472720976) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 8486466129995403804700))) (node (node (node (lf 13221798021) (lf 100062672142390) (lf 13221798021) (lf 13221798021)) (node (lf 1581121) (lf 1130496975293464602) (lf 1581121) (lf 1581121)) (lf 6376071201) (lf 3342673)) (node (node (lf 117108525670533) (lf 131948912148538) (lf 117108525670533) (lf 117108525670533)) (node (lf 40136939708425) (lf 909828289194442764) (lf 40136939708425) (lf 40136939708425)) (lf 13355938164705535475786) (lf 864776894657298443)) (node (node (lf 2886000675) (lf 1035937872303718472) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 1071957877524906022) (lf 62127843418185) (lf 62127843418185)) (lf 1728691) (lf 1117024657037197323)) (node (node (lf 1958079) (lf 9150611997831264501844) (lf 1958079) (lf 1958079)) (lf 8120901719) (lf 3195149) (lf 1116978477548781596))) (node (node (node (lf 80999653353768227677749252) (lf 9150485880549023481910) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13624713411) (lf 138001461411888) (lf 13624713411) (lf 13624713411)) (lf 15504007363) (lf 3490145)) (node (node (lf 12416360585) (lf 131948912394298) (lf 12416360585) (lf 12416360585)) (node (lf 114912455614661) (lf 104463671230486) (lf 114912455614661) (lf 114912455614661)) (lf 16175177957) (lf 981884780365135883)) (node (node (lf 15369347237) (lf 8412697192288196706376) (lf 15369347237) (lf 15369347237)) (node (lf 14295916691) (lf 936849889374634032) (lf 14295916691) (lf 14295916691)) (lf 16712130775) (lf 900805692213379100)) (node (node (lf 1499315) (lf 8855473100950141190230) (lf 1499315) (lf 1499315)) (lf 1117012018962530504) (lf 3244315) (lf 864785691555921964))) (node (node (node (lf 1543675923) (lf 8855401025763917086774) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 1130534361910591562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3457393)) (node (node (lf 14631010459) (lf 1035933474257207360) (lf 14631010459) (lf 14631010459)) (node (lf 50033081294923) (lf 909831588668850202) (lf 50033081294923) (lf 50033081294923)) (lf 62129856716849) (lf 963875879145439243)) (node (node (lf 401417) (lf 1026937269984591948) (lf 401417) (lf 401417)) (node (lf 990910679573217476) (lf 891820490707484740) (lf 990910679573217476) (lf 990910679573217476)) (lf 761917) (lf 8412616103305648078876)) (node (node (lf 11437512780695877238806) (lf 8855473108646722584676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9224362949183415074970) (lf 3424567) (lf 963864884029259820))))))
set_option maxRecDepth 524288 in
private def p22170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b453284bd13e20f8c5398a6301c60ebc41f47b794aa06cc3eb87b717da0a6c638857714da292c53d8a65097a31ac1738c5318de1ea40848a2e8f6f14b429a849b18e2161c5368a5314d229946218489097a236c07a8c510f6d1f5e51187d698e3064c50c4c6f805a0142635cc6b14dd31b608180190619311631185b493e3294c53285770a6a14b424d8a69091227c20c9c17f188a31b40c98a5a98db311452f462d8c5a0a82622c1af188931ae525844114e531160d88c449887299452985770a6a14b414d8489093627c446784e7035a27cc52a81d10306208a318c6250c4f1a6c3184005808600122e4c06f188603222e2c06f0b8a172434c868b0b6a189c002c04d000a0a82634c5770619319e357859094ff11940b24a7b8aee29a45398bef07c629b253ac0430191288e5118a4894cb299453a4a7994f229ec1968a7e98cb17140374c4582f2294a342c6a10d0a14aa52bc05700b2311452b4c378086009416a804c8b43003c0378c370b4118b6307862c8b8f171c0374c618366143262fc023008601dc083804d1483173c04f4a35808601c402f804d142316e42e04423880a0d5421183e6924308d40e1824691ab084c0f848a5845e0902426c6af0c0b1a84302483f8aee10c231fc63f0c1e170a3ebc1dd04262902301c19f00c915ae62e86148203004401681290201092615483b283bb15ac0ee883f0c06092429a852d035e06cc529816b0926236a124c2490479180e30181ed032607742c28a4318be297c51a88a50356070c3eb460383ba14e40fa819314be087411088a511c2070c3eb815f095e23520eec1dd1242180c426492183ba2844301823d14c6088449a89210842308435786a10c0a28cc25782311252057c3f449218aee24842128a72942314e40f781f5043a284262fc539143f08740f74a118aee08f452180a701660402370c6af0ca31a843284603843a15ae29c8a1e83bb08fc117823d14c607740ed82270c06181c30686ad0d26187430885ff0d6e15ac11086e090fb072c12046e1982615dc348c42513f115ae2a881fb02ee09020eec577110a1b8411f823d14720314508822f0a5a14dc62f88990a96318411382290282077463286150c361a4c30e86910d6e15ac61083b5084210b41d6887c98cb01141208243038604b40c280c718c7175c2f84c618a96160c2c286030c1a1ab430e86110d6e09042c981c103961394287889698bf08fc11e822114c5309651986030d5a309262ec6930d21172e2e5806e9473290c6178a389867193433086b48c871a843214a4d816607c250fc1f1143e29022d9c2410b66180a51dc555084e1652300c187002e180251ac5770116046c0804a3383b6089a355c6ad0d5630822e7c5cf0d3616da511ca3f097a291a50fc08b0c0128765118a33143a041c50f4a33821a04245194a23946a28ec0858a228bdf06140378c370bdd17b634c85ec8327084c619418b8326062c51341938326063452645eb8bd616e634585b8979f1ab43014a25890228220c5c18b144916fe34d85be8d0714ac2c08bcf0d05316e62b859498b3150c6108c578b022f3c3554065806e019262ac12b021201bc03085c50d3216f2629c58718a303540914c4f8b0e00b40178126989b139c4174a7986620cd453c45a98c5a01bc2d485cc989717240374c4980de0a8c2e48c478d16189a622c57706112fb62bb8bec8baf1a2c2eb4c438bae1a2c2e445d38d32174a2d1c0450b45310641984e9105930fe16f8292987b04c40634c3b837608322eec69b0bb930e62c281b7034d188e34c8622986f1a6c2e34c358aee03fa2d2c1b104a5168e043806f0b8e17242d185a50bba175c07b8423019130ce10e823c98631a6c2e74a65986208745324c31847a084c532466f8d4219ba617c577185530b62e085a50ba2027a615c091020519fe10a856e8b5b16b433f4c2980662f6a613c5870a6e0a1c1bf46018aee040a2d8c5b10c01309630882429847033c1064c218a96165214ec559053a0e5a60fc1df03e130762b082150ae1306e2b0859b043215c22d7c65f0b5e18641214c198b3215b260bc0cf075d30560a3801c8b6716cc3084c05806e05921e6c359079a3012609c5570b2930461ac8c06981f18442fdc6ad0bf5303611081f09817111c32186a10cb930261ac83cf180f1074602c0b50701300e1b083cf083202ec1c04c01843a02ec0f84bff8a8615aa5fec55f07aa2fee2cd8bf9843e15c2343c6870a551916349864497ef195c330860a8c9f1ab432745ab8b5617fc0fe4bf588ea2fce2c6837e97e3155c0fd43b98a8e0ee41a8837097df09941864bed874a10ba5f5c2af0ac60ab233bc6290bb319dc2ec41498b02199c34986a2828f051c0a4854097d314340d9851697cf023c1b54be58a5e14ec1d64be38b3615d25f0c55d0ae52f7e130826303d615021d8c15700390eae1d8853107550c1612f830497bb0b7c12e82ae97b70bb40284bd985ce0d325ebc58104821a7c350861297ab058c0ad801c97a7102418084cf17a30f942c0864f179f1ab434e46658d4219925e6c195179716042fb86810d492f2620283e6978f164c5e2c68d17871ab43554bc18a7614c424b81bd092126be1df83c5135d2efe2a185510ad52ef61ae835f00392eee0ed822f04492ee61df83c911d12ede48d83bd11e92ed60e384d70329) (ReplayFast.packedGroup 6 0x195c2aa842d0d6a165265dc41906b60e0218ac315095e1cc265cc4cd181d32d66278714993709e419143ed80aa01641a7835b06b21ca4391842d07d932262658c88990b0d6c1c24c7780b2015c26484df19361cda1f5c15f03e90c5663b868f0cde194431a8c8507d61c7c65a8715196609bc2068cad00b2014c1908475089e0c5265bc21d03ed32d638a8c8518ee1a3c31a865107d61c7c206805900a60c8c659c4cf0e690fae02a805900a6314c1f583e90e5210641c2826f050e1c3c38a8cb1867a0c7a63bcc770e1e152c1e48bfe995f18d432e44c389a21a7433684c29957159c1054c778a9631dc6554cad80b2015c26484df0e2a1cdc39a8c4f19323222655cc850a962ffc1e283bf0e3e1c8c654c287194f0d641c14ca5850e0e1a651c6890ce61312650c53b08ee11d401f82610521327e1ac8380990b321464f871f08261c5264fcc8501821b1420b8714991b32343624c9d847202cc3624c9b8e6a322627384c2990b027464280bb0e3e0f1402c805319121a3c30286350c860dcc2948c9b0afa0c8438a4c9b80aa015c1154c898176322438f4c998cda18ca64bcc8b0e520d3c1b083730e4632563218427192719742234c918ace033c1e783ac97eb0a1c5fa4c85990a02ec38f4c8f816a1b121f4c42507d10fae02a8059069e0d6c1f58728991b08cc3794c8b80aa01645ed83530ca619141b94c85813a0f142a58c850c8619bc1b983770a4e1c5418ac05900ae0c542628734845708ac3794c89878a321e2a58bfe990b1a3c5ff4c838b3a163a640cc5d06e6148c5ff4c7f868213541904c7d88ba116c00e4c438822310a63dc66d0d392f6e2038bda8ad715ac1214c7984621bca63bc3b517fd31d60a88c73818207d2617c4c9185d31c60e3819698d7015402c841d08361ca45ed871e98cb100c2c74c5f83aa145a62ac3d71831313e02c8053189d303e02c8057181d314e207871498a305540cc4c4f86820c82621c05500a608dc09c8114987b31745ff4c2f80b2015c26f87310e6a303e22984c497db076c1164bdb86a60faa5dbc25d05c20ab25dac03900cd2a0e2e985bc94f7043402f4a79988a013253ac09101f529c604b80fa94df05940f081f094db09741d282ac94d303ec07f809907f1299e20e858e94cb09a4133854094c7098c1484a5f86a60f9252ac1df03dd294e2ce824e949700841678317009a284650880609487303c1204a39806a01a251bc02d00cd289601b8a24946b00d40334a25833e01a2511c2570541287604480d2852b098c14a4a1b8826160250cc2070406150250bc31700c128563098240801f03242ec800e8347068c2c74a13979e1a724f8c25d0521237e00d82928d5b051c0b246a986de0282353c61b0b011a9626986608293052423746a18c9a14aa34fc5810c36090a131c26304c2150234dc5990ae9168e351865f088d04ce09985a28d3301cc62a46938102317a345c05314691a1e5dc8bb6818f04b40634681825a29d2026c043009911be2a2846e830b015c0c240f780aa03da151c0490545017e029805e8543012415040c9808a0322181c05906050186029806086ef151c1bb43758a8e0dd21b9c54706e50dc62a383708cf708d45da46798d261a1a325c6930c9517fe34985fe8ccf1a4c33346618d421a7a31ac6a10c6917d635085f48bc71a842f145d18d161742317c69918c9167e34c859e8c3b1a64317461b8c3a186a306c61d0c1917e630e85f88bd318742f4465f8cc2197a32bc6610cad1936330864c8c931984324463b8cc218ea2f3c6610bcd19ce34086728c731a0431c46698d0219a2336c6ad0cd9183e307867a8c43183c310465b8cb619e230fc69b0c3d160635485808d471a9c2c0469f8d3e160234ec69d0b011a2635285808b4f1a8c2c0452b8d1214aa007c5a7001d167e2cf800e8f7b021c0228c3c879b10741e643fb8aee0fea1fec57707f90ffe2bb83fe87f315dc1fc44018aee10023d4c55d183118b613282ac8327064c50d45f7832628522edc1931425173634085f68a270f440eec55f0ad9062e06a81f082031a642ed406f94c6064c2898a1901c629c40c580f11472292c0ee8a5f00f629b402c8193143204040968045088a29bc0288bdb05ce0adc3d48a6714d201bc12c838f0c5a17323d4c1bd14460b9c53c4513831630bc07881931472286408080df01c6161c29b838114e2292c51b8a530326286429a852d00a211145378bdb05ce299c5348497075e0dbc242838f1355031e03f80c683bb06bc0ee429b80320a5a107c193142d07760c58a6d035a03c461785390a5a083c0ee8a55097a06cc5324101805e161c2bb81008317290c14d81b5032616144f88a1914da297c52a81bd14ca12f428987a900a200bc018802d189e06940c58a1d0e991ea65328a5f0326286429a852d0b061614173850f092229a427e8a248a2729b414d81b514aa27c40de8a65097a297c0c98a190b06161c2bb85850a2629bc27f88df13ee03d453187a90f7929ce065809a945f050c0b24a23864e0cc454149f1835e0a6a46dc4af13c11f5e15483ae85370a6c3eb8a52907f00c402847d782ee297a3dbc0d9041d1ea606f8122853706b42bb81b30fae29543db8a6d14ca12f4219819314320a6c2bb8a7b18d60b9c028802f005a313c50e87a88f6f29540d987d70a5a1edc0c985371432)) (q (ReplayFast.packedGroup 6 0x7d265ec2830516007214dc011053532d626d823502aa070c0cd4cb3807201b2658c55d195b166c2b74ca58b360f6c2b84c8b881a151c6454c9d88ee326e29e81ee992f15742b74c938a7e07c2647c737089114ae295864906e1323626f858e9917076c0a74c2f985e1602640c5630fad31ee61e85a698f310342a183c50d46169c3248c8098ef0c041f24c6b83060c045a84c5389c2069a628c6730c11303e0c18b5798f61302569cc570b25053e118814e95a314f40fa410b82162b42557c551181d042e5ab8ad302162aba2d5c5ab0d612b465688af2985f18345194c0f83fa2ffc2d8869697f710941f34bf98abe15c25d8c6790d612ea665f837095a32b440868aac96af041c0848aa6965300e4034414f89a2060c34e8bcf044905360a6814f0a81172e02b85ca959f021c2e44acd80b20cbc3174acb816e07da558c5530b2529f62b1845f09251aae355868c94f3114c2374a77846a071c5eb4a3194f20a8239cc6e107cd183e010831100c117ce30785f28e6f197c35146a980561aa22e7c2d306de01342e780a08e6b025c08145c9808a1722398c03f00391ca622f87238aca150238fc33509020a8a38ac09101a51c3e5df8bc50b291c161a883b706e51b161a886c48dab197c35a46c5876e28ec1b9867b8c8a1ac2336c221149919562cd864d843e15d21f6c561063f16642b7431586c20fea14cc08b01f508ae2738592833b0a64115819d18a6197c3268649062a1ce41da83db07ba0f541f6871e833b179c629819d0d8a0c5439c805500a6045c04e831f0a2714cc60643ed8e1e1c8c2138351077219ec223422b845632cc38a422b98a60a64351860b0532015402b851f04550a66646819d8cda0fb439483150e72015402c8057080a0fa432986550c8a18e433986d50e3e0d4c38287350e6206742cc82990e6d067618a8739033a144c2b687230a5e0edc23a826f06e11cd61f68729080a016402a83e90caa18e436a871f00a61c5426c8c9a8e0b13246178cb50e6d1b5602c805507da1ca420283e90caa18e4336841d01821b52379c37f0a7611d236ac19d00b2014c1c38ca504de1cc438a84d9064519ee1da83150e7215541cb82b907ba1c3a336c3ed0e520ed418a873900aa0164202842507d2194c32886450c96197422383db07ba0f5438f870f0e460d4c1dc855505720e5a1f6c0b307d918de1ad837e87db0c5439c83ed081a1c7c1ed8cba87db106c2bb83150e720fb439b85990b1e132427084df185e1b54398867318f2151434443ed883615dc31b83ed0b1d18de2648cb500b2015c319866d05310fb618a873900aa015c2cd87050e2a13546278633179e1bcc19fc22f04510c7e18a873918862fec382419d862a1ce402c8057063e166439b819d0cba19bc14ccc890e69067618a8739063e0a6438f840d033a027438783c319161ca42cc87370686325c2c584470842109c1fc87230abe0ea413282ae85331c3c18a8739063e166439b83430b160a641bf835b06b20fb439487230ca2101421283bd19250c7e0ce809d0e1e015402c8053063e100c5fc871f083a106438a86c50e520cf41f486550cb218e42f483210afa045a18fc299062a1ce418f871f06fe14c42b6431f863e1b5414c870f14620f0c39485770b1e138c2708715068e1cc439b8275067e2ea218fca77053218dc38f837f063e14dc398858f18a632b231bca77033a02743878547146219ec20687290c6e1a242bb82770ce6163c63b873094ef32740ce431f86fe0fb432a85cd063d28c602a805918d62f6a33dc4d10e6918f62cc858e8c6f151c20683c3089f32fc1bb431f89b6014c02b8c508533067438a831f0532105c64742998e2a0c7c659826f00b2014c19186330cda0a641428731181e1cd214cc26f00a6016438a819d063e32cc191863d0bd20df401e829305320c5439c844f0b1e14b42b6444f862a1ce42cd87051886323a18fc715033a09bc04e870f00b2014c38f8413196218dc32283c306ed0a6602c8053099231dc64c8322833b1c3c65e871f081a067418f8cad051f0a3c00a8298863f06743878cbd0e3e0f0c5fc83150e72014c18f8cc51462163c2cc873706860d1c567431f8e1e32f438f83c317f20c5439c805914fa163c38a8599067a0d1c5d8419d8e1e32f438f819d04e61c520cec70f197a1c7c18f83c317f20c5439c805300ae29dc5658b57033a163c2cc873706860d1c5d4431f8e1e32f438f840d0daa113c398827709b6016402987150e6a0cf418f8c99181d113e3878cbd0e3e1b541e1840d17f2151c6568cc3089e2ac45668474889f0c5439c805900ae113c29a858f0e6a166c2cc84d1098a1c1439b86750bf219ea566c03f0e1e32f438f83c300b2014c148825f00d22b32558c05900a62ac4594847d198b00e412f829099870c5439c805900ae0544661859b0e6a1c1411a84c30b32139c39b4cc38ada14bc23b4cc18a7a11ea65fc6490d4531ae32a8673062a1ce4635826f04ee1cc463b8cbe98d7101c3298645062a1ce41dc81dd0e452fe6201858b062a1ce402c8053198231ac3628715067a09cc18f86370c7a19142f483b918861c8c382855f17f13306201805900a6195431c8715067a09cc18f4cbf88ea14bc2b64cbd80aa01640298cbb0e5232f42018715067a0fa432a863919660c8265eccbb0e520e041ac83ed0e46) (q (ReplayFast.packedGroup 6 0xf442b9446f84de11ba6fac0b507b60e026bdc453098131362768c4c932b26542d348299af620a26f9c1550fc937c653282b49bdf02741da83729bdb10cc1d64deb816607d25e3cbc717fd37a61b18bd49bcf072c3ee4de5813a07d2341c65d0d5e1a0a526c21d1499378e1b185409bc3085460f4ddf8c9e0f9a64ac0bd02c607d21dcc3c3192a0ee2605c273067a0f0c6058d0e8d07155421386828cab0f7432a4d53884e354a6eec3410a09376e273866a9bb3086c2b94dd7851611e26eac1c319b5374e2c4825298cf19846334dd188b2372a6e7c0f10245373622c84789b970aa46b64dc9862214126e3c4df1a01371626f847c9b8310346e048139b8a137426788129b8b260c26887fc9b87004c00d82909b83103c202897c8e4711643914dbf881e24e25fdc35317f536f625284b9129521c62a8854d10e136ee1e1885e9a63070c1204ba18792239a4a3cd31128e2e8263dc2ad09292e864d883bd12a12c6e2a18c7a887b10f45d08445163510f621f843d162d36e658c8b9f08822e926dbc25f060d1ec620e87b0900f201c26784d1099620224b1c341067a258a4fbc9f709a220926dacdb5099e13444054db5906a13744d14cfb884e0efc6b28cfa9b67107405a83d9070d36c626f863c99b333642c94daf855a125a3d8c3db0f6133b627384bf0a42164a4d0c3dd17c120ce1db8cec900f201c4d084dd1065201e26a84d7100d1ec605a83868e9b1ec426d874c9ac710946b14dad880a103c4c84dab8aca11842a04da9880a10443d64da7867a111a6d2cc0912a9368e04e81169b4310443ba4d9f89be331a6cec5630a81366e26684d10e913526208840f0f21110e1ec83808873352422184391b33090c66b8c129a932efc2b5868d087635226cbc40f08221e2a6cac1c317ad35766ae83a89b27136c3304d8586a60d444ea462b8cb618aa341c5911b0a111a234c4690d05364626c8279175115d61ee85749b1f109c2c84d8d88261a226c5ccd90cd536262b2820c83bb0f540ee4ceb884e33aa5d4c5471751361e2b182a90751361619c84e50a19360e0e085109b031394335451584d614526bfc4951afb06bc2884d7b899a35ea4cac66714f520a641484db09b2201a414c82909ba26526bdc4d1099e200a6bccbcb033135de02e86a30c760c8a3c3c40d0822103c3c34d75806e019a6b9c1390d3d35c60e081a49adf133c266899899db109c67687049adb158c2484d6b84ca0c1a17cc2f300660be26b4c0f50efd359e2aa842d18b5359636a84469ac7109c4e64d618a9630f2662c54f1989357e27689e89abb14ec2484d5b819e349a335c5570b251926324866a9ab30d9400e4d578cbe11326aac4591a9d046609c81189aa7154c27485909aa3157c1e883a89a9f15742484b6196be2c1c2208b60928f0efc1e489469a9b0d942a04d4b895e1dca6a4cbc318251a9e35382448d571aac5ff44c788ae13b42634d47884e0edc09c8ceb94761b546754d45827215ae2b58bbe9a8700fc0d5473782721cda6a0c4d30b0134fe1e183c512d934f607482ef01c934162a28d049a770b9424a4d39827224da698c3c3078a0edc4ae4d1f909a164a682c4cd08a6328a673c54b18f533161df8c7a994b0edc5d24c4f882e3312387c5570e1d171601585c4800b01e40024a7b899a347a50bc075142d29e60138a7a87d310141f44a4b89aa313a345c07514950c9e010868a84b30c9c12c4a49804e3412523c59d19cd29162668a78947f088c6524705881a1c12063c045018d28f602a857700b2291c5f78a4500ae28fc0da8a3d0372292429a852d1a6134de0598cc89a6b01a400a83069a67006c1834d318912126c0ce4d2f87362eda696cbcb032d34ae1e5837e9a5317d40cb4d2787a60eaa2e2c36f014500062e28001001228c2692c14302e1348e29e84969a4314fc1064a1d943a03ba3b7c22f04661dba68ec4071a39347e13c8a789407347c50184d509a62652501cd1f140613644d04d1f8996133c26689969a3b105420987888563159c2b282b09a3713a4273896e9a3312d425189729a2f12dc25a896c87e702641f94d1586b60fea187c46100390c0e12e82ac84b3096418783029a271664110856e8b43015404381310b41344606485d51862028a687c40706a60dc239bc737089934363218370848f091c226865f0c31342e09a8395019134261828cbb0521341e1b680a09a0b0434039806096ff0c4c0304a9783062eea15dc2bb152e0b4c5bf42bb858e0aec54a4d038a9e2ffa2c7c4e10b1d001e3148c470bb2312c00380c89a03116423b46998a7614bc1d7449980aa1a6224ac4990a5e125267fc2bf170133f616d8a9699f7152c2c84cf9871210d267bc3f5086533d61e7829099e7096c1814acf82622b3a678c4190b1d33be6718a9699db190c32e8ceb881a1122674c4df08e9339e0ea825299cb101462d4ce3858a0b3c5bf42198ac208646564ce189c6163a66fc35106e133760e5824699b7304c66cc24119af186c35b4cd58836163a669c4e302be33040f74cd188b2125a14ec5590d420a72002c5bb0c520b140024ccf883604a21f9c3f30205145613685408a2314442c48514999b03c41134ccb8ace1502664c213183d1b1620686c4998b08e46624a398b1a049451c8122998f116423a4cc589ba0174661c6890c720c9265fc1e3015e) (ReplayFast.packedGroup 6 0x367c0ad81631a7b0a0c65e87ff9cc21f7e05381f08f8b023c402855d19622f842b787df0b12166440481d7095612dc0e588030fde2d6c22c8cc703760b8424b408f811e202425a82211015023e402808f0aba158c4058ecb0ffd023e402808f0442202c25784b910061fbc6e38d9f050e056c1378cbd0ffa202c3e283c5081a2efc347864319be0dc43ff834f05520f4c06683ae900b201425284a70946202c3f788090aeb088418fc5990ae9023e69e880b042a158418f880914aa023c2518804811f159477987ff011e202418f880b1d9712bc25c88030fde367c13782870ffa1034765431f842a0c7a047c56503be12d425584b71016200c3f7821502b615bc2c48583198e1c8c60f808f19793bce2b28d3d101608542b9856f07a216643f784b710113bc622f82ab092d34f625284b5100a34f44044eef83be3b7a69ec213095e12e440187ef1b3e371c1418bd50196029c69e4eed81760f641c1426d8a760ffc136830697632ec42ca4eeb8aee106c31e4ee9846e090a773c365075d3b961088c1e9dc708cc3304ee184222952128c1d50b3a094274ac03f1d293b7e1098e849dbb1974357844709f6164276dcbf707cd3b2e1dd8ecb190d16ae2ab85ab18253b6650284d9134517760118081020e01dc07b85dd00993b5e196825b054129b616f8a6c9dab020409580f68b9f008c2e74ed385e20d2268ac4191a29333666b8e828733076c666435780fe0d5c1cc442381ea108a221c41d016a110a2f5c3d9197504ee03b813b0bd60132768c28719d13b1e1ec8ec69d9f076c0fd4ecd89c216740ea850e9d971a3c764c64319bd3b1e14386369d8b137c1438cc6800b0ca40024e29899a38a26fac41d1be935ee2668d7a94f301cc53c4a4b881e292a71ec41b1c793abe2718eae8c6f106431b413380aa04ca003c045000d28c60968e908d030b3c012804c8007001416285d90d0200340018a30959f01545674d938a8a364a36ac4470daa1652761c1cb17ad3b0601e82909d7f04e420884489d7b10946094ebb81a208321dcc40d077139a672e8e689d7314c4299809a9d6f116c14284749d6b048438a80e49d6714f4297820a8bbb17742db4e2b8a9638aa6dfc40d1b7d39fe2b284969b7739fc6dd4e57851a395a758c40f19893abe22e815908ed3ab673c801c9bc7159c6f14eab83a206aa2d1c4270b4539be0b18e6e8e53077c3944ea983060652753c4a511dd38ce71983bb078e23a2752c18101e208a2751c28506ba0e12750c5250b2938de26e84d1120135362b18d4c816310342078986808302c40204c61816638dc63081289d3f02cc0944ccb8aee39746654e9d88420c5274dc40d081e23da71ec0f91c79332e1b08cca98f738bc63d4c6198c2162c26f8e749d3300fc23a4dbd878a36f2630c3490b16137c6304e9789be11da50bc029142d05160a281869d2b097c00e4e93843a392a748c07f01913a3e0ea81aa9d1b14e45264e8b897a0612634cc6900dd09ae135830c9d13107406083850a760d741af8bd508f539fe1e48e769bd339fc7348de89d0f08d46984e498b2a304c7244e2b8aaa38aa742c0cf184606ec6554e5382fe2a8271bce53006e38dc0344e539ca6137c23d853d1bd53a0e11782429d0308bc5194e7f83be332a73ec231146538de71b853d02be37aa73cc41b1cf138de26f8e531c6d39ee06680e69cf30da407c830707fd39de42983c510bd39d61a485169cdf2f547308e6e9ce7159472e85409ce3057c6804e6f815607c2736c4dd033539ae12e8e6099fb083404a854085870b0c67e4e698ace3532729ce531651399e23b853d08b611740fa8e6581560072731c3c50fe139860f081e30039339e2a18ce69cbb079472e4e5f8ff60f0c40b4e4186c2390272ec1e70039394e0af8e52978f152c5e34b13971a11045894e5b881e0cf42264e59845e165442682289ca700e47298e57850a02d472accbf03ea078400e4e538072137c148845b08ed394619e88fa9c9f03040fb4e4d82be06aa611c5671845392e05981f69b7736ec43a4ba1974223d41e1890e97430f145d04e498aa62252723c22103ed000602480009c8b10944924e3b8bfe1ac2046c08d011e1502440c54b11012a3e71d8b2d02f22a3a721cd1912e212944bc4e4188360fe25f8c1db02d62fc271fc1cb19b538f61b483fa9c7705dc0bf8a8a9c730d0c4b1893a9c6f057c23d4e35852e0bda4d6c9ad078e0eec4ac49ad929a0f044d64e3391ce0f044824e31978619aa717c563092538b6298837e9c57154c4f04e2988a612fa713c4070826218a710c2791c41377e6ef869c986715546198590910315542ab88809c4b335c2c947398aaa10b41aa87390b21388e71184070812261a711c9b908262642710c2771289387e20e83809c3b115c2604e1b877e26a2662c54319893866212855718261abc62d86510a3a2f2270bc59d03a6094a70ac5630a820c3e22f830e9c2736ac00e4c3398660e62355c54b0d55358651d8d610d6138461df83c51019375611a8dd49c1f0f2c64f4e0d85520bca705c5f50c2538261b1845f1b39381e26d84cd10693816206842517f61b8460949958a8a2652701c27904ee250a324c64914f5362e2738d8a9c030aa424a4dff842a2f826fec55506aa10b439c859498330f7460c4dfb8b3219fe2b0867e9bf3157c1e88c189bef)))) (q (q (ReplayFast.packedGroup 6 0x13ec585476d881a1db27d3c4bb03093e9648484ed1215389609c8e249f47108406285aa9f4310f417380e69a7334e43e04f9f8a660eba7cec09301a53e6e07d83fe9f3312bc4aa4f97879e0f6415640b9815202e400e47d78ac61f5a2eec12b0bb9001e03e80069b1f15546c74ea989a23aa2679c32d19e53e1e1ec8f869eaf16747ab4f6d84363db27b2c5631ec935860388d609f2b07544024ef18ac63bc276ac1071da932a61e58ca89d1f1384747462180a6188270cc4051c3114ae2a3852a9c9330847244cfd83ce33f2755c4e11d55265626c899499db132c67645a1808a1682605c40d181536ae117822698ff103c63f4bfb880e2fea0f2c1e51b55254e213895287eb0fd42174c1580763052765c1311d95095e15e82569a4314c46904cef99de2e1205fc0bf015a0c3a7bbc59b1eed30fe12e8c3e9f2702ec7ac4f91881e136433042478272091a36ac4270da93e3e2708a669f1b17fc0fd4f8b884e31327c4c42718b5313609c8c4c9f0f02e414483829f0b15544528cd70b290dfe140837e9bbf102c07a8dde9abb158c1548d5c9f070aa42b183590751196e1378cc689df196c2774c4d9826335c774492f9882139c27481c7125d31066268c409f033e0450684ed141d3e0627384e914153dfe2b183ae9efb133426d87e89797084c3e280b7183d066e11c805d082e2f2c0cd4f7b8a8a151c4a44f1789ba3c5a2f7c0570bdd367622c8d9c841730ec1054f79842a29527bbc21f03de14cc2b84f759dfa03926f4c1df1bd13dce11e8b5a99d702cc077468583b61a122e1c3b719d509f6014827d0b86018270ecce7190e1aac34b843b0c363a0a701c4ed1c3916a602485a89a070efc6814371876e0dc26d3ce03129e09d44c2475d8826316a3a1c40f1b4d000e19480028e831d743a1822f0e811d7611a82310eb9113e2a3844e9ee329941564c51817a02ac18745cf8102173a093c03b006e049a112c4c118a20892709c1df0e531ca47094f5789c233c24ddcc7d137503f604580fc9983057c2c68f57198207d27b7ce6118d215023ebc3d30fad3cde26e84d9104138e64c884dd104d258e71c8963131d16a612b83350b5128e62708a389abf08cc58d4b219abe27aa546cf37151a05f45904f6d87ba15842b94c5f8b3a138462f4f6b9cc207d2568cad108f1375e22c8dd683e7077c10980b703e53da60ae80bd03e93d9e1098a549ecb117c15584909847077c1098c229ec70aa46684f6184de334a7afc237045e1d8a126c58904992dbe27e8b6e9ebb109c4e74f5b8a6214fc1054f59879e327a7abc285051a0df61be8e549eab078c05583ea9aef08e426e8d769af308e426e805d082e35e27a9c287070614ec674447b89c611ea7a8c52f0a622fd27a7c18303b608c41124d8389ca360c1204f4d883a0e041758c5686e30d4413c841306e13d2e05581228187057406181f49e9301ec6254f3b8b1604a278dc1430e612b361df83c51209002612d8f1a800f0ca409682c1071e001c0048f3a800f0b04096838f000d2a9e164871e954b04bc566409987ea0c3204bc09701323d1a551caa7036206ec552817715453d1e245848f0a813d162b2816d09253d0e03b804c800f001c15045b3845e16ca1b5c2050a82098c04a8bbd06d51cc613187308be706142f984ee9e83103c26e823519853cfe3f083c50fd93cf672e8caa84af095c38f463f807e0a5a1a2c63f0689091e11b8411048d1cde11b87369e7717240038f39801a0a82543cf3902f205d45434f39963e05f454543f187e203fa79bc17502f22a2279ac237045e1d7a799c4d90fdd3cc611a82370e89343e33d8d0e9e5f00cc0284f2d897a164a795c54317ad3ca616f84909e4f0a1c5d64f2586b23bb2401c22110053c8e1ee8f218aba08842b94f1f8a6614f42484a7789ae29da78ec05d06491a9e09c86a6842f085c127473788221cda597cb2f090a2db2691c5331a453c6e62382a28a4f0d84200446f8a6607ba1a7c34f0a4e11bc62b4f1989c218f20d5c4cf082e19820d4c1a9035a06aa3b6c4110ed938967128e829e2f08e42088660988b01fc09a80c89493311476b46818b7e292203cc0790d013c5669f89489e2713646614f1189e2143a787c55704662b4a786c1bd035e143a6b8c22f177609040c08d709e1708bc5eb414b829607ba784c39b0c593c1e046801c9d5308c475448df8026237a782c03500d93c0e0f081ee9e03075c738c4e31ce13bfe27184769cd339a400e426b86c209aa60bc567182d33c62bb8cf09dfb00b40344efb98d2097c0374c9186b2324277cc03d06fd34ae0ed822498af10741c24bad86b234aa25fc4cb175a19cc25f8ced0a36315a5d6c6b30d1214642c945b38b662eea591cb2302f605d45964b23964605dc58f4b4b8a8e10543304b49975a2d242408b4a975b12142418bac9def3bdc4ffc4a5095e12d44ff4ef79dee281c2518a009def127c2558a0c9deb12c45034ef383da094a765c087019137de04380f69b731744052430385be0c0a6b0c0210099188602b80551551170e31085c29377138c23a477d884a1df221ec43d1b7120264dd83c51401099613282b48c5709b41ff8db708f107fe31584ee808f011402381fe900b13840d248038abe37da3efc3bf1ac11f1673087df0039023e402808f0f8a202c25784b50972200c40487ef1b8e) (q (ReplayFast.packedGroup 6 0x78c38f803f125e057c00e82810146254e46c84b1116d028e05d8cb70e3e30040f1803f125e0074140815f014612b625788b08147087405d8cb70e3e30040f1803f125e0074140815f06da12b445e833d0146291c1a3492f817632dc01f8c0103c61c7c4a9801d04de30042998a3f05020a1445e892f0faa22c446c833d0eca150c6274953817632dc38f803f14fd24be05d821d183e1074604812302521c547ba47bd9f0e1f1414085c88e3f078460046f3850e0f5c2b685890b161bca25fc41d070d1236297853107ae2fd2245c34917d1110e0178050871b07cc028436b82aa17e47544205840a12bc68b84b912d508161028ef512f108162558d1681f710944f740078062001c0284097884a254a049c205019e0da41b54007812e037c2458d25037607ac76f8443012610d40de8007017606bc5a984bf16fa0e345b0409385ce001c0a1848b0376024c04b8d2501be029c05980fb0062007412a81eb1dbe02ec0d781f9037a06d42218b53056e28dc31084bf16fa031456e838d16ba1234583438d9f02092c1c684fd15d60eec5bc448d808a0cd438f84810c52311c24685d91e9201cc3de8aaa897f057c77b4007812e001c2458d2501be024c06281bb1d6602cc0da81af00622bc2245c031091628bc25f84e1012e02cc0da81af146e069a30fcb111586042457e44bf8062025c0a18007014e110c00e82a715d9122e04b8143000e029c2218031003a0a9c245448f89ce12fa245cd9f15d9110e0708096871b24bc62081c31231025e04b8aee84ff175430f827e812f110c0a18007012e0ce40f481bb0126031401880e309fe0bcc247848b06d20e324d4c1c3039620da21bc5450a8e26fa1c6c42f1f41025e2218143000e06ec04980c5006205440718213043a08840da84ff0b92025c173838d1b3e10d421b89a915be26c62578912935310dc56f89a9095e231a4d4c9b1095e26a24d8c4af045e0f1443c89d915d22d5425d8e1c8b8b104c13c8f12886f02c456f89b11196262c48d89dd13ca08bc4ca438d8696025e0188143000e110c2e48093018a13fc0de81af0442038c0f481bb05e61444247848b012e0da45cf84370b8a0e345798b6f17652b6e6f18e688b8b2c5c2ea8c3115b601fc2e28b9295bf2b7c1ca838d172d2b7e5cc838f1749110e01881f1037a2b7a049c1430062110c06a80d915c607c404981df0f8a06f47b280d2888706ec22180df15cd110e2218aef99923492575c9c3094a272a56fcf1f101b0a9c7304443800e2bac22182f315be0d2a246c049066a3122221c143000e06ec0d7803109fe17242468aeb15be0b9c247848b054e31a440680e90442110a246caeb000e2b7c2468aed86960bca575c2e901c2038c5764adf95be0bc45754aed978a07c256fc14300622b7c27f8eef1a492b7e0dd843515be2bbc21f8aec95e328dc6748c53145d2bae0de8d7c95cb02e41c14ae39a4a172e06a8cc886d315dc1b445c9977a3bb21b4c54106cf0da41b344ff8fae0d8c6ac444395d62b8c57684ff15e10d9e1b3801c812f0a9c63482a7012e0072003c143000e34947b68c29037a06bc2888ef7197a2d9c05382ef17090a6e248800988be2f2a003c2e30062050c0de80091d2a0c3c6a780068013172c0de8b670535001e0a181bd0b9606d40dd8b67035e001c0dd8c290b92037c5bb4007806230a428882e305de2f047bf847f0536007414082b7000e2bcc004429b85c63c7c5e082ef014e026c14d8443197603fa2e5c2e316ce0bbc0a18bc1037a06ec0d781b508fe0adc65e8db715ca172c5d384fb0011172e1718d55050e30a41778f7f0a222bcc28184fb16d113be11b869e80132c645d38aed065601f4022812d00122eac5ac85cb097a13ba004c12d008a01f45cd8b55001233ca003cb090a0613ec0038b7095cb029c2e440078a0613ec572800716d92d9e17180d517cd2d4e5f08f6d1a492c5e7658b008b9330a42e481bb15b517262e48c2903762c5a2e4cc2b05de0b8c61481b5035e06ec0de8aeb00fe2bac5b38b9517462d4c5cf812d00f60cd402b838f0b9130ae1718be781b2307c0f88d25178b06f478f44ff89fe2bca5c2c21301d10de61bc8be695e726bc4f383b71395061609f818495bb2b74098812d15e52b7656e812b15bd2d7e20784110f1d2c3e1b4809a95f72f947174ae9977e2f14335480d805e3c1a1e3c3c1078e203256cc361075904860188a6e814b02940904103824204a420d81029583307c11e4a7985922e12052cccf1855028e56c8189056e36e454c802314f20294051810500fe02045748a7515f529e658785d10b82062415b8db9153229e4560819f02fe2d7a6dccc6f15822c3c53c810d004e36e42e04cf380ae312a318ccf30c623b5a76dc4e31db63abc65e43f187e60a641f883809c0f381c41584d11409302e2128c0a9f57154c2128594979315142698ee29487290c5f845298c0a1944113852917912fde5fb83e89f5305ec4524f5b894a1e0239bc3430e6d330e32c86570c1a1ad46614c2199ae308276dcedb08e90ebe2b383ae9e7b0abc34c4edb98fa058423e4ea1882a03d41a98edb14650ebe1d78f5b0376348261dce5d0ace30ec79e4e83882235ca661cea11b552c7609c8ee8889f2d2c32e854704e60cf41e1844f089a04346614b0b82723a0a584cb0b161213f458e4b0b8a06) (ReplayFast.packedGroup 6 0x162c2874385982a0e122ebc7d71ab60d842194363895e0d8a280c4dd033513de0e188a4895b0a0405c446b882a101c3d2446982da39fa233c0f9161d0d8e69b83628723109c2a183908803103c206897e873313945e343919dba0e44330436394060d8c25a88d7046610442a18ee30c260e64585892a87333b9404e8ce718f20ed43de89bc8723140427b8cfa86c712d43d9434f846e2d2a19bc3631c29063e20684110ef104de3c082390fe903ce1a08c4e81930814023896d10be22dc2a280c9026e1e14119841101e606144b28f5717661fec26d869c830b08cc75e842501ea14a435740f3840a011c4b6885f116e032409b878512a2076c0798965082208cc2a28557030a1fec58b8f890d3a316c4ae8bcf08420d845198e21128a03c42008d76830b15144a284d91e1e04fe2728ecc826f0814064804712da217c45b859d03b6151409b895112ee04fc4b28f57170a1fea09fc13712a225dc22984cd0182076c2a28557080a3af4212814f0d5e2ec43fd866509c2299c1a7853918e904de0ed80f312ca15dc20d858f12ee322c3fd40f38a8a155c21283531762114c4bb40c9808e22dc4b688f501e61e14117854501923a0a079c04711ea22dc4b6854510be04dc4a880c90182107447a88b7045e217c0798b93175210ec0918bc5182504de2a2840d019203ce117855717563e2434e8c5b12ca25745e784210731032626c8944808f011c051813710ae032423384ad1e2a251c20881db076a15442a183c501e617f435781fd03f612746098593018a059c4a5842109ca2f9453e8c7a81e73b8c26c8938819304dc2a8804710ae081427a8c870d1e1a3430285fb031e12b40ed870f04662f1c55781fb146634ac0798469082204fc19b81350aa2150c6af8be7099a06142f985f108a2175c3428391019111a630282331a5625245a584bb12d1063e643868f0efe1d7c5e384e51d9a1de44a9874508d2364a09bc04710ae2164051875310a610542a588391b762da2023c85708d6011c2f7818f076a1df40ed876d11da1dac5dc8411026d1db6257877f02721db23bec46b0a8622c444e875f11563a0a0c7c46b190e1aac0c7868f0d1a1a5c3028bb30c3628cc3be80f5161623aa3b6cc2517522e622f7c46b0a8621643a9884517c23a0a023c0470ad712bc78a4467878a1de209bc13709b2239209bc543093a2bec477404790ae11ac602855117fe1a3c34686970c0a17ec30d8bc7031e076c5198d2b155e011c0fd8131027e04dc2338b0b1745119e2a88bff0d1e150c3b5876d11ce357c6c984671f4e318c765418f88d622746a2875e826f321c34b861b0d562f1c19b868f12921dfc4768b4b0ad6090425d818f026e17ba455c4d91155301642c88390ea6214c2a5841516d32f846af485796d2028c1028b6910ae0ed4090c0b3043a32dc523812101dd215e1028b6910ae12b40ed8aaf018a3006059821d196e291c09080e490af2da442b820497cf08c46c948579cee1674355842510ae15dc20d80b3149a32dc2c7812903c230125b4cb69095e1f7c6d24b6997ce041425684af16d10e6620d839906292da64a48b6911da34fc5d1c1db177e1c3c5d18ae897cf216441c8be70fbe302442a4be7908a08bc73b8e1d17c313644284bc581e21abc3028a3297672f0c5e78c1308422e9c5194bab884a33925d4cd99184a10845d3c0f11a292e4e4b28c09080a2e4a5d2c10714652e8e2b5868f0d2e0cdc55786050c3628cc120807b02652e6e0a8809d196d2e666b4895e95f7155c3308c5b0bfa1abc21081fb03fa164c0b380c509ca2bea5c9c9651ace25725b3cb670ef105360a68186970b053c207894496fb070c0cd4b6f84262c1a5b0c4a512cd2c1e05d8c1e947f1044207877686bb0e1451f835f06ba05741d8446b9e6a11ac44e493d960e2d8449e4b6d883a04a25b4c8b1045e23b2584c3bf12ad1f46584889d046a1f425b3c78507761dea5b0c4d909a6250a5aec54f077630f25accf310ed608e43ee440185fa1002295c231163511ae11782330ed511a620a84130eed119e2a7835103b611a4233846b0a552d5669b877e96a7077c7b84b198aa22c6a58bc4db1e652c4660e8def1bc12c26118822f0fb92c1e26a84d912d501b60368cb3006a0e12579c3cf19752bc605d8cba8b5f16bc2264aef817a3992575c15f09c63272573c53f1f3d28fe51f81f495c70304639853f18ad2b7e0608c730a7e0e0256ec59d19192b0e1198dde955708cc7504a7f88323212537c0f11d0128fe29f8384945f0f64603853f18e51c7e5e18a3a88d311a45d4437b966205e454941cf8182324c62b40a3839e30040f1853f0e3e02ec65b821d01460e1401f801d1d4629ba051c1cf0f7a0f641da80bb1802028c2998a3f0a7a1c7c65b858d080610741bd847502ca00547cb892f105228bc673897394fe2804258897294ff129c24f896c945f08c41198751094a1d2a0e7cc01017632dc0af87bd07b214cc51f81cf1d9a08120e7c21d039e06fc125492f8a7a14cc5e284968f7b02ec65b8c010a7e0e0c01f821d03c614cc51f871f0f7a0074142892f0409276601f8a6e92a708c41198744925f00fc52381648147300429f80bb01460e142c6853d08ea300429f80a31dda14cc51f8953097212b245fc8bf11560d0445a48bf867a0d0c45f40a3817630042998a3f196e))) (q (ReplayFast.packedGroup 6 0x152c5ff86970c361cc425c88e71a621fc23b9c86d081221822fbc3bb008e00242b4850f128e011c1dd8c610bee1cc625c8b588bef002402383bb0a1e152c6cf826f18c22ffc25c868f031e20bc3218cdf0fe613444ac450f9b8e056c6cf803f08b2158c3f4823d1df615041b287308a1b143c0d7850c8777011c6e384df0012150c2ce84b90ee60eec429883f0fe22534456814503b6060c0a785f718c91dce7388046877712e42ce80471b3e15a463084df0012150c4988773077625945b389ad0a1a21543f988af082a13942688f0e92cb011c26f8dc70b3a056c4988d9f007e3bc44a9c21d0f891dce02384df0b3a24c46cf8773073214362868303092924c60d78f108ee7011c2b18dc71b3e00fc3f48a6305223bec0dd8ef08ecb1d945d18772905f063c58d4047801215a425c80468fd324bc1558e608edb00dc01d81288b93070c795408f9c6e023c26787e8896712d42528930815f12940578a09099e26721c8c40f080a24ec259898e841b10441c840af899613544cd4097881a103c4c24093896a12e44ba88b503061fe2004c0970012024c3af82f504263d9c004815f0126025c25a84a5105e270c05780070ebe08344ef854b1a6e1ee411c876d09ba2672126c4e31c9902be04b80930ebe002412683b509220a1c7a88c2705ee17240ef80af1be1172623c847d0a762fca248c4b5094a0f144e1424d812e024c3af8009049a0bd614382b502b6058c2e440af879632a461380af12c90ad623c8ad108b6249a126c093012e09347b384b5094a270c109854b094a12d4004875f041a277c5ae84270d621652106c16302b6077c2b3820d01a225942c28ad8849b084c0498f67012e1d7c0048b0901263d9c0a181bb035e2c5c04b875f05ea00240b1815f03be025c04988db0ebe3b7c69b854b056a006456c8807049a124246dc4b5094a10344e1475f897215a468c84a512e1024e00480930ebe0a0c46ac9531ecd1d7e049800911aa116423c8565009e001c6688493054e06fc72e875e91ab002422c8479162e024c17a82a712a5024e00480930b0a235446d4b53896a23ca46dc56516a6236a46ac00901263d9c2c288d491b705bc66840938012340422c84750ad2236c69b809291b7236c01f8291199610cc6484b17812e0d2a584c28312a507ce008828d03e629ca57dc4a5127d0e164b784d10fe907ce75b84750a7614d42978384819719840d584d1011d02b60568c56812f002404b84df042607cc0b1815b019634f467441f3842611dc0f980ca95b332f463e8474955f0a1c6d94a85894a1eba34acc871aae1a524bfc28707b22a12065c97f019631f24a4c2e3000e3342075c08d01d51d2e1e288128917321c673868f1a1a204a0c9c74b09ba1e3204bc0970012318426f848b03263adc56c8afb155e152c4a44afb86b20abc60b4ad98a960ed41e7894997fe12e434a8ea70cbe12944ab89490f012abe25c84a51611064e1098192943335d40d3419380122b64065819318fa058c0f94193983e002426f8569012e32845578ad91b7a03540c98a1916f12b662b4800909be2abc4bf8477107e03b2557c3df03be3a12245c48b00112a1675b84750a761174572497f8a7a25fa245c4df0b3a122a53ec0a307bd29ce23e8477051a31f2044c08903e925fe297820a92cb2f5422d8de88ef312e43bc495382b62f2a4a4c4271d7d249e22e80b88403116c79e40978ad2002463084df1b3e371c4938093807e11642b280931d6e36bc72e816d012e00745de80b9186a29ca049c03f08b215946e1829119420f7c4a3825d19a2001c0c9872317be024c10080ea924f159400484591b3e371c01f84df019e249c75b8359079e332c6f649278012367c6e3803f0522236e0b78ef091ab11646f44749846a08dc3a447af881a103c4c044ad87b232ec2568636842f150c42b84af094a249c78588d2801334dc00483ff042e12bc46d8567019e0f4c46a84a5124e1ebc4698c211615236e257823b1a061a5c30d84a5124e1ebc58588d291ab10842128ad9094a27a2404c4af084e08ea3e7c4a510111d0625289268ccb1d04332823304721f3a0b2c01b002a05921b1c4af0476365c662423b894a275a10bc23b06c6167410b48ab894a264a42bc4af1b2d12762b4849d11b50ffe25784b916c1022e1ad84191f36022c1ff48398b3a074c788400996de00223dbc5410b0e0e023b0c2370ec1175e249829b892a14ec230845f01720a6a05fc53b017e3d3214dcd3b05be0e0a04bcbbd1ce5002604b85d70d0a0a6c04b85d70d0a0e642b2800909250a6e3db839902da159414d47b782da0a9c5e5477d9d921aba3b6c40d084e150c62d475f8f6e0822342c3c5095e386a2ebc2a9019e175a2b5c035061d124658d8741046e08e46af87ce806b05740fa80351d55025e0ef80970176235204bc56b012e13943428bc68013118400440978ad612442bb8431012d12460ef85650ebe05b45e5845f14ca12423afc1df0aca12542498a6508c22f2a04bc56907be1a142bb809715091d16230853b08be02e41c0470f895e1d9204bc4b9012d1a1625c84af12aa0eec4a44665846e1d022b5c56b07323d94611816d179515ae1b184f10ad60ed41b18f650cca1a14057830f1e8a0072342c35905260e0a332c3590be216342c5848a8be33be41c0456b8ad212e42b545ef8b1a) (q (ReplayFast.packedGroup 6 0x5e60478093008e0d8c64a84df016607d40ad8ad9003239e400480cb1a4a293411e84a507fa1aac1e980cd08422d1c5f28d2702f233a41718aa087fb1aac1ddc4251eb90d8e29e81e103c60be665e8ce88127023c04980b5008d064e0608e0e826f0d4c63b410b895e129446940938196023c023800902421d140cd843901260ff44164093826e1034085408f811e032c0238193076a0eec051819b0e92028c0cd80bb1052215c1da80470a86169c1b1882f0cce0d646538f8704de0a0404981511ca9066e2578740812720a42a1809305f21d5c2338a450336070c3a043bb89be3b4475b89271ea5064e047804703263b44143853b1dd9064e04780cb0326152c5ff868d1786011c2fb8bc70d563af425f8421101210641e5845e8327032c42b854b19ce12941dd408f811e143406586650a96150c3c3874b0cc21abc2c98779078a3e92047c50d0cca064c3c380cb0012339c047874d094a1d4c43341938a1a032c19c87870cca339c34a808f027212940c9450d8a1a032c023852b0e8b12bc2b487ce8a1b011c286852b843a14aa1ddc1930ea60eec4cd452b89be32740b1815b0a562b62286c50d043a294c0df81d30bdd143606587871052152c0238bff19ce1a342fb8bc30d562f1c75e8421101212fc1e9845e897f12bc590445f86c20c541fc8a751ad60eaa14cca71053207c2065c0cb08be14341da80c1097e2ca45b6450d88be032c20e80470182383c2a5875f17fe1a5c30d868d17863b142c9879309ca10e412081c10e89122e14482811cc102d620e8db3016a2ca4094445f88be371c0238d9f0506032c2868dc11cf22f5222fc48b0a1a100c06580470d0a158c154892f1b8215dc1b0854108be11846288ead0eda07d23eac40f081a2182245c0cb0a1a15fc2458dc10faa321c35586970c361e4c21d82428fab15dc023856305520d84497854108be1aac18384211c811e4e3ef89b0817b07bc0fb80bd1cc1172657781f48a1f2bbc73081f08a1b1d7c02380090a1a1d2c3c9850f159a384411a85c88f2715a43f3843910a608c479f450d81961d7c02387930012371c6cf828302b62bbc28784df165213c479d850c8f2720a4085855117fe2c6c34784390c0a12bc3c9475f8916137c41c45f785f208c43af448b8012032c0238121949a300409083d31f3910e611a822f0fa9042e17c875f046217da065c0cb008e042c762885687fb15fc21c410b8f0e032e24586650216122c004850f008e3b1441e810b0916002428780471b3e0a0c183826f1d8a137c28684350b1629a41fe8813019520f62728bc710273844566874b0b91122e08580471b8e367c1458283043a20f2065c54319ce122c643881306a60d4434789d101961e7241ec15b0f891de63308613048610fc62d474d977e1a5c30d8d8315d1042e3f5854302161d343ab8d4b0e9220bc6734749895e1d22085c10b0fd61de4023883d017620a4437874587b217bc2888381070e1d142988f28907b1de402388290fcf21746738c5909ca0ed434284211ab917ae05d85ea8ef308e411b84af0fcd042e3f58009047a1994023877901760f6465d806b01fe042a3bcc1c1008e17dc41e868519ce321c34b861b04823df43bc486f89ca21762a1854b15a5214e25788a2907b0aa40d784f1092917de04982f9026e13442fb474d9b361d32416c82916311d5e00484af0ead1f5625787d48fd7074c10e859d04a51f2649782a7016e39823afc009095e20f22fbc3c519cd119e00484af10c90e462b18f6285f3002425787c8852f0be44978e0d04c60a5a1c2c35905523e1c3eb818f925e033470a4137801212bc4374093801212bc4464047808e1d7c0238391094a011c25c80930aa2119c57d8f5b147e1fac00485430fea04dc0c78f170c260eec1da87bd1d4e04e4490418f831e216c1c28137129615442fb47eb87fe1f0e0af8eaf1dfe371429e845b07d600f4053801c8ea71374267882c8a5700643e24467808e12944b743c189ca303a1ddc54317fe032c3474201819a08021c8cc6107fd0b5e0dc81e99432069206ec40d1635024e00484a510b5011e00485690972011c73880c8808f12e416b80090ad2011c06483c10a56024c20e80c10f861fac75183b51cde07a45ea83bb01ba119c2a883910fa22c6a049c4b9008e1d4c25c80470a56150c1e08b5907761a745e78b5301263b0c5dd88b490a3056c5de47eb9cae37323e1c41d01823a8c56f838106be2f523a9c4b51286105c3c1404789720b5c0048543008e137c6308dc71d6e0544425852b16b2143c3a982ad18c2150c51f87eb0d3a139471847538f8621143a98b7d10a121360458cba9097212c3f784cf0fed212e26884dd128120be34e8bc3182610fc34f478f905e1e3c20487aa905f105c205898e85870b0c53c8a988fd70d246bf47938fce24a47a788a28ef31f9c4948913114628ec4268f4e8e63212c6b987568a57028c16bc0471ce20b5c29584b9096a253a295c4b500120b5c25c885d0aa21fe41e083c5081a14ac45a45f7878a2c6a1e3c3c7045e08d43ec43c78fd608c445343c1878225d426887f8877700241dd43c18996135c3fb43bb896a217216bc0471ce20eec0238dc702a2367c1378c610012150c2fb87310a1e1de4719881305ae1fc45be893885af150c1e083c705ae1e4c627897a8e63011c1dd85f718c2) (ReplayFast.packedGroup 6 0x7da166c47b05b60b3454a442d93ba10b44f7449b99de126c67f8a988927124c5c144b38306205a24ec415080e1eb214cc21d0532251c1ef849d12ba109c21a8b8e893b12741ef8947069a0d0c5c5449d87be251c4bc834d17160a7619e89a4853308745f1859b0cfe087465884f305320ed410e8435053a0d342738b91171a0d0c213877a853b1e84213829c85330874658849d086a13cc2cd821d05320acc6568533143e07c40708253069a180c30f82c31a362c4a24ec4350b36087424e8533143e07c4070825305320d3430182b30c3e0b0c213895a893b166c10e856e8937338c15c8a94853b1d643c187a10f721d9c3cc81db06a2115c2a3829c892f2e242428b3e892b156c7c4449189220f6c3de449197fa0874656853303e2027424884b712b21b144a6449395360afc5c3449193c61b144e3447b95320b545c0446b88d626cc205879688cf389c3b9445f94de048a1bcc40d06f110f66378a8a85f7057c17d443982d627a221bcedb18c1030e05d80c287ff103c45c43c982be334c0f78283051639821e3c1571ed5030e660815f01860fac751828d1cc10f0644f82310fc50dfe0e7837e870b070c40e4383838a1f8a0e7c1cf050a03721bfce4f018227640e74379881e260a17dc4e308ee14f415acc951ccd0a6e7aa8eda852f10143c440c3997e26ec23d853d018509861ff8972800701dc00142179cae0e0a101c26106f107ce00c8e788337150c21b419384063e72056c0ad1cbd042e209899481bb39bc05e40ad8792398a049c76f0ec21dbc44f408f8ac614f40478e6081170c1c045408f8556126a023c10b015a011c10e8aea808f02b40858093011e011c25a829701b902b60858093011e011c0c984e31ce2057c259847d046e0a2c05681f28327024c04784b5078d042e04785691dee12bc25a808f0126011c00488d7045e08cc49583850f65037606e876704621d3a06ec23304721f62049c4b5012502be20e8192815b3abc7aa8cbd1375024e04780af0336002404780af008e024c06e8aaf042e21a420780ac81bb0ad41bf40af815e042c0478a030aa2037460484391d6210f206ec2fb01ba0a6a1c2c0b3043a293465b892f04760aa401880371d6902be0858551011e011c0578aaf070a025c05681bd135d0e1604788db09222c6a14bc0b3043a293465b81e103c6058c56c81218b121694127410b8aa2023c02385430782048414b85eb0f1e280c330868f17fe042c7c985870709048609083c1856a0dfc2a180af011e07cc20886610d1e15442488bfe870703045718c5702c62142056c0af1ce22c6c04780470012150c2908551015a225c3e588410782374215ac08f008e0a1c15a815b02c62ef45af800901720f2c05683b5015e2c6a05cc28707062fd422d80b8815f023c0578e71100d10f62578996887312bc4ed435586aa10b46ef439987963e0a1bfc4b5008e0dfc0de839887fb058c6eb43998012023c05689af06fe39c4403878716350dfe25a82978f0e023c0cd855105f60a5c58d42fb878a0a6e25789bc852f023c501423b901a24ba0f9c4b503e505e61b08178842f0f1443941bd9ba206f41c841f3894a1ee2049c0090125066e00484af111d042e257810a82f30f4c6c34121811e27fa085c3bf13b502b62a7855110fd024e2528892811f011c0478093015a032e20e80c106ba0a24140823b1ca902b604980a30012011c04780ad0a96150c10b819b10ae0484085822f095e032c39840bf8796329a056c009011e02fc62f804701260a5c056823d09c2142467883d903e610c421e40ad8126023c02380bf02f205740ab8bbd09c2145c2c580ac82f307a449782a702f2398214bc1d10a2108ee0ab8bbd015907a605d81f482f30a241ec804f05f502fe049808f008e05e420e80bf01820d747a6828905020b7c29885370a7e0d7c72a8f1b092d05e604780470126074427081e9036a13c42eb85630bde0a6c24a8d3b09260c0c71640ad87b20e041ec837f0171024e04782d7008e02b4542808f042e1d140cd810b045e024c090c4af1156133c25289fc815b023c0e8808f015a011c73884e10a2e14442c18178815b023c73880ad008e0024090808f03a2023c0568047052e055c0ae8e7109e208ec1cc83b50d0a0aa41fe439989e208ec2f7839905520f4c1fecf651c690e66004854b086a2ffc347860507320d9c1fd80f10fbe26c425788c71d0221e21ccc6ab095e358a14bc08f008e37ac4978eab054e018c730423b85ce001c24a417987320ed4342856305520a5a056c08f008e085c0bc823b0fbe02b211dc179011e0b5c3428009011e1384023823d047607045e384e507fa06d40f443fd8382144424a8d3b05ce394a11dc7df047626c43b782370e1d0b5e10e8a4684771a14355854b17fe1a5c30d8241084e26c20bcc08f008e05e410bcedb02be0d8c05381f482f3011c047817903e61d1464386970c36066c0858b0b045e12bc3b2875683e70aa44978bc10fae0334278856b1ad905e627081d505ae3b32065c8570a8616042d8810b1d9e05dc10b40ad893a08ea049c0091636148c2a8854d10e2119c6c8888a811f011c04780930196137c20e8ed1050e07cc29d80ad18f9032e049808f09be0024065804701660d8c64a8a4d03ea08f40a2815b15b2006473c830b02f212941e28981118626d44088c6b1381))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec10a81d714aa296c2b7815b02c61c8c2c4836908ea080c6f047e19ce221543f0855712b213943f988af1a3e3d3a3f0c0d311d21f8c42a87e10fe61f9c2ae89591a26256c6ed8cd71d0d1fae004895c8fc725643f187e7808e25723f1c0d311d208546fd895b0396139c5b181d7095639c44aa47e1808e25742ae8e7112aa344c3efc4ab12b51f6629f8c0c89e30b1427847cf83862092278c4f100991f2e2138f848f93012402c832d18951d9e11a8d948ebb0a9c497464b895e10021cbc5470eb90a7e26c827914f6054462f8ecd1f2a3a3c19c84e50302016c6bd8c99064909fe330817b1429031e1a88553081a109c1db8d8f0ece30cc35786b10d6a190c325865f0e0a0e5c224802b018e0a7c13f47c58a8e36323dec23d00dd14c61ed8df50a6215ca199c5d30c460e541998f391a150096012804d00f201dc58247b98f72072c0e287e08f7320540e1890c834306840eb4385953a0b0454f4383870a0e0c48c4195838606521aec41d06b90e160e583848077307c01d815b08b637a23d9c9450f0a1e843fd4757921e1e6c4c388170eae070c2808a2d036228a23d0c1c30a011e760af8a5481a30a2c14180d119791d861438e888353138c0d4445b88b61d822e2c4250b891d862b38e5d0ec20072068c0d1187514562b385148f3320dc3e085011349115e22b8b568f2f10944af47939ba6069a3bec5451f211dee35b8a3a8ef30f74069420b83be082a39bc4d30e6d14560f38eba8617145418547739c5616523b7c40f133d124e2a284d309251d9e3be8d8e89271564274842718cd0a76249829d12f10a5e208829682db033c3eb84ff02da34820f2c57703c90ebe61d82a5075d1bce07a8bfa8b8b109c3ce44ad946a06a20f2c35b03ca12b21e3c2a91a450a5e20782968027004c1e3448d891a1bca106c5550419113e209844e8b53151c2e242bd857a16a2100c45904011b562aa86d4815700640558f6a8ecb034c65b87c9143d1d86068820a8083018c020463786b20f3c572408b909a32ec31b825f01150aae127801d0a7e0aac1d9475f819e03a2191c41706451d6609c88e482e72c9c598817316b5172629e845b08ba17223abc98700ba205a3a9cc7d06d11d3e1e78ca68e9b08dc7414731935224dc4d487308e9726644f783011409065611a81951c163a1a287c5470a1e29823a4c0a7016e0072337c903126a0c0449244c181820d741448281078e0072259c40f081a1ff20f1c4ab13f501a633786610a8e146c4e484b3098100de0348b29006d040e52680b3043a32dc0f18253144a040a01bc03715c51d161178c248e8335bc76c4731838a1fb2387c16b119d1b1626a84d311f909361fe823a83ab0754270815f049a2ed423e46ab82e234947814697903e01744c5469582b60be2347c7b5027224b217ccc7d05f11a360e285008d0b10443df45f78bee1dd411988a88cff272420a87be86eb36141ba46658f76105c4cf41498a8a052230fc817130e01743cd45f7846e08bc3b442478682091a2ebc4d90b01144679b898c873f0e7c3f6839f0a21169611786610b02184c3068d708ae324d411788e08ad3105c02e8d2c8a8715a42a1456b847a2dca24ec28f093a2dca2b4c231046a22a22a1c7db045e1fb2259c9c90966231225fc57719a90b3616684bf140d145e2ab85931f1a1ac2288c2370ea1143e4e58341130d143627389ca897f134c26c89a4893b12fc28689be881712744dc840b0f3514361398277133112fe13a8277130d124e1a18542874f0f6c1c0858b0ae10e7e11c82350ee90b3626a84d313310b0e21389e084932e7c55082c5172d07de21389e483d714cc29f824881a70874069883f0a1a034a05ec0bd02ae057428741438462284c73e40d3843a083c0a18eef01a5050e0698bfd0fd608740fb814303e20b0c25f82cd1c85050e0a181f70fd6087424981eb0586087406982af14ca0e7c1d380ec85870b0c7214493843a145a0fbc21d03ee07c449780ef043a034c1d080e483ef034c0fb8459092600ec0f5815b049d124e0fb80a3043a034c0f78dcd0ab63b020fbc0a301920a3c3f583470a21050e10e814303ee15ac10e814303e207dc05187eb01a6124c0b187e889270d1c147849282871fac0a1821d0ad215ae6928a8e85870d1c1614569843a08146e98c9c8287087406980a7016e15a40f5830f049e050c5474569816e07bc0f087c503de034c2adc2ab125d12fe25f8e6a8aa30c44318454f87d6057c29e8efe8a431514290454d847211ee02e8e6c866f09745f5424f9a9a0cdc00e41d380fe3442069c24f043a11ec0e98a7d0166087477281f103c6034c074424f83a615342cd824e8a9b29f40e9821d19d50ee613b83b88a8725e41a08944849f02cc12741d38146074a295c30500de35d461c452182aa1402166c347059912462488a8a89270b3406442bb8576124a284c509090612145c44509966a120459f4491966a0b1459c446f843e11bc65641d3843a074c14cc83f0a19074e10e829903a6167428b825283a70a640e9859d049f0874284824e83a70a642ce81d31de5064658f8ab303222caa14cc2990922011c50784b712ed145e0d78a8689230a64248435584660d52288c21d05990a6602382988a1b110c0fb447b907e11ea284c1f103260392278c02300422a8a25fc03d007e07da23dcf7701c2) (q (ReplayFast.packedGroup 6 0x29c05d83df01c22c0c54585f306d20b0a053cb3b09f605cc599844315160b4c05380c9017613ec59d8c23128d029e05d817309f6110c5998b3b15160b4c04b8a4f016e029c0698cd3174202b453b856b18fa33a227dc347086a2cec5fc8599069a0e121a3cb3b167a10fc5814173807a172459a834702e62cec27d8b3d071615b227dc347086905ce07080bb068e0f7c2e4828f06922ce4248860702e6140c27d8b2d03662cfa303c4df0b322fa21a3c5c9166a02ec1c4860701c22a2c760828f04be2cdc06b8b0315c2000c59c834718c228d455982c9091d181e59d8b03088a17ce1a48b388adb056c163856c8b9300f405d89f08aff0b3c0708a8a8adb014454544b39d962bd2247ca491ac10d1603a834500c109f618b827c88f7110459c440187c209620c9c12d1662064c570436987360da459a43ff888a2ce21c2cb3906f31114581436987120e740018ae086cf1104581435d9a5e0c0658182c388822cf214dc5c7025a09b606d8ae0845b10fc59e41a98a8a134c34e416183ae049e1108b5a8163166464b4097812e011c0584097824e025c74d81c30afe06a40a88f790faa0904309860502c106a609380971d36070c1bc83011d52173430b88a482c3025c74d812706f22a5c18040978352025c25a8160835305846e0857708062b74325416181621e1c2cd810282b3087c6584127824e12cc2018dc10aee05642cd8ce108023c6414d4127824e12cc0acc0b10f0e12bc17d8400824f12cc6e0822d012e0a6c20084e3024e331c25187ae824f049c3ea829b08023abc04b8159197a12dc6df41598f0e15fc71e84210585049e14d840108061e1c0ef85611d5e049c07c815903521d4a0acc15902c21d4a093c56106ba0564093826d06d10d760d48eaf06ce18aa0d4c06303510c0620683fe858738fc74d429b8956025a116c4b30f0e100c78c85390cd906ae2ae856c815f02bc46e41418602123a057c0af126606ac0a881410f760a6c41881551402085c2e489c51d2e151c506822d14ed0a6e0d58151015e24cc11782c31402151414d835d0c261abc452887d0382283440284e1036a1dbc51d85a513c2308c44a435d8586280414d8545015e24cc117876f0cc10b0e0a082fb0f75050608286650586184c1c28831028228341ae8bc914010e1616186130bea267c0578933045e070c26e805d032e060c5054141858618445e181ab02a205042108f671c910b0e0578b0b126506ae0578933045e0b0c3dd81ab106213dc0e186130bea11ec4cf41ab85861eec0578933070a04e4585879d0c2227845e1814108423bbc7244141815e24cc0c484f5028203c41178b0b0c26181c4fa8d15133e27142a381ab1415050658586111786184c3028dab067e147c29281410e9a38942ca84bb085217ca303c42501ea14a21c2c2c30f7602bc499822f141a21f4309835d140219945e4435d815e24cc1178a0d10fa184c06189c50ce22d2a161c2c3015e24cc117835d141a21f430982fb14021df44cf435d85860d747aa843686bb280414d8a01058602bc499822f1416114c1c289c501820d74137876f02910e1650080af126608bc085899e858702bc499883109ee070c30985f51d52282a14dc4d9133d075652e8f0a815f02bc46e413f81a60a6c0ea40af815e04fc30382c303aa2832161c0af027e13d433386070f7610441198385112a0b0c338c4d5133d199e2a380c31389181e05782fb027d0f8e3b08c60845b104c4cf413f9dee04fc05189c5141628041c2889503b602bc2ce84e10cce181c35885570ce208cc2ca85930f7612f425f822d07c627d2338c385112a155c7968d2a827f028c4e28a01141602bc3b98a0d0cce19c409f8e288ccf02bc270859d08a615141c2889503b6199c2ab867906a627d425f899f0cca0a7a3b9c4f51ded094e2ab8baa815f028c05787bb082220c411c89c50a8e094c50684d70d1216b44cf81c509ae0d047c0850484a7034c4e28547015e1eec418859d043a267c129815102aa287c1b18a008587155c7c08ad2815f20c41c2889501a6282c46e8c8b1e9e271430680af0d6e0b0c3b9468d9a1e3af21c2cd371dc20e140af8ef7070a084452343859dc205447728211133e1eec4188f0500ba28ac3468a0d0b3a094e28081c104a5094608b805d04a220c2111c2231341092611e82490fc60e123f3c4271aca363a3f1c2d9058e2e523ecc30900dd1e0e069823c874f02ec3ec83a68ad705cc023897882e705cc4b5856b02b628ec35789430efa1f9c45a456b8fc62ff43f58783181205cc4b58da7051e08842b547e38fc61fae06988f3027210440b9896b0a8a13bc26c89428fcf08bc06988f28e3f0884583417381a623cc45a81730e3e184458587e39a6e1e0a3afc3d50ebd1c7e1108bc314761f840ad41738fc6056c0b9871f0c2105ce06988f3047a22d411088a509ee07040b947e384421f862af83d50ae505ce3fc815f09c6340435581728fbf155c0fd8e3b18251e766668a3a840700244b6415b82b6255c101849f12a9080e3ef80d302b6255c101879d0d5621540b5823d1661080e06988e902b6255c3f982350386080c42a8a43115d080e0ad89570946256c6fd82028fbf056c4ab8221040712944ae415b82b62554101895d0fbe15be2ae8d1284073e640adc7e101a623a473887f303861fac0ef856508b2) (ReplayFast.packedGroup 6 0x2bd40178ab31676019c00a802d061a2a2c1f082d30bba2c0a033c061166600bc5598067020a2c0c0008ad5167600cc57a80810d5217440534061805e00a4559403399ee0d1a017cb03004e2cf40178cf715e900be581800115aa043400180a70ba200ba013c43f167500361728348800b000c010800300022b540138d61064e16d42db862318620014596803f00022b540d98b3f006630fc59a8aa704aa0034683863e80672cfc2388db7166e00cc59a82df04ba31ec5ee403384b62a9a002c189031a0514595400380022b54001807f15c2020457a805b014a29d2001cb3900f22ce403a800115aa009c0018a8b000a2cdc616860e800b000c5458033167201d40008ad5004e016c0028107166a2904278400380662ce40008ad505de2c0c06d8ae101422cd41948061166e00140018b3908822cf41fa8af501d20cf41a0856a81d301140008ad5004e1262030c075004e0c446168060814300cc5818b391a5e0b0a019cb3900022b540138b330d16285c54585c10ba200cc16580a080672ce45998a170b8217443458a8b00022b54013803301432cec04f800115aa01fc1364033942e17042e8807506de1aa4006827c8007000c1c28b3a800713d459c807500022b54013800301ee0e240198b3501422ccc0028b0301b62cdc570831114622a0c03040a186520402019c00115aa009c174839b07422cf457080e900fe17542df8c31142e0284599836d006627c207bc003167201d40008ad5004e03dc59a82e90c5a2cdc18880610b7a18741ae82e90c5a2cdc59c8b3304b20f84218830081ef13d459c800115aa009c19480f71666040618b82b9068903de00182ef1e5d000e59c800115aa009c545868b166603dc6b080030b6a0c440808b37000a0d9c59e83f5060a2bd41f08ed51605041e170862c81ef2ce416d8a8a81d3000456a8389074231145704029976a097c05e8b28800b097c1c48029056e0b8417782eb166a2a2c59c8d6106520012014c25f0712000456a80f700523c241d08b3d15c204d474885d90b7635840748a8a81ef03dc59c8071160503de0838a8b079e03da083c075020e2cd4194800115aa009c12f8389009a00162da8623054200340028ae1073a0c02002c0050bb23b2c6858af501322cf207bc25f01ed041e12f8339166a0adc1608491167603a60198cf480530adc08380e90051041e59e82b706ce17ca07bc033052103a615b8f0916760b642f940e180023b4c074407180e23b4c5454071966a01c42da862301aa2ccc12b833a81ab0bac1a4407180ee000456a8023166a0b24026402f80022b540838081167600bc3548a8b00e22cca053c0a7165a06c459840a780022b54040812b0bbe03dc1f082d5167e029c5f78b34814f04ac02a8049066a3d22038c25f00660bb4684402f80022b542228b39005e01dc21f85cf167a2ccc5368305166a0f8416385dc805f00041da80e880533cbc545402198522a2a001cd6100e22842000c0b3146a000c01080011666029c05d8097013a293c55980291516038417380d516762cd4570838f160600bc58f846d0696371434d8047133227743da831b164609ac09c810902221a8c28581b1190224b42f3850904a100be001802f0695012e48a849f122500be0148a8b01aa2b84581812d156601cc053800305ce2cd40708b3b00a60004599822d005e141c15e8b3e805f00a454580a7005e00845288309060e0fbc00d80190b1e0be40b24029814e0adc5598d610b6a188c0258003151e0d2c01080011666000c2858b3f04ae35ac59a40218052008406b8b3a804300a406a8001076a029c17b8b03087e008459e402995c22cdc08f80291675047e00180a7056e03841728a8b166a047c2478ed7156618a45478a870bb204ec301411f8006029c1728b3507120e5408f402995c2000c05383b500520e3c59a82e701d900a65708b3700022ccc00180a7056e05cc1738b351dae189431485bf0bb23b2c57a8319020a046c5818ab3005201cc5bf4319814e0adc00182e7166a3b5c31485d91d962bd40008b3306320c4c51b8ab28633029c15b863107c203f20b9c3b501d904ee08d84b2800336dc053800316060b7c59a82ed15160bac59d82b7166e000409d811b087e2acc59e8cf9091d04ee5da8ab3091e0e241c5811f886a2cf2000c0a700062c0c57a812b05be2cd459b832d05da2a2c03b82eb16760adc21f8b3d19f20002001cb39000601e61bc8b3a80430e9421a40039672029c1e980e101ae2c0c5458ae100062cd41708b3300f216d430e8441167a047c0108af4823f0fd459b80ad880210ba010c0790b6a04b4021807d00aa18bc195833a80072c0c06b8ae1025a03845458043167201f405383d3056e02ec04b8a4f0652000c1ca8393167a02b457a805502e617042ef8f49165a047c559802102120c9c0308319027637dc307823517a10cee59f82d5837e2cc208fc0e1023d05ce54585b91ac22acc547811f944a2a1a056ca8b014e0adc1fa8b370f9216e46b08ab3151e2a1c08d8602814f2c0c05380e1151605cc59980ad06760b5408f433b82e62ccc51a8ab3062e17ca08fc0ad01a61d643bb40ad814e038454580ad02e62ccc08283491672047c3458ab2823f15fc528811b023e2bd41b48055025615ac070807d1516010c03c85b5067618ba1b4ca390c7902de2dc8c36815b))) (q (ReplayFast.packedGroup 6 0x16647c7822106fd027e11081ce813304e43ce40679162019c4b680090191019e033856f013221644b38bf10b621adc55884ed12d102666fd80678132029410180a51162027c3ce806702b50296458822f0ad62164064855703b624f40528105014e025c7bd85a70b023c2c5698c5b0bfe18340e684eb03fa04cc51940a7879a056c2b581cb0f95029642c893d0efe08bc626874d02721e5c5d48f7a8143128c2b5409f82722d5204cc0d311d9024611e81268113146466c408589be0f8a041c283198d020626b86a280ff3a1c11a8d290c250006355800080fb138c03cc15f05f601de256854e80eb151c5eb40738b361de432640718442392a033c2150fc1018611083a680bf1a5c3d1404f89ce1f9a026c453029101260e58f0a80873a6423b403b894e02ba01cc183032900ce1548563076607ac29b853b049d00862aa8427004100060b58000806315846ec402f8b322fe2016c5610ae61584014cc1f01ae082a013c6ab0001009604b8bd6804713440c181db0449005e0058005041e00ea005c005000e3a5c22e8dc505160a0c1e98c7d0e9239ea003c1bd000e200c0014007800a002c2798006801700140d981af1519001e003817f02f62a22003ca9102fa2c92002c005000e002c145828301be3daa005c005000e037c5684007800a001c64d8478800f200c023800b072202bc000800705c613cc012400b800a013c00582e3002e24bc0f74017800a013c005814b01a205c2005c4791b9a117422d8170800f00146e28e9705c60a2c177853d0d32022463e4005800e00140188694800f001c141800517a9001e1e9800705ce2bb2003c00507a60bcc1528bd4800b200c0038391000a008c014802b05de0b8c17680cd1a4e3b9c299801709e62d242798047000e057c0eb8b290015005e0668019002e0c1404c80268057011c05740278e922c3a005cf810016009c597831102ee2ada014c031001b08740064027969a12145d740258906125a011c019002e00c44a9800505de0b8c14382ed06ca001c1c88803056e033460b8d271dce14cc2a48421019a11cc1b2800702a20e246db802303da026c0af8b2917d23cec11e80ff004a2ad45a18b4107c215445a24025808e0e7c6da80af02d61d5c1cb886a800b0014011c031001b00643ff400b89462692002c3d3019a0d9400583ad08420014173800707220544401800d09be33a45f4853d0b16167479381ed008e025c1f580af1bda154c0f98efd1b6a0e7c3ab80218a8e316a006c15f000e0e442798365002e200c0f680b9008e02bc7c0821d03ae1cc45b88b6b15ae0dbc25189ca8017001417380070722200c2978f5119d211d42c684e303da3bf4094821d02a2011c0d080af0e62143c2518798800b001c1c8880301be033477386990a6633a41f584f3043a075c02380af0e623e045974003808e3e02000cb03000611ec001812f001a2cdc0008ad500162ccc0158021000a0adc17882e515162cd403b804d0b721f22002c00b1666003459b8003065e04bc02c8005156600940118a8b008602dc625402580ee10f2002c02100162ccc0068b3700060cbc097805900022b54039831300660012011c02101b60382010c0270005002e000800b18520392005c00b18522a2c16e82c916762cd41d083028017002c59d80210052003459b800300022b54021802300ee013455285b48043000c0008ad515c20384545802300ee01342da85d3066628c459a83890605002e21f8003801a2cdc00183310675000e0018b30800b1a042e34003800600040778005037e2cfa002c005004a06dc00181b1165a2cac0068b37097a13940008ad516762ccc1b782d109fa002c59a82e70ad617bc1c3894c8017095c24081fe800b0094010800316760b7403b800115aa008c0db8f430b6e16fc0058ab3021a017c0028190801716dc61885b50bda000456a8023036e2cac0068b3716522ed40df8189020a2cfc745800b013d009600183ff1675000e59e802d00ce0094017800300721242017c02f167900e66378ab2804b2cf4033834900022b5459e80711516008c03b804d0b6a00b459a802515c204b403a4025967a00940018ab30072019c030815b005a2cd40068b37065a096c0008ad500e22a2c0118077009a16d431182a30ab201241da8059149e294403a812b03262bd459880910e2a06fc1038b3f04c6121c00e813d0b3e020c04286a106ad01d60068b37065a012402c862e80e300940338f2e8007000456a810d00050096012802f80ce0d22012c00d166e00b459a832d00ce0184599802f0b6e012402c8b39004a01f414d8a8a805f003459b802f0be501860168b35001a2cdc000806115a9019e0168b35001a2cdc0008ad5056e10d4030c389073a3b5c0338ae0805f189c056402d873610d2006c02f001a2acc581800115aa04340018071005900be581800d1566000456a810d005e000a019c04500862b84014c0db151500360068b39160600a4599802d00022b54030803307120e6c1ce8b3515c20ca415c8a2300cf19dc518403380662a2c51b806100020fd4091841b085d00ce0068b3900660184581800115aa0fd43498af480c32c0c00682c3167100ce0148b33056e0ae43168b34801b2c0c016800d00e100be006802c8053000456a8029156600bc001810d160500be06a802d80022b540308b330066) (q (ReplayFast.packedGroup 6 0x131428d85808237046c6f04109821204ac08d811f1bc2088411e8057169d04ae08f805300ae2aec097823c823f042406780530c0206d40dc81b718da0fdc0a6855f0aba09940ce811f15922ad42448ac4823f033c08d811e8213033c0848d33030d04263108d35019f033c084805300b2015c09541098266033c310805300ae289c084812d047a1cd42b0830a825b033c0964133821206dc63680cf00aa014c556412f80a6015c10d8ab8825b014c02b8aba8213033c02a805300ae042455481b715590426067805900a6015c084812b957a06dc56341098aee106c78c812c819f033c2708eeb021228f42cc8f8f012e04ec320812b0e261c04377871d045e151c34e84cf0e5504ae2cc805500b20fa421286570d6a04ac37e8c1306a62c4436d412b80aa01641f486570d6a1964306842500ae0cfc60986eb0dda1b64605856118321ba2067c13d02120d2c0958719019e04d42b540cf8212106c1a5812b0e12018c02a80570dee0cfc30686b714761c9418a83d10842304c371821b019e0eba095c05500ae04ac0978af7036e2c02097c05500b2015c1a0812e8257015402b86fb0dce292c3198bcf1a6e2fb436d41098256166409b813f0266042438486f70236015402b833f0c12183431c86b7147604cc52587251c82108460980e90dc504fe0958599027b015402c805300ae04ec319813f18fe1bec375813d0e2504fe02a805900ae1c2437b872d027b2fdc19f413b80aa015c5e7813b0e020cfc377413b8c9e015402c83e8826f04ac2cc8309025b04cc6b58cf700aa015c1fb8137021204b438486f71aa20cfc392860d0ef504de0998135867a103c02a805900a6015c08487090e761bdc267833f064218ec305410980aa0164029805718fe18cc5e781090dea0cfc383413380aa016402b86fb0e3204be38b8c890cea183419f86ea825b1c3438881090ad504ae08d811d0256068c723412b8aee295c0db87d8823f05140c381e103e9039e119822881b3039c02c805501b201cc39780a30e422f6c32b86b50ca6191460986e51dca3bbc04e87050e4d039e06c8073084a1cba06cc0730e36103c06c86cb083615dc02c80570e7a042439f8add19061ccc2708d0501ce1b5a084c05900a6015c63f8c991911039e11886f881b3036436b80e701a6015402c80530e36047c39f8c7f0c662f3c08487330792084437c86e5046628ca084c05900a631fc31c84110a8a042208fc0d90dae039c208805900a63d5c09f87210e66066c13c83230c72042634482330df1039e38d84cf0e79036606c84dd0e35036611c841100aa014c02b80a30e42151c2c085e90bf2045c5cd819880df02ec03740d58f2204e4481406f879e00741ac8ca701ce047c00e8ca716de035446f810901b204ac12e829300de0744102412b81920d24124410981ce329c6048b6f02122de45868127887e2dea08fc3ab066e0eb2073ccbb0865035605d8c09176a1d3a054c01d01a501be1e78359002a17c431b858d1a8500761ac8eed1f26007414083591f0e0df200ec06f01aa0a0414383591f0e0f2c0548147003a033464084631edd02a660483cb023e03340548eb907e2349c17180e6823f0a041ac8f8707610436448825313dd042611e81b1176a06dc3c940d596de028c11e406f87960d642c2852d0a6a14e42c387b7175a30242568577060a01bc0d880d480a30144107410786ca079c28a820f1e8d04061db8b8e81a329645eb40c78ad607146f340818462020204cc1591e01013e1198411084e155402784d518b60e2421a804f0682109c27a834b1501013e0638099009d031e06882330822109c08080c7020e042460986af01fe088c4c941098446219c1ee8c1a820f109c2aa85950466104435786b701fe186c58588fc820308cc208810701320402083c105020e0564068410191fa2394362854506860ef42d1404f81a210440828101021223941a183bd009e2402084c159020d040606880c7091a04044c086551a8e23fa080c0d1023e123451d86b70c36195458588f681a308cc0688109021a031c057811f0202261a08fc2330822109c2aa83b7023e197435784470b2213e4010411f8c862d2c66f84c90cb5043611980d1082213d44a2829d0219042611980d10822109c27a8999059a151424980ff092a0d54057865d10d62644010898703ca251414e8108820308cc20881051d8e040407a873909ce03444d14101820200244c840c78466104415b84e91aa6124c35786b50c0a190c328865f08460344063811f132226647638986823f0adc27484110466124c6a986af0c0a190c35a865f018e194421186b70c36109c32a811f11ee04e422585030489047e24685eb1319031e1198411084e0edc1a880c706e62e9422441078aaa041c08f893f09d2389406988e4823f041c2088343021b0ef436a41078f1a12843bb4101884e0a5c43188bb0f12304c11986af0d6a03fc32f8101021a03440838990821b13d449d896302130ef42234107871210c424683dd0caa25f411e8ca482031e2c4c68865030a22f207fc5450d4900e62688038805b085401640f7881204da074c21b0ebd038620e84c0806f00dc03540b7882e02da056c2350159037e2038a5e81b7118423440d78ac60aaa06ac5770a5503461df820c817308bc5d440b789ba3c72056c4d718e1029e0b18694814b) (ReplayFast.packedGroup 6 0x24402940598fe2070c01d4053808e034c47a8053045e22da029c0530ad6034c47a801510be072c6c5897680a7014c3fd80d3002a23d442f8e870c26181445b8f4f12ed014e4a284e101a623d40298785046e2c74309877d00f2019a029c01505f60322028c18108ad00a6028857509be16640d880291e1a08841bd40518b32137c110831f1ce900fe4818687123600f619e86d4804b07cc21b40098012275c0128047015e08845754009801213644c440098956277c004887b007e304c01e8915004a12ac4ef84e10a8a12bc1dd874d015e3bac3cf403f90f6009425589df09c200f448a85450d6e186c2578b1d015e1e7c77588c9139e08bc1294009801237ec0574025903600944eb84db0a8a00f448a823503862f5c2078988804b206c01280af0a9612d44ef84df007e185462e84b917fe056c1e2897f135500fe01e891509ee2322012c81b007e1e7c01e8915046a070c69b887b004a137c66d8eeb0775009640d803d13be075c11084d7007a24540e1803f0f3e08d452c8531004900fe01e89150272248430980611356151c78b8988807b01cc015403b8076239c01884b7121900ee018890d0076139c485403b807e243c01e8803120a01442c48031121a363c35985ad0076242468088f709aa0d04282815f0f71014601f890f07ba00c448681ab0946242201fc031096a243201ec031121a241c01e84a9121d00f61ee803b1e42242201dc03109462432018c03b121e00c42528908807700c44848dfb01b2211a018c56f008e243a014c83f1e5e11f2007c053001d00660b78459003211d42c28a550aca33f466882a717a900660148283051639742b2845901b629544a4820f08e6006456c40298aca29544a4820f05060a2c72e872308b20b845ea809501d5006604681f0802b077c10981ef003200c40a88d37002a034c5b7800911ea25442a387b3002a34dc004878516de254406988f5046e05440af806712ee042c4a240198032084c01440198426077c0f885610ace02ec1ef40158426006400a80590576126c66480bb069a37ec77783de80333d9c01d82130032077c01f85cb041e332405d82950ac21594130403b8032084c0ef818b0426077c107803d11aa00ec131403d83be159413188d4803300642b2803b8ac2002401d40198426077c02c80e5041e02ec01e8a62802b02a41348267002a006400d81df0426014456d8729056502a6109810705620abc1568059041e06ec054410785620abc1568059041e02a408381df1b120e8c0998c1503dd04ce0698ac08153077c65580a9041104be57581d6825b0574565412b8f6a061446c406180c202ec289400d8022003208fc7cf1245045e3248370822b1a9c49240ef838a072c3f240e98aba306206cc16b019f088401340ad843e056401340a987463d1a040c547143501fe054806e80b320fc1c6405789a2380a02ac4cb0cc1014e02380ad01b2020436d80590d9e015402985e1179e39f4373405381b202b4067822101021b6c03f80590d9e08e402a805300ae104408a8117013a08f43738d2b030a183438086b71476304c37f8421087e11042af836107aa0ea45cf802f17b203ba040c07f01b2016405686cf0472033c02a8053043610440408117013a03a437f86e7009e047a040c0ad01b2033c38f86fd0a8e179c03f84110436016436786e70102047e1f68708815b01fc02c805500ae02b462185e1179e0cfc36640ad80fe08dc02a805300ae070c08f80ad032e15ec08a85e70c32248208fc13900fd02b62e68617124101fe06c80ad0d7e016435c805300ae070c08f857b00fd047e05680d90d7e016435c811f0d82151c0e1823517ae1344363411f823e0f6c067411f819e02b408f86c90b32036435f80590d72070c11a87a9183a067435d8a430d79047e05680d90d7e016435c81c300a6015c26b807e823715142eb40e78a8a350202cc0d900aa015c08f80590dea1c1c19f860b0bce310a02cc11f01b2015402b80590236039c373411b8822015402b833f0236133c3754059823e016402b86090c1619cc2f38cb9098e067406c8e7118861c0a08fc0ad00b2015c363811f0c1219cc65c84c70d8639c40ce411f815a036402a80570d7a0cfc35f411d876e1a0a08dc05900ae08dc62185e50bd219cc08f41098c2621f2067c0ad0d9603643858c430bc22f3c37c80d90e16015402b833e815b02b40678d370dc9033e06c80ad0e16015c06786d7038616cc37c40cf815a036438580cf0e5e106c2ab805500a6015c37c822f0e8a396421384410e4e0bec7c987330e4216a438d40ad81b202b2067c05500b20fa43708ebc815b02b410a80ad0212015402c8053157e046c57c40ad8212033c02a805900a6015c3de823d025602b4366823515fe2d445638a6b023a04b437b81c7035a2d92096c05900ae166464686f110521bac37a8453081e328a056c0cf021204ac11e87bd00aa01640298057067e183457f8b51158e29ac35b811d162a02b45ce859507e615240a640ad80aa015c19f860d0d6e182c32b8059084202b41f48a3b0dbe390436e40ad8842015402b833f0c1a1adc30586570c12173402c80ad07d228ec3698e410da102b60ed822f00a6015c056843b0b02053c264863d0e7504ae02a80590d9e1b9c36d82311466182c30686570d6e0fa46098a3b0e02108472086fe823f)))) (q (q (ReplayFast.packedGroup 6 0x34dc444802313de264404889b904f205440198663148a27e2019c991004627bc4688091137202644ea81db0aae05740ab8077015e2f0c2fd8c1303fa1084062803300e902661b8867b147502460028c0913aa024404a80cb01a5025644488d1124a08bc4c8802313de13642a28dad0929024600280cb002901de011849f13dd008e00282fb004501a673884a3015d008e011882711a227e40c1807713f6139c1188e39132207140488e2300d2130c696867d1b91024641388d113f2060c71c800505ea085c0698151032a2492011c07713f627e4273882711a208c42a3851b1372008c046888880ef209c00288d1010a26e44fc8c8b1a6e2222032cd37000b019403b865500ee018404a8099014a02c403b8065012200140548545013e1f946f980e9000e140447d409f812e028440781390b86027c40c8df9104902a60568882812302640028095016a02a4410891d08d626cc0e1854701222f5a054c0a9016a02940638415093e26d2063c0990142127c41140b580c201da058c0771eda0192052c077000a1e943b880a50eaa37ec25587aa814b02643a381c3000a1e9426d854500ca02546ea849f17ae10843d385c50732025a04cc07700ca001404c87a5131a029444180ad01b227a2056c159123a2c747c58c4d0c2227342108bc307a236046ae40a5843237ec48e89ed039602946ff83b5048d02966fd89ed094627a204cc099014a12ac24f89f28153127c48f40a580ee029410f8a46814b01dc0528061083d02962708dfb0149026603b806502b2157404c8dfb18aa138420f80a58c7a0c243de409980ee0a5c0ac809501321e2447d898f0272027a04cc0950236186c03b809909562c743d5409982b212ac4914077800a011c04a89ef0a8a01dc4928da91322136434486690132028c4dc81e3053e27e204cc047132200144f785450f5a209c0aa8d7911a2060c4fc4077808e00144f787ad13f213342a2874c80cb010c0238065000a12c44f74065808601941e180610086001425889b280cb088403080d3002a010c0028065136600ec3ca80770a8a02c439b89b680ef21b406c89b480eb12c40214065808612c403080d3000a02543d2891d08d604e4069891d002a220c2a384ef1dd2184c3088605178619ac46680991a55001e077811e800b0014271815f00ed00160238095000a029403288270f5a27ec17a84d7038a102c4dc85470b4e128c32280af07fa26442808151000e3734137828306ea39846f24065814a123400280a90caa01d47b6806480eb029403a84a31e46247a03ac0ef014a1234054809500ea20043c484d7015901d607780a5091a025426a80b500ea1e5205ac4d5015b12344018075005a269c7c5886c815334744be84170f29029600280a500161e3a052c0d3002a010c00284b700cb075c41289230f9e27dc3b3823d14b9002e25b8042800b011c04a8029104e1eb46d48005002a034c44489250aae37547438f8b0856184c30a861b0bfe17d42f188270386264471c805d1e2e02042a681190a3e054c0e981fc800b011c0148da90f5a209c04a82f51372151c71c80050b3a24940e18114800b011c01487ad05ea26e42a3882713223c5c309805d083e36a426f811d11a2275427b800b000a249403285db1905026625d89ea812b3d7c04c8233114202544688219015a0564387883a812b02641198095095e233204ccf5f012a1dc43d28099095e1eb204cc219015a05643aa816b0f4d02567af8095008e057c04c82330ee211bc3d64099914211bc4684095812a1d1c11987d2812b08c411c87628123144479b84db1001023617a801480e70cf4139857d081a01cc1bb86470c8618e432e832502221132039c33d0afa043c0898e5b195e0c92033c90300ce1dd417a892d0a8a01cc3f681551af2060c49a407385ea24b403385f709b236842a2801d123612545b7884e80cf032c05a4059893a010a029c1550f41010e00a80d30086019c0488053011a02c40394043813202543b588450122014c02c802908b2010c2b5889d009e06140ad88eb0aee0d843f48d9c812b0264052803b013221142ab8091113a076c0548e7100ce23c402c805308a602544758eeb00e502562a38425012902a644e87dd191623c204fccdd0c36039a04cc09100a60884058856b0396026411f8f730122014c11080b1045e0d340d888bf16ed026604f809100a601841108097016215ac0e580d117ae02647bd409f9096024473880530aba019c2698d130ad5024605280970122216c06988ef013e019c2a28557018e02a411788b2818f024426c893e8153024402c805317ae2eac3a681cb12c21e04775856a8143151426d8766813f034c04880a102b6109c029885b11de28ec62686af0f02190c04f82211baa025c4a587f5076e3d8466f40a180a60284030809100a6166c47780290ad6025c4a58547039624fc26a8f0b116502860ee8052812b0d4c5d8409180a6127c033802901410236110805280b30164271806700a616142c68f1900e712ac2b5405980e6161404680d300ce15143e884c9012a1a240488669014a016405481c30fde1fdc0bd8a7a81531f7447288f102aa29ea052c06100a502560298a3f014a025a048c08d00ce151406987d109922f5c2c087dd11e20dac44e407381a601ca046c0d30b1a16140298db100e7075c063801501a6) (q (ReplayFast.packedGroup 6 0x406023880a81ff011c4c540fd808e268a07dc047120503d602389a481e7011c3c840ef808e1f02075c0470ea103a602387be81cf011c49a40e5808e2722070c047141d037e023889881bb011c4f240db808e213a06cc04710e903460238816819f011c41b40c9808e1fb2063c047106902fe02388e08173011c46040b5808e1f6a058c04711c502be0238842815b011c46240a9808e1f32052c047113502860238774813f011c3b4409d808e207a045c0470f4501a6023875a80cb011c3cd404f808e272a00cc01905ae011c4708065014619fc4e48547008e01a450780d30032013c0458e711f0101a60238a0f003201a4166408b808e283c06987bf0032013c787815f1dc22262032c0470032034c69b821d149a2264000812d0475006602380650f7e034c41a88e10462028c4e4867f0a8e0064703808b013a22642ab84951e1e316c4f284e508420f4c6ae409d808e00647038065014619fc4e4883511c208c4777802113c9022e02380190036127c0574019808e003410e80d3003202bc00084a31132283c0538ee08033011c05189c9043a034c41a88e1046200644d18db51132155c1cb81bd03ed019602380d31a6e08745268065113203743ae8000809f011c3df82330d0a006c07385e90a8a013c4f2809d139200741e588351346022c02e80f3000a09bc07a8da3017d027602386850f7e08cc00d81a90c9e03fc357804f13ca1bcc00283610ee60f4c02382a91b0e305c2108c131131025671e800481270d6c0024077884205e4002407184220062032c103149a3a4c2c1858b0a7e14cc3b686ac809703c42938004806729fc002402387f2001200dc8d9003624b40698023000a00cc10e83d31dde22440ed8001055203ec09585ab149a03145734033803624b401988911dca0844011842d000a236469b87b501fa03d42188afc8067008c21689dd000a006c49688d9014626fc2038aab0f6a040c059858b024603c46fe4023803624b401189dd043a236401987b50466006c4968a3b009e1abc50380a3148e26fc7038b4a8047008c77788908047006c4968023043a0002011c8d903b6006c49680d306c20f4c6c38fa30fad00060fc8001015d006e00d87b5047e01944ee8d370aaa28ec44886af0c0a236411780231a55006e02580fb047e313444881050d1e33245b7809d137e20cc77789dc8027006c009404b847e236401987b50d1e2c2c3098741069e02544df4033806624b420d88d900ca024c4ee40338066012c46c40338066106c74f4033843a00cc0cf8e92806700cc50389990682092c1a58a05037e139c5c640338b3a00ca025c82b00962664207882b1c0e34dc03880a3033501c644885570462050c086849518b603c420d8e9d13b9019669b889111b20194604819b012e01c4002841b06c201dc21083fb01e228cc30687410b0101de03b8c1280e330244df81db00ca0e242128ebd1c0a336c2d586af03921944567899905fe037a032c22f11b1008e4968a0500ca0014011892d00e208bc3da868f1616389430984bb0cc2066c04ac0b916de2242011c22f083626643a0809313ba30244df80810c1a008a049ca3b00ef1abc302802280e3103c4cc406580ca10244cc406580ca0f84496822f01f62eac2ca851d0d5e19443a583e480cb35bc502404b925a3a1c4cc86111786184c302861b125a08d426e840f010219844df85190a3e16546d58421174e03ea019c4e1097d008e69b80b308be2242004c0090126012c0138029122600cc01188f88097012c48984ab1231012e00480930066009c0af807080670f04004c0270066246402580331232009c032856f001101960b5847f03f2033c013404b9bf62122019c0330956244a019c02700c2009c0148919122e139c265803b11f21f142d684a3001239c41c18ddc804f011c48d402380ea12bc48d84e11dd6009c6fd8022804f16642708a670a5a3152011c005095e246c232803b04f2012c424859903560ed434640079cc21502002c005004600cc00380291246009c00540058066001c01380431ca200cc003891d00ca0014013802300c20a3a002c033000e24440118027008600143d883b90075019603b8033000e247401180270086019401d827707aa0884013804307862e0a03bc027051e019601183cd000900ce06980278046200c00380230862009c488842700c208841ee81010075009e32a8022800f008c0138f23008600cc0038027004612dc2b789ec804f019401980230442009c00384391105001e0118221000a08fc032823d00e200a4097815f000e2d6a019c0051a6e00cc41d80051a6e00cc03b87c702aa00e44424077800a34dc03b4091824a3a940d34077800a008c2588043012200cc436822f0a8a218c23384d900921984443859909c237e408e8876806708fc0fc8023047a00cc03b800702c101de2558033131e00140198023095612c40218077012303041eb80e106be387a03bc023136e026440189d28067001401180330a6619b2019cd130047011c6d68033104e2344118802313de05544c884d90a8a1a2433485cd13f2060c6828a4506260662019c0050066019403b89b9181228bc4ea80d3012901de46880331322008c4f784d90a8a0014209807713f60124749892480ef0194444803311a200144c8802313de13642a284e11d2616944924033800a) (ReplayFast.packedGroup 6 0x7413f80fa804308bc07d40118032005c02287c300360084008815102ae057453d810b00fe198c09d8bc30bf634dc06d855703b6127c60981fd0056108406280950079004600b80210f86006c02280b7004e29ec085807f0cc604ec0378bc30bf6004401c81df006a384a01cc0db1bd6155c0ed849f03f6164c015816709ca3aac031808e804f005c01087c3003602dc03a81751ece036c04c81db0fbe01dc0134021802e1f0c00d814b045e020430d8fa90215005e0a58039022604dc00b801b0336008402980fb019209e40aa801c80a7005c0cd8039026e044c0a586610c26014c07584f7013d014e0a58039026e044c00b819b0cc2184c00d802100a6040402e8fa9016901760a582790039014e2c085f90cc2184c27b805d1969008608280d10076014c0324017807204dc0a5801701a200ec0328147014e04e40358a20802f00e40a580df022604dc2a385810c1a035c06d80150042084c00b802681bf044c09b85470cc2184c05380b5161603aa053c1130cc2184c27b89210272027a01cc14b000a04ac01c80e509be31841b182b5014e3d2c06f80f11c3103960cd814b0072155c09580970cc216042fe86130c1a035c7438bd7016a05dc76740d7821a03247a780188073035c2a3819b01a202b401d80d909be077c15a801902a200e206bc12b012e035c69b80ae81af052c330861301ae13dc07340df804a3d2a06acd3701e5021e0af8d711ece029203fc03b0012045c07d404d88a6006200ec04d0031001e00e8061000e011e03a801a800f011c05d874f08e20a141468f590b0e0074030835900fe00ac2b18006808f02ec7ac858d079e007423b820114e5007617a80bb008e01841e58c11003a021c0518136810f021c0a88f25091607a2043c3cb1822018400d802b08a2007408e8359010e09bc776408782260522023c3cb193e161c653828906b20aa40c78c8080631014212822f006214a42918046801f00140a282fb022900160078005083a100c07480d5010e041408085470ecd021e002841d001e021c07280e901aa037c2a3851901a2165466b84f681d300ec2a3825301cf34dc06d40e5810e003c002841d017202b42a380de81c3041407a854700910356002841d001e0bec0cd80e104a60352070c00f000a107417d819b010e037e2018c5b0a46037a043c4250009003e0028425083a001400780b9015a007e69b80af1d7a1abc32880f70031003e095800f00270bec00d400f845e03ec20e803b025615e400280dd04f20264004803b06a602cc69b801301b6076c2ab868d0b5638143ef8bb117420314098808702d2115427f801f001d037e5e9801881bb127c01540d79a6e02a206acd370205031e0528bf10161017605a805d017102de015849f003502ae09c8a208143024c039838080870afc0214091858a010a042c2cf008501fe253804280fb0b64021400588360012039c419000901be1b08004808b15dc002403f88120502008c011015500f618780d6801f01140074021881a0082018ccc307cd002e069800b0062006c03e808509ba0352018c00b01a6136406a400b81a60284021800b003615140188427087e110400480d504ea313c042807f007601cc22740318016006c2a280d3025e028402180d5067a09d46278085006201bc01f403181a602840218ba1007601cc01e400b81a6002c08f8015008601f409b80850122028405b8031089e035205bc0d3002a01f409b8085012202ec05b80bf8232109c5798008816f034c00a807d026e021404880bb0086035419e80b70d5e304c06d40b78142021406a805d025e18d405b832104de29fc09f40918272070c0348cdb1d0e109c212843b0c26022c00286610a8e300c032408581d604e40644079867a010a02dc03b0e9a019201ec1130d46197c647874301a9009607c80048033009400c80c300b5006607e8019004a016c03780dd01ce00f40748f8b00f100f6012805b0196103c02183bd007901e65b780de80b7016c070800b00f2006c17a802480f3016c070801901ce031c0e382350482184c3be80fc80b701e41da805b01d2031c012801901ce03f4042801501be3134578811a80f3016c074801901ce031c07e8417027201e40218085804a006407382f50036070c29040798032039c11a833d0b5d016e0128085023a031c05f80fd004a021400d8545081e0242012c025022a0094264807902890096072854700320094073874d01d1009601280c701ca151c02d80bf0123006407382350cc2184c27b405b80b60392012c0e5004a016e20980fc804b039400c80e7017e04d40a680050836151c330869d17ae1a7c02486af179e0704070802509c2006c048805b01fa16a469b84411826037a0a6c0e50296053469b80e507c2046c0a583530a8e03a456180be829b151c00c80df0aae04d45d5414b828a04542648078808f1abc2ca4001808e000200dc04700350166023805880cf011c033403f808e00fa0a3c0470c3d035602380d480bf011c02f4145808e1d0209fc0470cdd04f602389a88277011c2fb4137808e0e7a09ac0470ae104ce023850c825f011c6d0412b808e150a092c0470e61047e0238d38823b011c703411b808e1a4208cc0471c8904560238db48227011c6a44111808e279a087c0471195043602388a8820f011c49b4105808e261a081c04710d5))) (q (ReplayFast.packedGroup 5 0xc00d810b02a200143b28ef70007013c2a3814b01ea104c00280030022033c0078569179a03bc0a88e928023052c027854701ea104c2c085b1000a39c40af802b1dc2031a001c1c10032052c027854701ea104c34486730b02183400280d30006033c00880b11e9e01c4052400f801e0062008c0cf00220062001c0190296138c738815f0056000c02881a4802300ac02b800f830602c2002c14b000a003c0898011009e041c0778547046e0054058834f0b02184c3068bd701ea006400b801b09c6021a00bc17b021500560a58005001e044c008804f01de041c11b8547027a2f5a009c4ab00350046009801101f5004e00880b9001e044c0a5800501c1004600c8011000a04cc01d800f00ca08dc089814b015a072c0448048802300640088547001e04ec08980550211004608680190296003c2a381130276015404087c50d5e1834339801109ce08ac676803f0b2e14942aa82fd0842089c02580088023003c089814b0091003e69b80050296003c00880ad0162151c0e5801302562f5c20980b880270014007801301610046086800f801e00140a58011020e00ec06d8547002a004c064814301e202cc09140138956004a00ac03b082603ea008c0050296004405280d90a8e012420981028023025c11e8005001e052c00880b30296005417d819a802b08bc6e78c2e802304940eb81d4800b005c3e1819b0022043400281130276027c0a58d72800b005c00880ad0f86006c00a80b90132043c03780b3000a00740668025013500160a580170f8600440568097002a001405c801b04f234dc04c810f00de02bc0ec853d093e00ac00f86330042145c3ef84e50842008c17e831d1b9601e2010c167078e01d200fc0170f86006c00880ad002a02e469b80af03b2127c01585330132043c0378557047a2f0c2fd85930b2a07ec0fe84e50842059c0628e01011e0eb4147805902ba038c020401d80de01147b48e1501b9005605c8425003d004600e8d37003a005400880170f86066c0a581130276198435780211ace022c7d58213005604b40b64021802e1f0c0cd80110276052c089805b0d3a193c379401d802e1f0c008801d0276066c0a581130d3a193c0cd814b00b61bcc1298068803b005c00887c30336006c00e803b01b60d4c21281db0aae01345d8401d82960014059812301e200c2008c0170f86066c00d814b012e004401d822f00b61a740028bcf1a6e02cc22f80d8802300442a380970296007413d827100421984013861301f62c2c06a402781f61a745e786610d5e17f45eb869f00f6040c2ab81db1d9e304c74081fd02d210a42d0401d8022151c04b814b0042) (q (ReplayFast.packedGroup 4 0xd345bb808501222dcc5db8b74801300040018a93005215bc1598b7500860a3c5b940058002000c1da800501da00bc50e400780022c341ee8b79000e10d409340078fc20002002c003069a2a4c03e8b7680070a6411080018002002406180050006000405d80070012002c212803304de003c039809300da0bd421380ff00be022c03c80ab1e81001600580010176001405f400b800600240078001000e023444082f50b2a1adc35a861b0cbe0034743800a801b00240078005026e044c00082f5000e090c3438448800700240078001011a001c0018010801300340078009001b05140098047003615140028001000e0054089813b0b02186c6b3810f001a022a00ac0010196011a009c04700020f6405d80a08023001407580c9189a02a2007c0010182107401b8128801b00140008b0b00cd0026006811d000a04dc089801b0a8a0004003869d1786003c51d8008801f044c08e801b0a8a1d9a006c11d000a006c2a280c90e9a03aa002c0a3000300140098000800b003c015800501a6093410e800d03de2f540908082801f128c0004003884e0272000c001001e385c002400180060004077823301610006002800301a6013c0588231019e3a3407a800f017a0f2400d8d37014a026400081110ab63822007c21d0009000e07a8019009e) (ReplayFast.packedGroup 1 0x8221000200b400080030f06195411e4003800201840038003152600145bc83d50012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22170 : (runProg 6 (evenMask 217) (s22170,get4 s22170 0) p22170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5260 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1369,Z5855,Z1369,Z1369⟩,Z2347,Z3579⟩,⟨⟨(R u1 Z392 1),Z5479,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1740,Z6677,Z1740,Z1740⟩,(R u52 Z2619 52),Z3830⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5604 u102 102) u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1879,(R Z7365 u31 31),Z1879,Z1879⟩,(R u52 Z2890 52),Z4439⟩,⟨⟨Z1023,(R Z5712 u102 102),Z1023,Z1023⟩,⟨(R Z2185 u122 122),(R Z7743 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4997⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5286,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z6041 u80 80),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,Z2401,Z3641⟩,⟨⟨(R Z462 u12 12),(R Z5513 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1787,(R Z6852 u31 31),Z1787,Z1787⟩,(R u52 Z2672 52),Z3875⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5628 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1948,Z7500,Z1948,Z1948⟩,(R u57 Z2939 57),Z4583⟩,⟨⟨Z1115,(R (R Z5747 u102 102) u117 117),Z1115,Z1115⟩,⟨Z2224,(R Z7788 u31 31),Z2224,Z2224⟩,Z3319,Z5026⟩⟩,⟨⟨⟨Z87,(R Z5428 u93 93),Z87,Z87⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z6256 u28 28),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R u48 Z2463 48),Z3707⟩,⟨⟨(R u90 Z485 90),(R (R Z5540 u93 93) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1823,(R Z6996 u28 28),Z1823,Z1823⟩,(R Z2741 u61 61),Z4083⟩,⟨⟨(R u1 Z828 1),(R (R Z5659 u102 102) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u48 Z2044 48),(R Z7598 u31 31),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R u121 Z2964 121) u122 122),(R Z4923 u93 93)⟩,⟨⟨Z1182,(R Z5779 u117 117),Z1182,Z1182⟩,Z2250,Z3375,Z5054⟩⟩,⟨⟨⟨Z269,(R Z5454 u102 102),Z269,Z269⟩,⟨(R u65 Z1694 65),Z6513,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨(R u76 Z587 76),(R (R Z5582 u93 93) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1846,(R Z7217 u28 28),Z1846,Z1846⟩,(R u126 Z2813 126),(R Z4355 u117 117)⟩,⟨⟨Z909,Z5682,Z909,Z909⟩,⟨(R u121 Z2121 121),(R Z7694 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3048 121),(R Z4970 u93 93)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5809,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2295,Z3451,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5265 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1389,(R Z5863 u117 117),Z1389,Z1389⟩,(R u62 Z2356 62),Z3594⟩,⟨⟨(R u65 Z415 65),Z5486,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1753,Z6805,Z1753,Z1753⟩,Z2632,Z3840⟩,⟨⟨Z654,Z5612,Z654,Z654⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z7439 u80 80),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,Z2913,Z4459⟩,⟨⟨Z1076,(R Z5720 u102 102),Z1076,Z1076⟩,⟨Z2189,(R Z7753 u28 28),Z2189,Z2189⟩,(R u126 Z3201 126),(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5299 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6057,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u63 (R u48 Z2409 48) 63),Z3647⟩,⟨⟨(R u76 Z470 76),(R Z5519 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1799,Z6920,Z1799,Z1799⟩,(R u52 Z2677 52),Z3879⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5639 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u7 Z1984 7),Z7553,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2947 57),Z4631⟩,⟨⟨(R Z1127 u94 94),Z5755,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2236,Z7808,Z2236,Z2236⟩,Z3328,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5434,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1637,Z6292,Z1637,Z1637⟩,(R (R u48 Z2477 48) u64 64),Z3713⟩,⟨⟨(R Z515 u12 12),(R Z5554 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u52 Z1828 52),(R Z7008 u31 31),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2772,Z4111⟩,⟨⟨(R u65 Z847 65),Z5666,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z7612,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,Z3018,Z4931⟩,⟨⟨(R u20 Z1199 20),(R Z5784 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u48 Z2259 48),Z3385,Z5216⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5461 u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1701 65),(R Z6576 u31 31),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2563 52),Z3780⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5589,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1853,(R Z7252 u28 28),Z1853,Z1853⟩,(R u63 Z2830 63),(R Z4375 u93 93)⟩,⟨⟨(R u20 Z919 20),(R Z5694 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u121 Z2128 121),(R Z7704 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071,(R Z4977 u93 93)⟩,⟨⟨(R u90 Z1316 90),Z5823,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R Z2319 u61 61),Z3458,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5272,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1421 90),(R Z5918 u31 31),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u62 (R u48 Z2364 48) 62),Z3614⟩,⟨⟨(R u65 Z424 65),Z5497,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1760 u102 102),Z6838,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2660 u116 116),Z3860⟩,⟨⟨Z666,Z5617,Z666,Z666⟩,⟨Z1928,(R (R Z7450 u28 28) u80 80),Z1928,Z1928⟩,(R Z2927 u116 116),(R Z4499 u117 117)⟩,⟨⟨Z1082,(R Z5730 u102 102),Z1082,Z1082⟩,⟨Z2202,(R Z7767 u28 28),Z2202,Z2202⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5305,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 Z1509 62),Z6088,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3663⟩,⟨⟨(R u76 Z477 76),(R Z5526 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1815 u67 67),Z6955,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u52 (R u20 Z2682 20) 52),Z3883⟩,⟨⟨(R u7 Z716 7),Z5644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),(R (R Z7588 u28 28) u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121),Z4675⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5759,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2240,Z7833,Z2240,Z2240⟩,Z3339,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5443 u102 102),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6412 u28 28),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u57 Z2509 57),Z3735⟩,⟨⟨Z535,(R Z5564 u93 93),Z535,Z535⟩,⟨(R u52 Z1832 52),(R Z7059 u31 31),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u62 Z2781 62),Z4219⟩,⟨⟨Z864,Z5670,Z864,Z864⟩,⟨(R u57 Z2086 57),(R Z7654 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57),Z4935⟩,⟨⟨(R u87 Z1212 87),(R Z5792 u117 117),(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2276,Z3415,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5468,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1720,(R Z6588 u31 31),Z1720,Z1720⟩,Z2596,Z3805⟩,⟨⟨Z599,(R Z5594 u117 117),Z599,Z599⟩,⟨Z1862,(R Z7264 u31 31),Z1862,Z1862⟩,(R u87 Z2858 87),(R Z4399 u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5699,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2157,Z7729,Z2157,Z2157⟩,(R Z3120 u122 122),Z4983⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5828 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2325,Z3521,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5277,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1427,(R Z5996 u31 31),Z1427,Z1427⟩,(R u126 Z2380 126),Z3618⟩,⟨⟨(R u65 Z431 65),(R Z5504 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1764 u102 102),(R Z6843 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R Z2664 u116 116),Z3866⟩,⟨⟨Z678,Z5622,Z678,Z678⟩,⟨Z1940,(R (R Z7457 u31 31) u80 80),Z1940,Z1940⟩,(R u57 Z2933 57),(R Z4543 u102 102)⟩,⟨⟨Z1101,(R Z5741 u102 102),Z1101,Z1101⟩,⟨Z2212,(R Z7779 u31 31),Z2212,Z2212⟩,(R u126 Z3301 126),Z5018⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5419 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 Z1520 62),(R Z6200 u31 31),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u48 Z2455 48),Z3675⟩,⟨⟨(R u76 Z481 76),(R (R Z5532 u93 93) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1819,(R Z6972 u28 28),Z1819,Z1819⟩,(R u52 (R u20 Z2686 20) 52),Z4055⟩,⟨⟨(R u48 Z774 48),(R Z5653 u102 102),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z2030,(R Z7592 u28 28),Z2030,Z2030⟩,(R u121 Z2960 121),Z4703⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5766,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,Z2244,Z3353,Z5048⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5448,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1666 1),(R Z6493 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3741⟩,⟨⟨(R u76 Z580 76),(R Z5575 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1836,(R Z7132 u28 28),Z1836,Z1836⟩,(R u62 Z2789 62),(R Z4315 u93 93)⟩,⟨⟨Z897,(R Z5676 u117 117),Z897,Z897⟩,⟨(R u121 Z2112 121),Z7669,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3032 57),Z4963⟩,⟨⟨Z1235,(R Z5803 u117 117),Z1235,Z1235⟩,(R u76 Z2283 76),Z3427,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5475,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1729,Z6632,Z1729,Z1729⟩,(R (R Z2610 u116 116) u122 122),Z3824⟩,⟨⟨Z632,(R Z5599 u102 102),Z632,Z632⟩,⟨(R Z1869 u116 116),(R Z7356 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2881,(R Z4415 u93 93)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z5705,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2171,(R (R Z7737 u28 28) u31 31),Z2171,Z2171⟩,(R u62 Z3190 62),Z4992⟩,⟨⟨Z1341,(R Z5833 u117 117),Z1341,Z1341⟩,Z2342,Z3534,Z5255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5262 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1379,(R Z5857 u117 117),Z1379,Z1379⟩,Z2348,Z3589⟩,⟨⟨(R u1 Z395 1),Z5482,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1741,Z6688,Z1741,Z1741⟩,(R u52 Z2620 52),Z3833⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5606 u102 102),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1893,(R (R Z7413 u28 28) u80 80),Z1893,Z1893⟩,(R u52 Z2897 52),Z4447⟩,⟨⟨Z1032,(R (R Z5713 u102 102) u117 117),Z1032,Z1032⟩,⟨(R Z2186 u122 122),(R Z7744 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 Z3195 126),Z4999⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5287,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z1439 76),(R Z6044 u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u48 Z2402 48),Z3642⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5515 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1788,Z6888,Z1788,Z1788⟩,(R u52 (R u20 Z2673 20) 52),Z3876⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5629,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1949,(R Z7512 u28 28),Z1949,Z1949⟩,(R u57 Z2940 57),Z4603⟩,⟨⟨Z1121,(R (R Z5748 u102 102) u117 117),Z1121,Z1121⟩,⟨Z2230,(R Z7790 u31 31),Z2230,Z2230⟩,Z3320,Z5027⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5429 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z6260 u31 31),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R u48 Z2467 48),Z3708⟩,⟨⟨(R u90 Z486 90),(R Z5546 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u52 Z1824 52),(R Z6998 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R Z2743 u61 61),Z4099⟩,⟨⟨(R u65 Z840 65),(R Z5660 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u48 Z2047 48),(R Z7599 u31 31),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u62 (R u57 Z2966 57) 62),Z4924⟩,⟨⟨(R u20 Z1193 20),Z5780,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u48 Z2253 48),Z3380,Z5210⟩⟩,⟨⟨⟨Z290,(R Z5456 u102 102),Z290,Z290⟩,⟨(R u65 Z1695 65),(R (R Z6536 u28 28) u31 31),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2556 u117 117),Z3775⟩,⟨⟨(R u76 Z592 76),(R Z5584 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1848,(R Z7239 u31 31),Z1848,Z1848⟩,(R u126 Z2816 126),Z4359⟩,⟨⟨(R u90 Z910 90),Z5684,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2123 121),(R Z7696 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121),(R Z4971 u93 93)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5811 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2310,Z3452,Z5238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5266 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1390,(R Z5864 u117 117),Z1390,Z1390⟩,(R u62 Z2358 62),Z3595⟩,⟨⟨(R u65 Z418 65),Z5494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1754,(R Z6808 u28 28),Z1754,Z1754⟩,Z2655,Z3854⟩,⟨⟨Z657,(R Z5613 u117 117),Z657,Z657⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z7443 u80 80),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,Z2914,Z4463⟩,⟨⟨Z1077,(R Z5723 u102 102),Z1077,Z1077⟩,⟨Z2194,(R Z7759 u28 28),Z2194,Z2194⟩,(R u126 Z3202 126),(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5301,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1472 u61 61),(R Z6061 u28 28),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u63 (R u48 Z2411 48) 63),Z3649⟩,⟨⟨(R u90 Z472 90),(R (R Z5521 u93 93) u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1805,Z6921,Z1805,Z1805⟩,(R u52 (R u20 Z2679 20) 52),Z3880⟩,⟨⟨(R u7 Z707 7),Z5640,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1987 7),(R Z7568 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u57 Z2948 57) u61 61),(R Z4635 u117 117)⟩,⟨⟨(R Z1128 u94 94),Z5756,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2237,Z7819,Z2237,Z2237⟩,Z3333,Z5033⟩⟩,⟨⟨⟨Z141,Z5437,Z141,Z141⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z6316 u31 31) u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R u48 Z2478 48) u64 64),Z3719⟩,⟨⟨(R u76 Z522 76),(R Z5557 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1829,Z7012,Z1829,Z1829⟩,(R u62 Z2774 62),Z4115⟩,⟨⟨(R u65 Z851 65),Z5667,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),Z7622,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112)⟩,(R u63 (R u57 Z3019 57) 63),Z4932⟩,⟨⟨(R u20 Z1200 20),Z5786,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2270,Z3388,Z5219⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5462 u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1703 65),(R Z6577 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2572 52),Z3782⟩,⟨⟨(R u76 Z596 76),Z5590,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1855,(R Z7260 u31 31),Z1855,Z1855⟩,(R u63 Z2833 63),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u20 Z926 20),Z5695,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2131,Z7711,Z2131,Z2131⟩,(R (R Z3094 u28 28) u64 64),Z4979⟩,⟨⟨(R u90 Z1322 90),(R Z5824 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2320 u61 61),Z3471,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5273 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5956,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u62 Z2365 62),Z3615⟩,⟨⟨(R u65 Z427 65),Z5500,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1761 u102 102),(R (R Z6839 u28 28) u31 31),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2661 u116 116),Z3861⟩,⟨⟨Z669,Z5619,Z669,Z669⟩,⟨Z1931,(R (R Z7452 u28 28) u80 80),Z1931,Z1931⟩,Z2928,(R Z4523 u102 102)⟩,⟨⟨Z1088,(R Z5738 u102 102),Z1088,Z1088⟩,⟨Z2204,(R Z7771 u31 31),Z2204,Z2204⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z5012⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5307 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 Z1510 62),Z6108,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z3671⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5527 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6961 u28 28),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u52 Z2683 52),Z3884⟩,⟨⟨(R u7 Z720 7),Z5645,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1995 7),(R Z7589 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2957 121),Z4687⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5762,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2241,Z7847,Z2241,Z2241⟩,Z3341,Z5044⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5444,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6416 u31 31),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u57 Z2512 57),Z3737⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5572 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1833,(R (R Z7073 u31 31) u80 80),Z1833,Z1833⟩,(R u62 Z2783 62),Z4223⟩,⟨⟨(R u20 Z876 20),Z5672,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u57 Z2089 57),(R Z7655 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3029 57) 63),Z4954⟩,⟨⟨(R u87 Z1217 87),Z5793,(R u87 Z1217 87),(R u87 Z1217 87)⟩,(R u76 Z2277 76),Z3422,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5470,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1723,(R Z6592 u31 31),Z1723,Z1723⟩,Z2605,Z3806⟩,⟨⟨Z605,Z5595,Z605,Z605⟩,⟨(R Z1865 u116 116),(R (R Z7298 u31 31) u80 80),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z4403 u93 93)⟩,⟨⟨(R u20 Z971 20),Z5700,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2159,(R (R Z7733 u28 28) u31 31),Z2159,Z2159⟩,(R (R Z3121 u116 116) u122 122),Z4985⟩,⟨⟨(R (R u90 Z1338 90) u122 122),Z5829,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z2334,Z3525,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5280,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z1430 76),Z6016,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2384 126),Z3619⟩,⟨⟨Z436,Z5506,Z436,Z436⟩,⟨Z1765,(R Z6844 u28 28),Z1765,Z1765⟩,Z2665,Z3868⟩,⟨⟨Z683,Z5623,Z683,Z683⟩,⟨Z1943,(R (R Z7458 u31 31) u80 80),Z1943,Z1943⟩,(R u57 Z2935 57),(R Z4547 u102 102)⟩,⟨⟨Z1102,(R (R Z5743 u102 102) u117 117),Z1102,Z1102⟩,⟨Z2220,(R Z7783 u31 31),Z2220,Z2220⟩,(R u126 Z3303 126),Z5019⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5423 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1584 87),(R Z6236 u80 80),(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u48 Z2458 48),Z3677⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5534 u93 93) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1820,(R Z6973 u31 31),Z1820,Z1820⟩,Z2723,Z4063⟩,⟨⟨(R Z779 u12 12),(R Z5655 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u48 Z2038 48),(R Z7593 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z2961 121),(R Z4711 u117 117)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5774,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,Z2245,Z3355,Z5049⟩⟩,⟨⟨⟨Z247,Z5449,Z247,Z247⟩,⟨(R u1 Z1672 1),(R Z6496 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2541 121),Z3756⟩,⟨⟨(R u76 Z581 76),(R (R Z5577 u93 93) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u52 Z1837 52),(R Z7140 u31 31),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u62 Z2790 62),Z4319⟩,⟨⟨(R u90 Z899 90),Z5677,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2115 121),(R (R Z7688 u28 28) u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3034 57),Z4964⟩,⟨⟨(R u57 Z1248 57),Z5804,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u76 Z2284 76),Z3441,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5476,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1732,Z6652,Z1732,Z1732⟩,(R Z2611 u122 122),Z3825⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5600 u102 102),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1870 u116 116),(R Z7357 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u52 Z2884 52),(R Z4427 u102 102)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5708 u102 102),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2173,(R (R Z7738 u28 28) u31 31),Z2173,Z2173⟩,(R u62 Z3191 62),Z4993⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z5835,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2344,Z3572,Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5263 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1381,(R Z5858 u117 117),Z1381,Z1381⟩,(R u62 (R u48 Z2351 48) 62),Z3591⟩,⟨⟨(R u1 Z396 1),(R Z5484 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1746,Z6692,Z1746,Z1746⟩,(R u52 Z2623 52),Z3835⟩,⟨⟨Z652,Z5608,Z652,Z652⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z7418 u80 80),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R Z2902 u64 64),Z4451⟩,⟨⟨(R Z1046 u23 23),(R Z5714 u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2187 u122 122),(R Z7749 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3197 126),Z5000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5289,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6048,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u63 (R u48 Z2404 48) 63),Z3644⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5517 u93 93) u117 117),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1793,Z6890,Z1793,Z1793⟩,(R u52 (R u20 Z2675 20) 52),Z3877⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5630,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1950,Z7521,Z1950,Z1950⟩,(R u57 Z2941 57),Z4611⟩,⟨⟨(R Z1124 u94 94),(R Z5750 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2233,(R Z7791 u31 31),Z2233,Z2233⟩,Z3322,Z5030⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1630 u31 31) u64 64),Z6268,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u48 Z2472 48),Z3710⟩,⟨⟨Z493,(R Z5549 u93 93),Z493,Z493⟩,⟨Z1825,(R Z7002 u31 31),Z1825,Z1825⟩,(R Z2744 u61 61),Z4103⟩,⟨⟨(R u65 Z843 65),(R Z5661 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2053,(R Z7600 u31 31),Z2053,Z2053⟩,(R u62 (R u57 Z2970 57) 62),Z4925⟩,⟨⟨(R u20 Z1195 20),Z5781,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u48 Z2254 48),Z3382,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5458 u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1698 65),(R Z6568 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2560,Z3776⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5587 u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1849,Z7247,Z1849,Z1849⟩,Z2825,Z4363⟩,⟨⟨(R Z913 u84 84),Z5685,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2125 121),(R Z7699 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121),(R Z4973 u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z5812 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2316 u61 61),Z3455,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5268,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1391,Z5866,Z1391,Z1391⟩,(R u62 (R u48 Z2360 48) 62),Z3596⟩,⟨⟨(R u65 Z421 65),(R Z5495 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1758,Z6817,Z1758,Z1758⟩,Z2658,Z3858⟩,⟨⟨Z663,Z5614,Z663,Z663⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z7444 u28 28) u31 31) u80 80),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R Z2925 u116 116),(R Z4471 u102 102)⟩,⟨⟨Z1079,(R Z5726 u102 102),Z1079,Z1079⟩,⟨Z2196,(R Z7762 u28 28),Z2196,Z2196⟩,(R u126 Z3207 126),(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5303 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z6065 u31 31),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u63 Z2413 63),Z3651⟩,⟨⟨Z473,(R Z5522 u93 93),Z473,Z473⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6923 u31 31),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u52 Z2680 52),Z3881⟩,⟨⟨(R u7 Z710 7),Z5641,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1990 7),(R Z7578 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2954 121),Z4639⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5757 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2238,Z7822,Z2238,Z2238⟩,Z3335,Z5034⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5439 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1654 u94 94),Z6356,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R u48 Z2480 48) u64 64),Z3722⟩,⟨⟨(R u76 Z523 76),(R Z5560 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u52 Z1830 52),Z7023,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u62 Z2777 62),(R Z4199 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5668 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z7626,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,(R u57 Z3020 57),(R Z4933 u117 117)⟩,⟨⟨Z1202,Z5790,Z1202,Z1202⟩,Z2271,Z3390,Z5220⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5465,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u65 Z1704 65),(R Z6580 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2576 52),Z3801⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5592,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1857,(R Z7261 u31 31),Z1857,Z1857⟩,(R u63 Z2836 63),(R Z4383 u93 93)⟩,⟨⟨Z958,Z5696,Z958,Z958⟩,⟨Z2136,Z7717,Z2136,Z2136⟩,(R (R Z3118 u116 116) u122 122),Z4981⟩,⟨⟨(R u90 Z1328 90),Z5825,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R Z2321 u61 61),Z3517,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5274,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1424 90),Z5984,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u62 Z2367 62),Z3616⟩,⟨⟨(R u65 Z428 65),Z5501,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1762,(R Z6840 u28 28),Z1762,Z1762⟩,(R Z2662 u116 116),Z3863⟩,⟨⟨Z676,Z5620,Z676,Z676⟩,⟨Z1936,(R (R Z7455 u31 31) u80 80),Z1936,Z1936⟩,(R Z2929 u116 116),(R Z4535 u102 102)⟩,⟨⟨Z1098,(R (R Z5739 u102 102) u117 117),Z1098,Z1098⟩,⟨Z2207,(R Z7777 u31 31),Z2207,Z2207⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z5013⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5308 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1515 62),(R Z6112 u80 80),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z3672⟩,⟨⟨(R u76 Z479 76),(R Z5529 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6962 u31 31),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u52 (R u20 Z2684 20) 52),Z3885⟩,⟨⟨(R u7 Z723 7),(R Z5648 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1996 7),(R Z7590 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2958 121),(R Z4695 u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5763,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,Z2242,Z3351,Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5445,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1659,(R Z6460 u31 31),Z1659,Z1659⟩,(R u57 Z2515 57),Z3738⟩,⟨⟨(R u76 Z574 76),(R (R Z5573 u93 93) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u52 Z1834 52),(R Z7097 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 Z2786 62),Z4235⟩,⟨⟨(R u20 Z877 20),Z5674,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u57 Z2095 57),(R Z7656 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3030 57) 63),Z4958⟩,⟨⟨Z1223,Z5794,Z1223,Z1223⟩,(R u76 Z2278 76),Z3424,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5471,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1724,(R Z6600 u31 31),Z1724,Z1724⟩,(R (R Z2607 u116 116) u122 122),Z3809⟩,⟨⟨Z609,Z5596,Z609,Z609⟩,⟨(R Z1867 u116 116),(R Z7322 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2878,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z5702 u117 117),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2161,(R (R Z7734 u28 28) u31 31),Z2161,Z2161⟩,(R (R Z3123 u116 116) u122 122),Z4989⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5830,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2336,Z3528,Z5253⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5282,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6032,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u126 Z2393 126),Z3620⟩,⟨⟨Z440,(R Z5509 u93 93),Z440,Z440⟩,⟨Z1773,(R Z6849 u31 31),Z1773,Z1773⟩,(R u52 Z2668 52),Z3873⟩,⟨⟨Z687,Z5626,Z687,Z687⟩,⟨Z1945,(R Z7482 u80 80),Z1945,Z1945⟩,(R u57 Z2936 57),Z4559⟩,⟨⟨Z1112,(R Z5744 u102 102),Z1112,Z1112⟩,⟨Z2222,(R Z7784 u31 31),Z2222,Z2222⟩,(R u126 Z3305 126),Z5021⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5425 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6244,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u48 Z2459 48),Z3679⟩,⟨⟨(R u90 Z483 90),(R (R Z5536 u93 93) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u52 Z1821 52),Z6976,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2735,(R Z4067 u93 93)⟩,⟨⟨Z811,(R Z5657 u102 102),Z811,Z811⟩,⟨(R u48 Z2041 48),(R Z7594 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2962 121),(R Z4715 u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5776,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u48 Z2247 48),Z3372,(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z267,Z5451,Z267,Z267⟩,⟨(R u65 Z1689 65),(R Z6497 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121),Z3759⟩,⟨⟨(R u76 Z582 76),(R Z5579 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u52 Z1838 52),(R Z7179 u31 31),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u62 Z2792 62),Z4335⟩,⟨⟨(R u90 Z907 90),Z5678,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2117 121),(R Z7690 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121),(R Z4966 u93 93)⟩,⟨⟨(R u57 Z1254 57),Z5805,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u76 Z2288 76),Z3443,Z5235⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5477 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1734,Z6660,Z1734,Z1734⟩,(R (R Z2612 u116 116) u122 122),Z3827⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5602 u102 102),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1871,(R Z7359 u28 28),Z1871,Z1871⟩,(R u52 Z2885 52),Z4431⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R Z5709 u102 102),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2180,(R (R Z7740 u28 28) u31 31),Z2180,Z2180⟩,(R u62 Z3192 62),Z4994⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R Z5853 u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2345,Z3574,(R Z5258 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5264 u102 102) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1386,Z5860,Z1386,Z1386⟩,(R u62 Z2354 62),Z3593⟩,⟨⟨(R u1 Z398 1),Z5485,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1752,(R Z6796 u28 28),Z1752,Z1752⟩,Z2625,Z3837⟩,⟨⟨Z653,Z5611,Z653,Z653⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R Z7434 u28 28) u80 80),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,Z2912,(R Z4455 u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5715 u102 102),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2188 u122 122),(R Z7750 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3198 126),(R Z5002 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5290,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6056,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u63 (R u48 Z2407 48) 63),Z3645⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5518 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1794,(R Z6892 u31 31),Z1794,Z1794⟩,(R u52 (R u20 Z2676 20) 52),Z3878⟩,⟨⟨(R Z703 u94 94),Z5638,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z7522 u28 28) u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2945 57),Z4615⟩,⟨⟨(R Z1126 u94 94),Z5753,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2235,(R Z7793 u31 31),Z2235,Z2235⟩,Z3323,Z5031⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5433,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6272,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R u48 Z2475 48) u64 64),Z3712⟩,⟨⟨(R Z514 u12 12),(R Z5553 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1827,(R Z7003 u31 31),Z1827,Z1827⟩,(R Z2745 u61 61),(R Z4107 u117 117)⟩,⟨⟨(R u65 Z845 65),Z5663,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R Z7601 u31 31),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,(R u62 (R u57 Z2971 57) 62),Z4929⟩,⟨⟨Z1197,(R Z5783 u117 117),Z1197,Z1197⟩,Z2256,Z3384,Z5214⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5459 u102 102),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1700 65),(R Z6572 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2561 52),Z3778⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5588,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1851,(R (R Z7248 u28 28) u31 31),Z1851,Z1851⟩,(R u63 Z2827 63),(R Z4371 u93 93)⟩,⟨⟨Z917,Z5693,Z917,Z917⟩,⟨(R u121 Z2126 121),(R Z7700 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3060 121),(R Z4976 u93 93)⟩,⟨⟨(R u121 Z1277 121),Z5814,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2318 u61 61),Z3456,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5269,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,(R Z5869 u117 117),Z1393,Z1393⟩,(R u62 (R u48 Z2362 48) 62),Z3613⟩,⟨⟨(R u65 Z422 65),Z5496,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1759 u102 102),(R Z6829 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2659,Z3859⟩,⟨⟨Z664,Z5615,Z664,Z664⟩,⟨Z1925,(R (R Z7448 u28 28) u80 80),Z1925,Z1925⟩,(R Z2926 u116 116),Z4495⟩,⟨⟨Z1080,(R Z5729 u102 102),Z1080,Z1080⟩,⟨Z2198,(R Z7763 u28 28),Z2198,Z2198⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5304,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 Z1504 62),(R Z6068 u31 31),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),Z3661⟩,⟨⟨(R u90 Z476 90),(R Z5523 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z6937 u31 31) u80 80),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u52 (R u20 Z2681 20) 52),Z3882⟩,⟨⟨(R u7 Z714 7),(R Z5643 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1992 7),Z7587,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2955 121),Z4643⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5758,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2239,Z7826,Z2239,Z2239⟩,Z3337,Z5042⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5441,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6409 u28 28),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2507,Z3733⟩,⟨⟨(R u76 Z529 76),(R Z5561 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1831,Z7027,Z1831,Z1831⟩,(R u62 Z2780 62),Z4203⟩,⟨⟨(R u65 Z856 65),Z5669,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R (R Z7643 u28 28) u31 31),Z2083,Z2083⟩,(R u57 Z3021 57),Z4934⟩,⟨⟨(R u87 Z1210 87),Z5791,(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u76 Z2272 76),Z3413,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5467,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1712,(R Z6584 u31 31),Z1712,Z1712⟩,Z2585,Z3803⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5593,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1859,(R Z7262 u31 31),Z1859,Z1859⟩,(R Z2848 u23 23),(R Z4391 u93 93)⟩,⟨⟨(R u87 Z961 87),(R Z5698 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2151,Z7724,Z2151,Z2151⟩,(R (R Z3119 u116 116) u122 122),Z4982⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5826,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2323,Z3519,(R Z5247 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5275,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z1426 76),(R Z5992 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u62 Z2368 62),Z3617⟩,⟨⟨(R u65 Z430 65),(R Z5503 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1763 u102 102),(R Z6841 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2663 u116 116),Z3864⟩,⟨⟨Z677,(R Z5621 u117 117),Z677,Z677⟩,⟨Z1937,(R (R Z7456 u31 31) u80 80),Z1937,Z1937⟩,(R Z2930 u116 116),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z1100,(R Z5740 u102 102),Z1100,Z1100⟩,⟨Z2210,(R Z7778 u31 31),Z2210,Z2210⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z5015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5310,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 Z1516 62),(R Z6136 u31 31),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3674⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5530 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1818,Z6970,Z1818,Z1818⟩,(R u52 (R u20 Z2685 20) 52),Z3886⟩,⟨⟨Z772,Z5650,Z772,Z772⟩,⟨(R u7 Z1997 7),(R Z7591 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2959 121),Z4699⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5765,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u48 Z2243 48),Z3352,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5446,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1663 1),Z6472,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3739⟩,⟨⟨(R u76 Z576 76),(R Z5574 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u52 Z1835 52),Z7127,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u62 Z2787 62),Z4247⟩,⟨⟨(R u90 Z895 90),Z5675,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 Z2099 57),Z7663,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3031 57) 63),Z4960⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z5802,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,Z2282,Z3425,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5473,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1726,Z6616,Z1726,Z1726⟩,(R (R Z2608 u116 116) u122 122),Z3823⟩,⟨⟨Z621,(R Z5598 u102 102),Z621,Z621⟩,⟨(R Z1868 u116 116),Z7338,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u52 Z2879 52),(R Z4411 u93 93)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z5703 u117 117),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2162,(R (R Z7736 u28 28) u31 31),Z2162,Z2162⟩,(R u126 (R u121 Z3156 121) 126),(R Z4991 u102 102)⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5832 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2339,Z3531,(R Z5254 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5283,Z35,Z35⟩,⟨(R u90 Z1433 90),Z6040,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2396 u102 102) u112 112),Z3633⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5512 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1779,(R Z6851 u31 31),Z1779,Z1779⟩,(R u52 (R u20 Z2670 20) 52),Z3874⟩,⟨⟨Z696,Z5627,Z696,Z696⟩,⟨Z1946,(R Z7491 u28 28),Z1946,Z1946⟩,(R u57 Z2937 57),Z4571⟩,⟨⟨Z1114,(R Z5745 u102 102),Z1114,Z1114⟩,⟨Z2223,(R Z7787 u31 31),Z2223,Z2223⟩,Z3317,Z5024⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5427 u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1606,Z6248,Z1606,Z1606⟩,(R u48 Z2461 48),Z3696⟩,⟨⟨Z484,(R (R Z5539 u93 93) u102 102),Z484,Z484⟩,⟨Z1822,(R Z6995 u28 28),Z1822,Z1822⟩,(R Z2740 u61 61),Z4071⟩,⟨⟨(R u1 Z823 1),(R Z5658 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,(R Z7596 u28 28),Z2042,Z2042⟩,(R u121 Z2963 121),Z4723⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5777,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u48 Z2248 48),Z3373,(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z268,Z5452,Z268,Z268⟩,⟨(R u65 Z1692 65),(R Z6500 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2547 121),Z3762⟩,⟨⟨(R u76 Z586 76),(R (R Z5581 u93 93) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1845,(R (R Z7193 u31 31) u80 80),Z1845,Z1845⟩,(R u126 Z2809 126),Z4339⟩,⟨⟨(R u90 Z908 90),Z5681,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2119 121),(R Z7692 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3047 121),(R Z4967 u93 93)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5808,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2289 u112 112),Z3445,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5478,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1735,Z6672,Z1735,Z1735⟩,Z2613,Z3829⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5603 u102 102),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1873,(R Z7364 u31 31),Z1873,Z1873⟩,Z2888,Z4435⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z5711 u102 102),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R Z2183 u122 122),(R Z7741 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3193 62),Z4996⟩,⟨⟨(R Z1365 u28 28),Z5854,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2346,Z3575,(R Z5259 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22170 ok22170)
