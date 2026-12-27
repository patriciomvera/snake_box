import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954875280248963148) (lf 57349) (lf 57349)) (node (lf 102266259734699) (lf 1026920779055136822) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 7305766414088694906892) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797121270128132100) (lf 1117019159478976523) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959873587) (lf 7896125303430559924288) (lf 3959873587) (lf 3959873587)) (node (lf 5839151127) (lf 1103475377529241626) (lf 5839151127) (lf 5839151127)) (node (lf 3277083) (lf 909820590197129258) (lf 3277083) (lf 3277083))) (node (node (lf 2214780937) (lf 9150548925446248644652) (lf 2214780937) (lf 2214780937)) (node (lf 12953559221) (lf 1026930674659786824) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418639) (lf 138000118644778) (lf 69825364418639) (lf 69825364418639)) (lf 3408231)) (node (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 8486529212276024311894) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361843598295112) (lf 6493974564656153624584) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 1116991672695062580))) (node (node (node (lf 1335431) (lf 1026937269984591883) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 864793391492759610) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695943) (lf 1103489670241091596) (lf 1695943) (lf 1695943)) (node (lf 2105589) (lf 101165807435798) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 7527091331768779194412) (lf 647199) (lf 647199)) (node (lf 169328347742228) (lf 9150548936441364922432) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120885333) (lf 138001058627616) (lf 8120885333) (lf 8120885333)) (node (lf 3178801) (lf 891820485338775620) (lf 3178801) (lf 3178801))) (node (node (lf 120409073868947) (lf 1026915281496997932) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 963882477557563468) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821471) (lf 138003608961118) (lf 17248821471) (lf 17248821471)) (lf 3424633)) (node (node (lf 15369347237) (lf 9150422830154240180278) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 119855224012890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291535) (lf 8191237149027105013768) (lf 69826438291535) (lf 69826438291535)) (lf 1116992772206690358))) (node (node (node (lf 9463472261) (lf 1117010364392734806) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 9150539925943575281722) (lf 16040468655) (lf 16040468655)) (node (lf 15101173905) (lf 1103478675661520916) (lf 15101173905) (lf 15101173905)) (node (lf 2105537) (lf 108858631045142) (lf 2105537) (lf 2105537))) (node (node (lf 3288604689) (lf 7896071249239915102252) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 105561572851776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991329) (lf 1103490771363348516) (lf 991329) (lf 991329)) (lf 3440955)) (node (node (lf 990879889287708812) (lf 8265006135112823734324) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7121298999747529801888) (lf 8265105231896812109908) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 138001863475268) (lf 1876069) (lf 1876069)) (lf 837764092583575559)) (node (node (lf 12282355879) (lf 900819988146356278) (lf 12282355879) (lf 12282355879)) (node (lf 4899528773) (lf 126452293779558) (lf 4899528773) (lf 4899528773)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987)) (lf 102263641948218))) (node (node (node (lf 1368199) (lf 1035951066443415563) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 9150611983537613340730) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 137999849668630) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 1071957877122252832) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 8486421102795223040044) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8412679177889687191624) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1130525563401519142) (lf 14832853205) (lf 14832853205)) (lf 3227975)) (node (node (lf 4362346513) (lf 7896161325630509187124) (lf 4362346513) (lf 4362346513)) (node (lf 15235342531) (lf 1026937271729553492) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 5460866824533992112136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1116987273641295883)) (node (node (lf 96768164659336) (lf 8412679167994082541622) (lf 96768164659336) (lf 96768164659336)) (node (lf 50033081294923) (lf 1130496974085505032) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691)) (lf 105560230330379)))) (node (node (node (node (lf 286727) (lf 1026932874287022156) (lf 286727) (lf 286727)) (node (lf 26941055131685) (lf 100064014712886) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1103466580496564236) (lf 14832738501) (lf 14832738501)) (node (lf 16577650871) (lf 891789699013197836) (lf 16577650871) (lf 16577650871))) (node (node (lf 11610988677) (lf 136347495776267) (lf 11610988677) (lf 11610988677)) (node (lf 12550840499) (lf 918839884214009920) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470487) (lf 1130507970409906202) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195173) (lf 909831590682116158) (lf 3195173) (lf 3195173))) (node (node (lf 270357) (lf 8486484153190006341676) (lf 270357) (lf 270357)) (node (lf 1548469) (lf 1117002666804592712) (lf 1548469) (lf 1548469)) (node (lf 105785658223678075989245982) (lf 1130511270421233712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3228009)) (node (node (lf 8338730055520019054755) (lf 1116991671688314932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1035945570495938646) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 8191075019440519381000) (lf 61030076604459) (lf 61030076604459)) (lf 837769595309211702))) (node (node (node (lf 1597603) (lf 1117009264881107028) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 8412616119798322495546) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1130514566540247052) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 101166210138134) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 819749697295401004) (lf 1433745) (lf 1433745)) (node (lf 9002857884217955877012) (lf 981890278997311552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794711) (lf 1130514567882424352) (lf 794711) (lf 794711)) (node (lf 3309873) (lf 8781650087062056714310) (lf 3309873) (lf 3309873))) (node (node (lf 14832378011) (lf 94566456573996) (lf 14832378011) (lf 14832378011)) (node (lf 105565935550638) (lf 981896877409255500) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821409) (lf 1103489673596534846) (lf 17248821409) (lf 17248821409)) (lf 3187075)) (node (node (lf 99517413499013) (lf 7896071254737473241142) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520195) (lf 9150612004428334268512) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503584176538181550126) (lf 999873891047030792) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 864793387331960843))) (node (node (node (lf 10000375941) (lf 1008926169741606923) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 963872583295090746) (lf 12819226791) (lf 12819226791)) (node (lf 1646737) (lf 1103489670777962516) (lf 1646737) (lf 1646737)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 7527172396562072010796) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161190) (lf 8486421118188385828936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224275530) (lf 1130534359360454692) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277119)) (node (node (lf 990895282853150860) (lf 8265042163909842763828) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9445602264933327044768) (lf 963886876946251860) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134550210374361710628) (lf 1130525565549002822) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 963864884028997639)) (node (node (lf 8486322024707295297670) (lf 8265060179407863906358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 1103463281693196296) (lf 4899528713) (lf 4899528713)) (node (lf 2007267) (lf 765688905285681164) (lf 2007267) (lf 2007267)) (lf 102263642112058))) (node (node (node (lf 13490004101) (lf 1117015860944044043) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 1035930177333149754) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 16443179030) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 909815092638990368) (lf 3162383) (lf 3162383))) (node (node (lf 14295408787) (lf 7896161321232462676012) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371814563866) (lf 963880279876485192) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (lf 3293515)) (node (node (lf 15100813457) (lf 9150539922645040398388) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 116556689129556) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 5903624711100845686792) (lf 131407143297191) (lf 131407143297191)) (lf 819754097288069172)) (node (node (lf 1400875) (lf 8265123229802647207990) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1103486371437723656) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 7010510422517748121612) (lf 2007253) (lf 2007253)) (lf 918844284206678088)))) (node (node (node (node (lf 548883) (lf 112157300195335) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 7822284280641524072506) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130493675819008012) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284664) (lf 8781559983183671934988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 918828891648401540) (lf 136347898544139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388643) (lf 8412670166292385923136) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951430) (lf 1130514567479771162) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227943) (lf 1071965575314260038) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 8412724198492798189612) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 8265096220299510841420) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373654) (lf 1130525564072607792) (lf 123160269373654) (lf 123160269373654)) (lf 3309935)) (node (node (lf 11611185315) (lf 7379535399074901999670) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172896167502018) (lf 9150593986731289870426) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876589) (lf 7305703361494888349704) (lf 876589) (lf 876589)) (lf 918834388602028086))) (node (node (node (lf 1409359877) (lf 981902375571374166) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 8043699252721969889338) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 104465953177622) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695919) (lf 7822257251347178405932) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 9150593972437638709312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510256201) (lf 1103475378200330276) (lf 6510256201) (lf 6510256201)) (lf 3506485)) (node (node (lf 12684845197) (lf 819754095341912116) (lf 12684845197) (lf 12684845197)) (node (lf 175926223028272) (lf 9150593979034708475980) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 8486367065097252634678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 123153758896224) (lf 127008023044291) (lf 127008023044291)) (node (lf 2105583) (lf 6051198665889813790732) (lf 2105583) (lf 2105583)) (lf 963872583899070522))) (node (node (node (lf 13221666949) (lf 119855827992666) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 981886980462428218) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1130525562193559572) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7453340374375221149722) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 900814490588217388) (lf 11879587985) (lf 11879587985)) (node (lf 12953526455) (lf 7896161336625625464904) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287405265141786) (lf 134702523793446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408193)) (node (node (lf 6375612447) (lf 9150485879449511854132) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 1130534361642156102) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008900883591462956)) (node (node (lf 12416589991) (lf 8043735279319965663286) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1130488177992351752) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651)) (lf 963875882433953856))) (node (node (node (lf 221195) (lf 1035953265466703883) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 7822320312737077985344) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 138001997414422) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 891813892429758502) (lf 3293455) (lf 3293455))) (node (node (lf 14295670933) (lf 954857686116761644) (lf 14295670933) (lf 14295670933)) (node (lf 9224227824150620029098) (lf 8412724213885960978504) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810637) (lf 1130507971483648042) (lf 1810637) (lf 1810637)) (lf 3440987)) (node (node (lf 1335331) (lf 963869283418030132) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 981902373625217110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 666607518621007880) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900818890580885556)) (node (node (lf 90067113590792198824411146) (lf 981884782781349942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1103490769484300296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 7305676342096147333132) (lf 8121147495) (lf 8121147495)) (lf 1026930672914726919)))) (node (node (node (node (lf 1204357) (lf 112158642372619) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 8412580091001303466042) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1103478675124649996) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 101165002047508) (lf 2056379) (lf 2056379))) (node (node (lf 253963) (lf 8264952087519248678956) (lf 253963) (lf 253963)) (node (lf 6863008549520194945170) (lf 8043744292016778559552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254830145734) (lf 1130493677161185312) (lf 135254830145734) (lf 135254830145734)) (node (lf 3162411) (lf 8191246185913173721150) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 1008900882987483180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 954875279644983372) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 138001461477438) (lf 1843297) (lf 1843297)) (lf 3424627)) (node (node (lf 125905692565667) (lf 8264979114614571089974) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1026940570264436826) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 7305766411889671651336) (lf 1957999) (lf 1957999)) (lf 1026920779659116598))) (node (node (node (lf 2483134469) (lf 1035945571099918422) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 8043735281518988918842) (lf 7449600047) (lf 7449600047)) (node (lf 1843407) (lf 1130493676355878932) (lf 1843407) (lf 1843407)) (node (lf 2105593) (lf 130854232637462) (lf 2105593) (lf 2105593))) (node (node (lf 2214731789) (lf 837764095804915756) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 9150611986836148224064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 696393) (lf 134702523777060) (lf 696393) (lf 696393)) (lf 3473719)) (node (node (lf 12684894349) (lf 837768493851426868) (lf 12684894349) (lf 12684894349)) (node (lf 106115691389089) (lf 1035940071595622476) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 1130512371275055172) (lf 15369789603) (lf 15369789603)) (lf 3539327)) (node (node (lf 10847144907794593103878) (lf 7822320307239519846454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 1117018059967381604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17181819056) (lf 828743704692031500) (lf 17181819056) (lf 17181819056)) (lf 1008908580172857402))) (node (node (node (lf 188423) (lf 119855223881739) (lf 188423) (lf 188423)) (node (lf 1369121227842879504) (lf 1008908578226700346) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 137999044263958) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 828753601639006240) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 7896125292435443646508) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184565) (lf 954873079279550536) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029675162) (lf 1103490771497566246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178821)) (node (node (lf 4228112407) (lf 8265060178308352278580) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1008922873220038740) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 138003608305758) (lf 61029942616103) (lf 61029942616103)) (lf 1026915279751708683)) (node (node (lf 11879620745) (lf 954863183674900534) (lf 11879620745) (lf 11879620745)) (node (lf 13490512009) (lf 1130493675550572552) (lf 13490512009) (lf 13490512009)) (node (lf 2056403) (lf 7305604284502109274124) (lf 2056403) (lf 2056403)) (lf 1008911876090232843))) (node (node (node (lf 9887652990688889487364) (lf 1117018059967332363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460881) (lf 8486403099391829803072) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 138004682096662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 1071957877524906022) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279781031942) (lf 8265105209906579554348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 1008916276150272072) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 1130512369530224682) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 11208532131) (lf 981883683269722164) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 8486511197877514797142) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 891787497707847688) (lf 57731273498697) (lf 57731273498697)) (lf 1008905281637974068)) (node (node (lf 102816082665643) (lf 9150593966940080570422) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263389532354) (lf 1103503963624030216) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523800631) (lf 8781415867995595816972) (lf 8523800631) (lf 8523800631)) (lf 109960223342664))))) (node (node (node (node (node (lf 155653) (lf 963882479503720524) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 1035927976967716918) (lf 102266125508770) (lf 102266125508770)) (node (lf 13758980293) (lf 1130534357481406472) (lf 13758980293) (lf 13758980293)) (node (lf 16712130743) (lf 7453340366678639755276) (lf 16712130743) (lf 16712130743))) (node (node (lf 11611021453) (lf 126452897923174) (lf 11611021453) (lf 11611021453)) (node (lf 3959840803) (lf 8043699256020504772672) (lf 3959840803) (lf 3959840803)) (node (lf 6376054855) (lf 1130496975293464602) (lf 6376054855) (lf 6376054855)) (node (lf 3293467) (lf 855785096081817648) (lf 3293467) (lf 3293467))) (node (node (lf 270359) (lf 963864886713696300) (lf 270359) (lf 270359)) (node (lf 12953559213) (lf 1035937872572366920) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418591) (lf 1130534359763107882) (lf 69825364418591) (lf 69825364418591)) (lf 3457383)) (node (node (lf 15235080355) (lf 1026919678201331764) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 9150611998930776129622) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960523) (lf 828750301493461000) (lf 7449960523) (lf 7449960523)) (lf 1116991671687872523))) (node (node (node (lf 1597575) (lf 1035944469373550603) (lf 1597575) (lf 1597575)) (node (lf 846773498580074636) (lf 7822320309438543102010) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1827023) (lf 1130511268005314572) (lf 1827023) (lf 1827023)) (node (lf 2105565) (lf 855771894291628054) (lf 2105565) (lf 2105565))) (node (node (lf 647215) (lf 7822239236948668891180) (lf 647215) (lf 647215)) (node (lf 101716973625493) (lf 963875881829974080) (lf 101716973625493) (lf 101716973625493)) (node (lf 712789) (lf 1130507970812559392) (lf 712789) (lf 712789)) (node (lf 3211569) (lf 999906876395864132) (lf 3211569) (lf 3211569))) (node (node (lf 119859250946194) (lf 1035922479409578028) (lf 119859250946194) (lf 119859250946194)) (node (lf 864796144299327662) (lf 8412697194487219961932) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321377) (lf 16443179112) (lf 15101321377) (lf 15101321377)) (lf 3449251)) (node (node (lf 12148056197) (lf 837769594705231926) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1117012562812010586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 882780300735184904) (lf 69826438291503) (lf 69826438291503)) (lf 100064618856502))) (node (node (node (lf 10000343173) (lf 117656804900950) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 954865384040333370) (lf 11745452199) (lf 11745452199)) (node (lf 1679505) (lf 1130500273425743892) (lf 1679505) (lf 1679505)) (node (lf 17248821441) (lf 7010483408616565243930) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731940489) (lf 8043645201829859950636) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287311026) (lf 1116998269160849472) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 991305) (lf 1130514568150859812) (lf 991305) (lf 991305)) (lf 3506491)) (node (node (lf 990895282853200020) (lf 864790091615698996) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9445602264933595545776) (lf 8412679184486756958292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 1130534361507938372) (lf 7047258181) (lf 7047258181)) (lf 837764092583575563)) (node (node (lf 15503581351) (lf 9150485880549023481910) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 136347898544234) (lf 57729259987013) (lf 57729259987013)) (node (lf 1666396739890462770) (lf 666609717644263436) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102261695397899))) (node (node (node (lf 1630343) (lf 123154362876000) (lf 1630343) (lf 1630343)) (node (lf 12953460911) (lf 1026922978078392378) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 138000118136854) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 855771897110446112) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 918828889097732140) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 8486466154184659615816) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 134701315325990) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 6510092321) (lf 8265096207105371308084) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 1035944469642133588) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 5903588682303826657288) (lf 131407143526599) (lf 131407143526599)) (lf 94566456066055)) (node (node (lf 101166211170440) (lf 8486466144289054965814) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829174317131) (lf 1130500272620437512) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224480056518695862450) (lf 7453205258689818394636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116998269764829248)))) (node (node (node (node (lf 155659) (lf 1026932871938015243) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 1116992771602710582) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1130488178260787212) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 8781541968785162420236) (lf 2039929) (lf 2039929))) (node (node (lf 13758472325) (lf 9060728938) (lf 13758472325) (lf 13758472325)) (node (lf 12148170915) (lf 918839885556187200) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1130511268944838682) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227941) (lf 104465953521726) (lf 3227941) (lf 3227941))) (node (node (lf 172041) (lf 981879283881033772) (lf 172041) (lf 172041)) (node (lf 1548461) (lf 109959619362888) (lf 1548461) (lf 1548461)) (node (lf 123710025195735) (lf 1103490772168654896) (lf 123710025195735) (lf 123710025195735)) (lf 3342697)) (node (node (lf 1351717) (lf 98964503085108) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1117010363385987158) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355938164155175485482) (lf 720650714149552136) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 837769590141796363))) (node (node (node (lf 873787397950718084) (lf 1117009263874179083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228259887) (lf 8486403096093294919738) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1130525561656688652) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 855775192826560534) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 819749698637578284) (lf 1695889) (lf 1695889)) (node (lf 9002857885867424645268) (lf 981890280339488832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120885321) (lf 1130525562998865952) (lf 8120885321) (lf 8120885321)) (node (lf 3375413) (lf 1071965570348154950) (lf 3375413) (lf 3375413))) (node (node (lf 10403094669) (lf 1116987274044571692) (lf 10403094669) (lf 10403094669)) (node (lf 105015844192430) (lf 8412724216084984234060) (lf 105015844192430) (lf 105015844192430)) (node (lf 1153045214564941984) (lf 1130511271360757822) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3219847)) (node (node (lf 125906229502117) (lf 8043645207327418089526) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 1026943868799320160) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 1071931485487693832) (lf 16040911055) (lf 16040911055)) (lf 900822184887795723))) (node (node (node (lf 11074117765) (lf 1026940568519524363) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 8265123232001670463546) (lf 16040452263) (lf 16040452263)) (node (lf 1843345) (lf 1103490770289606676) (lf 1843345) (lf 1843345)) (node (lf 3252619) (lf 909828290133966874) (lf 3252619) (lf 3252619))) (node (node (lf 10805715081) (lf 7822320301741961707564) (lf 10805715081) (lf 10805715081)) (node (lf 106115288719541) (lf 918844282260521032) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 1130496976098770982) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326271)) (node (node (lf 2214846491) (lf 8412616116499787612212) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 8412697198885266473044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 134703462809670) (lf 125909316706469) (lf 125909316706469)) (lf 963864884028997643)) (node (node (lf 11879637157) (lf 8412634131997808754742) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 1130484879457419272) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 792710503452557324) (lf 2007251) (lf 2007251)) (lf 102263037575179))) (node (node (node (lf 13490069641) (lf 123154363039840) (lf 13490069641) (lf 13490069641)) (node (lf 1450157) (lf 1116994970223198266) (lf 1450157) (lf 1450157)) (node (lf 5704818709) (lf 16845832214) (lf 5704818709) (lf 5704818709)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283283) (lf 8265096202707324796972) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414162721943142426) (lf 8412697192288196706376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843421) (lf 1103478677137915946) (lf 1843421) (lf 1843421)) (lf 3424597)) (node (node (lf 15101075617) (lf 8043744285419708792884) (lf 15101075617) (lf 15101075617)) (node (lf 55530505183301) (lf 1117009264277127252) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 828743704423596040) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 819754091852234763)) (node (node (lf 32438747504683) (lf 8412697182392592056374) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1130507969201946632) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 8191102043237306908684) (lf 2007221) (lf 2007221)) (lf 954873081225707592)))) (node (node (node (node (lf 548899) (lf 112157300195339) (lf 548899) (lf 548899)) (node (lf 3288703013) (lf 7896071256936496496698) (lf 3288703013) (lf 3288703013)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 8781650055176219508748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 139271) (lf 7379508371979579588652) (lf 139271) (lf 139271)) (node (lf 12282388627) (lf 954868681233039424) (lf 12282388627) (lf 12282388627)) (node (lf 122060220809414) (lf 1130525562596212762) (lf 122060220809414) (lf 122060220809414)) (node (lf 3260711) (lf 122058139566174) (lf 3260711) (lf 3260711))) (node (node (lf 10404224882845061103626) (lf 8486511174787770613804) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 8412670172889455689804) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373646) (lf 134701986414640) (lf 123160269373646) (lf 123160269373646)) (lf 3342703)) (node (node (lf 12148056227) (lf 7527109351664846848054) (lf 12148056227) (lf 12148056227)) (node (lf 7822338331541218279556) (lf 1008926171754922074) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827469) (lf 7453277314084833198088) (lf 827469) (lf 827469)) (lf 954863182198259723))) (node (node (node (lf 2483101701) (lf 1008923973335646294) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 918836585679126586) (lf 7449468971) (lf 7449468971)) (node (lf 15101190349) (lf 137998641578004) (lf 15101190349) (lf 15101190349)) (node (lf 1720444884563640382) (lf 108863999754262) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 113261375783046) (lf 8043618180232095678508) (lf 113261375783046) (lf 113261375783046)) (node (lf 11437512784544503578662) (lf 1008911878103760960) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967253) (lf 1130496975964553252) (lf 8120967253) (lf 8120967253)) (lf 3359031)) (node (node (lf 14832328845) (lf 7084387492795500675124) (lf 14832328845) (lf 14832328845)) (node (lf 175926223028256) (lf 1008918475173527628) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181459523) (lf 138001460822078) (lf 7181459523) (lf 7181459523)) (lf 3408255)) (node (node (lf 1368103) (lf 864791191127326774) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1117015861346893920) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248936113) (lf 6124985642184786214924) (lf 17248936113) (lf 17248936113)) (lf 963872580610506763))) (node (node (node (lf 13221798021) (lf 119853881704459) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 9150566947541339553850) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 134700107366420) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 8781505947684724785178) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 9150485875051465343020) (lf 1319057) (lf 1319057)) (node (lf 136902151184567) (lf 8265096218100487585864) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 138001058676774) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 2080595991) (lf 900818889976905780) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 1130525565817438282) (lf 134155788124324) (lf 134155788124324)) (lf 1008900880973791243)) (node (node (lf 11879637129) (lf 8265096208204882935862) (lf 11879637129) (lf 11879637129)) (node (lf 7047028745) (lf 1103469878763061256) (lf 7047028745) (lf 7047028745)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635)) (lf 963875879145439243))) (node (node (node (lf 352267) (lf 125351439925259) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 7896107289032050409536) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653364932) (lf 138002265882646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 954862087049461892) (lf 9150539918246993887276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150620029082) (lf 8486511190180933402696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1103489672254357546) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 2617548835) (lf 9150548929844295155764) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 9150566962934502342742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 720650709317632008) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918833289090400308)) (node (node (lf 90068884478223274941366282) (lf 8412724203990356328502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 1130512367248523272) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447)) (lf 1026930675263766600)))) (node (node (node (node (lf 1335429) (lf 963886877550231636) (lf 1335429) (lf 1335429)) (node (lf 846773498580123812) (lf 8486367067296275890234) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 2105595) (lf 855765297221779476) (lf 2105595) (lf 2105595))) (node (node (lf 385035) (lf 8412526040109193527340) (lf 385035) (lf 385035)) (node (lf 1482805) (lf 8265105220901695832128) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 1130494776672829472) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195179) (lf 891817186803892286) (lf 3195179) (lf 3195179))) (node (node (lf 12550627475) (lf 8486529189186280128556) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 8043744298613848326220) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338081) (lf 134703329247300) (lf 6510338081) (lf 6510338081)) (lf 3252619)) (node (node (lf 125906229436579) (lf 8412553067204515938358) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 1035947768177016922) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 8191210127429340741640) (lf 69826438324327) (lf 69826438324327)) (lf 1026920777309929483))) (node (node (node (lf 4630618117) (lf 1035945568885194763) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 8265096210403906191418) (lf 11879702699) (lf 11879702699)) (node (lf 15101173961) (lf 1103473178103300116) (lf 15101173961) (lf 15101173961)) (node (lf 17249018081) (lf 891817184522125334) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473613) (lf 837764097147093036) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1026926276613275712) (lf 105015777091751) (lf 105015777091751)) (node (lf 991317) (lf 138001058660388) (lf 991317) (lf 991317)) (lf 3522871)) (node (node (lf 14832377997) (lf 7379562419573154644020) (lf 14832377997) (lf 14832377997)) (node (lf 106115691323553) (lf 9150621000632472748108) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 1130514570298343492) (lf 15504007363) (lf 15504007363)) (lf 126452897726475)) (node (node (lf 10847144912193109417990) (lf 7896107283534492270646) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466157489772093574) (lf 125352782151780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (lf 1026922976333217803))) (node (node (node (lf 319495) (lf 1026943869403299936) (lf 319495) (lf 319495)) (node (lf 11215908654132681342992) (lf 9150593969139103825978) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 137999446966294) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 792721502327144480) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 8043699245025388494892) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 1130512369261789222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195205)) (node (node (lf 6375596055) (lf 8412634130898297126964) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8486529211176512684116) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 1130534363252768862) (lf 57731273252903) (lf 57731273252903)) (lf 1035922479140667403)) (node (node (lf 12416491657) (lf 9150539923744552026166) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 1103473177297993736) (lf 13490495625) (lf 13490495625)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371)) (lf 1026926274868150283))) (node (node (node (lf 9887797105876965343236) (lf 125352782102539) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 900825485704495168) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1130491477735243802) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326231) (lf 8191246172719034187814) (lf 3326231) (lf 3326231))) (node (node (lf 2214780949) (lf 8412679162496524402732) (lf 2214780949) (lf 2214780949)) (node (lf 12685107381) (lf 8486529204579442917448) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701903) (lf 1130514568553513002) (lf 69825498701903) (lf 69825498701903)) (lf 3490145)) (node (node (lf 11476967587) (lf 8412724202890844700724) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1008923971389489238) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 999873890375352328) (lf 66527500755017) (lf 66527500755017)) (lf 1026919680147488820)) (node (node (lf 102815948431523) (lf 1008906380545622070) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860593524939) (lf 1130525561388253192) (lf 119860593524939) (lf 119860593524939)) (node (lf 7986798647) (lf 7453277316283856453644) (lf 7986798647) (lf 7986798647)) (lf 1117002667811340360))))) (node (node (node (node (node (lf 286725) (lf 981896874993221643) (lf 286725) (lf 286725)) (node (lf 102266259726498) (lf 1035927978309894198) (lf 102266259726498) (lf 102266259726498)) (node (lf 13758980237) (lf 1130484879725854732) (lf 13758980237) (lf 13758980237)) (node (lf 16577781975) (lf 8781505939988143390732) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758505101) (lf 126452293746699) (lf 13758505101) (lf 13758505101)) (node (lf 3959840787) (lf 8265060184905422045248) (lf 3959840787) (lf 3959840787)) (node (lf 6376054807) (lf 1130500273828397082) (lf 6376054807) (lf 6376054807)) (node (lf 3178785) (lf 882802290967740464) (lf 3178785) (lf 3178785))) (node (node (lf 188425) (lf 8265123224305089069100) (lf 188425) (lf 188425)) (node (lf 1581245) (lf 9150620998433449492552) (lf 1581245) (lf 1581245)) (node (lf 105784551419033653416149022) (lf 138001058758704) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539303)) (node (node (lf 12013887651) (lf 9150611980239078457396) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 1026938371241181270) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 7010483398720960593928) (lf 7449960491) (lf 7449960491)) (lf 98964502642699))) (node (node (node (lf 1335443) (lf 116557293109332) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7896107285733515526202) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 1103490769752735756) (lf 1958095) (lf 1958095)) (node (lf 2105533) (lf 999887084514967574) (lf 2105533) (lf 2105533))) (node (node (lf 81605370723245044590002182) (lf 8043600165833586163756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9002857885867424759972) (lf 8265123235300205346880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272585) (lf 1103489671583268896) (lf 6510272585) (lf 6510272585)) (node (lf 3244337) (lf 1071964470836527172) (lf 3244337) (lf 3244337))) (node (node (lf 10805797013) (lf 9150620983040286703660) (lf 10805797013) (lf 10805797013)) (node (lf 105565935583414) (lf 981896876067078220) (lf 105565935583414) (lf 105565935583414)) (node (lf 141302345490593) (lf 16845832296) (lf 141302345490593) (lf 141302345490593)) (lf 3473785)) (node (node (lf 15369412773) (lf 7379562420672666271798) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 8486529217773582450784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503516619794991923246) (lf 8191246156226359771144) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064014286859))) (node (node (node (lf 11074084997) (lf 117656200593419) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 8265105217603160948794) (lf 12819226795) (lf 12819226795)) (node (lf 1843401) (lf 138001058529300) (lf 1843401) (lf 1843401)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 8412580083304722071596) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277862) (lf 7896125307828606435400) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 990895282853200012) (lf 7822320306140008218676) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9445602264933595545760) (lf 963886875604074580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258149) (lf 1130514570432561222) (lf 7047258149) (lf 7047258149)) (lf 900814492534374444)) (node (node (lf 15503646887) (lf 900819989488533558) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1103458883646619656) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669)) (lf 1116994971229945914))) (node (node (node (lf 1122313) (lf 123152416636939) (lf 1122313) (lf 1122313)) (node (lf 1450159) (lf 1035930175990972474) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 134701985955862) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 5704687637) (lf 9150503889449974857772) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629418) (lf 963880278534307912) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810651) (lf 137999850209318) (lf 1810651) (lf 1810651)) (lf 3342663)) (node (node (lf 10625756967207516225552) (lf 8412670159695316156468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1035944470984310868) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 6493884492663606050824) (lf 135805726941383) (lf 135805726941383)) (lf 94567060717612)) (node (node (lf 101166882275464) (lf 963870382929657910) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 134702523547656) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 8191075021639542636556) (lf 2040053) (lf 2040053)) (lf 105562176995392)))) (node (node (node (node (lf 286731) (lf 1035940073541779532) (lf 286731) (lf 286731)) (node (lf 3288703019) (lf 7379562422871689527354) (lf 3288703019) (lf 3288703019)) (node (lf 14832738445) (lf 1130491476795719692) (lf 14832738445) (lf 14832738445)) (node (lf 206716307161192) (lf 8191264172823892541452) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552835717) (lf 8456585227) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 7896161332227578953792) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1130512368456482842) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162407) (lf 1071961177267748926) (lf 3162407) (lf 3162407))) (node (node (lf 270345) (lf 9150566939844758159404) (lf 270345) (lf 270345)) (node (lf 1564735) (lf 1117002667207360584) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1130512369932877872) (lf 123710025195727) (lf 123710025195727)) (lf 3441003)) (node (node (lf 55528894341157) (lf 1116991672091082804) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 1117010363788755030) (lf 125907840311429) (lf 125907840311429)) (node (lf 876645) (lf 828753600028393480) (lf 876645) (lf 876645)) (lf 864791188308672523))) (node (node (node (lf 1089541) (lf 116557293273172) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 900822188511789114) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 134699570495500) (lf 14966972615) (lf 14966972615)) (node (lf 1153058959936684220) (lf 891803990382395414) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1433735) (lf 7084387488397454164012) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 8412724209487914467392) (lf 1499191) (lf 1499191)) (node (lf 712777) (lf 134700912672800) (lf 712777) (lf 712777)) (node (lf 3391797) (lf 1071978764487688286) (lf 3391797) (lf 3391797))) (node (node (lf 12684845205) (lf 8043600170231632674868) (lf 12684845205) (lf 12684845205)) (node (lf 1581121) (lf 8486511192379956658252) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (lf 3416479)) (node (node (lf 125905692565637) (lf 8265006136212335362102) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 1035951068054077536) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 666609712141336588) (lf 16040911023) (lf 16040911023)) (lf 954865384644313146))) (node (node (node (lf 13221601413) (lf 1035947770123173978) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 8412697184591615311930) (lf 16040583343) (lf 16040583343)) (node (lf 1008919579920498832) (lf 1130512368053829652) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3285391) (lf 101165405372442) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 7896107278036934131756) (lf 11879456905) (lf 11879456905)) (node (lf 12416639157) (lf 9150503904843137646664) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 1103478676869480486) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935)) (node (node (lf 2214846487) (lf 8486403092794760036404) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 981901274113589332) (lf 1597507) (lf 1597507)) (node (lf 134155788370116) (lf 138001997692998) (lf 134155788370116) (lf 134155788370116)) (lf 981879282806915079)) (node (node (lf 12416508069) (lf 918834386655871030) (lf 12416508069) (lf 12416508069)) (node (lf 7047028805) (lf 134699301388296) (lf 7047028805) (lf 7047028805)) (node (lf 2007219) (lf 909804095509020684) (lf 2007219) (lf 2007219)) (lf 900825487650652224))) (node (node (node (lf 900799099506311300) (lf 123153758814219) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 102263037968442) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 138001460477974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 12147925125) (lf 8412670155297269645356) (lf 12147925125) (lf 12147925125)) (node (lf 105015911211163) (lf 8486484168583169130568) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1130500274902138922) (lf 14832804045) (lf 14832804045)) (lf 3408215)) (node (node (lf 123708011454609) (lf 8265105214304626065460) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 8265123247394833252438) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 7010429355525432049672) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 837768490630152203)) (node (node (lf 58827831877675) (lf 8486484158687564480566) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1103489669972656136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 747674510937079820) (lf 2023543) (lf 2023543)) (lf 963880280480464968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004866834595916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 8043645209526441345082) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1103475376589717516) (lf 6375989323) (lf 6375989323)) (node (lf 140754200461496) (lf 1071933684510949388) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 253969) (lf 7527082324569524437036) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 9150539929242110165056) (lf 12550824099) (lf 12550824099)) (node (lf 135254830145746) (lf 137999044902938) (lf 135254830145746) (lf 135254830145746)) (node (lf 3309863) (lf 7305793463174249873470) (lf 3309863) (lf 3309863))) (node (node (lf 10404368998033136959498) (lf 1008900881645305900) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705591) (lf 954875278302806092) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269340878) (lf 138000521297968) (lf 123160269340878) (lf 123160269340878)) (lf 3482023)) (node (node (lf 15369281699) (lf 7896044233139708969014) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 1026940568922259546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827437) (lf 855785093397463048) (lf 827437) (lf 827437)) (lf 963870384875814966))) (node (node (node (lf 4630585349) (lf 1026938371845161046) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 918836587021303866) (lf 4228243495) (lf 4228243495)) (node (lf 1695949) (lf 1130491477332590612) (lf 1695949) (lf 1695949)) (node (lf 1720444884563509310) (lf 122058139484182) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187857) (lf 8264979109117012951084) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8486529200181396406336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794709) (lf 1103478676735262756) (lf 794709) (lf 794709)) (lf 3408183)) (node (node (lf 10805747853) (lf 7379535397975390371892) (lf 10805747853) (lf 10805747853)) (node (lf 175926222913568) (lf 1026932872340865100) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (lf 3441023)) (node (node (lf 56628540203047) (lf 9150449851752004452406) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 9150621013826612281444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958065) (lf 6272559594774731063308) (lf 1958065) (lf 1958065)) (lf 981886982408585274))) (node (node (node (lf 7231862348606289805445) (lf 1117012562409111563) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416605713) (lf 981886981804605498) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 137998642249748) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 8191246166121964421146) (lf 3449251) (lf 3449251))) (node (node (lf 1450129) (lf 900814491930394668) (lf 1450129) (lf 1450129)) (node (lf 16711622839) (lf 8412670170690432434248) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1130507971215212582) (lf 120410684874907) (lf 120410684874907)) (lf 3522881)) (node (node (lf 4228112411) (lf 7822338320538517733428) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1008922871877861460) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 138002266128458) (lf 1892455) (lf 1892455)) (lf 1026915279751708679)) (node (node (lf 12416508041) (lf 8412670160794827784246) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 1130491476527284232) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 828747003226963980) (lf 2023603) (lf 2023603)) (lf 981890277923356683))) (node (node (node (lf 614411) (lf 1117018059967332359) (lf 614411) (lf 614411)) (node (lf 1581233) (lf 8265042170506912530496) (lf 1581233) (lf 1581233)) (node (lf 1098999269653364884) (lf 138003608223766) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 3691175955) (lf 954857687458938924) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 1008916274808094792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1130511270018580522) (lf 53332690034775) (lf 53332690034775)) (lf 3539291)) (node (node (lf 2885984291) (lf 963869284760207412) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 981902374967394390) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 101164196741128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918833285130780683)) (node (node (lf 90068884532267570048622602) (lf 8486511180285328752694) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 1103492968507588616) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 8191120057635816423436) (lf 8523800679) (lf 8523800679)) (lf 1035937874518523976)))) (node (node (node (node (lf 1597573) (lf 963886874261880843) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 864793390150582330) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 138001058463756) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 828753600833699860) (lf 2056413) (lf 2056413))) (node (node (lf 647179) (lf 810742498040643628) (lf 647179) (lf 647179)) (node (lf 169328347856932) (lf 8412679173491640680512) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510272597) (lf 1130496975696117792) (lf 6510272597) (lf 6510272597)) (node (lf 3244331) (lf 999903577860980798) (lf 3244331) (lf 3244331))) (node (node (lf 14698111123) (lf 1026915280154820652) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405487) (lf 8412679180088710447180) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818464) (lf 134703463465030) (lf 193520556818464) (lf 193520556818464)) (lf 3375481)) (node (node (lf 12148121765) (lf 8486340043499488362550) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1035947769519194202) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 855758702970912776) (lf 69826438324303) (lf 69826438324303)) (lf 1035927976698888203))) (node (node (node (lf 2483200005) (lf 117656804737110) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 8412670162993851039802) (lf 11879702695) (lf 11879702695)) (node (lf 1679561) (lf 1130494775867523092) (lf 1679561) (lf 1679561)) (node (lf 17249018049) (lf 999903577189629974) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 7527136367765052981292) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 1035933475868033088) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967241) (lf 1130507971080994852) (lf 8120967241) (lf 8120967241)) (lf 3359035)) (node (node (lf 14832279693) (lf 7822284277342989189172) (lf 14832279693) (lf 14832279693)) (node (lf 106115557171361) (lf 1117004865827848268) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (lf 810742494416699403)) (node (node (lf 88859811120685952352403462) (lf 8265042165009354391606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1117018060370149476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899)) (lf 1035930175722176523))) (node (node (node (lf 581639) (lf 1026943867054456843) (lf 581639) (lf 581639)) (node (lf 1369129474381430800) (lf 1008908579568877626) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916691) (lf 137999715434518) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 855785095008075808) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 8265060173910305767468) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 954873080621727816) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 1103492970520854566) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439)) (node (node (lf 6375858207) (lf 918833287144243252) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1026937270387376212) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 134706147213416) (lf 61029808365607) (lf 61029808365607)) (lf 94565113888779)) (node (node (lf 12416589961) (lf 8043744286519220420662) (lf 12416589961) (lf 12416589961)) (node (lf 110514207752328) (lf 1130494775062216712) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 8191048000041778364428) (lf 1859795) (lf 1859795)) (lf 1035933474257109003))) (node (node (node (lf 81000834017446539126980612) (lf 126450951569419) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9150485886046581620800) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 999890383721447462) (lf 3195163) (lf 3195163))) (node (node (lf 1543675913) (lf 8486466138791496826924) (lf 1543675913) (lf 1543675913)) (node (lf 12685107373) (lf 1026930673317609544) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 1130525563669954602) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 12013838499) (lf 1008905279691817012) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 9150593984532266614870) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 74773770190856) (lf 66527500738633) (lf 66527500738633)) (lf 1026919677798285323)) (node (node (lf 837765199746654370) (lf 1026920777712959542) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119860459299010) (lf 134699302060040) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986667575) (lf 855785093665898508) (lf 7986667575) (lf 7986667575)) (lf 109960223506504))))) (node (node (node (node (node (lf 548869) (lf 1008918475777507404) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1116992771199942710) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 137998104707084) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 8191246158425383026700) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552868493) (lf 136348502524010) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 8486421113790339317824) (lf 12282405043) (lf 12282405043)) (node (lf 5839052823) (lf 138001058578458) (lf 5839052823) (lf 5839052823)) (node (lf 3277089) (lf 891817192172601406) (lf 3277089) (lf 3277089))) (node (node (lf 2214764553) (lf 8412697176895033917484) (lf 2214764553) (lf 2214764553)) (node (lf 12685058221) (lf 1035937873914544200) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178857)) (node (node (lf 15235113123) (lf 1026919679543509044) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 1035945569153761366) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181262891) (lf 7305631303900850290696) (lf 7181262891) (lf 7181262891)) (lf 837769590141796359))) (node (node (node (lf 1597587) (lf 116555346771979) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 8265042167208377647162) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1130512367516958732) (lf 13893198023) (lf 13893198023)) (node (lf 2007261) (lf 87967909806102) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 8412535047308448284716) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 8412697187890150195264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967255) (lf 1130512368859136032) (lf 8120967255) (lf 8120967255)) (node (lf 3260721) (lf 999907975907491910) (lf 3260721) (lf 3260721))) (node (node (lf 10805797005) (lf 1116987273641803820) (lf 10805797005) (lf 10805797005)) (node (lf 105565935583406) (lf 9150566957436944203852) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101304993) (lf 138004682702958) (lf 15101304993) (lf 15101304993)) (lf 3539321)) (node (node (lf 15369281669) (lf 7527136373262611120182) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 1026943867457142880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538449985582) (lf 891787499989942280) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 864793387331960839))) (node (node (node (lf 13221568645) (lf 1008926169741606919) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 8412679170193105797178) (lf 16040452267) (lf 16040452267)) (node (lf 15101141137) (lf 1130507970007253012) (lf 15101141137) (lf 15101141137)) (node (lf 3195139) (lf 8191102050933888303130) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 864785693569187884) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311014) (lf 8412634141893413404744) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909840411) (lf 134701181108260) (lf 52232909840411) (lf 52232909840411)) (lf 3211583)) (node (node (lf 990895282450497676) (lf 7896107282434980642868) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9445602264933595480224) (lf 9150548947436481200212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 1103503967784779846) (lf 57731139018789) (lf 57731139018789)) (lf 918828891043889196)) (node (node (lf 127005875364007) (lf 7822338321638029361206) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 1130480481410842632) (lf 7047028807) (lf 7047028807)) (node (lf 2056437) (lf 720652908340887564) (lf 2056437) (lf 2056437)) (lf 1116994970222805003))) (node (node (node (lf 9740205138888510980100) (lf 1117015861950873696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 9150620990736868098106) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 138000520839190) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 891800694129475616) (lf 3293453) (lf 3293453))) (node (node (lf 12147925139) (lf 918828890439909420) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371814629402) (lf 9150548940839411433544) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 1103512761730449446) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 12953329809) (lf 954862084163272756) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 1117009263874359380) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 666607513118081032) (lf 135805726941351) (lf 135805726941351)) (lf 94566456066059)) (node (node (lf 101166882259080) (lf 963870384271835190) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829174300739) (lf 138001058430984) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007269) (lf 828753600296828940) (lf 2007269) (lf 2007269)) (lf 105561572507659)))) (node (node (node (node (lf 286739) (lf 1035940071326973963) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 7527136375461634375738) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 1103472078054785036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140754200477940) (lf 909804097522712588) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13758734477) (lf 136348502573176) (lf 13758734477) (lf 13758734477)) (node (lf 12550856883) (lf 8265096213702441074752) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 1103492969715548186) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211559) (lf 999907981276201030) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 981879285223211052) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 7896161338824648720460) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973774) (lf 1130514568956166192) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 7084387493895012302902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 8412724223781565628506) (lf 125908377182341) (lf 125908377182341)) (node (lf 876621) (lf 8191102041038283653128) (lf 876621) (lf 876621)) (lf 900819990092513334))) (node (node (node (lf 872488965) (lf 116556688949259) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 7822338323837052616762) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 137998105378828) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 999890383049900054) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 7527109346167288709164) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 8486511185782886891584) (lf 34638307581975) (lf 34638307581975)) (node (lf 991319) (lf 1130534359092019232) (lf 991319) (lf 991319)) (lf 3424565)) (node (node (lf 14832328853) (lf 8264961099116549947444) (lf 14832328853) (lf 14832328853)) (node (lf 35738356162593) (lf 1008918473831350348) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (lf 3359103)) (node (node (lf 125906229436549) (lf 8412580088802280210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1117015860944126048) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407076245678) (lf 5903624713299868942348) (lf 131407076245678) (lf 131407076245678)) (lf 954865381221548043))) (node (node (node (lf 11074183301) (lf 1035947767908483083) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 8486484160886587736122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1130514567077117972) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7305766421785276301338) (lf 3293443) (lf 3293443))) (node (node (lf 1187977) (lf 8412616112101741101100) (lf 1187977) (lf 1187977)) (node (lf 136901614297269) (lf 918844283602698312) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558295504352788506) (lf 1130500274633703462) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375425)) (node (node (lf 4228128799) (lf 900818888634728500) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 981901275455766612) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 1103512763877933126) (lf 134155788370084) (lf 134155788370084)) (lf 981879285827190828)) (node (node (lf 11208532105) (lf 918834387998048310) (lf 11208532105) (lf 11208532105)) (node (lf 4899512329) (lf 137997836271624) (lf 4899512329) (lf 4899512329)) (node (lf 2056439) (lf 1071933684510277644) (lf 2056439) (lf 2056439)) (lf 954868679756480523))) (node (node (node (lf 106507) (lf 1035953267681312868) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1116994970625966138) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 134703328296982) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 882806693175001126) (lf 3260687) (lf 3260687))) (node (node (lf 14295408773) (lf 8486457131592242069548) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 981894678385999944) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 138001058709546) (lf 1810645) (lf 1810645)) (lf 3391835)) (node (node (lf 123158188531856) (lf 8412679166894570913844) (lf 123158188531856) (lf 123158188531856)) (node (lf 55531042086981) (lf 8412697199984778100822) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7305577260705321746440) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864790088797028363)) (node (node (lf 58827831894059) (lf 981884781439172662) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 1130511267736879112) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 7010528436916257636364) (lf 8523817079) (lf 8523817079)) (lf 1008916276754251848)))) (node (node (node (node (lf 1106053) (lf 1117004865827602443) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 8265006138411358617658) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 720657306387398676) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 8043591158634331406380) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 954868682575216704) (lf 12550824083) (lf 12550824083)) (node (lf 135254360342726) (lf 1130534358689366042) (lf 135254360342726) (lf 135254360342726)) (node (lf 3326247) (lf 882809987549134910) (lf 3326247) (lf 3326247))) (node (node (lf 10404369013426501148682) (lf 9150593961442522431532) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 96111964126363120197550110) (lf 9150539935839179931724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177982670) (lf 1130534360165761072) (lf 122610177982670) (lf 122610177982670)) (lf 3391859)) (node (node (lf 99517413499043) (lf 8043618185729653817398) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 9150612001129799385178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 630829) (lf 7231979435594699227144) (lf 630829) (lf 630829)) (lf 1008906381149601846))) (node (node (node (lf 1409392645) (lf 1026938369496236043) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 7896161328929044070458) (lf 7449468967) (lf 7449468967)) (node (lf 1695945) (lf 1103472078591655956) (lf 1695945) (lf 1695945)) (node (lf 1720444884026638398) (lf 12348882966) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1140957193) (lf 8412553061706957799468) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1026926275271098432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120868937) (lf 1130500274499485732) (lf 8120868937) (lf 8120868937)) (lf 3424567)) (node (node (lf 12684894357) (lf 7822257255745224917044) (lf 12684894357) (lf 12684894357)) (node (lf 106115691389105) (lf 9150611993433217990732) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1103490773510832196) (lf 15369789635) (lf 15369789635)) (lf 3506559)) (node (node (lf 10846928735012479320070) (lf 7527172402059630149686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 1035953267077333092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105521) (lf 6493920523659648335884) (lf 2105521) (lf 2105521)) (lf 981886979388424203))) (node (node (node (lf 73735) (lf 119855828156506) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 8412724206189379584058) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 1130534358286712852) (lf 14430150867) (lf 14430150867)) (node (lf 3547567) (lf 8781650062872800903194) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 7822338316140471222316) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 8486457146985404858440) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675210) (lf 1103489671985922086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 6375596059) (lf 8043699249423435006004) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1130534361910591562) (lf 61029942616135) (lf 61029942616135)) (lf 1026915282100977708)) (node (node (lf 12416589989) (lf 8486457137089800208438) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 1103472077786349576) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056419) (lf 7010456379322219577356) (lf 2056419) (lf 2056419)) (lf 1008911878707740736))) (node (node (node (lf 1155085) (lf 1117018060974129252) (lf 1155085) (lf 1155085)) (node (lf 1450129) (lf 8412616123096857378880) (lf 1450129) (lf 1450129)) (node (lf 1098995421161226388) (lf 16442523670) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 101166210678822) (lf 3277079) (lf 3277079))) (node (node (lf 5838921751) (lf 8043744281021662281772) (lf 5838921751) (lf 5838921751)) (node (lf 9224218816401005428890) (lf 9150593976835685220424) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 1103490771766001706) (lf 69825498701915) (lf 69825498701915)) (lf 3277151)) (node (node (lf 2886000675) (lf 8412697181293080428596) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8412724221582542372950) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 855758700152012808) (lf 66527500755045) (lf 66527500755045)) (lf 963869285364187188)) (node (node (lf 90068884532267569981440010) (lf 1008906379203444790) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300482) (lf 1130514566271811592) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523800663) (lf 765688909446594572) (lf 8523800663) (lf 8523800663)) (lf 1035937872303685643)))) (node (node (node (node (lf 1204359) (lf 1008922873824018516) (lf 1204359) (lf 1204359)) (node (lf 846773498580123788) (lf 9150449853951027707962) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695947) (lf 1130507969470382092) (lf 1695947) (lf 1695947)) (node (lf 2056381) (lf 891794097059708948) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 9150395803058917769260) (lf 385055) (lf 385055)) (node (lf 169328347856916) (lf 963875880487796800) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839167561) (lf 1130500274231050272) (lf 5839167561) (lf 5839167561)) (node (lf 3309867) (lf 8191246189211708604484) (lf 3309867) (lf 3309867))) (node (node (lf 14698373275) (lf 9150611975841031946284) (lf 14698373275) (lf 14698373275)) (node (lf 106115691372719) (lf 8486466156383682871372) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321437) (lf 138002266783818) (lf 15101321437) (lf 15101321437)) (lf 3408249)) (node (node (lf 11611185285) (lf 837769593363054646) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 1117012562409242714) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271)) (lf 100064618692662))) (node (node (node (lf 4630683653) (lf 117654858416139) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 954865382698156090) (lf 12819243183) (lf 12819243183)) (node (lf 1843405) (lf 1130496974890811412) (lf 1843405) (lf 1843405)) (node (lf 2105569) (lf 104460584468502) (lf 2105569) (lf 2105569))) (node (node (lf 3288473609) (lf 7822284272944942678060) (lf 3288473609) (lf 3288473609)) (node (lf 855785096552530086) (lf 1116998268758081600) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 794697) (lf 1103489671851704356) (lf 794697) (lf 794697)) (lf 3391803)) (node (node (lf 846764701211852940) (lf 8043645206227906461748) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115288670369) (lf 112158642618444) (lf 106115288670369) (lf 106115288670369)) (node (lf 1035953273856082082) (lf 134703328591940) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 819749693805658123)) (node (node (lf 12282290339) (lf 8412616117599299239990) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 1117019159479009382) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059)) (lf 102261695397895))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 11879702701) (lf 1026922976736215098) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 134701314785302) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 101165808025632) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 8412634126500250615852) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780468) (lf 8265105225299742343240) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305051) (lf 1130514568285077542) (lf 15101305051) (lf 15101305051)) (lf 3211591)) (node (node (lf 1318945) (lf 9150503893848021368884) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 9150611997831264501844) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 138004682096744) (lf 61029808136231) (lf 61029808136231)) (lf 1116987274648551468)) (node (node (lf 101166882275492) (lf 8265105215404137693238) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 1103475376321282056) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763)) (lf 105560230330375))) (node (node (node (lf 9887797121270329483274) (lf 1117019160485757030) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3959857203) (lf 900825487046672448) (lf 3959857203) (lf 3959857203)) (node (lf 5839151175) (lf 1130494776270176282) (lf 5839151175) (lf 5839151175)) (node (lf 3244315) (lf 8781650069469870669862) (lf 3244315) (lf 3244315))) (node (node (lf 188437) (lf 963864885371519020) (lf 188437) (lf 188437)) (node (lf 1548475) (lf 9150611991234194735176) (lf 1548475) (lf 1548475)) (node (lf 69825364451407) (lf 134701583761450) (lf 69825364451407) (lf 69825364451407)) (lf 3391845)) (node (node (lf 15235063971) (lf 9150593965840568942644) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 1008923972731666518) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059760200) (lf 6272613635771236352008) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1035926877187244043)) (node (node (lf 95669055742114) (lf 9150611981338590085174) (lf 95669055742114) (lf 95669055742114)) (node (lf 119860593516738) (lf 137997836943368) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791)) (lf 109959619084299))))))
set_option maxRecDepth 524288 in
private def p27955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31e231bcf651a0607bc11f8d17041233241058c3118f2076c6018101195e04d462b81db01fa300a0f7c6170c6e07bc30c832704920c9445b8f651a06176c2e78c79058a1aec16a84af121919361ec849083df187c30d861903de0cac168864d0e9f09d41a5464d98f207bc30b86370e9e17642e78ed101a6356c05984211aa2126c24588f683df0cb47b28d030c2e186431b88b3121607bc3a688b700e6193231bc8b71eca340c03986190c6e1d8c45d892903de3dbc19687650c9b02c411f8d170c9a32bc19c8d269edf18647b28d030c6e0c9c1248325116e176c2e78c79058a1aec16a84af12551d9631b87651edb0cdc69347658c321d9430f861b0c2e17642e7832b05a20d2c76880d31ab602cc2108d5118f2126c24589029ed7108c0594f57880a0fea31bc8b70c32185c63c86371ab63dac19380b1048a145c681847d0d771aec06b80db1ead3dae31b8d5b18f2016445b8617065a3dac0588225047e091468b8d0300e619347688cae9ed718647b6463798f2016445b86190c2e3d7427e863700ea131c64b81231eca035c68186bb065a3dac7b6c32b05a2349a7b5c8b70162089411f8d170c9a3d7c65780bb1ed3049c61846bb80b218641928327055a089412480f919d219e40bb81b70ca21a5231bc4fd09e61aec31b86170bb2173c6ab8efd0936163447f4f678d2a029432886709ecb18647b0c24504013ade0bb81b6916f186430b88b7192e048c06e8c7901fe315a45bc15318f11aee30c86170d760c947ac88b701620894124823f048a33a468b8d0300b601cc75b8f611ab6144c0b58caf1ec7053463c4f6182b631e275bc32d0c2e175c2e3864d195e3b446ad8f5d1ebe02ec05f8c3118063adc048854d881615327afc257014a1a8439486688c9b185c06082570d421a9c322864d0cd21a1c0528f5d1ab6144c28c8164916f1aec45b4f5d8c2e106420a8d511dfa355a7adc619015a0caa7acc61901520caa75bc5d70b8e011402385508d77186c2eb85cf0b8e1aec75b854d0c1e357c46983c71aa23b4c0e2856c9eaf248464b4eb78c36185c2eb85cf0b8e1534307838106ee249c48688e507fa0f946ab49218c32185c09146bb9eb233a42ec85d70b9e171c63c854d1abe15b435d8ed3092d1aee30b86bb090a121c6ad8d51085a145a35dc8fd0af6156c46683d51aa119562f78eb68c6f0c3449086bb0caa18dc48f85ef0c661cbc32c871d1eae3d6615d8d269eaf24842f78617120e24742eb85cf1eae3bf46ab860d07ca237c2b6891b0af610ec4674f5798f217642e784971aa2121c47d463792420c3432a8f570c6e1cbc32c86cf1e7a2314199810318f13d5e30b8907124217642e784f309fa125447d46bb8c2e241c490891109ee356c35d80b10a25195630c8655064922de30c832a8cab229c490830d0bf218cc30c88b705021cd432a86b71a4e0ce415a8103195d3d5630c8f53849a0c9a7a8c61b063e09d4794c5b9084a16ba78fc5e906fe13b423946bb9e3e3ca419546578cae1aea7a7c5e901c613bc23a4f259e4a1af2794cf451e52247a7a6c5ef0c693c5678a86bc9e970a7c7a4c71f0d5b1cb43564f478e42195436983309e8b18e47a1c6031e253cf630185e50c7a0b4c3094f378bca18e43084f1f9e6e229c490830d09e63c7c32c872f0c6a17bc48f8f3d0c123d062f286390c1d3c7e3678f1f118a0c3479a89109e7f05f40154f3d8c32244447d85150a2210a424e88ed08b2138408f84dc9e7719643674f379e3e2314488830d09e63cda799c5e508ae3cca79bcf370cb21cbc4908f398bf218d279bc6cf1e6b058c1994f3381e211d2798c6590d9e0cca797c333056a3cb636786b38e621aca795c0b106513ca626089108d5f1abc19986550da53c9e3978f258e621aaa791c4ef0c593c7e4888f1f0982247a790c27d053d3c7e186892109e60c6c45385f90c6a1cd432a86b70c7a3c6c47d8edb05b2226c13e8f1d81ee0ad278dc6011e3318f42f282dd0c251c6638c85c28dd71c8c3754f178de61bf43614f158e621c72789c5e50c1d3c4632a86b705693c3e2e186f10e461c6213cc7230d5d099e13c826701653c36278808502d2051275fc5d70b923afa785c3050c593c262e885c90c76183a783c5e70a993c162fc831305653c0e00c802707253c061798ef302f63bfe12281fe87ef0d741fb4efd884e0d741ff4efb8bd60b5c18082a48c2b18ec30a4ef9800a000411481b904b23bde3468ef58e521a8217bc61905fa0bda779c61905ed3bc6181862c9ddf017c065806c9ddb0bec14482a49dd702bc015417d82fa05fc2f14ee980c6109c1da4ee780c6183c2ff860107793b9621880b29dc717442ee84949dc3108c2874edf8c7a185228ec4f70a393b762628ed11db13b6e2f286148933186453643f7884e0fda249c4990ba6124a290c5290a4e18b228fc5210a3e18b276ccbf7098e2fea76bc5eb034a154a76ac495092618147694ec986ae3b22769c42100c60f541aa83b69da3148c767c4230a253b3602f842107b20eda765c05f019e0f6c0364ec98806107c1fb4ec7835e066c0154ec58bb2172c761c4f1061618b2760c5d90b963afe1828ebd89e218b275dc247040107f60c081fc8dff1cb437f4eb989d218b275bc60d0c661c7475ac7310e5d3ace22d845d00553ac6140830f05c93abe0c082430391) (q (ReplayFast.packedGroup 6 0x40562ed85cf202a401c77d82c31261405630f85c70bb6250c4d982cd05491ba610386170c32320c1018201003600a40bd8181015202c4112823b048e0ffc63e8c7f190a325c648821100b606dc03a841718161a5404886f908021ba41f683510816322a0f5c1eb202a407c80d83112052321c80981cd03ae2f4463f8c8500ae02fc322ceb70c8a1a32815c3d1006a019a814cc7d190e409e2e385d70a9e40944d989fd031a401a812c2d1059a250c0c68ab6a037171c2eb8a09204a31f481382cd2035409e30f85c70bb6175c152901aa04b321c10381d705a23214560820b065e302c63d80c50096024421f816ea03f405418a830f1582407c64381cd204731fc810c2af18b1407e2e385db0bae31f477d901b93162eee0c6854f177540561869015062a0c3c5608bb12036176c77d898b0b8e185c2eb86190246037480e854f1776063461c8c98a03b07a419f81271f76306c1078cb6a037187c30d8345024e30741078cba9763187c30d90170c3e186c0eb82dd068e2f0c0b584c117614056186861f0bb6173c30d90110622405480d81cd03ae0b244d982dd068e281c0b584c113ed406e30f85db0b9e186c80d50158c3e176c2e7861b202a406e16189b3202f09d41a150158bb640541668efb136540562e385d7202a24c44d982dd140e405c80cc18d0a9e27f280bc61d0b8e173c2ec8c5d095e279425d81050986125c4ec8bd913820f5c23950158b8e175c168854f0b2a2ada808c5c70bb6175c2e78a0905860b240e6854f0b2a2eea804c2e705d20a0413f9001a01240448008bd1190e404e0ee81db190a082463e501199122fac6369011183e04ac0938c4701f6328a808c20f041632f40ec8d06a013185c30c9009191231b4807c12301ba403607e8c46a017040463650098c3240148008327190e401e16882d712614006802861f0c3a18647f78f871f960c9c800807702920cec6825005849a400e11f86baa00309d430f861b0d76306c12681271fff3f2c1a54f5186560c9c7a882c49ffb0a0418a82e6980b040407e8c35024e3012397c7310e5e3d327fdcc830b12324276cced917a1240e30b8929121e240c473848b07ca35127f6c6171da13e1e12886190d7609341958fed1f0e176c2e782c49ff3175c2e78ff78ae216ba7fac42501653fce113822919953fc621885129f0f094435d824d0c323d541958f51838a3d427b1c05919fa33e47c3815b1ec53f5e20c84151fad3fbe06e8920987330e407d8c5c9fdb3fac1268fcb8c323f2a7f5c2510d753fa6654814d18e53f4613f8fd09f833f0462c814b18b53f9e64e814d18c53f7602d866f0d2602942d081bc8ecb07cc05287650d353eee7ee8fbb182d3f9630b8cfb1dfa33e27b8c2450c320804102820702e23dc2613c61707f6309c200802f00f53f8e38d86909fc3318c61f80fd17c13f7e05f80bb178d3f76108820b1965197638d865c9fb7185c5fb8efd17e53f6630b841708363f5e66f8efd19b53dfe02c80a51efe03e27eac0a51fa719a4322c6450d4209727e8c29d1e4a0b9a7e7c7310d793f362ac855f1a993f2e1938fc985a20caa613c6171dfa0fec2028c269f8f030405f8bd49f8b0a747e1cf490c193e0e01b80791f0619927e0c14d02a631ea7dfc1f31f7b1a6c7c1cf8304b13eee1048c109ddf010c7774fb99e9618327dbc0c11f153ed630c85db0b9e1d8c162832a9f67337c2af8d449f631cac3324faf855a3ada7d6c61718fe32442af8efd1919196632c872f0c693df67be86909f5705ac1a54fa980b63e627d3c14b014a01ec7cbc6690e52198a371c41f1f2d194620b841b1a89001e34686950c8a194432d86e3000d192e3258fa58cda02927d1c0a50cd219b4322864b0cb61b84003c00700cd3e8638d86e09f3f1a5437c86e29f3b3dec12c4f9b82e208127ccc17703713e5e30b8f56874f0d4c24583a69f2b0b440ef4f93804a08127c8c127193d34562ac8d149f1f185c20b841b1f1b343c77e8d0c9f17029433486450d4209627c4cefd1a913e1e06b80db1242320a7c2cc8d1dfa32427c1c72b0d453e0620f80b29eff19d47bec71b0cd93dee32886a89ef33dd4649815b18b13dd60a9815718e9001e00383a29edf01c40398c829edb32ec1048cee9ec7122c07c46818e1e1a0235dc61b0b7107be30c8f62813f187c30c81ef0d76027c1248f6d04363d8e0c082049def186419b82bb0649027e35d8cc919d205cc02d81ef040e187c30c8f6f012a027c7b18caf0676345c10d824506560c9c156832d1ded3dbe0f78f6f1a2e08fc30c8269064d3dbe35d8cc919d205cc0f782070c3e1864128821b048a08140128921192e01c47b78f71018232bc3b18d269edf1864122820500423dbc20880b29ee308a402d8619014a3d7c336832d0c960c9434882ad036d1aee7b88f7518061aec65781351eef315c07e8c788d771aec6018f7583b6349a77bc2571dee06da7b6c23f0c323db41934f738e5619f27b8c1ef1ee208fc30c832703de3db47b8c61f0c32087c1118245116d3dbe0f7861f0c3202a4193826d0192087c7adc223116f05ec10246dd8e521b723b2c72b0cd50cee30c823f06760c9a0f7c1ef1a4d18de2ed85cf00c20b147ad41ef8c6e1d8c65781ef1a2e31e40ee810118051d8e30c8339064d07be7b28d0303de08246648caf0d76076c60146bb8202) (ReplayFast.packedGroup 6 0xc9a811c5ab0bae173c8115025924203740a45023884215aa810c3110661407e30f8619203b088c110901984760812809c6191f6d403639986bf8e5a1afa602c61f0c3a248406e814900ee3014619810718b53f2e19d8c849f7f1c843694fb78302090c102464f8df2193a798c04102913bee77d8c5b021a2f3a77dc10502062f52498c3af09351efe2f7860c8ddf1cb437746bd9e621af2390c7230e411e7e33880a48d4703ec14f41ef84fe0a7a0f5c1eb0f7e24c43cf81ef18da1a8c651814d00b2341c30f861d0c2e18640918025003e009c06e81491df633c47df8fcb1a6a3edc208841707fe34ba7dbc22700e63eda7e5c425019202ca7dfcd0719e2089c03980c10c2e02c41ff8d2f1f96092c66a81771f7d3f2e6838cf1044e01cc0608ac11a693bee636814d0182016430b8619200e081404780b1044a091c1fd8d351a5e01d4560c4171f151a8e0f78d070c2e18640918127004a037460f8c4700de02ec01b80790cca198c39587290d461a645608205044a0962560cc1f00de341c678822703e605dc0ba8cd5197a073468c4a5f9a0e187c30b861b0c320cb41a38123024e009406e8c1f188e01bc05d803700f2199439586a304ae0894113820519e107be30f86170c36186456081ef14be3bec1a38123024e009410f82051e53091c2dc41ef8c3e176c2e782c9058607040f781cd05a2086c79d4ac18c3e176c2e7832d1e763bd416482c3038207bc5604ef5865a186477a479f9262186464490130f3e0cb477ac9b31e5212623cfc1eb126232248098a5f0f7e3214115861f0c363bec1a1879f19063dbc7e5821b18fe076c0bb8bd103e602fc34c8ef504ad1e7e30d861f0f7e24c464490131df60d1c3cf8243048e31fc64b900d20422822806c61720193bee30c8efaa0271e7c49885db0b9e40460e082c8a01b18bc7688c929e77186445c89290622231a3cfc9310f7e07ac79d879f18fd3cee644861f0c3618640f78fcb1e7622e44948311118e0b441a14f3b8c3e3cea7e5cc890c3e297c79dc21b039a321a77dc9b31439297e30c8a5f11711e7e3df89310c3e186c0d98efb065a0d0c1a382d10f7e32144988c89045607ac30b8fcb0f3e282479d868d0e521a8412b80b5016610947688c970c5e324a7e5c9312042322279dc05b0c323adc0db8f9b19053bee4988c7f1912176c2e7861918b20b2415789b3133d24c63df89309583073410d498b866e321a3dfc27503d61efc49cd0050c320c9a3dfc7bf0bb6173c49c81d10592262c4d9826914bf24a418a88a8936726cc1878315158126ce50483111365262e2eb85c71272075c2a785db0b9e07441648cbd1a66297c4c5854513f9262e3df82510502262c1734a5f84ea09ac463498b86623cec35e49398f7e176c2e782c3127209a4494898b115124e62ed85cf05861efc49c89b31582262e18a8d189273176c2e782c30f7e3464188830f14111efe30c826b117107ae30c87bf03d6401480041eb8f7e07ac24c85c70bb6175c30c898b1912321c0eb8c7d0a9e297c0c689391df60b3450e8f298626267a4c5c4990bb6173c30c898b0586267c13a8fcb1439262e24c85db0b9e18640e882c9133e262c13a8a1c93170c4c4c547bf83d612642e385db0bae173c30c89310f7e40447948d07201a2874189899f05920b340e68939196e153c0c68a5ea01b081c8038ced18ce341c808861f0c3618641688347133e407415781cd199d3ca680886190c3e186c7948a1d05ba0d1c535816b09822962794d0110932176c2e7861b0c324034189899f059207140e08f28a01b081c8038c6d19e208241058cbd183e076c095900d17d5404624c861f0bb6173c30d861906860b0c50e899f1f970c4c68c47bf990e32140f589311912186424c82070c2e404405480b10f7e31f410482111906302c10182470036325c048862f192610fc28947bf83d624c46428619040e07340ed8bd1017e402463f8c89190a08ac30c87c30f7e12647e58c82a02308ac30c81eb0f861efc24c82070402320c104901318fa2f440e680bf18fe3f2e0bb8f5183ee1a7434d871b0e561a443518eb706260972498d0051f0e3f2c68241eb8bb6173c30c81eb200a24c47a8500184ea0c9a4a1c5f709f218d2498c1eb0e6340147e541eb928607ac49886bd0e621b3c8008d072022075c65e8331204d40460f58d18a003250c0f58c89040e401c67889310d7a1cc4355820920022ec613f829c928707ac4a1898b855a262c103900719e234648088209041e341c60f81dd17622faa80acd2f082e34d2803c619200d404668c82070c3232f40ed81d717d6341c5d88c1f041633c4804c17b04052ec6636812b2019262e30c86e892870ab40f5861919121ba6802832a83d7081c30c81eb0dd20c541878ac11286320c10181812045250e18682070bb618645d88efb1316250c803c2031777009449049438b8e175c5dd8cb28dd307ac18689310d7a1cc435582070c3e176c2e7861b0c321ba4803831112860b0c4d9834304c608046775007861a40424a1c5c70bae401c16882cd12860a740c5854f2049401e2e385d71366401c14e818b20311ba60f5830d0bb6173c14186e89263176c2e79009061a07ac175828305021ba613f86e920220c4480a8931039a401c16489b29263187c2e386170bb6173c30c82c312620a9c80dc0dd0245))) (q (q (ReplayFast.packedGroup 6 0x15c82180a50ce21be43888d030c5e16a42ab8d009aab186405a80b7209208140108f80806701ec18690570c2e09047ae815700e2015c30c80a50cd21ca43318033093234ee10280291993107c1ff4699805e01f224cc62f00f63d740388157061a415c02b80a50ce21be4388906f1996157c2d4403380e2185c30c8d0304020814103802902f60ff46648401080a00cc03e8c308483131c1208699098e34ec67d807b093134ee03d8f5d00e2055c120822500ae131c11d8d0f017e029433487290cb6404c6ab82451a5e18bc32e85551f663b4c69d8035079e019a32ec0a50ce21be438885a8848301ec2638d570482355432e8cfb0c320b8c31787c9016603548444d5580f6131c6ab824119f608cc7ae815700e2015c7a880a5017a02fc6548d0f067634bc171862f0842351430c90231aaa155c5344f5180f6131c1208cfb1a9a1976697865d0d75353633886f90e22355c1198f5d0c5e10846a28d570b52155c6aa4241898e090405f80b71a1e40cc6144699a00a34ba32ec33b20ee04046544499a0a6355a120c07b098e355c7ae815700e2015c30c9013040a337c0b88237014a19b438d8691036e0ab41959077055e34ba03dc07100ae185c03d869909323bf4215907907fe352467e83571a7a00d41e286e3185602dc6a082250482092c6888ce1041605dc0f880670cba1a726a0c42b07d9126634c807b00e2015c6a98d41044a0904125824d048e34446708d3119fa02fc0bb81551a9a352484783e91ea21262847c057014a1cb433485550e523b4c32d8d3d205635626a6c4130e5a156c6ac4d41884a1a646a9807b00e216d468881111ab233f47ba8227017e16bc2aa80571a7235242b48ce102ee3e64396869107d21c6c34e81f69a7302fc20990628d530cdc69046998d5202c4263815700f601c430b86991dfa0fec201843f087a423c6a08d3907a235326a0c3cb078a350284ac0bf016e306a848c4c702ae01c402b90491fca33d405b802f0832424234cc24704960904112805719f6343c66f80bf02ee16b46aa90931a8a3b4c69d803507a2019c32d87290d3208340f85093817e10642ad9062a1230f14835508d878a3e8a354c4c702ae01c402b8619211a10942d785b50aaa04441f68d2f19f6343c19380bf044e0cb412e86a50d521c6c37c86910ce23e640528cdf083215a46a243ed8c2e0fb2847c619145a13dc513508d898e185c212908b07db0ffc01183eca11710942da8111211202cc03080631ff1044630c820500420442844cd0f19f60c3430f861b0c32034c0648ca9068e420e614821f115b082c45643ed8c2e42141fd41118c3e18641008205016605ec840407b80f60444056824d210634c2088cc75022234c40808cab0ec63482088c61905c6420c67e8021040901ee088807100ae01ec1f6822504820934123905f19e2416c68380b7005e082c7cb807887db109430b83ed07f60ffc2219087804602ca1f6c4250b5e15542da807b098e044403890771a5e343c6aa80bf020232a47da90130ad233ec6a282270832418a03dc4c70c2e1864171807b0042008c05680af040a0fb2841c61f0c320b8c67e8247040208140bd84252105421622180b280f7131c30f861905c601ec8378247040208140bd90791a8a1084841c0b30b6a42060648222a0f3186412382050052185c21583fe9f4f1554396407b85c6131c088807100ae185c1ce84191f4e034c212907f19f641241fd80b7005e02cc200807b044a3e5a7d3c419073a131c03880570c2e109483f8cfb193a41241fd80bd005e10047d3822b20f141fe21285d70b9e404c1238ff69a1b15a42da8d0ca0fb356c2458c78a0f71b8c615505f9a62307c263905ea09333f460b84c7209141e62da8cec8ce718bc82240138ce60292008c2e30b120044009507798ea131c639507598f2105c63950739fca105c681506da08641b2838c6171a5a34c477e84c71a5d41be7f284c719f941b667882331a690c663178318a0d7029433487290cb6019a834c40107f5419e0f58ffb192d0fc62c483f0a08708c48215065806a0f140334ef78c3e18740a243ed87fe33ea0facef71a41004e0fa859707d9004611882e30022004c08c83eb03ed418e1e58fa380ae3e8a830cefd1aa519463288d510826355a82fc6e31a5d22b619782e311594176823822b19e13e1630b841508323e127e9c0a5065e3f4a82dc617082a106469790599dfa34b282bd057046e08e466a505799d208d469a4f899f12354a82ac61719e233ec31784c7173940fe2af903e87df16241f750538c3218bc171858514d940ee2c48a509ecf12541de472d9ece06e21f7c1f30b2e0fba38bc617082e106c81d45c38e5a1c5c2e1503d84d60802555c6170c3240f4187831314a926ae30b861913562aac18a8a14862f0b8c18b5051840e00bc03c504f9a0640b4664504d80e601bc03a904b982e41263718cfaa08f08c41138d068ad315a42d750458b12354a7ebc6171fad410e11c8d02a0830cbc12e503f878a0e8a7aec41d1eb93df67be81baa07b185c30c89f10622265a81dcca91dfa329a364c70f0d9140e668382af18cd1a7e33881f10df21a7a816c17b205940de0bd821ea06b08ec66546e58d9a1b92819c619042e08027cbcf97014940c667682e31a0d40be1bb8ec6a05b186410a8202a05303f46225027847e) (ReplayFast.packedGroup 6 0xfba484c49919aa185c2eb85cf0c320e742af8575109a2e6c52780b3047633c413081ed121114262838cd500e2015c20f8421084a34bc696905709320d4c2af80a50cda1c6c37083a3079634ca283c0110c2e176c2e785070a1216d43398efd059241d47c08fd9055e27c42ce89ee8ce7185c087861f0c3a3b2432845098822185c2da8f5d1ab6106c20b9061212d141e83580110c2e18646a685b50a0e3384674862f01aa295442b80b305c640d2283c15500e2015c6a685b520ae0294337870f0dee004430b86191f363bf4844850705c629443398a548a0f018c8478155002218bc28485070022185c2e7861b1e26129c5d1508982aa01c402b80a50cd61cac33e801121113e6e82b80110c2e175c2e786190aea425c7cd855f109a293c5ce82e3213b18bc847d08f19f93e6e335872b0d36004403886170c3229941718177206629426a6c42520ae3534210903c9a9b05540388057014a19bc38786f70022175c2e7839d0aea35346708ce9090614226a6c15500e2015c052866d0e361a4405880110c2e18646a6855f149e2e7417183150c5e33f47cd81bc9a9b05540388057014a004430b86191ab6299420f8d4d05c6426e2c38a50a1331cac37350978c2e18646a48d510c5e295442b82e319f2423e11d908ea123015c05286690e52196c03380050e59423e30c908d840209c613880b2a1132994843c2e3022d14263178508a07b02c400886170c3235246a8862f14aa0b8c81e8cf8a0f7332c1f68c12a0e3307c1f68cf09fff12641268619064e185c30f861b1da23ffa008c01120d7185c0328efb9da23bea834c61720d13fe61ce8ff89fef175c2e782251fed41a67688ca2a0cb043c7e0505f8c2e145c829c5cf0bb2125a828c61707fd18de31b80b2a09f0abc2c4899ea087018411e80b2a07f185c7688c9e981b185c7688c9d07da3032618cd0307da30c2819c59103e1408e1258d408ceb19d438d867f0225400e12585689f4f3b441a34fa3865e28727c0c10518f13dd602b8fa68067055403880329ecb10b42188d509ea3185c087861f0c3a3b263718ed1028935561578c729a870354059469980ae1a6269ac4230a2d33d663c8ed1020232ba532c66d0e361a44681901319d20c3482b8057209e05cc0db82af18f11f0621885b503ee0414631407b873a104c03d46a9845608d466746718c2e10c428b847d02aa01c40fb8ccb0066318a0fbc247022101ee83f8cfa8067036c1578f7e8023185c03d803300223bf46a481f70ce209046988f7503eb356c0fa8233083601c402b81770d33157c39642418ce201c40aa82408ce302dc83d42419ab608cc30b8efd1a92106c02b80a50cd21ca433186711a221b8c20f8241185519c630b8efd1ab6352420d823300ae0294336871b0d2219c411e8c268ce3356c1198d4900ae33840bb855f037a093e1578c7483ef01ec0198d5b0c2e004477e8d49083601c467e901319c208dc2af8671049e34c40aa81f68ce300cc67e8011017e355411d8d1083ef07dc30b8efd1f4635220fbc6171dfa35241e28ec91a79004603d80331ab601c42eb85cf0c32354c00880b5017a02fc05b8cab1a2230ac19d8d3107da33f42c482e30f8207dc11e80b3084235242b58d590aae29920fbc0bf1a2202dc61583ed19fa025c6ad8ce102ee07dc34e871b0d2219c42ac8d588ce3025c02b8f988cbb33846ad85d70b9e18646a485750abe29921f6c23b206500460198d5300220fb469841f599c207d435d43ed80f600cc35d8619047e1aa4193424f80e2015c30c9013048a3d94670820506560c9c103823702e20ab419681b70d2a1a3437c87290ce21a8405282570296344419d8caa802301ec0198d5b082e01c402b815504720294335872b0cfa1a6c373824f2026004467e424f80f600cc6ad841700e2055402b8239014a19ac395869b19c2093c67e858905c605dc0fb424f806601ec6ad841700e2055402b8239014a093c68882390c323e2c103820302f6084c662424f8cd21ca4331803300e2186411d90330402414461542418416093a019c07b048200cc1f6823d0d75093e8348698806700cc120807b19ea093c69a80b720be08fc32e4d3580f609040198cf5049e185c05883ff06ae0d341128f5d02ae01c402b80a50cda1c6c370900300f6126402b907119aa40fc695424f83d20c34132824e99eb09041f6c41f07d9309e30b841f01aa421c1ff407f8ab6357a019c07b006601fc8098cf10d760cec325cc630202327203fc07b006612641208f5d02ae01c430b807f0c9602c4112824504760ffc8388cd51a0e0d5c2af80bf211a34aa325c07f0482185c30c8d3a8933027c69a407f8066185c1208efd00f63d740ab807100ae340c6658cf1046e12646aa864b00fd126603d8d03199608dc120861701620ffc1ab909080ff19d430c832b055a3d8c6314033848201ec7ae815700e2015c30b8033016208941ff835700fe404c11e906f19ea33b401a83c5017e41aa03fc2410c2e00cc05883ff0052089430c84990476080c03f865d8dc6425203fc20700f6185c1208efd07fe0d5c7ae815700e2015c05286690e52196c6a1862f0dc601c402b80a50cd21ca4331861707f6100403f8c271826157c32e4d4380ae35448328d42893301ec6818499016e4122019c24100f63554019901320de404c7ae807102ae)) (q (ReplayFast.packedGroup 6 0x254171807b14aa29442eb85cf0aea293c2cd8ce900fe354204bc07f19d102560088005017e01ec05e8617012a40fc6838d1719da3444809862f199e025c68a8b9c812f001405f809500f633b480985d70b9e15b204ac011000a02dc03d80bd0bae173c6188c0d20e202540309013047a33f46138d4308421b9c680856b0aae415204ac005016e41ec05e8c0d00f630c400880b5012a025c84b80630143099405940978c2e175c2e7839d0abe15d4426909d17390256008807b0c2e175c2e784210aea40f42af8b9d012a18bc1e58d58812b185c21b8aec80f7001405f80b50022185c30c84250b6a044468382e30f6a02cc1258ccf00f640e44cb407b884a16d400280bf0222341c17186190022185c05a87b50166092c6678095012e045a002c1f50d7601ec002841103ea18642cc824d064e0cac2d7832d055a02846a081c5061a028c7ff824f0a123f5c670424f9a1e105468840a1849a166418685691a8233ec20a8fff19f901ee00281f50022187c30b861b0c3201ec0508f5d0c8a093c1718a5114aa16746ad8ed1068e32bc1f1c32f1429093e00280a11eba185c80a8d311dfa19ca050c07b000a104405080612006092c6a0824f1a5a104c697424f8822350400886170c320b8c8458a5107c602cc2218a308143001403286170142416c77d8d30814307d4008861f0c2e176c2e7861b135613ec30c8617002201ec171800519c20284127899681430b8c00880a119c113ee03d82e30c32004430b8a55000a13ec5258fd703ea187c30d8cf50e2e05ac1a34cf58022028605080a3022f01c402b82ad1d6e1a5437c8683022d2aae10588b293573b441a387c185921c5e55589aa80f700140fa80110c3e185c2ed85cf0c3601ec7ae86450cf6106c20b907320261f047688673068e1c5c77e82c91a5e2dc619789aa8f83185c7c4467b8c2e33d46ad46459f1e345a03dc00503ea15a403d8fe5082a1f0467e407b883201ec7a88cfc8ad310440fb411183ee33b2002c1f50d76001430c824d065610942d781c5000a09340fa861916e204441138569064e0cb42cc830d00e2015c7ff8ce102ae3f522b4cb710222089c0028619049a0cac1568327065a142602b86448223001430c824d06560ab40fa8057084a35040888d010a1215a482f8cf9079619ea284cb7103ea00141268425022216bc2aa861906560ab42cc830d00e2043c02b8ccb1ffe3fcc7bc8508800b3534686807100ae2dc40fa800520264174052866b0e5619f41258f7d1f0210942d790030aaa34b48318d329f03004403890869efb092c80984250b5e400c2aa8cf920c63402002c0051a9b07d435d4ca782e2080c1038f8a800b34340fa807100ae329c0029047014a19a4394865b1a9a34b466a81771eea3b4c695902b1a6535360388057014a19ac395867d0022421a002c42503ea00140fb8cf0800b34342128b7103ea08ac0fb800507a63402686c155029641a46a64ca7994e07d48238b71002201c402b80a50cd61cac33e8d0d210e3352686c66d0e361a4433487290d42015c75b8f99055a156c12e8aab1a65329e1ce8b71084a41fc7fb8cf102aa0f240024b7183ea2dc435d4111848a04425b8cb71061a07d403880570c321664212824d02220cac2d78ced055a15546538d0d199e3ffc1178d1102ae1422653c24d084a16bc30c832b0bae173c1ce8571057634125b8c1f50d7607d421280110c2e18645b88ca703ee33b4818909a96e307d46838155073a41fc5b88cec9ec70b8c1578996994f185c7c64b7180e2015c0fa9047014a19ac395867d03d20044818811901b6319a002c07100ae0294336871b0d2219ac395867d0cd21ca4350865b0022332c67880670006001408c81b7061e097233dc39d19fa33ec63183531ec6122c33d86e50741299668383f11a2d0fbe7f9822f199d07d61f78061047a07d42088d4283eb07d4832833b1fda35320fac3ef047a01840fa8a650676350c2108ca694cb07d41f7823d202601840088d430dcf108c21282330482167c1f88ec88b3f108469643f18c2e1864171862f14a9090621284211aa108ce2108cf883eb0fbc11e9013002218641ce824106560ab42cf85b5013e08cc1f8905f03e9167e12083ef047a186419582ad20260044212809f04660fc421181f487e30e742e785d909e6126c2cf423387de08f4809801100e2015c6318c27046631cc05283f1213219aa2cfc0710c2e036c2458b7116ea167c7bf424187de08f412080611a8509061f7901300e2015c532842520da029412084231a610906335872b0dce10941f7901308460902532c3ef047a404c008807100ae109483680a50cd61cac3738a6519e2126461383f11a5d29960388057014a19ac395869b0cfa004430b861914ca0b8c5288119001e40ca532c3ef047a404c008861714ca18bc6138ba10b0633ea764c6170c32352467e8d5b1dfa0b8c81d8d52848300440388d5b19fa09041f88d52994f31c40808ca687e30d4c1f841f583ea33f26a6c15502ae34c21f7c3ef13df186411f9000921308fc30c8327066e0cec65045099efa0292283c22f1d6d0fbe00886170a0e03541f784110b6a4054484905887df141c1f78d31201641a21f7c50701aa3354008807100ae185c0ab85090b6a415c24c80a50cd61cac34d86e7121234b40318efd1a5e02cc11d8cf102ee) (ReplayFast.packedGroup 6 0xb12003c005000e31b464486170c32403a006d0691a61001e04a861700ca3bf4003901303ea408c0fb86171dfa001430c8241001a3232120c6170c32003400280570c2e321462c8f6f192e02fc20d80a50cda1c6c370841f20a20d341ab8c8b078a0e8423e848b0a2e324a003c61700ca3bf400381f7802210a437140078c2e019477e80050c32001c646812301ba1b9a003c09500ca185c30c8007001b048c0138cc8800f1aa408883df000a015c64b8c8518fe3eb420d80bf083e41441ab8c8b078a4244003800d0371044630b8efd000a015c215907920a2009c1ab8921191632146468c7f190600d41e280bf00ce196c394868d02223e62032c06503ee404c11986170c32048c06e864500ca07dc80982330c2e186409180dd000a07ac809861083ef185c0fb809500ca415c31b86170c32048c06e864500ca415c04a86370ca2090420a84170cf5090680386170c32048c06e86730ec601d4120476398ce03f462146518c2e186409180dd0ca23dda31bc005192e08cc6428c9118fe01d420b86370d33056462c4637817e001402b8619014a19b438d869118b20abc65381b68c23167c30885890c6d184607e8c3e8b3f184463c4241840e015c7c54065800a185c30c842504820194030824b2006323409180b301ba167a032c61700ca07de0ac814f00223b4462d4065812a10940fb86170c32048c06e8699084a185c3da8513012a09040fb86190246007c06e802700ca1b9c22283b680cb109430b87b50a2e11f404a81f70ce61864091801f01ba1d8c12380d70d52015c2aa80651f3201cc0bb86951eea1be433c884d18e60abc07c484d8bb6173c1648095000a07ac30f86170c360fa47d387168f6b025421281f70c2e186409180dd0d320254212824103ee19cc30b86190246007c06e8763048e009c35480650dce21343da8644909b173c2ec8f668f6b05dc0398f75082a31d407e8c508ec7167c05946e798e203f4626459f8c3e187437341f7800a324400281f71906161c0f54241884a187c30e86170c320904091801f01ba167c12580b30dcf034c06481488b3f10941ce82410dc6025433986170c32048c06e8ff9048e167c32246e38c2e173c2ec8011092e145a339c0bd017e3e4484a459f86a6104c03a86a90c2e186409180dd00ae0294335866d0e561c6c32386910b3e19cc34ccc6101fa30f2339c6170c32048c06e80d700ae05dc00a803118660abc75b459f8c2e186409180dd00c909062128095000a185c6428c91045601d4120824b0b5e155464a8d39029e00447688c7a848302540028c850482185c0028ed1021a31ea120c00518fe01d411580111926424c64a41f5a08e41746764095800a07ac30b86190b6a07d464484990246009c04a8589199234ba04ac1f5012a08ec67841f58b6a07d41209013047a031c3b1424183ea001430b86190482167c77e83ff191a009c091459f848216d40fa800503d6185c30c859f0246031c06e823b1eee19cc67d86518c2e186409180dd000a07ac2c480648b3f001430c8c8d0466018c11d908c848307d430b82410a2e0e7482942418b9e16d42eb839d0aea415c0fa800500ae185c008824107be0ffc013834d06ae24846458c9719263eb41e2841b0c5e0e8c44286e10e3619b405280b70dc6302a120c5cf0b6a175c1ce857520ae07d400281eb0bb617643288241018e0b2424d823b09f601cc2cf85891f66354c639862f0dcd167e30b86190246035c0088c7920fa33a41578f7f017a02dc2cf42418b9e175c1ce8575000a325c63f8c9304660354317855f0476220c05940c78c3e187430b8619018d08ce002906683eb00140f580b10d32404c0fa8233048107d605880af0b6a404c3b186170c32048c01281f50bae173c1ce856a8ec700140f58c97184e3fea34cc005084602c40f586170c321a6412087630246009410282338466162461384211a891d8e2108c8c8d3302c461386988dcf122c5c44699802216d482b80b10c2e186434c8123004a037410286e689f7173c2eb839d0aea33f428484fa8d331044058800503d6186464b8c7f19223fec03a83ed040a302c0b880b70d311b9e00281eb00ca3ddc339c5890c8b31cc07e8c4e8c6f03f462b406580ca3f82308c58918c5167e7b48cae8a13340c2af8cca89f7340c6658c63049f18bc1578a0483eb176c2e781c903a20b0a08bc235199504462ad8c94818f048c00f80dd0166031c068814881471b7432d4095800a185c30c8c8919e201ee7c98122802305640ae8c74800b001405a80bd017e004403d8c9f0d7601fe12684250ec618da03dc011000a02f44844011800a02fc05e801100f6025403f903f14ca344203fc095002201ec30b85d70b9e01fc030823d184e028c24c8d431a5e10842cf85891a6615ac2ab8b9a81470044002807f047a309c04a80b50c2e18641718a512086108c05183f12089028e008800500f602d403f86190c2e410c21085c70bae173c30d81cb03a2153c6af856b0c222934527857714a501fe04a8011000a02dc03d80b50c2e01fc60f84990dc634bc2c488510146108405040a399aa126430b85d70b9e15d4696855f173501fe04a81e90022001403d80bd0c2e18641718a5100fe0e7477e80a307e216247648ed11951028e30b807f1dfa1864008809505c601ec52885871aad01fe30c86170022)))) (q (q (q (ReplayFast.packedGroup 6 0x131c670805b02ca1cac335868f0d8e06f4052811904aa34841d38eb68233185c768815502320c5a0dec6171da218742e386190bb2104c1f483e11a9228cc1ec840b1dde34f423c8c5108d628fa0b2c0710379025e30b8ed1012d045e171800d0d520554038861f0c2e186410f8165022e082c05d88b30e8222e426383e919c202940bb869e82cb001430b86191db22aac5e3416185c6034c30b8ed1000a187c30c85d917c6344402f84c70226076c10d8cb71166083c60d8041012204d40368ecb1e3e310c684846b1471000e06986171da21aa40aa80050c3e2f846768ccb19fa017c02d8415098e044c0018041006701b40ed821b087a0242001c00517c201c460b80bb014a19a433587290e56198c33e80bb00e204540ed80031f7601e2003c425001a1aa40aa80710c3e185c30d8619068e001c6658ccf19360b8c19780c10f4e287450a83e9098e029467086690a261ca428c868502c9001e30d861f001a0d1c21286a900e2185c30c805b000e144c28b847d04820b8c0bb81610576093c1a6833f00660e7412a8ca103e21a7438d8691036e0e9e18988bb03b6086a019c03318b50d3630c832f06990aee00286170c322f547e3832f143a28541f48033179d0586006805b000e1aa430d861f068e109430b85170a260904171847d193e093c19f82bb02c20e7630c834d943a0f9421f8a0e867f176c2e7861907d228741648ef4857700cc63342418c2e109428985190c36187c1a386a90c3233b464e832f0182093c1208a1d07d219c2120c15500e2176c2e781650d0e1c3c33780a507d20b244d94233800a18645ea88ad178d07de33780a4800f016c30d861f001a0d1c354815500e218640fb8ef704660b8c12082bb098e32ac19780c1143a0fa4052866b0e5619f434d8007041233140ed8d208577186c30f8347049f176c2e787c08483176c2e78d11098e1f02119c0770c36187c1a385db0b9e33b464e904904630b245b841f7800a185c30c8be117c62f5476c82e307c506f633e8135017a314208bc61f043e185c30c8c1b1856131c4598fbb03b6044e30f85db0b9e186c16083430e2d02f606c8112801f001430f861d18063b645fd83f1001e2f8204ac6170c32267c4cb83e51325003e1f68144801b0034002800e801b186404a823b040a0084063809503d202f4838902d197a00e466a805b0b6a405424c8d2f00e2415c30c823b040a05c469683530abe31b406d8153002a191c395866b0dbe02941d380b9001902f630c80950476081401080bd018f035421080b2817b186404a823b040a008408885db0b9e0b242da85d70aea02f466f8c731aae3ecc1278d52817b186404a823b040216d42e785db059202f408c80c6817b173c2eb85750c2e02f46748cdb19c23394263855713d902f62ec85cf0936185c05e89ed13ba3f3483e8d50817b131c6ad8fcd0179044606a8f6a818f09a438b407d9f2e01f204ac0951a1a1a6464440959ede00142da9067018e025404f85db0b9e0b2403286170c320b8c0888cdf18e6355c02d817701b60abc4d1899f0c5e166c6a981bd085a145c34a847d0df219e407c41118bb6173c164839d05c6044408b861903ee33a463085891dea334c50e833f0206326a0fbc2af03ba31aa08cc4c720ee0abc670411785c6185c30c8787132e267c263859f0b12036c6ad8f650a2e11f433a80f8812b001404a809f813e2faa04ac5cf0b6a175c2ba80c720ce176c164861905c6025466f8c731aae3ecc157899c812b031c2da9067012a108c82f4111800a18645ee8bcf209e300a063c5b520ce176c2e782c900ca001430b8be119e233ec6658c631a06016c06d82af018e0e74088842d0a2e11f407c86770e1e1a4c0ec8cb302e606da088c61719fa41bc31789f0818f340c2eb85cf19f215d428480bd8b06280a04fc1dd1a31025e2ed85cf0592001430b861917ba2f3c5f58ed91ec502561718619012a1624536862f0cb902562e785d70aea35446ad84c70c2e186417183f1012e293a032c065046208bc66a4065822e33c2007cbd103ba321a003c1f1001e05dc08c8cdf098e3382002c00700ca02541248005013e0cec7e081110852031a04fc00504660252002c0071f0e025400380050d7609240308619064e186c30f832b05760d2c0b380b308620194633815b1a21001605e8007012a0924809833b018e00140888431013d02f600380bd012b02540fb86ba800b019400281eb1fce16247f441f7800e02541868599049a3ed47ff811180ca0444080815b1955044662d815118e90196032811103ee08ce81186ba83ef090400380bd0223019430b86190222048c01383ff016208ca088c065012a001463f8c850452044435d406580ca07dc7f780070c32092419582bb2052001c30c824906560aec6354241800e0cec60241f7800e019405ec61904920cac15d8005190d019600385db0b9e07dc05e80650ce502f605f80bd000e00147e58c7a83ef001c30b85db0b9e18640fb8225064e0cac12081231f6a0b140128337040a0fbc32542418c32001c1128327000a31fc114898b190907de00381f7200a08ce0038fb5180907de04a8007061a00146428c9118fe07dc20a84171ffe324a0fbc005192201d400380570c3202947b8866d0466320c38d824d0d223ebc1954095800e176c2e780658c3208fc193832b066e) (ReplayFast.packedGroup 6 0x75466f81db198605cc69786a918e6016415781b70d1a1ca435085db0b9e0b24687810f03d6187c30d8619068e32a4060832f131e095c0f68207200e33ea008c10f03d6187c2e385db0b9e01d400881d503b60b240078161024e088c0929007055201940dc80811f7606f4196816b14be01d430b815904823d7c208841507d2144c67082af114909062eb85c70a9e02ec6098c2f18220abc11988a70a8e308a0dec5c70b9e186c30782de8103019430f8223001e176c2e782c900ea185c6678c43183632dc6769039007a083c0b981b7114a1a541f286f90cce02020dccc67180e30cc7dd80bb1f0505860078011014a31b466a8ca31a0e34cc65e814d018224840b9822900ea043c0f5802701ae0374623803d037a1cb40dc83e702c106f62aa855b1d9a34b2052c61b0c3e0d1c2ed85cf059201d408781eb0e2e0fa41f5800f0d52027c30b86190246035c06e80a51936326461a82af02e600f40db8161802a193c34a40a58c2e186409180dd02b21aa400780a501820cbc7af8207200e03ec61c8209187d029607d8c42813f316c6338c5d029e03041978f5f040e08248038c62802301d408781eb000a187c2ed85cf0c362fac5f18bcf006e08ac02c8159068e3f1c5ea8011065e401c809820705923d7c1f48b70806f01d40928127000a185c5f18bcf1fbe2f1c5e5822b00b2056401b809f00f21994395866b014a10547688bfa813f0014103820b200e2f82006d01300ba1f7c638800d0b3d00460028bcf17aa004407d8bca802300145f08be30c3e04ac5e3821f0416161c79d4007800a001c0e881d317cd001e00180050bb6173c1648007013e185c30c8123004a09040138125024e043c0f5861d0b8e175c2e785d9037a08c40ec901f0a9e09d42da856d1da23b3424a847502c2093c20780111aae31cc6148cc31aa6083c3178902849f009c00c83db072d06f60ee81bc8483186480c4097812e1c5a04ac09518d508c60028be6837b00145fb8be10b1216d46014007800a027c001800704d6401a05ec0bd0e2d001e30d80030bb6173c164800703ba16d430f8345019a059402f810f03d6173c2ec806d07b2125c68f8617002210ec28881610b12349a0b2c0430c3e1874798416189f633e2008c7170b3e0f9400882af1996162467440bd87ca31ac04a8010812f0f940084095855e334a008c095134d003e02c805b18c1001e08781eb000a18645fb85b5180616245f0823b17760812001c0050006001c5e881d5190d001e0018005001e001c00190130c3e185c0088097017a07540e7821b1a3e3b4417186170c32341469084c71166082465d40bd812e0b8c00880070006404c00280bd02c207345f34161800a2f8c30f86170c322f6410d8160817b001476e40978006404c0028be103aa33ba008c00303a60042019c0290731004600281d117cd001e0038003000a003e5f581d51a31001e30d861f001e0d1c0019013000a00445fb8d0f195233ec003832f05c600cc2dc80412026187c00680bd039e086a008c00f0d76000c007861b0c3e0d1c04b8010817b033c30b85cf0bb2024421f8164812f092c21280cf00c202ca008d013000a185c30c8be117c62f5404b82e3017a0cbc0068a1d142a2fcc1f28a0f17fe10f42058a0d07862fba007c00f0022000a0b2c4970a2104661d78496802308f40308110801f000c002800f03a62faa007c0030b6a074c007400d885e400a001c617037a3b440de8003192201d400686bb191205946438c7f190a10946498f85002200145e886a903b631f411880bb1816010408c423182e6016c3968f8b0aaa082411885ae82cb31fc6428c931f0a3224008800517a2032c02d805f0d52187c2e385d70b9e186c2ec832d0686076c1198c7d191615440b28c0b008201b464a83d90a8e323424885710ab6120c5c04231848e320a0dec0031922003464486a9190a187c30d834718f6322463f81eb0bb6173c0de83e9046106f603a80c1029e016c7e94003801a000c69781bd0d76057c8348d31098e34640028beb0196017c2e385d70c32076c1198d2b0aa20904123907f040a0f6400d806c848332f4683861f0c2e33c410d8209120e151c6994233808e3b2a0dec003037a328a0f8c2470b5d06f60818c6c812b025418889ce82cb084405d8f5e82c308244594003801a000c35d411780b606e2089c61f0c323d6c10040bd800a18646018be117aa16241718fa28007003430f86190006091c1008205004205ec11180bd018a3fd205ec00d0006187c1238619040208140bd82230042081c2b486a902aa01c408980bd000a2f745ea8fc700b60cbc7af4113800a2f8c05ec0c31fe9025e30f821f000a2f841198be280070034354815500e2000c66f8cfb00b605dc1718097022600145fb804105c6337c3548155017a1cac36381170233032c02f806d088a05ba08bc155065a355418b40bd80e219f409a80bd189d044e67d8d0f0c3e185c30c821f1852082c05d88b303e222ec34d872b0cd6029427f8ed11aa5025e67d82e3000a2fdc02f8d0f0c3e185c30d834719520cbc00380c3008200cc2188513088a01b2019c6170c322854510861d0c36354c27b852b142d001e67d8d0f0c3e18648414003801a187c30b80071da2034c0018161022e025c02f8041023200cc089411982c20b8c30b8ed10d520554038861f0c32)) (q (ReplayFast.packedGroup 6 0x1764316439b8dc20e6c41183890db51f7e0478222873712e43fb4391872200741cd47dd8c7218b23e0c0c901211ef678985d107cd1ed625c88228f4f12c427588608f0f138422c83e284f709ec36d477f89fa13423b1c31105d11d3e0d582a88daf138c047811f028d09ee13d87f70dae12f443047418c12126a39dc64104ea16e213dc6d710c209ec25984a7104620ec1c1872d88ae0d32384c38307391b5e22286d68df309f418982b48daf1b5c3fb43598bba0f9c783805306b20e4a36bc27b096e12ac411883b08db139c175c45707c509ee07184c110c209ec42786d70efe11b43de82eb0dd71b0413c81ee88db13ac30c82ff08da208c2f4850c88db22142f7807100ea133c22986f104f21c8437582a10c1a11b40c5854506ce0ed443846d781e212ec411427b84f6116422f8823094220ea286c63f0c5909ee260886109be185c071827b07c21b5c43885e70c7e04b4316427b89be185c44285ef09e6142c41d827b0e6618d428687bd06221f743218f0b0bd21284411450d910a13cc2f7827b0e6618d418684df0c2e221417f811f05e61734147862d0f3a190c18987dc84f7143426f86ad0d7e0bac3de811f04f50bae442807100e60bac7fe82e904fe1e7418683110efe1f7416583090c8605ac1a2427b8e760bfc13d82f31de6091405981691e1a051440780830df109ee13d82890e111cae18682f28e53139438d47238c12125238dc11f07c11c661c18f068e2f14e4015471589de0d22389c4f709991c46320874e8e1f0914193470b8c8218b2384c29f0efd1c0e07783408dfb14e429b802a8df7179c316427184c209c237cc5970eb51bde17e862c8de73efc199416982d202ca362c6c50c591b9e07882a88d8b0c1417f86c50fba0c3c3de46e3834a0a92370c80f0b1e21f236dc8710daf163443e46d586161d6c366c59110f91b16038807305fe0ba43de46b784fe0baa354c2470d4305ec0ff469f84d20d0a34ec4e50c591a6e2118699889602ca34ac0f107c5133e22984ce8d270914176832a8d23031405940a38146015a346c0d31ed51a2e27581488d13178c0be802b0a6e06c2343c45f09be142c1dc4565827218b22b1c5630aca178a342c53f0bc519f62f5862c86c30d841af85e28cf70c2415246778b0e0e4a33ac421076d19ce22b83488ce30a1c152466f8a4605ba336c5b30c59199e193832905fe199a2dbc5b70c5919ae058844c8cd313b43164667851e3bca332c30b0441198e11f81108cbb115c78f465b869e0e82329c24d1dc9194613f82e48c9f108415d464b853a1ab436883308c931084226464786aa0e4a322c0290729169e23b85a68c6f0ab47bf462b8bd6179416f4615849a0ca2309c3811d7e3c1a308c24d016500e606480388c1f0d541cb45c79f3a197a2cfc4dd0665161e1ad83590bc51496292862c8ad31acc35541f3844e08240ba8fbd03e5154e31c8eda8747034c22642c78c120b0215fc2bf0baa0b1a0ddc1bb1f3e0e8a2a8c2371fb908ae11590408a9f1794773454d8c323c02063c063018d019e0028ed880af015c03341f380e607ca08ac07102290e9602e83a4874701741d1407980de01e21d0c05d074106ee02d81ba81f3016407c40818bca0202284c7230e31141e39186b6882f1c6c20b44ff8e361c2227dc71b0d15137636b86d489b71b5c36244d98dfa1bea26bc6fd0de5126638a870288f71b3438944798d9a1c2a23bc6f90e2111d638786f688e71cac36d441b8e561a2200ac6530029105e324801487e3016c28343ef8bfe3c4a1f6c4ef1e650fae2f2861487d3179476f43e78bce153a154c5eb0551072603081c885e7186417943e38bd211d21f0c61709b10ef630b84da8777185c26e43b98c2e135a1dbc063076d01b602f806c876b179c2a943a78bce15421cec5e908f50d362f48476869317a423943418bd211e2153c5eb054d0aae2f582aa854b17ac152433f8bca184a17ac61905e90bc630c82f0862f018c1dc42e380c60eea15dc0630769001e1ef800684b700147ed424f8bfe3d02120c5eb1dd907d61ae8ee883d7018475741bd800a2fea0dcc00517ed06de0028bf282cb00145f74161800a2f8a0acc00517b905060028bd4827f00145e740bd800a2f42052c00517d5027e0028bfe812f082c12c4095828218ac09f40818c02183a032c22b0182019203ec5231dc10196197825a8073102c048403780c60ef2008c3490c4a0d02006c4f911ed001e4f780038022347c00180111a31000e0068003024a049c03a810f0bb6173c00882c303d6186c003861f068600dc38b83e907ca00e480981f518d601640ac8065039e3eec65d8c45183a00f405d807c80cb001c0088d048073000c08785db0b9e004416181eb0c36001c30f8343001a00dc093861d012a025c119840e801b004468c8003000e00441188075021e176c2e782c303d6186c30f83430e2e0fa401c9013039e07d400681f51a0a32840ac805901820cbc7b68f5e801b01d462d8c67013e0cbc00640398006176c2e780110586186c003861f068608c4052810f03d602f40b2861f0c3a171c30b85db0bae1864091802501ba0524153808f0a9a06c2008c007000600140088bf71a5e343c63981d503b61aa402c8cdf19860abc0b981b70d2a1be43338065024e30a403780bb042200e403c40658006001c008800517ee) (ReplayFast.packedGroup 6 0x331603880730d6d330e05480ab03fe00a41fc4cbd886232ee12380b28aeb157c2ba827a996f1c4c4294cb3823e326a657c5ff1e3132ae2e98f1299530bec1784ca78bc20b12651c28905f60bca650c34f0749327e27383e2993b017c0618652993711641f04c998bc6161c64ac53d0055324e1aa864e81c3038426a8122991710a42698512991313ac185850c990f05e40e44c85894612a42578b5681fb03f440f84a7103503f625984a11065001607e80050792017c1e38d7c98fb13c40a44c7b89da0d02638c5cb0b8a126a5fcc063092602bc3c38512800b03fc00240fd800a31c407e806317f131e60eb83e698eb0f4469b4c4580c23112638cc71000931ce15c884098e3017c03180ff1af131ae27782ea98a3018c03086050ae1019e27980af00c6017c011801f0bb2173c30b813f20a2248424d848b00ce20c261cc1ed1d61307e03185dd0ba2126a2b9c01f05fe048a002c00509d600141df80af014e13c42264005800a0f2400280630ae62fe61e98e408ae70414002c00509e60ae41df8c1f000a13cc61c8c51077e017c6358bf918e20f1c04f85210ae531c61df8c6b17f2018c02f81b70a1931ae031805f18d631b61e383cd1b3d31667f5816098a3189409b852a9873018c02f8c38867b190c316833d0a5530e66288d6e8ae7017c1e38c6c88e30f3c1e98ea088131214419400588e20f24002422f845e3ea2002c47107a631642b980050a46018c733806302023902002c63f000a0efc0318d47079e3a7c2048c388e5f1cbc3df447198b215cc238852300c6017c63883c71af2040c6c34c718a46017c636cd7d0206362a635c06300be319e6d383c11b45318e182851e800f017c003816098c33f0c7904bf98046005c2f485e7072d11c61df806300be36941e08da1081218fc5fc44098046005c204847107252fe602f81bd17f230e661c852a98bb007c00b85eb0bd203ca003c0af00be008c82880070371316e08f828f05e5316625f82d30986219a62bc0af014e11322b9cc5700be018c2b98d6e98af0f2402f8c51878e35c2627c85b0b1a218a626c53507cd311e2ee85d1092d311602f81e0988721044148c3f8c0a307261ec64117a115ce1e98e1e8adf15cc2e8856e987304dc3164c358bde18c2619c6411e1530c61888f4c985f0bfc1934c2b85aa26aa613c3051e45308e30182cf17ed192e13e864a9827304c24e84b10fd9304e3f7849f10650b4e60982d29817307c60e8c0a982302bc03185151822144a60fcc1f106612fc3f64c1f895212b43f74c1d80c6306e22b84969817302c25c84b50fdd302e40f84bf0fd520e605786010a290b4e1698c1b1072302c053816f021a389241cc2dd1071306e16981051817018c02f8d7b090e3692169c063092620e44198c1b183a0b4c3e880a700be058c0b78d8885a7017c6bd82d30f2a040c60583391b11307641c82dd00c6124c41987d1020a029c0b1816f1c49306e030805f1b1e041471748399826018c24980611d1e38d473a84871e6e17fc41c855b1d25304e05780630a2a144c3008c1188be125a606c1031ae9302e02f8d7b055e366a603cc071cfa39ec2ab8e7e980f301c75385591d51301e2ad855f1d5926ae0568061057e180c16289ab051e0c9a602c3131e72300e1988bff89ba1ce2411c30b10452fee356829e97ef018414382c497e7018c0308bef8a6a15c20aac15302aa3cba5f5cf2d06652f9e14782fd05e505ce1a783c10741045e0b98237022d2f8e02080c300d92f8677583b697bb10bc1db4bd9815602a42d7431985fe3af20aec15d04720c623cfc05902b61e7a10bc3650bc5060611e8217030207fa5eac30b028a406c3454bd18c320be43164bcf88ae18242f14bcb8c863bc25e3c5351e0d03ae14680eb05512e760158eb301d20f8a264c4f709912e6e185808f043d0e1e1bb838700552e26189833296e309e414e4aed87060f72555c30105492996277830514c929b60d283e694cb17a43854a5f8c0a046252ac71f0d5a2ec2529c3e50991293e2fe8f1c949711641dd4a218c7227b250ecf110e69285615a86570e4d280e27b84ca93e317cc140829f0ad20ad24f7c5f305020c3c79749ed8c020cfa284c5090e691f7618187dc936718044d5c63d067d268e0268090830b06140c385e2933f1894310861b052a178c0c38ef2932f0fe41ff84e309a1263e05d80c11ac5262e2fa863292130114036472f8e5e1c7238dc45f0e35240e275869588ae1a522dec1051b590ae6031849285630ac42de82b89177013c07948ad8c7618b2442c0a902dd220e12280b28acb04ec2b248818c0221f631d8f1290e314ec430c6070bc5214621682e2909f0a1c18482a686470bb41228322909b180c167833e907709e4369482389e2023c0a4480f8e6614c42e147f789d614aa3eec26906950fa616e83e88f3b067415246db8c7a18b236ac4e70c591b16273834889a3117c1f0439b87023c1a13dc39b10c213ac13d88810c761b5442785e5110a01c403a80811e2620ec2e7860308aa13f43ce84d10dea136c362439b84f622041cd88230c7209ec4408081093a20ea1cdc4ef0db60e6c3dac3830f4f0d243adc5dd1e0d1b8612283288dab1b54272861704f62204366c5e50fb90e6e13d88810c721fdc1cd87a709de208a1cdc7f70f6a1b343ad830b073609ec44085e50692))) (q (q (ReplayFast.packedGroup 6 0x244448e8ed98c72179476283198c320c62488c91d1d962442766c91d1d9710fc7624ec980a60e5a762c41f07f5244648e8cc912213af62788c3c9d6f164444b4ead8b3617d431849119d5a2444259858d113924362c8890c9d5f163c4ab4ead8992367c2598b2a9d53163c59144c9899209ac5cd4ea1924e16545dc4cc99a7a3322488c58d12213a7e2e285c90ad53a4e2c88b689d1f2a4c45fc591117d1c5e1da83e7071a1c5a476c8ed166a16545ae48ed91da163447843f39cf6084c198408585fe138c09083f3023e333c1f085dd0bc2153417983a7048a0e3404281fe9cff177c2a64e1f8a5a062c1f34d218c023d02665c5df1e0d247648e8ccb1a41260e30c89829a430fcc2718121023e333c1f085e105fe0bcc12281ff0036021601080851105260e17f811f1a4102160428e1e9223164448f489d8b22244244dc89b113a16544c14e7d82be0cd2050c2770141226e2c685911135361e2f88d86923b24746674e7b84fa0a7271ac5d51e31333e27282ff199d085e1b182169c5f163c2c888e499bf16442c7889499b7336c66f8cc305fe047c70fc0f3028d34861f085cb0c592cd62c6859111d924766658cdb1a42238e70f891d0b2a164c471491d923a165c59a4e25924e165c59e4e1f8b1e16342c888de9b4f2e9c6d2c5951229336e012802719b5348666f8d3d07f234e4775495d913a165c4ae4ccb9a42332a589c58f0b1a2c4a6d1c26b043534561358d149a570c4c6954b2b8b1e16345954da19af22ee26cfc58f0b1a2cda6cdcd3d07f1363e2cd86328243119c09083e09b13107c1fc4d878aee18324adc95b0b1e260a6bdcb130b1e2d726bcc593167935c6302856a9abf0d7421383f89a832dec69dc58d16ed332e17e861909ca047c1f08ccb0b96119c1b181fb0e161bdc1fc863f01563bac044816f0289348617e84e30992333a2cfc59f0e7134560d0821a9a0f16345d44c7f89422dea5b8c0050fdd25962c689648def186437b4b4d9d660d2251ec3031a0d222e759834907c60d5c074802a8f9b13b43e6483d86ae0d22381c4ed07161c0a3fcc0050ff91f361c483488de300143fd46d7800a1f3235bc0050ff11ac641e84f9111517060128027040a02c41ff451d821e1ada26cc027003a03ca264c6d709b210ac047830b1dfa07a41ef8d71087e170437886b11a82132451e851d0b1a33b45b08b51062217bc27b8651201a18d2264cb6909922d32358cd411a761ac45b346f19a8231fa2e0c6d709b210fc77e8b710b823504259858d0de117066a0843f16e2163477e8d3b0b822ea25b8cd151dfa2dc425984a109262dea5b8cd711abe0c2c0478d7116e207a41ef8d791a7629ac5d783111a423c5c3284d799a762f0a6afcd3b157d2dc60f48a5115522e8413f831105ca1b046af8b709a2b34ec21f8d1480f702c403d4d71811e0c2c278826f086a088c1ff80271176048c0a34d6f82be0cca456c5e51159358e230802a89b31b5c0fc84d89a9b12f421e8ad48de310fc250849316ed1ac62c68b5e8b8312742498b828a3b16345a544d99a9a10d401183fe89932d742788ced099210fc5aa44c989ee1bc438984c9021e17040a3814501c6057c14f86b109b21472378c6f109ae1c8439b87bf02b215dc4ec8d5516c5357e0c58d5b84d6088a6acc5f9062618ca6abc5f30c1935560e2856e9aa7038c08781469a2b34544b34d5181a605126a6c4352109352679286509a8f0c443df8f150ca1351678b84ce9a7718e421585b9047634ea6a1c1ef1e921efa699c43507fd10ae21582471a65350669c820501620ffc69ec36506ae3c1a69cc18702f60f9a699c20500520ffa698c4b3096e2bd2697cf270c6534b61c08bc68a6314c47874d2b8d5e3c82693c4a7097a2b42690c4530991345e23185e29a2b25f425989889a0b2ebc27b8b9e995316345564c978b8a18b2648c58d12f509b613682228db7179436d46d787e60fd464886d6947b163451e46d78dae023c18584e30c2e051c0a283e101be172c762870b0c7e32a464b816e99530c2c6548d0499230fd41f986d7011e0c2c08e8ca9040a341411d8c909a231adc7928bb0995300840bd827104451b5e047830b09c6185c08f81fb0dae05141f080df0b963b14654870b0c7e05ba687c5310b36162a686c31114c134260bd83a69a0f09a41114d05840a340e056802a8e170c0c3854ca9814e021c6544d0186223f423b8c0050ee133ee0d083b499f312c42598afe99eb12c42598b0899e306841f347eb800a1faa676ca9119d316345494ce58b1a2b9266ac5b50ad932ce25884b3093a2b9a654c02b192f0354648c19f044532365a8858d16a9320e806863298ff25942c6896697f312c4259895097ab001c6194bcf89d62f52238c3c908e1263e2f48bce8eff11543bf46d785fe1b5a115c0c1045501fe069807e8e37139466a463789c232ca2bac46d17f106de05f898e82b30c4c79c40bd89ca1c6a033c0710c2e01d46488efd191a01cc641901318fe41e464b85d70b9e15d2003c619004202b4102801f12423dbc02f813f017a036c03181b70046185c05783ff0372104c003806102b208a403381bd0a2e11f40a980031f6a3f1c31b832a84870a2465441fd848607f2661ccc319be0242670ccc50f75337e00d801d19b707fc05883f899ab047c1de4ccf823e332e1f085e11de5) (ReplayFast.packedGroup 6 0x203c1de8531010a2c1443188fe960b203c1de8531010a23fc2c88750901f203c1de8531010a18dc3f588fe901f0ef42988085101e12cc443c88711fd203e1de880e91ff0bfc1448979023606bc5fc8f0707ce0dec763480f8966164425888d28a6334e431b8f19077a33d476882ff0c6e0ef40428289035e333c08d810f0c3238bc27b8a0309ae1cdc75684b1101e14c4659480f89662c12298c5350bce181462885e308c214c21dec2ff0c323d8c407419b83360ef4763480f9a7218dc78c880f096223242c88aca901f203c2008d38901f100431b880f1e310ef661183bc901f12c42c78f0e8a630e4c76383a6877b00ac7ad80ad0652090a0d7c0ed035e0aa216cc63d05b23b6a14bc63705fe0a6c042880f0c7a336c298811f09ca0ef414b8ef51ea2006c01280f2852f139408f82ff0bc20a5c1dd842907f2007407980c48a6314c431b829b010a203c31e8cdb1ece38d404085971e32127447f4e358b1e14c631b829b010a203c7b3863d19b614c458a80811ed514c631e8cdb05fe38d4087824f1e7a38bc7688f191e3a164450184530bf209f429888e09edb01340a34f6b893a2c82407c08505fe186440788c789ca1b32407c085049e186417f80850d9a13c44638f670c6e3d147178ed11e323c742c7859109ee114c13e85f9117a23844078158918f3d9c46380848d631ac416948c78c6e0bfc30c86cd09e23d147178ed11e32231c78e845309ee09f42fc81590e661ab42e18e1f1cf51b8677986e105e53da62fa8ae29c6b38d44bc4f679a7202147b2c2ff0c323d8e27886cc9a1310a41fc4ccf9de60bcc1228d08877b047c2728ccf077935c629a8d709e7725e46658295052e0e1a042c0851c4a021479d84b31a7135c61d78d709e7718dc78c4f1d9e3a165c2c788a89e3b27342c888a09e333c642cb858f11e13c6658a859111ad257666f895c818b050c0a380c50121342668481ff1e2b006c01483929e03011c0f048618bce14d44304ed19e2a163c2c888da9407114c5014d399e323c02693c1a707692fe629c85371e75021627885e7187a02125acc4f1003a022c1c68d3292d312d425c8af6921b2d6425e8adc8a9b27e425889c2899324345cf42f58236047c29c85371dd63d8c79d4085810a0bfc2f384c906f60e344b482f51a4e0f9c2a685e117f213c417f840b028a3b4476a4d278bbe14e477a4c1f9a4e2a3a5fcc2ff017a117c5fc85d50c121b847794bf98c32178c6088f3285eb0bfc17982f5052a3d6a4b4c08509920e341c0837b023e046c4b48bf9032a1adc79d4bf98e2e307c1f349698a2602bc78e8eea928b25144a8897f096225a24a2cd3917f212f44a24d39929212dc4b14d27897a29c2449c9d3096e26f2264c2ff199618dc08f8ecf023613c42f386190992103c0458f07076a17742ef85d1183e1a22042c8930c6e021438dc4230a290216042871a8d6f1adc00285910e89224e44986370702302e69c8cb31a4e302a69ccf671eca34e27adcf5b1e753d9e5a08b5709562b4a7b2c4a1096e2b7a7aec2bb0add3c760ca87169a732bdc24f8b7c912710f4288889298172d1c2528ada92bf17bc2f985f11409224e31b84f10992103c0458f070ba214e429b8c0b1e7518de30c82ff09de1b3478e838f07060df427782ff0c6e0a2407882a903363cec00287ef0ff60bac25387ec8c6f18dc78e838307123d744af84bf1125257e260895e92f33bd469c8ef29127165c4494975897e12a44a3496b92d625e427a897492d713e427b896a9ec7144c60f4f5d92b2163c4be4f5b815a07fa4b6c4c1095e25b27a8c2ff1dea050c0a3801b02ce02427a4cf3305e53d1e25489009e770bfc799802b02363bd279bc4af09862b7a799c295052e00aa798c143028e03140b74d339a66103a48ac23b03fd18de277891508b218dc08f83bb08520d241c48f2f86ae0fe2717ce2f0b1e16444734e2f9252165c59f4915922a13bc17f86191e3a0e2426086cd1c4b38bc7124f258c0e071429a856c9e3b13bc3d34f159216165c5924c03980618ca73fc5390a6a2f82665cf071cfe0ed248acf151996245478cc5910b1e2372788c5710ada10bc15d4ccb853610f45b88cca922b0a6c43189151e22332e1c48ccb09de0bfc2f386190712103c0458f07076a17742e8854d02361a2278acf151e2f10a42894f15853620f266dc5e70631333e2728ccf010a336a788c597165d3b961ab83fc907b20f47728ec4907b1324772883c9e1f165c46848c79512165c4634f01965e165c48a4eff8b2a231a776c6191dd920f6276841f07fe0d8c41e4efb8c0e14f42f14ef789fa13dc5be4ef59de63bfc1794ef189da0e243d34eed851e263a774c05107293b9e0718f209dcb18dc2644ee18a7206541f34ecd88b213841a44d4d8c0a178a59ac58d1571272e2c789ca923b138422c891180a6013c1a044c9923a3324264472b9e9a043c39544c992222cd45ae84c90b2a23c259ac91d19922cd47668d4d0c72179427886f69dbf0b7413a81de9db3179430c828f0c06178a684cd0903fd2cd64888b349d9b24747624ea19e8e18326a6c91d19923b342c68d4c8c970c4c3254d4d92222c4c5af8d4d16a139f61288e7c9223247476c89109b4f3b745ca49119d9a244448e84c91992369a684c5391a11369e75084b31b4d132648e84c91d893b762c98b249223)) (q (ReplayFast.packedGroup 6 0x62c0d3839306aa15364a28ab1121a153437184f31f513f362f38f8107ce175c2ef85d10cee011c16f81e69f030c143208f8702ce03247e64ee384a209d47fd827504a20f9c6058ab1121a153460284f31dc53dbe7c08f6f083e1132395c3590c4618743958ff91f0e3f2c0538c4d0a6a21840e28fff034e0d547b34f85834e3e047c24fff8c0e15c27c2cf8518153fe613b872b1f020d64324874118151cae7fb861d0c463c0c1ac85e71ff23e1c7e580a7189a069c0ca82990e56302a7fdc18b0c972514558890d0c9615327fcc2771f0219247d44ff78bce2dc67ed802091271dc436b80050ffa1e3c5b883130dc609f428d86ae8a9b224c2a64c1398261faa7f6c53903320f9a7f3cfb71fce15b27f4c5df0ba2299a7f3c5ad040922ee0a4814501ba22ea7d6cf7707453dc67bb8f709def01440794b918526048a4b4cef712d22e42561cfad15853f967dd850c8cd70814054866a9e9300ac08d8f488a6318242984d2f862234bc5d84fe189822c427efc50b09a13d1e7a389169fbb3b140014fdb8c320bfc2864fd984120cc27ebc5970b2228ca457c8b90b1e22ba69ec2090ca1345e3028d169993332469e8d091fab0d647b78fd3883e366a7b2c31105cd047608e8f649fa308ec1004f5d9da23d727e6cfbb0c593f2e7c38bd90b713f060298f069f7b07b46884fbba04a051251dc3570055288e5118a27096e28ea511c4b314453ed61228204937b41440014893912612f44de46af8d5e0a727d9c43f0f813e5e12685ae876f10b41db492b9f2e24aa7d7c5f90df13eb6537830f14153ea62498c0a9f4f0c441994fa39dd611321fcc4e508ce04741fc8f9f9a120eea1fcc4e51ede0f841fc811d1dd515a673d85690df126f64dc89bd0966270a7c3cf870b713dae0f68f6a9f3b2c242c78acc943f181c7b385e29343268450f49918622264279bc4c11e6d288e25e8a229f372a541888a409f3302a41934f97978607b45374f938c12345a7c8c3e70bbe14dc29c82a91f1f039c0154f8385160a340154f6785223e0a469c061015a3d9a01cc04d007112c64698917096223ca7c6c45f1edd3e26465819a9f0f10942264f858c120e4c1aa84909f070a4c0154f81884611327bfc63f0a1a3d562dc8c1f9eaa000a5b9c4bb09822b4a5abc4ef08b20eec0958786943f287c18a89b492d313e45b9419b92d2066c5ab4a67864e0b0242bc3110c6a403417440eb81d60aa4145802a8f7329ac2cd8a668f6321ac42b84f510851eb63d687b9093a1ec2416c82d093a210a5cec4ef17391436275850c921b3e047bf890c932b0c4418989948a9b15344ed4ab1983e29f454a84b11561307e60f84b7096629d27c0cb0d16d612c45d94f7f896e12cc57c4f7d86220b92042c4b501092686189831113413de62838734915b13ac4564f77815605ba7bac4f1081d3dc609180949edf13941dc4f6b97620c446a44a5594aa1efa7b3c327057d3d9623383e09eb70c740594f1d9eb612e478e4f5b969212b456e4a8d951a12e47ad4a8d951a12b45384f5b894629ca78ec4a315d10e6600b802300be018c1cc83dc9d5b12ec78e4e359d5a38d2717ce2f0972128c5734f51887e0082465c4bb0986232a79ec4bb09862b6279dc4bb095e23a278ec4af16893c3e78784b709422332787c8e90956232a77acef5096e12845724ef595b212ac5a24ed18c0a15b2756c4b909462b9271acb45095a2b62717cb47095a2b6a480c8f3094624026d2c0050e89337e1aa83168d3310e434c4cdb83ca24240ef475f89e6056233ec0210c7e0bfc27586190cf90dbe1b7875e999f142c05e489d97fe18ca2cfc3130b3e35623afc36d159911062ca875e8867110421980b2901f13bc1f14505895e2dda010c5050042203c44e4ccb8b26236a4abc59312ad32ce2c988e699331904133834a992b18142f18c7d8a763252282c80f0a09314608f82f2901f1304407472b8c0a3262265c4530e3e1c743778eb50e56132a611c5e909de30f25fcc2d116b3190480b4b0585fe047c370496b8326068c015480f901e00844b589789497118429d8d4c92f3247c2c88bb8924f1654493496b8b2a203c493c58d124d17f62fc85fd16fd259e2b4829e913b22745d345058b1a369223ac1f708ea1412443c9e906262e4a431c08b18f920ee13e80e5053d20960878142901f00847b288e2900313bc339400d89ee0032371c1591e4e39ea358c27d0c7b3cd431bc83b053d143e214850e87cb13bc08f8a4a877b0d8401b42f5892a125c21685128487050c0a2804901e5021625f84a915a1008630c82ff004213941218084852f12e42518ade8487008408f82ff051225e2042c6cd0109066e25f8ada80430ef421e8d39077a10f40cd860b010a0ef431b8021101e12cc41240218c6e0bfc0cd860b010a0a240d783bd101e25e40108023021e3d6c121830d1da20a5c259882c852f13dc2598f4d10021ccc1f286ef0e25066e1de829705ea066c4be8863101d066e17a83bd052e18f41c08cdb16b2066c44380848c7b0bd471283bd0c6e0a5c31c80810d62203c4b3849d12e1066e31e819a85eb0ef421e86e283370bfc6658f07076a046c29b82f517f2066c4b582d28dc7389414b8cdf05fe0a24371480f85fe0a240d78bf91e763c1c40783e691ff10a41fd46e385b61b8a407c11b205d14c623085e2877b) (ReplayFast.packedGroup 6 0xe62371c18b081220cc15c84f30dc621aa3fcc18b000a1fbc08388670ff2217c2f882d70ef209f425d881f0706216c2bb8fc4900f018402f81e50ea309ac3a880050fde10f42cb88068ff31024419860517e6313a2d9c2cd17ed1026627847d020e219c031805f000a1fbc57680fc858b01842ef85d105890cfe270862c820f018c03082d309e6041c15c8833067e120c7164107820e0cfe16984f305721022083c1070ef20b6c030805f03ca018c71b8e330ab6217c2ff87f90b660cfa083cc2b0f2e257c16e87d7014e05bc3cb827d015a017c43583290bf20c4c37c8d771c461ad40838bfa92bf018c030805f03c638dc719818b10d6156c2fc885f0ad232bc3eb48af85020c3c15948938c8209bc2dc47f980c601842b7479d88fa03f4414849d10cd1cae0478f74835f0c240d746f389be3f7a08ec4e5023905560a581548d6f010c0364689860e1e7233bcf071dc20e1a323c3070c5918de0698ff48c4b093406980b28ae71bcc30645678c6e3e9a2a6c53514d90cd66988ad9097a2d52161c4f71e7109b6041826c80ff179c03f8309034a0f9c2ee85d70bbe174429b850d035e0aa407380f11cfe125c6098f9080ff025403f82a18616023c0d08d5a80ff025421f8095054213c4770802100fe0cd41c48195076a3c1c0c585dd0bbe17441a080e9005602b419382c311250cd619a86248a7314dc250c675188d0cd604a837b066a14d42a64393892e0edc24a433587ce062c04a802100fe0cd2161c2c3039a0b221c6cf671f250cd64a28ab1121a066c7c48f3d1ed6288a150c38d1a4d01fe27885e7060a190439d8ebf0c5a3c1c20584031f7601fc00140959dc2179c04a830b034209ac1da83e70446175c2ef85d10a6e0134041850d0cee3e8c00f8b9c834f181c0e28f108123030c04841958a6e0df47834189860a05ac3884179876a0f9c29b8392812b3b842f38179012a13bc0c48195178e14d41be81a708963ecc1508b9d00c2018c7ff856685430c140b58fe4834f0654626818b02f22f1c1be8535031213bc04a8ee10bce3e045ce806100c63ffc449419582f2062427780951dc2065431f85b90872069c78385dd0a6e0d042d780e91a05069e0ca80950c7e10e42dc817903123b841be85af015a2e720cacee10bce05e427780950d6e3f2c30d81891d6606541da8f070682177c2e880e90d1106560bc86b7054106261c78d26812b05e42778095178e313429a837d071e06540e581891e22174c1f180e91dd616d47ae41898b6a3b4204acff71fa202540d38539032a06fc1488188834f09dc7fb827504ca025419a89a302f213bc0d3863f071e0df42f384a101d211bc7758be11b3615cc09b812d0a560eec7c285168ae714347dd833b8676000a250cff704ea099404a8335034e05e464f85d30bba17841f381cb03ae299a19ac3b51e0e072c0eb8fe8834f02547fb8fd104ee05e4226838f06fa02bc7b381a7015e0a861be838f1739069e29c8195037e062204ac17909de1e9c15081d903ae08c42f384a10a1a069c0bc84ef0c7e06540c5827506fa025407481370a5613cc19a87f900550cd601587710dae0014371878e812b05e41be82a103b2075c11885e70942143413b81a7012218fc0ca818b04ca09d41288c9f0f0e117404a815f1dd615cc19a86d10d5a00ac3b880051cf61e3a2b9c6d702d1025604a85730e5512861508195034e09dc0bc84ef09423c1c2ee8537068203a47d144a18542062c13a8893032a069c0bc837d17390a86132827704ea05e41da83e7071e14e40e482df00da078a0bcc5e702f22f1c1da8f070bbe174429b82a10942191c31f85b9087216bc7cb90108c973f5c457464782f218965e38f070a6e153633a8c47181512862eb84a10cea062c2a6863f0b722f6421c85af0496159e16f8cda89430c14320850d1f950a860bc8f070ba2177c1da8ff704ea09940e581d714ce09d412881791e0e14dc2eb83b503162f1c2f3864b09d618fc28684a101c604dc295867509e6311c71a8e2f151a3c744af8c05054212bc2cd89e2894305e47838ff706b2349c5e383b5031614dc12882750c9618fc13b809104ca174425085671c6a38bc2c888ca8acf19d42918490894313ac12880950a561cac087867509e61dc436b86f1000a1e3c6238c05094105e67818ef70c4a179c7fb8ee3199218fc21c85b902f2191c7cb80030a1a0c142d781c11da600e47818359046607840c585670a461d0471a8e2f151a3c7446584af097625847b58a368acf13ac04a852b0246142c2b344a19dea3c3c2508fbd1485128625b84a115d1159e7128ef50b223c3a0bcc6250c7e3b8c01c84390b723fdc6648f0306b2179c77b823312ba0c9416f800303ca079c0bc824b0a960a642d785670bc52576182816b0d150a8631887330d5a0a844ae4f6f89e614aa771cf6f1dc618927b7c01700460e4a771c2650c7e1cac21c81688e5713ac088852a8c4b3c0c7fb83590e563b8c3238f6f1f9618947b880ab00723b4c1d1814502463f5438d8f858c12125a7b8cee31ede1cac1ac89a31f0a191c7e586250c36179c7c083e70bbe174433b80511f5a05227b7cee31fee09dc4d18f6e8c8f313429a81c51ffe069c3234f6f84ee0d647c2826504ee09d478183590bce0f9c2eb85df0ba219dc00b805101663dbc7b84ee38e56179c7718f811f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x17942f489450bce12c40c68b5f19f22ea22a1caf119f22b5219ac58d066911ae1aa849682d33b3c248411992e604642a185e909862dcc4b981190a86130c07185e70c5217a4419846b15aa0424085857715ae05a43458be317a505a621c8a370c4228744bf8168906725cc08c85430986179c2f4843f0722346c25d810915aa32942bb8ad7146e17242e28621143a20cc2dc4543946e179c31085e50bd2150c1e383d3079a066c21c844b087e0e4469b8bed00da2f8c00e867516a628744bf80b296a7038c314868a969b011c3074b2d8bce17a43074a418b96125a4bfc2650b71150e2f285e90bd62b6c0728950823325cc5a68119165a17142e686290c4217942f4844504ca16e4123824d04960bc42a18b5312fe2dac5208f9b05a20b024bfc5e50bd612d4072897e96a734a4119810b17d1150e2f385e50bd211ac2a18b5e948317942f489db16d60c545204b4d88922bb651b8aec965b12ec2f385e9088a2c142bb8b0f89822d42582c4c116a52bb621b80b2823317142e58118951b164c5964a6d86261e42533c5c50b960eac2118490946f17142e58a2380c6125a4b9c5e50bd217ac511897301ca2d1a511c4bb0bce17a45a1857d15a217a42f38b43087a164c5874a1d8b5a18da1b8c5ad0b7100fe01f837093c739dc71b82af1d15259e16b8b5892bf17a41858f22922f07ec17b464580361912480c1ab1899239e07182ea871b0e3401548e185be077a46fc4571f090cfe2f48617067d237627b8c3491b313bc5a640918082024246bc04b0f81231e4de8357000522f623684e7114301441a442e5862a0a0417242598d4a096244ac0dd01be0f82338c2cd0ce108d612386368377156c11a81ba90df2af450d8315136102de05b805690d7091c10242e388420b8a1cec4ed0739219e5ff8b8890bf0434606485b860a051212bc4e70a55089e105822704ad20e61ea8c92906b107c797483185020b9a406c07300e2374a2bfc029004e0a642c344279ce20abc743435d808603ca01bc42706ba00da08bc559022e1a5c23c857e8df30d5c68445ed80b2016c15b45c7860609a410d454d817e171c02b403380a600cc0d84095812a23642f688e5094e237425584451191025637c854d0bda2394464857d012a237a37cc5ed11ca1be4470857711be20342f688e508ae0e0c36284c111b91be647185ed11ca20c45e345ed8bda236444088dd0aa6153444a82d505ba228445e827d11ce0c4c31e80e301ca31ac46b45ed8bda128c46b45ed8aa6153444a883511ba18ec78985d30bda180c4738c9f1142038c13e82dd117a03dc4b386f8906b154c2a6889511ce3d14450827d05ba22f407b8313081120ce132827703a202cc2d5856c8a9b153447286390a9a239416d8eda8a9b153447085770af6237c4648ed710630e0c406482d8ade0f640f2481f85f60aa22a6c54d11c5205629d83b10ae1203625d88d6901303c442746318be2166c31845098a1218d2403c617118d200e07887868ff323cc25a89168f63130425d88ea8f5b3cec48042cb86020b2a3cec2750c8231342dc83b5084a16bc5ec824b03c2011c1ed806c85970b2c3384799860609bc32083468ad317e42b447918bf2287479c477b9b3e36823bbc68d0842124200ac6e5002905ce20c817286a7104c1a983a0829703640a5811486e30d3c1e0846b06e11d5e3cc86d08ea3138464d46e3860a1ac62f48f22881317dc50e894281fb1024083800500c6017c25380fd0fda1e441ee4409820e12a4083840910820b4c3ab8787096a206a204c4090f62210a204c01f002e03cc08384090eae0b4c3d884c11081102620486b108b23b3408384a705a61bc42d9cf1f070616cc40a46b185a61fbc4204409820e13e422c8ecd000a1d4478f877a815f041c20480af0c160b4c30186010f3a1d5c2ba87ad0f0e038c25488430eee1b8c35847ad815e180416987570ba620e427283e1021e1ca408386030aea146c204860b0f3a20b43d68ffd0d7e1b447d340af820e130405747ef8982041a057c409020e1e740b180ae8faf3c9c0f740af88121e742ea80af111e1ec4639884109e6144c3048b050f421f140ac87d197fe3e9a3d8c4a9020d1e7608387e305a618043f2877389f21f42371c7d106261e52179c11f05fe0bca204c4090ee61b8a3ccc6bf0f2d1dce08384a7000a1fb42e9806300be03f478f880307ba00143f683830ee51e5e13f82e68f230dfc3bdc3830ef3200c3b9c59310691b8e20486e307d21e744204757820e1ec427c84f710611d463f684f90ff91b8e2e280070c82309a2bac79509f21e8a204c4090aea180405786f10cba0ae440a85131d9a0e0c2d9c59310ed15d62048605015e00142ba87f50cba0ae440685131d9a0e0c2c9886e8aeb174c20485b30dc615d4385c4ed069115d620485b30aea315a371c5750c0217143718023002e01fc1ca46e3800a001c1c484ed0fe6165438587448aeb1824057865d057215d428980e31d9a0e0c371827d0ea220247a58d868ea313842e280070b26165c38587568dc71e442c987988b6702bc15c85131d9a1dc432e83830ee6164c3bd4409820e13043008399820e12d441442a38c1216ca083c2a30f2e10244198609020e219c60e84bb103d0a8e204883300c6018402f80050fde201c1ee8751087a07843fc87d70dc61de40d282a30aea) (q (ReplayFast.packedGroup 6 0x3d841604e2f845202fc77c854c8cd317a43344df188fa3cdc2548af69b7f01cc0378df0944717542f08a22870f36fc7f68386909f0b34427496b8bc2116c22e896b0dcd38b679b8ae7097e2df2241c483090a38ea70dc5d50bbe15b2699c08f1a651fe63fc8b370b2e247a3fcc5950ff1249e4938978812b16542c980948eaf043c3ab4e198bea13dc31a46158c2a0cca70bc1e905d136de18786bd1b6d374e4c88a2c9b870c446e1476581821d923abc75706653716187828113e20a7c35686d11a57040c199475f9a563c840af86ab0a563ad43af4d6d9ada041470d4d678206359a6e1c3331f7e1efa6dfcdbf1e0d3706530858d14d536fe37e81ad076936f60c8819f005536ee22b86c49b73057c7b74db7861e20c26dac4bb1fc127b616a89ec967f163459f4d0183aa0b2260ec0af18391f5e3eb8c30981b062c6804a19943230326d9c3110f2d06ee2ea85cd0bb617840dd4db18bbe17542ed85e1030a3f9a6d7c315128536b618a8f389b432bc42c68af487eb25a45d1422789c20fd205dc0bb044d0fe601283f884db0c1413648338c8620ca19fc641067d14ee302853a902b181440a4173890605ca406c06f101922f622b88bc9b130c247c8466b82f619aa6c1c2ff1e91329e2ff856c87f300641fc4c7d8c3e3eea445c4ef11150a5e14b8e2e93130a4477d498389ca260a287c4d30a1d013e0278f3e880f01341ab8407072925f62e98ca692e303bc0748c7c929f25c44c4894f098225f26bac30f17fd35ae78f85d31e81358e28382b292e3358c69089709ac7253c254897c9ac30c14139816706950c0e18188929aab03dc6aa4d5b82f621aa6aac315050210226a7c30b0d9932661c2834c97ff0a045274b418bee0c448108bff0c692096071882487030e0467d483389d620ca568c4e90ded1b562f486d4929f11144a78ad109862622569c389178d2b464408971088a12b44a74711849207ac17846478b1a3bfa312c1a1189a07c468a413d827a191a181c42506062d643128710852f130c25784bb15a10216042829715a612b45a0476580e61d92068c0d102dd1a7630b869c98bb396471481011b19092612481c8985f16344684bd589e61d42235c45705d60d24028846b0729185679682b28a2f0c444a142a384ce190420d424d849a145c34d8431049a353c61782a3060a145c64c8ff1023e3f2228bcd4f05460c140a48d4f18ba2f52151c24d1a9e30bc2188615064e0bfc08f811b0292145c3048d55002e018c60d82a301e535561268d4f185e0c9c08f869b1fe130be0a2885b185d353e27284eb1fe134c631c84789a530e041da4717804a00a478a8717072d2f463218bd09a4f0c3c18a8a7e81470f14051404b809e012c0a340a381460d4a06fc0df1ac534360f88f9705e10cfe181833e9a07119c2328ec6935326544d44cf98b2e164c4834ce792d22eca664c36507f932ee31f8eb88dab18fc36a4b258b2616345924cb3833e356a650c45708b6069a33bc6771dc21bf41c38d26993739ec7938d5898f70e2c63d4c738616050a62bc3af1aa9313e2c68ba0986b0b3433d453b8a760ec42b54be1875e2fba5eec307033a19c25a3cc85168e12ec2608b4097a7107c7ab4b0589762c125a3cc8516fa321425a8b4697230a3c5c84b2d965a38640858d74965b041407f8d6a8e9f217c596428d88ae1f32073c307051a039c3a746478bd6191a1cec37f07391c662e887188dcf0c2437349a38b2223e2484c2b5090a3ce240fc58d14b11f060f682e48dcb164c4e446b19a5a01fa34bc59512311a3e1bc834c811713bc045838b081d18de17f86190d6116f60d08c4c88370c141a34419880a1f0400e8d8887e3101c4d142bb8512207a08bc355057500b66d68117005a040c6d741bb830a081208bc5bd1ac100b601681d51b7100b608b8db31b86032c02f82331b7a0f34212802d1b7e0d3c1f88db51106091c6dd868d1b8236b420c82af03750fc66d98dc3005a36fc2ad8117046636f41e6805f0c6e09346dd8dad055e0fc434b86e5090e3282016c3d91b66045c6278db502ee370c11980cb121201b46d88bd3003a00b45ee8555045e1a3c20d8db9031e07745f041178466370c6d98dc51b7a0f3461a8db117a6045a627c42f0196017c65d4835880620d261ac1db1b71309e37587968337066c5b9c4c316e5304e2ca8cb2961f12ec5874ad784d62b5a502cd0d157121be4378a69061e2812606ca0115760c3c5314a19981a26bc18a8a18981b0c4c188899a933b21bc189831113392cb66c181051c412b0e42f8e5c9343268456149ad935a0c5450b48e5820a042c0868e168ff3164c47247b18f621fe20f9c0c103e52a8e55185590ab6353a551cce70aae3362524c04d1659266618883131331033e06786b693230c4c4c849e79492279c1878aa297f7165c46a4bf78bee3da25f9c3830ce5219e27387088cc3219c0ac447984d616e205bc02f0b0202dc23c86608acf09fc2b34be1841236da5e9cdb10a8e36f25c4c4df07752dae1898d948d3f0c0c34f42998052009c14c43f586f20fd42074b538c32185c5284ad7860e067410d489d862222747d34a378196242250ec5f31f8639ea4bfc5490b7e0a7208cc11901fe31da4b9c58d1e7925161268636906705ac29547778c4216e22b9c5f30ae51a2e51b85c50b961ddc05944b18bd6) (ReplayFast.packedGroup 6 0x130453a456789de018417580e301e213044a489f10206159a32cc87f12a60a0441488d3128a17cc19287e9095e29cc22b890308da36ec49d80e30cb23b523f4c63f0502220c3f482df1a32257c3fe84571b763b542798791020619823fec7fd050212bc46c88cc8fd303c43f48c9e910712bc5708457120611b46dd894b01c6220a4a9c82910fe234c4a289530982289a4a9c5f3095e289422b890308da36ec49a80e31daa09f432cc29f09e61964355494594fe25142608af8928b28b42578ae9120611b44a980e31b89134627284d091a725cc46948d9831a15a408186ae91a712ec56a488f8616222e04784f1028921fe43f89be91073b5427987d690ff16344e0483181ee0a0418a8831149d217e07b840890631ad43c886bf09e620c40878750832f03c427781968837190c0b5841a908712ec4dc4841820e1cba414c829134a20a46938a0c9053374c18789911389206e0c282028353257c01041978fd20f8a031c3070682018c22e845b0352065c01547fd92a212bc4a347fb95fe12bc57047f59cf63c840c580e30fdd005e14480168fe70c3c0b18beb17fd1fbe4118e7d01e5109e18584268fdb03c442745318bba3282002c0050a611fae0028cbc88cf0014233438d800a0e32027c005009d1fa6002896a8fc700146de4387800a0e1a3efc00512e11f2600289448607001418140a1800a02823e2c0051a051c5e002871681bf001406f47a3800a3252151c0050545184600286108f43001450f46fd800a1bf23cac00511b108d600282348cef001433b478f800a360a3c4c0051b111e060028a3a8ef300147ad4773800a2e723b8c0051f0510ce00284328d33001434c40eb800a03aa3b4c0051ecd1d3e0028f328e8f00144454745800a220a138c00504e11a4600286908d1b00143464653800a194a331c0050cc50446002811084cf001413340b3800a02ca015c00500551bc60028eb28dcf12ec56646d78bd63baa34dcf4513750e262c9838885730ae456345b3866207a41288b9a8aeb3d144df45499dc611062ca8c2e884f023c1104399800a1a6a194c329158e0e262c68aca86df163458443298b260ae62c78afc814f2b6c1b78afe80c337c4716405f86f21c2a003c00501da3e3a002c00507d2001413a800700be029a003c05f000a001c37885750bd20ca460e8c630571017e002806100be0b5c0f2432989861f8a162c643060a3eaa083c4f31065018e03182a881fb03c437385e107c502be43e85d3193d02b617f8c5a80c717841a0401f84fa17e41898d590e661cd42cf86ad0a0e1a8c15a4017833a1b9a002c017003e018c00b8005015a111437887f5097612bc3f58c3f0fd902b60838017015a041c26084b50952310a056c4c110fd018e002824f0fea11140574017803e001400b86391e26180403187fd088a0b6c07e4063815a005c31c8f130c060ca4300801f000a1b5c0318061015e11143c787ed062603dc7158e3b0ab638fa00bc2c5002e110402f80050ff6018413581e1033a11141cc8c1d01f90b16162806300be0f741c18017003e11141cc80af9e820b6c05742c5802e007c00286d70de20b6c61587fd0ee21e3c31c8d210f7a1fb40c58ec6802f005c22287ee802f005c00287ef095e12ec3f682c51b761faa162c005000e1fcc3f583890fd21fbc36a830b0b2e3692011c30f1fb23ac200bc5931b0e1c7c37f852f0aee150421383670a9216540c582c5000a008c00b83950e8a149613580f2884f001421387e9087e1fba213c06300be0f72162c2c5087a1d1a169ce351c79029e22280a6858b09ac62240f386161f7a053c0af00c603f46088492803f017c00f80170a4a029c23480f2814f14943b982d30dae029c02f82c50f0220a4447874f165a217c0b780e3026e04942b387c50b661e843708427144621022d9c06112fa16cc36244278dae02b415683130652109a162c52500be206c3a780ad058a0ab4194805f165a049409b815f0dae018c03084af0ed2306c2ea86e10f9204146ca82af1b191da602f884316d60c4c0828e30858b017c5968125026e038c0af86d70a4a018c16287690f46159c3c486e10bc2175424b84af0f290b16053877302de01844be82c511a61b1478f8eed070612bc3bc481b80be007c00b80f381e62cb2292c05f0e9e17ac1698007014e05bc18484eb103626ac292884093570b4c4d5881b094620a240dc0a702de13ac18485eb000e206c292c5250571206e4d584bb095e206a3e4c9ef1c620c4c3e449ab80be03c459647e581e20c241a685e1054d1dce16987730de215d40028063095e237c3f647e3895e1fb23b9c05f0e9e0b4c37880050f1e1b5c02f815f165a038c2ba80f10ee23c8435686d106660c4c3fe457589761faa213c427090e38c2169c9ab05a5109e0318061084d0b4e36b80ad014e018402f832907d6288408382d30aea05bc0b18c5d15860abc7104427884e38ea36bc7e50dae041c3b984c10fc51dce0838d210ee60b4a36bc4450dad3bae17d8cba90ef01447b64441888221da771cafd0b22233a497c28104fe24ba3d3c3831e26188c3d34ec781ee15a275fc6390f79387e13f86ad1762387c2e14eb98616086a74ccfb704353a1e32085b89bb701bc03a8dda9cff0bf417845319d660d021c6c531071938d624284871d31119e30b85e308ce11940154e3383fa))) (q (q (ReplayFast.packedGroup 6 0x8a42a6413d83861dca00bc67b032a112400b813d04ce15ba09ec307027915be0ca867b0c16005c13582f702da0c2c48088d30acf0644378880f01d21f8c0e1c3750f29005e17b861914ca19ec17b80170cf6065421b844903850bde2b382f6855316345b4413d84d606741118ad70bd622a47db8db107b215bc154907f0b6204f217bc67b061606540b6857708920bda2bbc26b0b7a068467d8d1503d60f6c0f042f7832a111417b85768b5b2ec473d899a8b5723840f5821a85ef065421b82f7032a111449143a98966129c5a242f7875e02cc2d685aa838709ac0b6860b016616b40e181f90b56386c47083a905ee046c3f149018616022465948d39d3223822bbc57711a612cc6bd48d396562e9a454ce9903c115de2bb88d290df2674437467b832a22a433d87b589de1ed2468c4bb13a5232621d88e2915323540ca48a788a6294a1eecd5f106a0f72416cbb70b1a2f023e4cb6509662eb20f3c7c9176d079613a81e703ca321c1258e86903f18141d78c1a854f179c619419395160c3c51a4007854e068c0c980068cf719ec22281948ee30bfc3a78c508cf7159c48e42a7861219ec15580ed0ee1001e18480070ee20a9a2d5c56f038615aa133c5ab04cd1e2613a8b59065616b40e1882c8547207c52b40ab815202ac0b3832b0545159e21e81948a7714ec453858d115114ee2c8859513f90cd63028be0832b0cd42f5819502da14ec261860b16e201fc2b341af8f120f9c2ef81ae8a7705b4288c30715ae067413581eb08871444111433589860cd40ca816d0c1614ec03f85670652182c277826b0bd230f40b68b9b03d60b7c2218cda8a77130c464897d1de20cd21bdc30b01e6088c0448178832b05b43058335098623440ca8901002e159a0cac8d109860cd42f481951322089e30c8c88832b130c19a88d1032a0ca419a88d1134a267c0ca826b0bd213bc37b830b011e03cc65981910ee6089c2d8853a832b13bc7f6837b032a1dca4d2c3351846267e46884c3132305b430585bd0acd26262c789b691a325f4261833515a623264c488c90b1e23424c4c5910b2e2b2a4bec4c30a9125161e38d988a232f8c0f0422786f2089c2078511107914ee4be819f08ae0bf4135816d0c1614ec4b587e30e9e0b7c4a28395068203743704945928a08824bec2fd04d605b4305822305be2f8c0f349678b32259a4b9c6ab0d663c122a1c591129d0cd63fd83350c1625cc4b8854292e712dc25e8b5d16a210fc58943358afa0cd44b8c43f0651254e2c685a4929b0cac4a2c0a90386336a2d5c5ab0e7524ee2d583b30add22f61858d148cef14d45f783551e2119c627586431e15198e0d2867088c70b44162c26905890d161a286630a5505b60b6844511790e3e184850c86f700641c7837b032a179c78385dd0bae17444a2416d82da22f477086770032118c1c186f101d20d32231c4631247182c5a3446382da22f433b8027087a182423183f905e9220e1688815902a220a0e3c6070b5a071c2b6491d9a7212cc78c48bd82da1fee305807e8fdb2fec567446b9a1220f21bdc3b507ce0e3c37e42b986f63c1a110c443086a02ca0b6c221088a0ae40b6846a8faf09ac644830b0c2e3b2c7bf446b8c16130c3fd42b985720884222835b887e1824273846a82db08840b6835b088a15dc2be84af15c50d6e11082b90fda15f42bb834b02da10fc48e844508da038c6dd84570c122c1c45e894d06aa0d6c2488eed09e61f5c515491d888a29e215cc2b9088a088236bc4af09762d0a2bdc6190dad0ae648e89230af6088421f82b8924705b448e8afb096e2d6a48ec57d02da15dc110843f0b262b2246ac43d11c5234e2c9858d16711f262ca858d124508861a587c911a615ec2f888d509822eac5568af10fda25ec28284ef04420bac52b80e3062207bc3558ba71d6a363a110c5e90c12088246ac7c9161d234e3e4816d09822e92110c4570c320bfc0d484ef05d619cc1cc80e906ea1dcc0278021133e061411047c98f9215dc0b684c1160a12bc5bc865d151922862c68b868f9305b42bb857d09822bca18dc4df0c590886095822085f30be418d8bf886971cec45082d104ea19043e48305069522861688883860a2d621b8c4570935099e320826706e202ca40ac31f0ad5178e2f485e30c3a0f8a373c399005515ae21b893a83f707ec10d4563864202ca139c4ef04e5123e2ee848f0ad50e6645083e282db234c0e2816d0c7e0e642b783b312a50e660b685ad0732234c46a816d0c1625c421f8f3d1626163c25b86e682db235446981c516e6115c2b18ed10ade0ecc050896b02d9158e46988d516e625c47f885ab08ae17a40e288150c2e24743c389890ed2220c2b18c4692e3115c303849492d7188c2dc496784a216e24a9c0a10b7122f645e83951b75247648e8ecd01423c024a2c04f0681235646983ad838a315c1d685ad1275234e4a288d50c16071427582970a62327c1a487df11a5251622288d4875b16ac1d6856e927711240594903953a23662c68a9e91ab12bc2608d4091a7069c1aa8ffe84e717740b6c7df07c500460b682d104e60042002c0e90009220e06f8d4c8f4711843d1487f8ace0dbe1b78afe8ffb165446a47e98602259a2b3c567098236822b3c5671066112c13a841b0ca61cea32cc6530b71159e414887f11a625144a986590ace) (ReplayFast.packedGroup 6 0xb6c28842fb94de282c0b186bd1d610aee1b4899913590a264438aa4833b03f433e82fb033a09ac11182bb051204ac37047b99b3e35e2344cd9f177115be67c8b228a23039c59a8abe8a1b143408681031aed14366c281051c450fe60808e3e87a309c40f043778fde281a124c2490add0a962ca8f88800f0c2400342498492365c1e58e9484930f441e18d9883db07b418a8313141d07b64c98311134d077e53081ed123d001e003843f0492001c2f582a50bb61432003c00705121a240104007800e0ddc0ce826b15ae3edc0ef437787f223541bb8ed687f31ee43448ad707f214423dcc0fd0aa601fc14545678f7229ba1b6c43d03350dae2c68b9e86d32974559830f13f50b5e16b89e686370074014846707f50c062fc86331ac61cd216bc9a9062a265450942cb85962d7c1b4836d166d0b2e1b5836d162d0a2e07389268483185c18d40cd819a088a07ec0fd087a0904124c19d034a238a120c2d706020b2c1208aab051609d43f481df0ace09221fac96919ce0fd427a8b8c8bc317542f0893085ef0d8424b4189817e028a07ec2d7031203f416b89b305ed1e8e6838bae827f053409f42f785ee066a337cefd092d0b662388c6d10cd068e68b87a3005503f616c87e50c820c040d1807f052e03c407e88cb07c5068e27787e509e20e440d287e509de13c41c882d71e060c040d1866e8fcb0b5c3f281890109232e2ec845b00a619a41ca47f580c23cdc3fa48c9820a38a22abc5570ab2156c74845579ce2155c73c486788e2319a421c4230a55207e5c18b9709fa2ef23fac4bf095a2df23f7c58d13fd0cae058832a8d0f36ec41a86868eb7116407583570775110e13581c508851c26305897c8b573d44471457b887a01fa113c271210202ca0fdc38700fd065e014826b0fc60bf40fd40eb88b23e7c3a840e781ce03ac25784c3097613044f289c113b227dc32e84e7139a2fcc2c989fc81d7130425d84c301ce03ac56c844516a903ae07580e70be6005c22b84ef032e0f8c4a780e318c103ae25d84af01ce17cc00b860b168a183438f86ad032e0b7c4a78f2101fe38da073c0e7098612ec07581951086163c21d89c681d7130426180e701d6089c146857b09ce2fcc4c4457b851a163c4e442278982130c25789bb0af6277a075c4c301ce03ac491865d0b1a272a075c58d01d5039e11380e70be6005c25d85ab0c1a1c7475a875b0e1216443f7475b89761d6a3f7c8cb11ea35642cd85991ae223ba3adc4af0b2223a2384c0e7044e19ee25d88ec8b5712ec11380e7117d089e113860b00fe039c25784c1044e15ec4d1828d1a7115ee1c1875b0d89089e26180e70b561c2411385f3002e19ec306871f095e039c2c686bf1212163c2bd8b1c8e13130426184af01ce1c242d5c5ab0a911c2647c8595060d089e2f980170cf6183438e8eb50e3e1ab426182270e1211b4071858d1e42252c4c3881f1ab2166c4c04709898612bc0738709119a16545704709844e039c4644227802e089a33dc4c3095e039c468858d14ee16ae32e88e2844f130433d84ed1655039e073894d044d15ce2c686d681cf089c0cb8b7301ce163458742278be6005c2d5860d0e3a1acc38f86ad09761c242b988670fde179c2d585f3002e183438f86ad0e4e13743848227098212ec4b187f50b1e36d23f7c0170b561c243f7486790ce24da2b9c5f30c1a1c743598281061e0ad4081857290cf12ec79080ff02123ebc4f78a428fdf12ec4b284bb0be6183439384dd0e3e1ab43f74709898617cc00b85ab0c1a1c74359871f0d5a13bc499870911ce219c41485730212040c79082b5050224d2473c5e909de1a5438448678706219c36280ef0bba1e540cc83a68e13130426184af0e12252456f88e71e411c265f987091dce25b2499c4ef0986005c305867b1266111443f4933802e13bc33d85e90d2919ee26085f30c1a1c7c356867b05d6038c7908c908cf713042578d3a8b5717cc00b84bb0b5624cc33d893d14222a5c7dc860d062a03fc50a467b8982130c257860b09de250433d897d888a01fa4a0c5ab0986182c43f8445128124ce13e8932928316ac27784c1095e17cc00b8941142e24bc54d82eb01c63ee233dca9b17e629d22d5c4c1097616ac33d8445151d16ae260860b061616ac2f48619191232a21c0c38100fd253627585eb033a322434a826b0c2e03cc1928fdc8b5706842de85aa92670a0449945ab84d616aa3f7ce7b1e42062c07187ef1625248e2c689be871f17ac1c740e781ce0e1a484c8fb1872291a469c593164123464608595153919be37e83e686bf0c5c1af83488a7314d429c41a98c3206a2247c605091d0fe62e68db081fb13bc07e40d381a619ba013c02707f11e2630e8c7c857314dc15c471780e2376a347c45b0d1d1bde2fb89088c4b0c2c31240a3806a028a378c01b0e2d1a2e069868a8d2b18fc37b467b8976130c53845779d463a9c1e28da88adf3a6c6ce83c51d2d159e5ac82750f122532155c60b161e16543d841a3834601441554505862a2ffa183c4c10a090bde2778694832b130446840eb895e2782031c38319f5005e0ca867b05ee005c18384ef01e2018c1c28375033a03aa133c3830769005e0ca867b002e0bdc21e843704ce0cfc44986411d8a1b8c7cb800284cf19ec135801705ee06540b6860b061624042b385aa8387)) (q (ReplayFast.packedGroup 6 0x147238cc30b0f7e370c188871f0e4e057c35f84dd11160cc4128810f1c2e2e6a161c1a104cd06b60b6872e833306640d682c2858f03cc6ad8b9a82831da4163413f827e05021c0c4f106161b341c045b38e32038c0f786ab0d5a3f3c36885b30ca11c66278808f0616208c0a3815f0ead1c26188808f0e121b4435686bf03de354c3cb47099f4e40840af8251111603cc0878c0c8e0707e410f469b8c820bd233bc2d10fb919b65df858f0b22163459d892507022ed231ec007129d14c621180b28a3f182c0b680ab05bd093664e824c8a2f34f4750446f9e4a039a22ecd4903dd0e4e07b8a4f0f22141c27986d31ade14aa1c5c5f905663de479c437d84fa0c4c31e432788ae1804400837d072509ce3e8851684270c9c1098a7319ca2b8403f837f04e623321c2c26903421c0a109c21315d109ce2c88ae4842709cc571838519ca2b8403f821319361a6a109c27317ee062c1c58c0304a2084c572858f01e62b12109c21311990e2e18989bb19ca2b847a2807e870b166c572437f85ba0c0a193c007128d09ce1398ce515c1044e0898b9a84e719dc29a8cf1137609cc57485f915ca16644668ff7144a1f0418a8c8284e7001c4a3827315ce005c1938ce515c23c9450e89ba864f2b940c58c4d064d09ce5728273064f1634570427395d232bc53985ff000e251c29a85bd1e4a15b446689bb036609f478286b50d5a39ec0c5818d189a2b82100c51f0a2506560ca89db096a27e20a4c05d00ea104c7d240dd8292051406e835c80a7005c025c2c10c0e012a026c0530099012e277804b06920b04298844508ae163411741a780420802025c2c1038a069c139856d1ffe0d5419385d908b21174298846f070a0f5c3b9844506fe13bc2f4866d03c20644010804a86ff150418588e2864f15042f482c104e607147ff832706aa0e543d083d7013d0c9e48088e2834f0b041398719038a17a40e387091ffe15b41bf838b06f210bc0d385311dda1e8419388c68e330b443208d250dc51c26385843d0a6119d608181051b15120e48a8f2885b319d416c43df8042402217dc32500050b4e47282d301fe04246b942d391ca359c6b4425b89060b4a052c619064a000c1ef80a505f6096a374c3250dd212b416b46e99ada042c07f8d768d7b03440a442bf9a52099a0e0c2d10d79004644180110e120c7c34c40118e120b4400882bf03821ba2384cf450fe919560b68654843b1f8c10e470381e6099a374c43901651b3e32086128d7b205403f46bb8b36253a33bc607178e071433b438d9e0e0f9c029838c8d272c0427b8aea8cfb0c2c4034679842e0ff220fc3a90279103e27780ef10ee0d321d4c0ef19310b960c68912832f07d4649840e8113065c015406997aa18d202ac089033e01a41c280ef00a90b0605580e6854b1ab435f844a800b06440cf80050fc502ae00380aa833b0ea416040ab802e02aa0b3c05f0ee502ae17280ab04de1a4c33c40ab854a0b9418280ab02ce19043348ec10e061c541bf806d04620ce4001841f118d02ae172843f0cfa0a9417280210cba0c1435d86410156067433446bb81de218a33ec60b045e164414042a585ca0a9433e82690d272e6c342c235112519f617282a5011e13c418288bb147919e604784f110b609bc3cc86931735198e2e78c96854b0b94331843d0549198e21f82e4889707bc412879685cb0b94320844b071e198c19f895f1d8a1ba4001444b84ea0b94320841b088a112c4af89011eb20672225cc1304ea106c18682e50c8219542cc86bb0dc50b962258663088a0b94137841b061a2102331c54111c5187e6f6855f1c11169e38e87271d6a13743198967066115be35a86ad0a8a39ea22dc5410f7106be270875a81d7138407541ab835606ba02fc45b00bd0d1638c87a68677185c77e833b000610b4289861b0c3a187c30c823f064e0cdc1a24511800e2382268d01b0291112e2c68593162a12d4597422f898208ba1c7c64103510a9630582a486ef15bc2ca8cca85eb0c1434e42678ff6099c1bb87fb0e12182c1f383870bba174401382f5168d0dde3fd82670e12247219ac1c506690db62728617054d0da613486ba83e310940f843098f3a039a17dc2d710520e7c43742418c7e0902172c4c309762b7216dc5a70cf10b360418d508097048c02540c58b0e0312161c6fd08cd0a061408f46818b05f4342404b80960312160cc7f16a90a1e5c58baf093a2d9a140c4c1095e23e2117c4af16f503b62788d32809b013480e400781da3d1400340ed81da0c240038bdd0cc6249a0e7c1cf045e01b2053c2cb014d077e5028bbc834b077c5dc40fd96be12d45d440f58c8a161c29f40df81be1252076c0ed17ba03f2076c0fd050e03b40d28c3481db03f407a880901d908be7cc82c081db03f4471816d0c160db4427838f01da112c21d819d80da027a0aac939000503f607e80e681eb03f416680e6800f001c0d281ae800f001c07e819d064a17ac184863f071e1a747658002800f03f400382db033a039c4d0836901ea2ecc17d81e915ae24aa07ac0fd000e0b6c07387a306d203f400382db033a039c4d0851106ee058c19986cf1d6a250c36985070da21afc2fc82811b6e198417288af0586356415a810f02aa13cc07a81150cfe3f8c117859b1a0a13445c5451181fa001c16d819d01ce37021b4c0fd000e) (ReplayFast.packedGroup 6 0x3441858b9109de050a0ddc5db0bd2322202fc0d1051e017c3438bce80bf0a44147830b203a0a4c02f87e304d60dd416f405f88ae13b402f412785220a3c185804c81a3176c4af85290c820a3c1858127026a0342093c623051e0c2c798812701a305bc06880a903750b7e335821e809301241858cb2819b2f8c066806c859b19cc31189ec850319d414041bb8376087a15ac42d0a9d0a066be810d1c4d09be0908328845f08bc16682b504de0c1c79b83830c16164467d8280845f08bc137c4c3088a09ba166c4af0b1a130c137822f0876234a15acead0ae6182c0908b4684df12bc109419b83de0a8a06ac6191a9e20f427288fe80c336ec0308ea5019e0f3c6d5406180c2066c22b870b1d4a01840cd845708d211f41378dab006a0354226864908223aac32d834f0dbe11cc1c4837281ab115c06a896b069109be067834c844f001c16f42158a4a062c4bf420d82da18320e7c58d004506ce1a28326835b0c2c1664045808a073a0bbc46105ed054e185822681fb2c3c07e40bd82da1efa011c54902a629dc011837f15fd008e0a98a7704de19040118a2905fa2c0457e80170f7e1c7c377863715aa05dc2e681ad017a2bc420d831d0d3106b638e8eb516023d34265830d05e62baa0bbc6410c6e2b5417e869d1d7a05dc57588a7158d05de7ed80bd15e1054e0a9832d02ee039c57f417782a626fc0118a2905fa18643668b01000e09ac698894b0b32326c0c58329081a088a0a9c17714ee3d140a9417780460be451441539602008c5148aff0bde05b430681ad0e3e1c7418686ef1d6a2f9c08781530c7e2bc457e8b010652021c5758693099a160c46e4153804628a40d6830d17ce043c58085ef02da183438f86ef05fa186419482f1010e19a45788aeb14062b52011c3eb042a15d45808315004629dc0a986ab1762062c0bb86b50d7e19440f485c71dc505de0a986ab1762062c0118a7716020c542fc821504fe06ca0a9cb01062a1acc0a98bff0425054e0118a771e360852011cb01062a17e413f87f1004618cc0ac841d07f21aac35686b31f9e1b4415a82b31d623d948108fa702a605dc114820d0b0a1d921fcc02316020564790883b01c62b5427782eb042613f44188aea80472c0415682e10e661ce435686bf09ba16b475890210316008c1fc41b3856606cc76f421596022bfc2f782e110fe05b4306871f0d7e29540c5840114ee152432085c703d21944186821488032c0457f85ef05c221fc0b6860d0e4e137438f86bf14aa062c1888d472042145c1fcc1e904a23ae446740bd960213e410984f3017a1a4a1f5c00712950bc60d68b01062228a4186828f0a920bfc17881f915fa163c2198ac6835b2c040d683eb12e22bc21f5c4f3094e1a4c05e8212842b0b4434f41f1842a07c42dc43e79126109431243a583423afa1acc359129e16342c7897b054225621cec7b500fd0d662a1889886a3115c20f426185fa098438142a385460d641ce835114b50e761ac82bf03420e721d0c2d106050e7645a859114b10d661ac8a5b144e12b46908a4486b3130c5134351868a348405d84a314890cf631c85e51d850b4e30f8e14850f2ff46a583c51a7d098e44f80e511e5096e2bf8ee882e70be405541218bce05cc120843f0c7e0484222843900fe366c12d8b89025a1ef41f581db05a5096e22c835883631de42b180e6834737946f0848b1b8d06767e083e682e705cc31f81210fed05ce2228d35110201fa0b8c94f0b362632090c44500fe05c4293863f1e26198c12784391e120fac44084450a46179c2e7833d18f216e43018f9703b63c1c41c8fdb026e05cc12d8121042505ce374882882e318fc3de897c82af17d4601412182420f4c1e48e9a824325146ce408d82f6022202fc05f0dcd021e21f80870041022624181fe810f138c17e8617024218b4044808d04d6173417e821f1cfe021c32c41218c42023c0b8408d83f20882044c15709c604841dc85cb08ca05c4046808882e3138c17e86170b6e1c0c1104157800e20f20a3c3af0c0a126c63885e10bb217740d1413b97c6037209cc2a10585042e278830b011e051c213401d805200740d840db833a0a1a06bcd9d07f2398a069c3110ca902ee05d88eb16aa32342c782a1162102ee2c88b5481230bb47da407d84fa25cc790403f802e19b200ac0151192363200ac0150122387200ac7571cb200fc2918e750a4e08cc73780cf008604941ec843b000e3914738815702e6005436f835d09b23dcc06b889507fa131c08a403f846639bc01f8de70eae39640488e1d019e010c1df83d9000e39dc738834f024a391400a835d01ae38a40a9848700fa131408e811501a61a3433f8683065a098c7d08f7b1cda0e9405d8557048e39aa03ececf0926154c5a340158eae39640928e451cde0d3c02e803f1bce00ec037813d10023b340b8807d1cea38a40b980db0029024607f8e28807f1d5c72c8cd3026a049c09d81391c3a14840488401080a102c7398e6f06a2042c6c68be3077e0f641ce8e71082600fc36c8f310dba1b6c64283a082171d5c72c8135021502463ab8e59026a38743ad85210eae39640938135027204ec04883031e6114863ab8e59027233446698520898f131c739410b821638723adc10b1b191d5e0818e288e5f3154629862c86cf0d9c395451d802e28720a3c14703d2)))) (q (q (q (ReplayFast.packedGroup 6 0x163440940e98b1e164c43940d58c72023c038807500e606ac06a8e4904321ef2070c8190b1e2232068c30b100e0314033863912be023c038807501a21f2c42c8819105e133c37a859309b621ec66281ab0f0903461858807018a019c31c895f011e034407088050b1e214a070c63900e201d438984f70dea135c26d873701c21ea46628dad0ede21343c640e180e201d438984d70e6e1bd426d84f700e61d8c0ac8f450f150346038807500e61f6442482a3017635143b140c58c720312066c3f70c02038424d40c582660c2c2f280790c590196032830b00f222b2061cdeb1c26157c70340918b82048a03cc07500de01cc30c861700ce024460b8079185102460338bbb0c2e1864047904d0122081400180b107f5019603a806f00e601940339007209501960308007088a019439e8597087e1dd2032c065115902d639f809f8bf2215a032c2ff013e220417f863b016a01943d984ad0f55019603280e3015d027e07280650e86048404f40b58f9e20743d78cc50d82141c6ba8f430f25027e072859500ca1eea030c3e900c101e62e0892080c32224030858d10f10186090806080c71644444406180c2018c1f4885500e201d40038783096a20ac44887130dea136c662838f0f8d01963758cc480c70fa430b84e511121634153887880c30fa4434404f83360d62026c61905f5012663584570e2a0c2c01d84ef009a103c030804f01e203a4071802b000a011436a822701ce018c032804906aa125c2ea86e080cb0c944d08d9507a63a2a031ca7d161a2bdc4e1837d12a10186777806d01860512027c03b000a115c30b85cf092e19bc0018f590d6e125419d865318b100ae015861b010100ae40084ef05d6001422b8601092e0d5407483ed06160134207803b0bd200ac024804f030a109c12d8c4d036501361358c6b01d20134078812b01de043c002830b0bd2017c10f822300560c8c0c580610c3618fc31c822700ca322c41e806280cb31ac095830b044603a402f821f009a0014030803b040e18e4113863f0c36062c19180ef01d200ac07881250256043c2f4806305de292c388801500ca2f6466d406581ce089c032809f1c7239841578078813f039c33682270ab2397c11389e300f326d40b189f880cb016c7188dfd1d123a0c72e8e8d029a01bc05c82291581018e07381e9053221ac4d08a4b02863a32030c92112bd013627785e9067e30f4091403b809a00ec022405fa06e088a026c30b00761b54690804d10020e0c003800508ae203c07180e7130a2ae44ff8ba906fa2ef2026cd210cba116c00280e6809300ac3a789168077001430c865d0c2e18743398ee500060c94195845714be3e5c1b44005809200140c88350800b0124002803b008b19044af403b8c360b4433b8a3704610016026804900c6017c30484570bd2011408981d7000a031430d8789080e3d52002c0450092049c031804d03ae001430c861b013e05b433685b9058e03d2002c5e909de182402f812700c601240268005042e1cac08885e909de182402f8049000a0d8401d842306e100ee23e85e909de182402f812700c6012402281130616001410b81d703b60d84066872b1b76257c2d88457069a07340c882ad040e113405a8083035a034410f806105c20f940488201065209242bb815d047218bc20e86c70d961b247d8847b0d4e16a403282d31d0a00ec03c4113808a0134024806300be182422b85e90226031430d81d70b7220d460f4113808a13bc024805f0c12115c2f48dbb069a22147bb8135000a075c0a0821706ca044c18d41418e560e8a022c04900c6115c27789110bd2182402f804502fa01340628794822305b433680f58d1215e47ce40cd9cd2362c7328e670312396a022c619008a08c204fcd2503b6027a026c049033e01342f486090092115c0be816708ae017c2f4804d10e218240248063072a13bc1a080e9009d013646f861d08ae0ec41d9834908ae012430e891100c60e544de8617009a144c22b80490c3a24442eb805f0c12178c0c880de809b10cc11f824517350126024880106ea115c1d48c6b01d200ac0df845700922004026874107560f5c1e8404d809a097c088404d88ae0124026865d18d620041ba83a901d200ac2f486090df205540c28eb8809b0134024805f131e0d440c182691f290136024865d08ae185c30e83491dca000c136831f01660eac7c2404980920c2c2214049809a0c2c22b85e90c120334024868f00c6017c4c7853f030a368a066c04908ae013463d830b028101360248457069a018c02f830b0c8a03d430c804d019903d630485e901ea263a024c04902e2017c0b4898f0616018c0bb805f02d2263c0b8853d094105de221853e82e3017c0b486090bd205da0b4c16908ae18741a441698616018c02f860908ae125c3918355085a0edc1ca81690c2e0cec4de821b048a10cc28941698fbe263a0a0c6190199018e02f8141131e018c29c41418bae33c2093c609024e186c789412789de0b5402f86090bd20b342c3898f05d6115c1cc830b01d20fa4015817f030a060c0a0821b0cca08fc095866680bf049c02f829101de1e52066c26b019a22a2093c05f0e59034613582de80bf06ec09382910526017c015835506f2182422b80d1025606bc0b440d18526017c09382910f022d5c06841438cda159c688817081a3) (ReplayFast.packedGroup 6 0xcb4073822f0966001441340658016018c19680e700ca1c7c0484065800e1bbc35f84e900ce01c403a80650b2a021c3ae88530d2a133c2f4882680cf01bc033807100e62234031800b065a039c05e871f0d7e1d8c3e186ef10e601d40908087196e2192037c00b00c60cb4073806700e201cc44680bd0e3e1afc3b187c3051e1bbc43985e7002e01d4133812110ca1c4c429811f015a009c5b88e4d057a0662033c00b00c60cb407380670e1a1c8405e820d10f617c4117827b00de002c696828d0ffe12dc417406780ce09ec03c809b00df002c031832d01ce181c00b807500de01cc2f38535189a071c0448619051e01ec33c8e811c1e086435040898016005c03a8073116e3f4c740407b8c2e14d40ce8bc7189a179c0058063065a039c303801700ea01cc14788610b0e119c3e2846b02f63a0203cc00b00c60cb4073806704f6182c03c852d0b7616fc106871f0d7e1bbc358806300e201d4039887b1efa1eec043884b099e1dfc4108eed106d01e60058063065a039c033827b00ea01cc2c585910b3201ec43d875900f21c7c05e407980f2018c038807500e61afc37787630f760bf4043884b099e1c4c41086d510b901ee0058063065a11ba033c07500e6343c43d85910b1e1d9c150881880c7002c033807b002e018c0448d570f35018e005806700c602ac2c68091817a2232044c00b00ce02f443d807b8016005c031800b0272024439d806f00e601ec46b86a91bed01ee031873b084a3b840058641027201ec03a807305720ffc0448e808123002c03a806f002e099c1da84030072383a03dc06700c6002c03d80bd01220db443d40918b2a0b44181876680f7019c031800b01560db43cd85f3002e1834005406780c61c7c033807b000e1afc048809d0d7e026204ec17300150246320800b00e201d403780730122021c272811f187a30244c185cd191e320421482f3198606c410c826c8137163c405407b8e3e001c37786bf00f6024404cc58d00c90246670877c80f7002c0b986190c8201c403a884b099e1b8c410406780ce002c09c8ff680cf1c7c033800b0c160702033c5e70dde1afc038807500ce1f2c320812105461c4c17a87b680cf001c66280710ed63ff43c24065929e33143e1406380c6048403287da80c7018c3ec40658b1a1f82031c4c10015018604387f88017002c444800b00c601843b040638016018a030c58d10f20a842c7881680170184032800a8057039405d400b80160084033802b05aa01c403a806f1a3e37fc04d8e4a80cf00ac005807100ea01bc026832500ce01ec3e5878b062639447018131026618e437d8f6311c501ee0158067064a0134038807500de01ec3d2830f1ca2380c09881330c721bec06a407b8056019c192804d00e201d403783111ca2026c701406780e201d43d487e70fb21e3418a8ffd0d86136c26b87390e263ce46d787d509e63e343e9402b80e200ac27980671e8a01ec3d4878d1ffa40346d6407b800e3d14033802b09e601c4039807b0eda027c3b5407b801600ac27980671e8a01ec04882a30f16058c330409180e201cc42b8d110bea17e40c5818d04f631343cd407b80e201cc05a874280cf00ac645886d1e8a1f2c3f380670bca01c403783250f4a0c3c6eb86390aca058c721402b80e6024403d802b00de37d40998cfd013101ee005809d00f61d4c27c8d210e9501ee03d800b013a13e431c8591010220fa04ec7670b22223204dc13301310246015800b0bca01bc80381fd1d761c3c04884d51036180430185ff006e09ec04d80c3013a02a46f4855f1c0102a631787e70f960c3c3d2409d9c0a382c6e7848b05ad026e005809109ca401c04cc1310d9900ae005802b1d76002c01581fd00e201bc0d383df040602a40588029030e265c653827b006e026c04c809d0abe10646e840998406061c7b0807100de377c729809907e203441d384f901a9027610181871ec201c40378dd91c9e0fc431783a701a9026e72b8e470abe3952015c00b005502663a9807b8b222192015c4191019002e03d80c5005601bc03a80731be603840058e031f321d12005c075005601bc06280f11c22033433e80e11b9a03a4706800b013a026404d80ef0c5e11f43f387cb10320c3c07c858f05b503c669080c500de01d401580e11ea6380c6e680e91c1a121406840cd80ea00ac03780c518520cf203dc67d01c20314015871700ea01bc039807b1be500ae07480e10cfa031401580f1061601bc0398c171ea637bc7b1807300de20346e48df507ee03346df848b01a103c606280e1061603c4813821e81e301bc06280731bf203a46fa880d182e038433e830b1bde03bc7b180cc8057038433e842b0e1e024407480e10cfa0314038807500de37746ef8dd701de18bc01587e70f962164417830f099e1e9437a84db1baa3314167878481df18bc068886d09ea2162074c67d1d9d038618586191ec6038433e8ec481c3031403780e9005a01d40708f7701dd0386062806f00ea1c5c0398df305da380c30c867d0616144c70686cd04e203840948dfb1bc60cbc3ea84f70fb103be0848de281d3186406280e901de1c5a074c6190cfa031418580e907f633241fe83631db23cac0778145194613bc26c40ef825e353a074cf7707f5035643d858d111903463e9884506221eca062c0c5011e034406a80e91016)) (q (ReplayFast.packedGroup 6 0x8c0808117003a11f402881190e5d01de08c8c408073312c2ad8c3a803b179c2f483d50c1d00562da8039002a074c0e88be4802b01dc050801505c601dc00e80a10046179c2f280c7154609ac336857d1235031e08880c70072005c5fe40c780ee00e405080150bca19b417180ee80ef17242e2856d1d3e005405080390c4e179c2f285e903a6072c6008bfd17ae005c03b81970722029c5f64077802e00e400a80a103ea2fd42f385e5149206045f68bdf0a8e16245dc4039807202843138015018e065c03b826b0235031e2f3826b11c500e6050802300720f246a5403981420f4c011401d8142008c00a85e70b9217142f485eb040e00e400e81d91d92072c7888317021900e61038015018e03e401c883902362fb4050802302470f345fe411b8142005401c8839004604061e983cf1a7d00e607c80a10046040401c810d850e043463a8bf0821b0f0c1e58bec820330b461283cb178903e60e981dd01f217142e485710bca040469140f983a6028400a85c90b8a335417140c7818e081c08680f90235044e1e68d1a81f30284011811301f20f3469b411b821a352c089c23b01420054327802903fd04360508023021a0f2c1e280f91a7d04360868bfd02230774691410d81420f1c01140f9847602842f486f103fd031e03b80a10046005431385e70b9217142f285e9018e0e440cb80f9021a0f2c08881d30ae2040600b81010cd904465ef820f17ad031e03b80a10046005431380c70222065c1e080f8822302842f385e50bd2029c00b810d998e083c67f40f99982083c67b40c7997e083c67940a184ca15aa00ac2750bce179400a826b0515005600a81c512760282062c5e70bd20aaa00ac0f9018a179413281dd018e348c68e8015007f156c01f40f9818a179407c866d021a338c13280c71a96157c2da8d5c821b03142f280f90cda099406381018b6a2a8a07cc0f9002e331c0eb8d2281f3031413a82650316078c315816d17fa1a2c0868cac81e3014430740ef97b62fc42af8c00818b074c0e5823d04d6074413b80ef03922f9469180c507a6111401140ef8bd200a40508a67086a008c78a82d8818b32e4691816d15da12c205bc4f701e1027618986b5149d008e011824f0139008e05b8023018a163458140c581de03141bf809c818b02740428023018a03d62c6863c818b03d407c80ef013a021469880230b3216344e080c514f503e658580b7039d03d67a2809c81e3114c28440ef813a02142a440c58626262c39987350e721ab428384dd1e423ebc07d8332816f021404ec09d016e01fc01140b7816e11042c68af5018a12cc56c40c58582001425382128173370c0af8311089502de03f836e812f12dc062408d860a134442d4085810a0484690871a810b021431c87bd03ae3b6a042c6390b7210941d281210f7a093c69083e91e263b6c0ed85d30ba23c1c01c8ed3011a3e5c5ec85af106a05bc11280971f0e1f3404240978c1615041df850d0502160438384ff0dba1a9404b80b70456372c0808d64816f068c6f083531bc5025e2c084ff0d4a02dc05c8d7f1b0206dc04b40b98d4a053c11580b91b2605246c840c9800e018a058c0631fda048406485150162081445e40c9874a068403180c907ce22f41358fb70a2103260d083b50616018c002826b11520f6c1bd406380c622f40d081f90846054a031c0630192179c7f6828f0c320e342ee872281930f9c2de83a5117a09ac0d081eb0a21018e67880630a6e3fb4480878e80c70f9c0318f2b019203bc00c83871e8601fa077c063019204840d48619070214d405882fd0bbe1bf408d8ef303e215ac0bc40c980c618e421b807e80c70bf42ef85350ba2177441e86191fda0f9c09085e71a1a0ef407786230c720ee413880630642158c2b580c90446152c1a48c0a80c7039c388806281df14d417e85df1a1a11e2074c59b01a503860438f171079009e30b8381004e07ea06ac0e111422e0415080d511f9038658f858f170d03562c88b8681a33a7428d8e62819b3a3c0688a95019a2ac403c8cec81a333a45488a93074a22fa066c12119d9031625e80ba809708bc062843f01a203540b687bf019a0314090804b065212dc154404b82da012a06ac0c5024205b43df8023096e0d6c5b040d1888a0312066c0c5024208342f8816d0f7e20b2062c22f02da1efc0628005019a0a3406884bd1232165c59940d1841a17c40b687bf01a213045d640d182da0314066828d000a1efc19a87ec819b0314002816d041a17c43df80cd097a03441d681e681a31ff401140cd8d2e2eaa062c16d041a17c43df860b121a1f241d78a5f0926117c7f8848e8017002c23a40c380161e7a009c00b002502f600581f6816b002c20b40ad80161542054c00b1f15027e0058f5e813b10fc137409b9186058c48240999646163c5ca40918b262a0a044c00712ad01ee2c88b9480f3068415f407580f62e8c03c8aef01120d145cc8d6b00e9022603d8ba3169e128c6908b7480f701ec4878591174101ee6278b990542313c1618b9880f3130c25f84ad17462e4c4408b7480eb164c594407380e6083c1088cea80e732c41058cb480e3188431483470c5501be090877a80cf023c4ae406581c6042a031c3f5180e19b2005c0670016018c2c9881280c71634033400b80ce163403380650b2a21943ae800b00c6) (ReplayFast.packedGroup 6 0x220447b405f80ea00cc01888a5062609f4016863b09d60e4a019c047002a00b431d84eb00ea0a6c019805f06321634035405f964a00ce03a80330131002e005831306fa3cd4369850701fe3eba005c313108e02ec251883b01ca1aac356807d1d6a1b446ac815906620ccc11b8151083a03040054051810a2e3a019c30b005a18ec275870900662932023c085005900c67a2802d80ea00c402380e700a21644028805f00ee01c40368a4d054200b2036c07100be011c025871f0d5a01ec5d8818b0a4a099c036407b80e2001c02f805112ee0a84757407780be0144170858d005a01ce0478261044101c62c6805080bf005402f8b711165017e01888c3008e05b46e1804b0e4e137481080c10e9a1c7475a8c3102a2034c11680510b3a02a2028c05f00a2011c025872709ba1c7475a872509321c7c35f86ad02da0ab42f78031155229444858dc32042034c618815104a6095420e800700e2253c1048bb080bf00540288b70807f2ec413f803e80a301445ca805f09de01440188edd000e010c554806b86162944384894e8087005421e80071fb60384395808b06f2010a02fc01500be2d4c6448051008e012c38f86ad0dfe05b40358b95000e01cc4a780e106ce0852039c047054612cc51c406b80a2369a02fc05100d6001c02f407186223df417485bf050a0a0c08a86830d0211dc05680bd0b4a01742b0406b8616011c025871f0d5a2ec40c585250062011c0358091154d01ae025871f0d7e1ab40b685ef062202e431185a680bf0144023816d006225dc49f871912ad014609c8046806301d4003803100a2017c4bb8a4d00d601b60238017172a1efc6a18a550e3e038c0c586bf02163aa2035c03100be241c018807b00bf011c02bc34b015501460238173002a014410382e100622e5475e802c80a300540188ebd06ed00c6090804700ea005c1c2802100621e7403f818b0d9e29543254031808e0e140038030808f011c593858f173d011e1b58b9705421322021c015011e0bfc30c84f1008616dc02f404381da1dcc1cb404186261aac3568eb50da205646dc8332807f1c9c26e871f0d7e3e9c81081f31ef900e604289ea806b03040544033802a2b42018ceb7129d00be0428b6e805b163c46d8a3101922c8a009c47b08ee004c061805b05610076060801b82a202a200ac101003a00bc0ed8015023211f40394015803a005431386290bca17a42f58031044600b406e801b0f5a08d4028401b8036007431485eb0bd201ac01781d506ba00940218015044617142e685e501be194c3f582c900a218ac20d87b0805b005431480310446006c2f285e9005a11143d840318bca006c2f385e9006200d401c8033186e151c22280fc8067007402086270b8a18842f285e90bd604d41ae80250066037c2958b468073189c31486210e5e04d4656810318ed00d66248135194a040c637403184660072016c015186e3104108802c803700d4018802f003a005431485e50bd217ac06581db1dde01b45f1801b008e088c01c826300a2091c0ff4039802a18a411186270bce18842f2872f186e3104624802d0a8e084448f4031807e00bc00e86270c52188402b8031088a033c01180390e5d00c601f802f003a00c40ed80150b8a18a42f285e90b962d1c06284910446086c21782470d21015e00e85e70b8a17a42f585cb0a3e130c36b864d004500fe017801d0062076c06580150c521fac10d8523018900c60198030807312ac08c4035803a189c31485e90bd604ea019c02f003a00542e285cd049a34040384031806217a42e285e50b9612545a340318c4e1884295402f805e00c400e85c50bca17a42e58b4707b2125a018cd23004600c41e38d1c8063008c089801d0bce17a45a6402f8bce17942f48445087e008c69183911a36005c165401d805e007431385cb087a00c41ee83ba8063005400e84450c4216e47f880a0805f00c4050802f09a63b2c28740318b8a015c520402f805e007405080150c4216e422487ea805f015c2e485c501e215c42f2802f17e22f6c01f8bfc805f18a400e805701e202840808431077e005431385e70c4217a42f5802f0892111421e8531044a145423e81e10066081c10f812b006a15340188c3b0e5e00e47174035802a01da017c0570b9217140788571005e00542f280351a16344c01f8ccc806b007422280a10e3611f402b80f1017e02cc66c8cd701463372017c031006a00bc624812b184102ce00e843d077e179c0e1820711c5015e00a8057014210b400e85c50b9a18842f285e90b7211142248611179a2fa40788bdb05920abc0ca4057803a0f5407c801500ae04146324057806a0284216801d0892005431085b90c220efc05f80570cbe02cc06340f1802a188400e85b90496112429880a081670054310801d0b72092c22480a1085a02ca063c0c7020a317a063c5cd0b8a0b247bd80bf0452097419681050c5631a200ec01d01e2031c21f810c803b008c00e80c681e317142f485e51816172c01180c7092e00761e9801c818f008c063812317d9031e2f385c50bca17a42e58391087e302c063849701e22f22086c0230bce17a41c88470820300543bb40f9820a31ba077c16d0581031e2f285e9181611f408c40a18b8a172c24a80738bca17a45a38445052d014600a80731832303c1048c14803b108431386290c42))) (q (q (ReplayFast.packedGroup 6 0x4202bc00500dd0156002866c80a700143bd4051800a2c5a027c0051679012e0028b30808f001455f4045800a2d9a01fc005175d00f60028a6a806700145e14003800a00cc32083e70006017c3bd4033800a249c002864100fe184c712402d800a3892014c5790045005e0028926801b11640054005801a001400b803b045d005e46a807b000b001409c8016800b0014222800c800b00145874017802e00a433d82ad0612062c28e4017802e00f425d802d1d2623d2016c04b0cf600a430580330b220704066802d00a228fa019cf19006619ec30588f10382033401086b1116203a4477403d807a228c2c889d8807b00f44558591141100f601980290cf60c240c58a55096600841514033824219ea016c71f0d5a00fa014c007000a00a4090843f12b500a600384c106b100162c9802d00660014014830b0092014c01e80ef15162a0454387bf0e3a3ad402286d5150a13e43188a88808b185c544800b09fa18c201ec003008900b60028b3f065a039c01e80ef0f7e1c9c26e871d1d6a001401980290092081c2c68811164228cc6188fa72042034c2818501018200b201ec0330052186417e86d5006600a402480050b1a2c842538b2e80670b0401e8023012e00cc025871f007a008c25b80cd000e00a4002830b0d7e1ab40b684eb009e164c4aa8b19017228ba01ec445000a164c6da4033874200a2002c02900e603d4160804b0e3e1ab400286bf00ca00a2002c029058200cc002822e806710f401184b70b1a28fa014c057005100c61dc800a805300a42a080310d5a0b040258595000e191c2c6889b125200fc45c40318e3e012c160402d845a02a2014c5410b55003e15681ed0325000e001826901e6003c181861706723f72007c30504d2186c3ee8731068d000e30d8305000607640ed83431ac20da42128610800708c430b800f00062f4c30d8269060a0d1c342821e801f187430b8619040e0cb419c808d066e073409f8083011e08640b0800f1fe63fac7e38653037a3b1404f8415037100961f3816b0c8613ac0168269083600c4024803304ae0154421813d088e34d43a2802500521e1c075812b043900ce16282dd005a00340374031858a0c14275816b05ba001c0168445001a0e4409d80a702ca011a00ac49f0045004600884eb002a2ae40b5803314c22ef401889ff062a01f418282a50e6636b40088015020e2ae2008c0151572249c5d4803314c22ef425a8b5f00922e0c6aa801113fd00ce0348688802b01f400a804f0121005600a832d177a29840ef827f00662e0c40f85f7168218d412887330d5a1afc5d88f7d031607a41048eb9123d00ce019809b12f100ce530832d03be022c4934015924e005430b8071013500565de8b8300ce00540308a60802b17dc0198ab9000e2614170831104fe005431a87330e721afc26e82e70666057c0444015800e261413f803315720c442fb84e5098a21d42798503002a1ab435f829f053a3df417380d9007a05d4087811507c219fc22780b50b8614cc5dc40158a0614040198ab9062217dc003898510ea1b443998333066218cc060822d017a1a0403b8c2701ca00545af407782be13cc08e8007130a00cc55c831105c21394262810f02961d4422e824306160692033c03301322ae2030c4df00ee0182018cab908c62ae4321830509d6019c0188663034a0b442ed8e3319dd026e02480fc81230244010409981322ea45c189430e72137479a4099924e0cb40ef809180e61dea034c06900e6247a034c207124d00562778bbd08b21e1c76688030732038c4c280150d5607bc53082ff023e1ca41f284290e8e0d5c14a80eb0ee23bcc7868744802b200c4c28fcf002a2e0c66786f30a16298408788331b662ae200aceb50f0e17dc00a82ff060a04b40ef8068811716cc037408994c21ab40f784e501c6043c639892680fb001c4c240799206021403c88d900fe2a7203cc079120501965d881ef0316019203ccaa100f223042c88a9e80f7182c1ce4015802a090203bc0150d2901d600a87d680e30054644406d802a32ea033c01517a1017e00a8ec280a300545b8404f802a3f6a026c0150631011e00a8bca8083038c02740398352266a019c0150d3500c600a8670805b00540b5864300ce3b0c7f7888e801b130c011400b801600b4006802300be12b454c402f895a008a016c3e9005900360168d21088a00b41f4800b153212a4552400b801a002c0168007010a25da006c00700160034018892c801b0054016800d005e18e4761800b011100be00682ad005a0cb430c804d1a6209ac1638ec4801b002c2ca8007112d002e00685950066146403a802d007209f4189800b06fa217c27780e305d600ba01cc031008d00ce0198031008e00e4277803300ea00b413e831300a218ec02083931e42038c236802e80a301440164039806600c40168071010a00e40368b4a80e300c403a800b13d101b6016863b09d601d4020883a808f00e401640338b2a003602f802d1e8a00cc0068b6d065a27a4144827d149e1ad428386ad0da63c840848332801b01d4019832d001a0c2c0238163006201b427784a913ba2dbc13e831306fa1abc071818b0b262c6c04786bd01e501b603a800b13a212744ee406b897e008a006c03300ea0cb401689050136017c00686611e8a229202fcd21005900ce016803300be) (ReplayFast.packedGroup 6 0xa02006c0010112012c02780750ba61b1400283db0501000600c8051002e0074007806301aa0b8c0008003001a033c0028d9d00463a6a000c00700d20a8c4ef8b7f06b224bc5bb85fd0002055c44e8d2f007a006a010c0790691007603184ef009e01d42e983e30692011c00283db01ad003e031801d09de013c03a85d306920f54007401d80c6013c27780750ba601c41a48049001f00140108e9a801b033c01d400b8f6a003c2c9807e801316640418019008214ec000c001000e1aea000c01d0052157c2ac80010a5e09f42fa8555005a18bc157800b0b861bb424680088017013c02c844f002e01a40068455001600c4720402d803a00b4399827d0d6a010c37b8068805b000400e85f504fa14bc2e186ad1e42038c02c801700d21154022401d8052016c02b80010a5e09f42d085a30bea0c4c00e8faf010a00d427986d10b86113c244805d00e61252014c057000209f42d085a300523c142b7802c805301ac0148067002a0022014c00100d600a4297827d0bea005c03480330ac21c0438285c30cae120415b406b8002166c21e859300c90036034845508a2019c006847f0902390202cc06708a2002202bc5950003166c000801900d900260218068800300040048faf00ae09e407f8f2080af00040048faf06261b4c695400986261ad428386ad0da60fca000c599000200640418056800309f42d185f5062601ac02c80010012024c2f685690a0e063c36984fb04b20cc2035c59900ee01ac039831304fa16842d185f5003a3c147d7855d010a13cc01a86d10b86113c24a4035866600d4198407784fa16842d185f50b3201da042c661006a301203bc0190626020c3aa801d149d01ae00c808311f5017613e8069062616842d185f50b32165402e855905660074041874880bb01a42fa83130b2a14bc13e859900ba0cc436886ad0b860a7c22780e301ca020c40788e880bb168403485f5062616542d1802d00b600747d7803504fa0ccc36886ad01fe0a7a01ac14d0069007632b85070e721b4c31a8333003a0cc2016c52f04fa0c4c2fa802d05660e2c0a886b90a0e126436985610662017401a404b808e13bc1f185d300ed011e02384ef026e012a023c61b0b9e01d2008c011008e16342c989cd087e10f403589f6807b06d41168300803714bc01e8085031a09f42fc801b00b601742f686b9093215142b0401b8182006c01e4085883a356439987350d5a141c79080fb1f5d00f6189827d02b21e4433087330d5a1a8a018c1f510a200c2007c00f010a273a007c03d001d022601e82ba810f00f416b4085807a07b2001c0af000502060408002810734c4001407f807a286203ec87d000501ee440800280f332ac00140779e82000a03acf13000501ce300800280e317fc001406f807a2aba036c03d156d01a601e807880cf00f40664065807a2a22031c03d0649018601e8ab480bf00f44d84057807a231202ac03d1579014e01e8a1a80a3093c001404f8c72000a01bc03f00d602ea008c55300050036001800b001a0d241ba801707de0ad401b801080971b34001404989de005c66f835e808f0b5400140439a42000a020cf45000500ae0158358807b0fa4001403b807600f40218d988077365c0118e94807312a425180ba80330214001c019000500460068038800700ec008800300a100ee00884b50006015c02540118af60042016c27d0bf2185200bcd21005a012400b402d805a348403f402d9a4210f401d802c8007163c00140058032093c0024039801600c2002c019000a011c31c8052800b0fa431c8cab010200e400280850c72001c0208359095225ba020c04100f22ddc5c28f4f06f90106030827d00be2ab404e86ad0352010440740478c7202040428039055a00140038233008e013c02a806312ea0d62031c5fb04fa00bc03c8b77170a0c4c0b186150ab2167a030cabb17561fcc0d48a6280bf03dc13e82ad081206a450c405581aa2edc5d28981156a13e413e80f714d9013e01480d5055a02940278abd175a1fcc0d48a68809f009c557835901ee15a44af82e480733d141f48038808f0b740f24039800a011c02786390102021402a89af140227840b182730071015602386390052014e21e8f410b9e257c04a404f810a27cc014843d0dc9011e0028f4513ea18e404084a901a90116006800b07c500162228005015e220443e860301c618ec1f4800709ce0484022802f01aa00a44f04045805e01e406a802912de1d7c5c2400582420154014800480470f240114043879e008a01fc4b9004500f61e0802280670e7c0114027894a008a005c4e10015009601280748043121c71f40118022000a00cc003073a00462c680048007000c1ce80188007009c0278003010e00840218018800700840018047006600f41888010804f164c002402180320e7400b40198032005c2bd802c803300640058003008e00cc272830b004e014c043803d0e1218f200cc05f007e011400c8053087a33d200cc63d00423fb4019805f007e01142298003008e0a6c03180b1007a0c4403f83870032018402a814701b501862fa8e191c3e1cca010c03300be00fc0228003008e00b4003894f004201fc358803d07360154188827f0a5a17d405b405f80be048400b405f80be00f417e861900da015a02fc0330006011c1888057002316cc31e4005800a)) (q (ReplayFast.packedGroup 4 0xc2c68051002d000600c806f174a0014000800d0021002e00380028013001c00c8051007e000c005800f001200140208015003e1664041859500250006000802a802f00045b140158002275a009c00111dd003e0008b5a801700045b24009809e002402680510002013c0338003000a014c020805500be20ec35586b30a0a020403440098012002c2c680648017164c004c00300a20182001c005001e002c00b8003002a0004009859511ea009425480ba8007005c0078005003600040338009169201cc001401b807e005e000800f009e0014040801700d200245a484b5088a2dfa00bc001088a00e2009c0010012019a005c00f009e006400280810002002c0048b6109462e12007c0110002010400c89d5009e020425189e08013002400f4005800a010c0074005802601ec002401380861114007c00106b2003c25a8960801f12a41ac400d86263c8435586ad1d6a1acc3688d5902b23ebc198833300121074116815b0182004c4a9400b8002019c2518068800b000401f802f12c1000e000807d006d0006000804f0c6d0006020804b0002018c00280030a190016000843d0015000e277804f07b60082000c04f00ea13bc2e983490002146403180170e3600140688027010d000600080890096003400180cf009e01d42e986c5000a) (ReplayFast.packedGroup 1 0x28800b000e002422280030002000c00484451759000e001849d00a2010c00580d48007000c00380048007006414d8003001a0144007400d8536))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27955 : (runProg 6 (evenMask 217) (s27955,get4 s27955 0) p27955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h69 h75 h78 h79 h84 h104 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s27955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4514,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5498 u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u121 Z3047 121),Z7002,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z272 u14 14),Z4703,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u57 Z1248 57),Z5599,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2193 44),Z6246,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3446,(R Z7676 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z551 12),Z5283,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1539 126),(R Z5697 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2418,(R Z6488 u116 116),Z2418,Z2418⟩,Z3786⟩,⟨⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨(R (R Z2692 u20 20) u56 56),Z6782,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4567,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u118 118),(R Z5520 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6070,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3200 126),(R (R Z7192 u28 28) u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),Z5211,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5623,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2245 44),(R Z6312 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3545,(R Z7801 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z644,(R Z5302 u127 127),Z644,Z644⟩,⟨Z1590,(R Z5721 u117 117),Z1590,Z1590⟩,⟨(R u104 Z2488 104),(R Z6560 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3860⟩,⟨⟨(R u84 Z903 84),Z5429,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,(R (R Z5834 u117 117) u127 127),Z1787,Z1787⟩,⟨Z2842,Z6860,Z2842,Z2842⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z5549,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2071 104),Z6126,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7276 u75 75) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z5238,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,(R (R Z5649 u117 117) u127 127),Z1389,Z1389⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6374,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3593⟩,⟨⟨(R u78 Z700 78),Z5345,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1653,Z5754,Z1653,Z1653⟩,⟨Z2560,(R Z6624 u116 116),Z2560,Z2560⟩,Z4197⟩,⟨⟨(R u84 Z948 84),(R Z5450 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1820 44),(R (R Z5865 u117 117) u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4655,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1212 120),Z5575,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2123 121),(R Z6184 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,(R Z7452 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),Z5263,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5674,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3645⟩,⟨⟨(R u12 Z775 12),Z5373,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1701 65),(R Z5778 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z6713,Z2637,Z2637⟩,Z4247⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5475,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1873,Z5984,Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4530,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1077,(R (R Z5505 u117 117) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1961 104),Z6038,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3060 121),(R Z7020 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4715 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1268 121),(R Z5604 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2202,Z6260,Z2202,Z2202⟩,⟨Z3489,(R Z7735 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z5287,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5703 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2427,Z6504,Z2427,Z2427⟩,Z3795⟩,⟨⟨Z859,(R Z5413 u117 117),Z859,Z859⟩,⟨Z1755,(R Z5810 u127 127),Z1755,Z1755⟩,⟨Z2735,Z6790,Z2735,Z2735⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4582,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z5526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6080,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5218 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1339,(R Z5628 u117 117),Z1339,Z1339⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6328,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3550,Z7831,Z3550,Z3550⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5309 u117 117) u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5731 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u104 Z2500 104),Z6570,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3866⟩,⟨⟨Z907,Z5434,Z907,Z907⟩,⟨Z1794,Z5841,Z1794,Z1794⟩,⟨(R Z2850 u56 56),(R Z6881 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4623,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z5558 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6138,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5247,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1393 u75 75),Z5658,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6400,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3610⟩,⟨⟨(R u78 Z704 78),Z5356,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1657,(R Z5760 u127 127),Z1657,Z1657⟩,⟨(R Z2584 u58 58),Z6644,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4217⟩,⟨⟨Z969,Z5457,Z969,Z969⟩,⟨(R u44 Z1827 44),Z5958,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2951 121),(R Z6905 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4667,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),(R Z5580 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,(R (R Z6194 u28 28) u75 75),Z2136,Z2136⟩,⟨Z3382,(R Z7477 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z473 78),Z5268,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5679 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6448,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3668⟩,⟨⟨(R u78 Z799 78),Z5380,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1723,(R (R Z5785 u117 117) u127 127),Z1723,Z1723⟩,⟨Z2658,Z6733,Z2658,Z2658⟩,Z4254⟩,⟨⟨Z1023,Z5481,Z1023,Z1023⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6962,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4537 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5511,Z1088,Z1088⟩,⟨Z1977,Z6048,Z1977,Z1977⟩,⟨(R Z3119 u116 116),Z7026,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4731 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1276 121),Z5611,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u108 108),Z6272,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3501,(R Z7753 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z615,Z5292,Z615,Z615⟩,⟨Z1557,Z5710,Z1557,Z1557⟩,⟨(R (R Z2450 u79 79) u127 127),Z6524,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3824⟩,⟨⟨(R u84 Z891 84),Z5419,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1759,Z5821,Z1759,Z1759⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6832,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4590,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z5534,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7248 u28 28) u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z5225,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),Z5636,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2253 44),Z6354,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3569⟩,⟨⟨(R u78 Z686 78),(R Z5323 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z915,Z5438,Z915,Z915⟩,⟨Z1805,(R (R Z5849 u117 117) u127 127),Z1805,Z1805⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6887,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4634 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5562 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6160,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),(R Z5254 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1425 84),Z5663,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2321 u61 61),(R Z6410 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3615⟩,⟨⟨(R u7 Z714 7),Z5361,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),Z6652,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4226⟩,⟨⟨(R u84 Z1001 84),Z5465,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z5588,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,(R Z6208 u75 75),Z2180,Z2180⟩,⟨Z3388,(R Z7590 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z485 78),(R Z5273 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1495,Z5687,Z1495,Z1495⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6460,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3737⟩,⟨⟨Z811,(R Z5386 u117 117),Z811,Z811⟩,⟨Z1734,(R Z5792 u117 117),Z1734,Z1734⟩,⟨(R Z2663 u116 116),(R Z6746 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4266⟩,⟨⟨Z1044,(R Z5487 u127 127),Z1044,Z1044⟩,⟨Z1897,Z6002,Z1897,Z1897⟩,⟨(R u57 Z3020 57),Z6975,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4551 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5515,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6058,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7043 u28 28) u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z5201,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1282,Z5617,Z1282,Z1282⟩,⟨(R (R Z2240 u75 75) u108 108),Z6296,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩,⟨⟨Z625,(R Z5297 u127 127),Z625,Z625⟩,⟨Z1579,(R Z5716 u127 127),Z1579,Z1579⟩,⟨Z2454,(R Z6536 u28 28),Z2454,Z2454⟩,Z3837⟩,⟨⟨Z897,Z5424,Z897,Z897⟩,⟨Z1763,(R Z5827 u127 127),Z1763,Z1763⟩,⟨Z2825,Z6849,Z2825,Z2825⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z5543,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6116,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7256 u28 28) u75 75),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5231 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),Z5641,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6362 u28 28),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3577⟩,⟨⟨(R u78 Z692 78),(R Z5336 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1638,(R Z5743 u117 117),Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z6604,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3886⟩,⟨⟨(R Z940 u20 20),Z5444,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1815,(R Z5858 u117 117),Z1815,Z1815⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6891 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4394⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5568 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),(R Z6172 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,(R Z7413 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),Z5259,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1433,(R Z5668 u117 117),Z1433,Z1433⟩,⟨Z2344,Z6422,Z2344,Z2344⟩,Z3632⟩,⟨⟨(R u7 Z722 7),Z5366,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5773 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z6704 u116 116),Z2620,Z2620⟩,Z4231⟩,⟨⟨(R u84 Z1008 84),(R Z5469 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1851 104),Z5976,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2959 121),Z6925,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4443⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4687,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u120 Z1228 120),Z5593,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2187,(R Z6232 u75 75),Z2187,Z2187⟩,⟨Z3428,(R Z7596 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z519,Z5278,Z519,Z519⟩,⟨(R u126 Z1530 126),(R Z5692 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z6468,Z2407,Z2407⟩,Z3756⟩,⟨⟨(R u65 Z840 65),(R Z5396 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z5797,Z1743,Z1743⟩,⟨Z2669,(R Z6757 u75 75),Z2669,Z2669⟩,Z4286⟩,⟨⟨Z1051,Z5492,Z1051,Z1051⟩,⟨(R (R Z1920 u69 69) u117 117),Z6018,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3031 57),Z6981,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4518,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5499 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z1951 104),Z6028,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3048 121),Z7003,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4706 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u57 Z1253 57),Z5600,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2194 44),Z6248,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3447,(R Z7688 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z5284 u127 127),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u126 Z1541 126),(R Z5698 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2420,Z6492,Z2420,Z2420⟩,Z3789⟩,⟨⟨(R u65 Z853 65),(R Z5404 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5805,Z1752,Z1752⟩,⟨(R u54 Z2722 54),(R Z6783 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4571,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u118 118),Z5522,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6072,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3202 126),(R Z7193 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z316 7),Z5212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1328,(R Z5624 u127 127),Z1328,Z1328⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6316,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3546,(R Z7815 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5303 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1600 u79 79),Z5726,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u104 Z2489 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3861⟩,⟨⟨(R u84 Z904 84),(R Z5430 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R Z5837 u127 127),Z1788,Z1788⟩,⟨Z2843,(R Z6861 u116 116),Z2843,Z2843⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4618 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),(R Z5550 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6128,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 Z3306 126),Z7298,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z361 71),Z5239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1390 u75 75),(R Z5652 u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6380,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3595⟩,⟨⟨(R u78 Z701 78),(R Z5348 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1654,Z5755,Z1654,Z1654⟩,⟨(R u54 Z2572 54),Z6628,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z4199⟩,⟨⟨(R u84 Z950 84),Z5452,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1821,(R (R Z5871 u117 117) u127 127),Z1821,Z1821⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6899 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1213 84),(R Z5576 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2125 121),(R Z6188 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,(R Z7459 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z5264 u117 117),Z440,Z440⟩,⟨Z1461,Z5675,Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z6442 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨(R u12 Z777 12),Z5375,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),(R Z5779 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6716,Z2651,Z2651⟩,(R Z4249 u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5476,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1874,Z5988,Z1874,Z1874⟩,⟨(R u121 Z2964 121),Z6940,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R Z5508 u127 127),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6040,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3071,Z7021,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4718 u117 117) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1270 121),(R Z5607 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6264,Z2207,Z2207⟩,⟨Z3491,(R (R Z7739 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z5288 u117 117),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5704 u117 117) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2428,Z6506,Z2428,Z2428⟩,Z3800⟩,⟨⟨Z864,(R (R Z5414 u117 117) u127 127),Z864,Z864⟩,⟨Z1756,(R Z5812 u117 117),Z1756,Z1756⟩,⟨(R Z2745 u61 61),(R Z6791 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4315⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4583,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1137 7),Z5527,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z6092,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),(R Z7218 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5221 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1340,(R Z5631 u127 127),Z1340,Z1340⟩,⟨(R u44 Z2250 44),Z6340,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3563,(R Z7832 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z683 78),(R Z5312 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5732,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2503 u108 108),Z6572,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3868⟩,⟨⟨Z908,Z5435,Z908,Z908⟩,⟨Z1796,(R Z5842 u127 127),Z1796,Z1796⟩,⟨(R u120 Z2857 120),(R Z6883 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4627,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),Z5559,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6142,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3322,(R Z7356 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z365 71),Z5248,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1421,(R Z5659 u117 117),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),Z6404,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3612⟩,⟨⟨(R u7 Z707 7),Z5357,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,Z5762,Z1658,Z1658⟩,⟨Z2596,(R Z6646 u116 116),Z2596,Z2596⟩,Z4219⟩,⟨⟨(R u84 Z997 84),Z5458,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u121 Z2952 121),(R Z6906 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4670 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5582 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u44 Z2151 44),(R (R Z6196 u28 28) u75 75),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z476,Z5270,Z476,Z476⟩,⟨(R (R Z1472 u30 30) u61 61),Z5681,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6450,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3710⟩,⟨⟨(R u78 Z800 78),Z5382,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1724,(R Z5788 u127 127),Z1724,Z1724⟩,⟨(R Z2660 u116 116),(R Z6738 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4255⟩,⟨⟨Z1025,Z5482,Z1025,Z1025⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6968,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4539 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u54 Z1089 54),Z5512,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u108 108),Z7035,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z303 7),Z5196,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1277 121),(R Z5613 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2237 u75 75) u108 108),Z6284,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3503,(R (R Z7766 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z620 u14 14),Z5293,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1560,Z5711,Z1560,Z1560⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6526 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3825⟩,⟨⟨(R u84 Z892 84),Z5420,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1760,(R Z5822 u127 127),Z1760,Z1760⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6833,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R Z5538 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2058 104),(R Z6104 u75 75),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7250 u28 28) u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5227,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1363 u28 28),(R Z5637 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2254 44),Z6356,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3572⟩,⟨⟨(R u78 Z687 78),Z5327,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5737 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R Z6596 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3882⟩,⟨⟨Z917,(R Z5439 u117 117),Z917,Z917⟩,⟨Z1808,(R Z5852 u127 127),Z1808,Z1808⟩,⟨(R u120 Z2913 120),Z6888,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4387⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4635 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z5564,Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R Z6162 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,Z7369,Z3327,Z3327⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5256,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1427,Z5665,Z1427,Z1427⟩,⟨Z2336,(R Z6412 u28 28),Z2336,Z2336⟩,Z3616⟩,⟨⟨(R u7 Z716 7),(R Z5362 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6664,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4227⟩,⟨⟨(R u84 Z1002 84),Z5466,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1838 44),Z5970,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4435⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1225 84),Z5589,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2183 u108 108),(R Z6212 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z490 u76 76),Z5275,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1496,Z5688,Z1496,Z1496⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,Z3739⟩,⟨⟨(R u1 Z814 1),Z5388,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,Z5794,Z1736,Z1736⟩,⟨(R Z2664 u116 116),(R Z6749 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4270⟩,⟨⟨Z1046,Z5488,Z1046,Z1046⟩,⟨Z1899,Z6004,Z1899,Z1899⟩,⟨(R u57 Z3022 57),Z6976,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4554,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u118 118),Z5516,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3195 126),(R Z7044 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z309 7),Z5202,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1288,Z5618,Z1288,Z1288⟩,⟨(R Z2241 u75 75),Z6300,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3519,(R Z7780 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z631 78),Z5298,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1580,Z5717,Z1580,Z1580⟩,⟨(R u44 Z2461 44),(R Z6538 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3854⟩,⟨⟨Z899,Z5425,Z899,Z899⟩,⟨Z1764,(R Z5828 u117 117),Z1764,Z1764⟩,⟨Z2836,Z6853,Z2836,Z2836⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4603,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z5544,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2067 104),Z6118,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3302 126),(R Z7258 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5234 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z5642 u127 127),Z1372,Z1372⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6364 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3579⟩,⟨⟨(R u78 Z693 78),Z5340,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1640,Z5745,Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z6608,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3955⟩,⟨⟨(R Z942 u20 20),Z5445,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1816,(R (R Z5859 u117 117) u127 127),Z1816,Z1816⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4650,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1206 u56 56),Z5570,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),(R Z6176 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z7442 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),Z5260,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1435 84),Z5670,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2345,Z6424,Z2345,Z2345⟩,Z3633⟩,⟨⟨(R u7 Z723 7),Z5367,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5774,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z6708,Z2623,Z2623⟩,Z4235⟩,⟨⟨(R u84 Z1010 84),Z5471,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1857 104),Z5978,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4447⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4691 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R Z5594 u117 117),Z1235,Z1235⟩,⟨(R Z2188 u108 108),Z6236,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3430,Z7615,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z547 12),Z5279,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1533 126),Z5693,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2409,Z6472,Z2409,Z2409⟩,Z3762⟩,⟨⟨(R u65 Z843 65),Z5397,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5798 u117 117),Z1744,Z1744⟩,⟨Z2674,(R Z6761 u75 75),Z2674,Z2674⟩,Z4290⟩,⟨⟨Z1054,(R Z5493 u127 127),Z1054,Z1054⟩,⟨(R (R Z1921 u69 69) u117 117),Z6020,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3033 57),Z6986,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4523,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5502 u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z1954 104),Z6032,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3058 121),Z7008,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4707 u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u57 Z1254 57),Z5601,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2196 44),Z6252,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3469,(R Z7710 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5285,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5700,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2423,(R Z6496 u28 28),Z2423,Z2423⟩,Z3792⟩,⟨⟨(R u65 Z854 65),Z5406,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z5806 u127 127),Z1753,Z1753⟩,⟨(R u54 Z2723 54),Z6784,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4574 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z5523,Z1129,Z1129⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6074,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3203 126),(R Z7199 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z317 7),Z5214,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1336,Z5625,Z1336,Z1336⟩,⟨(R u44 Z2247 44),Z6318,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3547,(R Z7817 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z679 78),Z5305,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5728 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2490,(R (R Z6564 u28 28) u116 116),Z2490,Z2490⟩,Z3862⟩,⟨⟨(R u84 Z905 84),Z5431,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1789,Z5838,Z1789,Z1789⟩,⟨(R Z2848 u56 56),Z6866,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4619 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),Z5552,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6132 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3318,(R Z7322 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),Z5241,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1391 u75 75),Z5654,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,Z3596⟩,⟨⟨(R u78 Z702 78),Z5353,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1655,(R Z5757 u117 117),Z1655,Z1655⟩,⟨(R u54 Z2573 54),Z6632,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z4206⟩,⟨⟨(R u84 Z952 84),(R Z5453 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4414⟩⟩,⟨⟨⟨Z141,(R Z4659 u117 117),Z141,Z141⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5577 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2126 121),(R Z6190 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z456 12),Z5266,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5676 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6444 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3651⟩,⟨⟨(R Z782 u14 14),Z5376,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5782 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6720,Z2656,Z2656⟩,(R Z4250 u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5477 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1879,(R Z5990 u28 28),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6943,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u54 Z1080 54),Z5509,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u104 Z1965 104),Z6044,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7024,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4719 u117 117) u127 127),Z292,Z292⟩,⟨(R u121 Z1271 121),Z5608,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z6268,Z2215,Z2215⟩,⟨Z3498,(R Z7740 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5290,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1553,(R Z5707 u127 127),Z1553,Z1553⟩,⟨Z2429,Z6508,Z2429,Z2429⟩,Z3805⟩,⟨⟨Z882,(R Z5417 u127 127),Z882,Z882⟩,⟨Z1757,(R Z5816 u127 127),Z1757,Z1757⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6808 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4319⟩⟩,⟨⟨⟨Z35,(R Z4586 u127 127),Z35,Z35⟩,⟨(R u7 Z1139 7),(R Z5531 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6094 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7220 u75 75),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z5222,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6342 u116 116),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3564,(R Z7852 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z684 78),Z5319,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,Z3875⟩,⟨⟨Z909,Z5436,Z909,Z909⟩,⟨Z1797,(R Z5846 u127 127),Z1797,Z1797⟩,⟨(R u120 Z2858 120),(R Z6884 u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4630,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z5560,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2078 104),Z6144,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3324,(R (R Z7360 u28 28) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z366 71),Z5249,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1422 84),Z5661,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6406,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u7 Z710 7),Z5358,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5764 u117 117),Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6648 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4221⟩,⟨⟨(R u84 Z998 84),(R Z5460 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z1832 44),(R Z5962 u75 75),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2953 121),(R Z6911 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4422⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4671 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1222,(R (R Z5583 u117 117) u127 127),Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6200 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z483 78),Z5271,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1487,Z5682,Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6452,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3718⟩,⟨⟨Z804,Z5383,Z804,Z804⟩,⟨Z1726,Z5789,Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z6739,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4259⟩,⟨⟨Z1032,Z5483,Z1032,Z1032⟩,⟨Z1894,Z5998,Z1894,Z1894⟩,⟨Z3018,(R Z6969 u116 116),Z3018,Z3018⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z5513,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6054,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7036 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z5197,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),Z5615,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6288 u116 116),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩,⟨⟨(R Z621 u14 14),(R Z5294 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1566,(R Z5713 u117 117),Z1566,Z1566⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6528 u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3830⟩,⟨⟨(R u84 Z894 84),Z5422,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1761,(R Z5824 u117 117),Z1761,Z1761⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6839 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R Z5541 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6112,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7254 u28 28) u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z334,Z5228,Z334,Z334⟩,⟨(R Z1364 u28 28),Z5638,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6358,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3574⟩,⟨⟨(R u78 Z689 78),Z5328,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5739 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3883⟩,⟨⟨Z935,Z5441,Z935,Z935⟩,⟨Z1813,Z5855,Z1813,Z1813⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6889,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4390⟩⟩,⟨⟨⟨Z87,Z4643,Z87,Z87⟩,⟨Z1196,(R Z5565 u127 127),Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R Z6164 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z7380,Z3333,Z3333⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5257 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1429 84),Z5666,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,Z3619⟩,⟨⟨(R u7 Z719 7),Z5363,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z5770 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6668 u116 116),Z2613,Z2613⟩,Z4229⟩,⟨⟨(R u84 Z1004 84),Z5467,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1845 104),Z5972,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2957 121),(R Z6922 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4685,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5591,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2185 u108 108),(R Z6224 u75 75),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z496 12),(R Z5276 u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1497,(R Z5689 u117 117),Z1497,Z1497⟩,⟨Z2402,Z6464,Z2402,Z2402⟩,Z3741⟩,⟨⟨(R u1 Z817 1),(R Z5389 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R Z5795 u127 127),Z1740,Z1740⟩,⟨Z2665,(R (R Z6754 u28 28) u75 75),Z2665,Z2665⟩,Z4271⟩,⟨⟨Z1047,Z5489,Z1047,Z1047⟩,⟨Z1902,Z6006,Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z6979,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1125 u118 118),(R Z5517 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R Z6064 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),(R Z7097 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z5204 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2243 44),Z6304,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3521,(R Z7794 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z632 78),(R Z5299 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1581,Z5719,Z1581,Z1581⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6542 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3858⟩,⟨⟨(R u84 Z901 84),Z5426,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R Z5831 u127 127),Z1765,Z1765⟩,⟨Z2839,(R Z6854 u116 116),Z2839,Z2839⟩,Z4351⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4606 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),Z5545,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6120,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 Z3303 126),(R Z7262 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),Z5236,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,(R Z5646 u127 127),Z1374,Z1374⟩,⟨(R u44 Z2259 44),Z6368,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3589⟩,⟨⟨(R u78 Z696 78),Z5342,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1644,(R Z5748 u117 117),Z1644,Z1644⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4191⟩,⟨⟨Z943,Z5447,Z943,Z943⟩,⟨Z1817,(R Z5862 u127 127),Z1817,Z1817⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5571 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R Z6180 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7444 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z5261,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1438 84),(R Z5671 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2346,Z6426,Z2346,Z2346⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R Z5369 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5775 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,(R Z6710 u116 116),Z2626,Z2626⟩,(R Z4239 u117 117)⟩,⟨⟨(R u84 Z1013 84),Z5473,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5980,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2961 121),Z6929,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4451⟩⟩,⟨⟨⟨Z270,(R Z4695 u117 117),Z270,Z270⟩,⟨(R u57 Z1239 57),Z5596,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z3443,(R Z7630 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z548 12),Z5280,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1535 126),(R Z5694 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z6484,Z2413,Z2413⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5399 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5800,Z1746,Z1746⟩,⟨Z2680,(R (R Z6762 u75 75) u116 116),Z2680,Z2680⟩,Z4291⟩,⟨⟨(R Z1070 u69 69),(R Z5495 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6022 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3034 57),(R Z6992 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4526,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5504 u117 117),Z1076,Z1076⟩,⟨Z1957,(R Z6036 u75 75),Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z7019,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z289,(R Z4714 u117 117),Z289,Z289⟩,⟨(R u121 Z1265 121),Z5603,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2198 44),(R Z6256 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3472,(R Z7734 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z557 12),Z5286,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1544 126),(R Z5701 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,Z3793⟩,⟨⟨(R u65 Z856 65),(R Z5407 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R Z5807 u117 117),Z1754,Z1754⟩,⟨(R u54 Z2729 54),Z6786,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4575 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z5525,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6076,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3205 126),(R (R Z7200 u75 75) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),Z5216,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1337,Z5626,Z1337,Z1337⟩,⟨(R u44 Z2248 44),Z6324,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3548,(R Z7830 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z680 78),(R Z5308 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5730,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u104 Z2495 104),(R Z6568 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3864⟩,⟨⟨(R u84 Z906 84),Z5432,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1791,(R Z5839 u117 117),Z1791,Z1791⟩,⟨(R Z2849 u56 56),(R Z6867 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4369⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4621,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),Z5553,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2074 104),Z6136,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3319,Z7329,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z5243 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1392 u75 75),Z5657,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2310,(R Z6394 u116 116),Z2310,Z2310⟩,Z3608⟩,⟨⟨(R u78 Z703 78),Z5354,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1656,Z5759,Z1656,Z1656⟩,⟨Z2576,Z6642,Z2576,Z2576⟩,Z4210⟩,⟨⟨Z961,Z5454,Z961,Z961⟩,⟨(R u44 Z1826 44),Z5956,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2950 121),(R Z6902 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4415⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4666,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 Z1217 120),Z5579,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),(R Z6192 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z7472 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z472 78),(R Z5267 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5678,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6446,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨(R u78 Z798 78),(R Z5378 u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1712,(R Z5784 u117 117),Z1712,Z1712⟩,⟨Z2657,(R Z6731 u75 75),Z2657,Z2657⟩,(R Z4251 u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5480 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1883,(R Z5992 u28 28),Z1883,Z1883⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4535,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5510,Z1082,Z1082⟩,⟨(R Z1975 u118 118),Z6046,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7025 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4730 u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1274 121),Z5610,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6270,Z2226,Z2226⟩,⟨Z3500,(R Z7751 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z5291 u127 127),Z599,Z599⟩,⟨Z1554,Z5708,Z1554,Z1554⟩,⟨(R Z2449 u79 79),Z6512,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3823⟩,⟨⟨(R Z887 u20 20),Z5418,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z5817,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6815,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4587 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z5532,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6096 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,(R Z7224 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),Z5224,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z5633,Z1358,Z1358⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6348,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3566⟩,⟨⟨(R u78 Z685 78),Z5320,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1614,(R Z5734 u117 117),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3880⟩,⟨⟨Z910,Z5437,Z910,Z910⟩,⟨Z1799,(R Z5848 u117 117),Z1799,Z1799⟩,⟨(R (R Z2877 u117 117) u127 127),Z6886,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4631,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,Z5561,Z1177,Z1177⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z3325,Z7363,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5252,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1424,(R Z5662 u127 127),Z1424,Z1424⟩,⟨(R (R Z2320 u46 46) u61 61),Z6408,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3614⟩,⟨⟨(R u7 Z713 7),(R Z5359 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5767 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6650,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4222⟩,⟨⟨(R u84 Z999 84),(R Z5463 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1833 44),(R Z5964 u75 75),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2954 121),(R Z6916 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5586 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,(R Z6202 u75 75),Z2171,Z2171⟩,⟨Z3386,(R Z7589 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z484 78),Z5272,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1490,(R Z5686 u127 127),Z1490,Z1490⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6456 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3735⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5384,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1729,Z5790,Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6741,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4263⟩,⟨⟨Z1038,(R Z5484 u117 117),Z1038,Z1038⟩,⟨Z1895,Z6000,Z1895,Z1895⟩,⟨(R u57 Z3019 57),Z6973,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z5514,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7038 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z5200,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z5616 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2239 u75 75) u108 108),Z6292,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3506,(R Z7774 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z623 u14 14),Z5296,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1574,Z5715,Z1574,Z1574⟩,⟨(R (R Z2453 u79 79) u127 127),Z6532,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3835⟩,⟨⟨Z895,Z5423,Z895,Z895⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6848,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4599,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z5542,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6114,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7255 u28 28) u75 75) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z5229,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5639 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2256 44),Z6360,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3575⟩,⟨⟨(R u78 Z690 78),Z5330,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1637,Z5741,Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6602,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3885⟩,⟨⟨(R Z938 u20 20),Z5443,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1814,(R Z5856 u127 127),Z1814,Z1814⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6890,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4646 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),Z5566,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2112 121),Z6168,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3339,Z7396,Z3339,Z3339⟩⟩,⟨⟨Z387,Z5258,Z387,Z387⟩,⟨(R u84 Z1431 84),Z5667,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,Z3620⟩,⟨⟨(R u7 Z720 7),Z5365,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6672,Z2619,Z2619⟩,Z4230⟩,⟨⟨(R u84 Z1007 84),Z5468,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u121 Z2958 121),Z6923,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4442⟩⟩,⟨⟨⟨Z247,Z4686,Z247,Z247⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5592,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2186 u108 108),(R (R Z6226 u75 75) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3427,(R (R Z7595 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z503 12),Z5277,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1498,Z5691,Z1498,Z1498⟩,⟨Z2404,Z6466,Z2404,Z2404⟩,Z3754⟩,⟨⟨(R u1 Z823 1),Z5391,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5796,Z1741,Z1741⟩,⟨Z2668,(R Z6755 u75 75),Z2668,Z2668⟩,Z4278⟩,⟨⟨Z1049,(R Z5490 u117 117),Z1049,Z1049⟩,⟨(R Z1919 u69 69),Z6008,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3030 57),(R Z6980 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4562,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u118 118),Z5519,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6068,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3199 126),(R Z7156 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),Z5206,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5621 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2244 44),Z6308,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3524,Z7800,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z635 78),Z5301,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1584,Z5720,Z1584,Z1584⟩,⟨(R u104 Z2482 104),(R Z6548 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3859⟩,⟨⟨(R u84 Z902 84),(R Z5427 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R Z5833 u117 117),Z1773,Z1773⟩,⟨Z2840,Z6856,Z2840,Z2840⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4607 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z5547 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6124,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7263 u75 75) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5237,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1388 u75 75),(R Z5648 u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6370,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3591⟩,⟨⟨(R u78 Z699 78),Z5344,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1649,(R (R Z5749 u117 117) u127 127),Z1649,Z1649⟩,⟨(R Z2556 u117 117),(R Z6622 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4195⟩,⟨⟨(R u84 Z945 84),Z5448,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,(R Z5864 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5573 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2121 121),(R Z6182 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,(R (R Z7451 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),Z5262,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1443 u76 76),Z5673,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2377 126),Z6428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3644⟩,⟨⟨Z758,Z5371,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6712 u116 116),Z2632,Z2632⟩,Z4246⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5474,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4702,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5597 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2191 44),Z6244,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3445,Z7631,Z3445,Z3445⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5281 u117 117),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5696,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2415,(R Z6486 u116 116),Z2415,Z2415⟩,Z3776⟩,⟨⟨(R u65 Z847 65),Z5401,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R Z5801 u127 127),Z1749,Z1749⟩,⟨(R (R Z2689 u20 20) u56 56),Z6781,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4295⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5497,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6024 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4511 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27955 ok27955)
