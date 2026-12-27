import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s16312 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 138000118906922) (lf 1138821) (lf 1138821)) (lf 15369543813) (lf 16577650871) (lf 8633941016587685855284)) (node (lf 810731505810817156) (lf 1540295949653041234) (lf 3359079) (lf 8265105215404137693238)) (node (lf 1400875) (lf 6510223393) (lf 7084369463003828371480) (lf 1053967664244621370)) (node (lf 101716973625493) (lf 15906676909) (lf 1026915279751823404) (lf 1117015860944044104))) (node (node (node (lf 13221666949) (lf 134704671424600) (lf 13221666949) (lf 13221666949)) (lf 15772246211) (lf 2105533) (lf 8265123228703135580212)) (node (lf 12684796045) (lf 66526426882073) (lf 3424627) (lf 8486529194683838267446)) (node (lf 1351106279510458404) (lf 15369789603) (lf 864774696976515096) (lf 1116998268757803072)) (node (lf 12953526455) (lf 1076488969238724782) (lf 1035922479140896812) (lf 1035951066443415636))) (node (node (node (lf 1417357) (lf 828759097855049740) (lf 1417357) (lf 1417357)) (lf 14966989007) (lf 3162395) (lf 1008906378532044854)) (node (lf 11611185315) (lf 123159866687640) (lf 10201022488) (lf 1035933474257109050)) (node (lf 16040452263) (lf 16040911047) (lf 1080947480969510936) (lf 8486484164185122619456)) (node (lf 12953559221) (lf 2023669) (lf 8486511174787770613804) (lf 8486511197877514797142))) (node (node (node (lf 14027202705) (lf 828759099868315690) (lf 14027202705) (lf 14027202705)) (lf 1728595) (lf 3440961) (lf 100061195862070)) (node (lf 12282355879) (lf 6510338139) (lf 136352327729216) (lf 128649974677562)) (node (lf 1466419) (lf 13355938164155175485482) (lf 7084369473998944649260) (lf 9150639008433912496192)) (node (lf 1153027620096901296) (lf 2007269) (lf 98960878813236) (lf 8486529217773582450784)))) (node (node (node (node (lf 1597579) (lf 2056224) (lf 1597579) (lf 1597579)) (lf 126457663250626) (lf 25233924214) (lf 981883680853655604)) (node (lf 101165338624136) (lf 1108004270019068102) (lf 3391851) (lf 8855401025763917086774)) (node (lf 129204227498147) (lf 1153045214564909264) (lf 8264961083723387158552) (lf 1080990361923141690)) (node (lf 9002857885867424645268) (lf 7584211051) (lf 864785691287486508) (lf 1080990361923141704))) (node (node (node (lf 83572548509828) (lf 1622152) (lf 83572548509828) (lf 83572548509828)) (lf 8634058124478159274122) (lf 17249018097) (lf 8412724202890844700724)) (node (lf 103364428988556) (lf 66526426865737) (lf 3449251) (lf 8634112154473037873206)) (node (lf 103915460059277) (lf 15772442819) (lf 8412580072309605793816) (lf 1026926274868314176)) (node (lf 16711622839) (lf 202317723713584) (lf 981879282807242796) (lf 1035953265466703956))) (node (node (node (lf 1695889) (lf 972878684514615316) (lf 1695889) (lf 1695889)) (lf 16040714443) (lf 3440941) (lf 1080963973643714614)) (node (lf 125905692565667) (lf 6107521051) (lf 105565330604086) (lf 5637734458)) (node (lf 11879702701) (lf 1974503) (lf 9150548914451132366872) (lf 8412724209487914467392)) (node (lf 1548469) (lf 2056439) (lf 819754092120686644) (lf 8486511200076538052698))) (node (node (node (lf 14161191059) (lf 1071957878195994672) (lf 14161191059) (lf 14161191059)) (lf 14698602707) (lf 3391829) (lf 1035927976699035702)) (node (lf 12416589991) (lf 123710025195727) (lf 774702703623634968) (lf 1008926169741606970)) (node (lf 12282405043) (lf 9224444023324234498218) (lf 8043600165833586163756) (lf 125351037141064)) (node (lf 1153027620096901296) (lf 8121147479) (lf 1026919677798334516) (lf 8634112177562782056544)))) (node (node (node (node (lf 873787397950750852) (lf 2007224) (lf 873787397950750852) (lf 873787397950750852)) (lf 48933703852101) (lf 9445854497302812229816) (lf 1116991671688036404)) (node (lf 18925436955) (lf 53332287348821) (lf 3375473) (lf 8634058111277509328950)) (node (lf 1053937981860438154) (lf 140752589619408) (lf 9150404799263056248856) (lf 1117024657037197370)) (node (lf 1107986675685277862) (lf 132507192090831) (lf 8265006130714777223212) (lf 1080981565829988436))) (node (node (node (lf 1663115) (lf 13289062536) (lf 1663115) (lf 1663115)) (lf 15906463885) (lf 17248952513) (lf 9150593965840568942644)) (node (lf 158336117121048) (lf 53332287234073) (lf 3187075) (lf 9150639002936354357302)) (node (lf 8707655931444491223180) (lf 195719848542244) (lf 963853888912949272) (lf 1116998268757901376)) (node (lf 12416622745) (lf 132507191877809) (lf 1053936877918912556) (lf 1053968763756265556))) (node (node (node (lf 1433759) (lf 7969876230037792391194) (lf 1433759) (lf 1433759)) (lf 1712209) (lf 3375413) (lf 7896071254737473241142)) (node (lf 12148056197) (lf 1126021967331868874) (lf 12885426234) (lf 126450682888250)) (node (lf 12953460909) (lf 2040049) (lf 9150593950447406153752) (lf 9150593972437638709312)) (node (lf 532535) (lf 2056419) (lf 7896026217641687826484) (lf 8634103167064992415834))) (node (node (node (lf 1220629) (lf 1071975470918910040) (lf 1220629) (lf 1220629)) (lf 14698569875) (lf 3359063) (lf 963870381587464246)) (node (lf 1368201) (lf 122610245099679) (lf 8486276976612030644248) (lf 1080983764853276730)) (node (lf 12282388627) (lf 16175177963) (lf 8633895976193365557292) (lf 1008923970718318664)) (node (lf 15235326147) (lf 974903) (lf 1116991671687921716) (lf 9150639026026098540640)))) (node (node (node (node (lf 13221568645) (lf 134704671277144) (lf 13221568645) (lf 13221568645)) (lf 1663051) (lf 2056429) (lf 1035926877187506228)) (node (lf 120407194820755) (lf 53332287348809) (lf 3482023) (lf 8486511180285328752694)) (node (lf 26941055131685) (lf 7181492323) (lf 1008889885857628184) (lf 1026926274868215872)) (node (lf 135252212596902) (lf 1080995317913796814) (lf 9150449846254446313516) (lf 1053962166686400596))) (node (node (node (lf 1187981) (lf 118760544469080) (lf 1187981) (lf 1187981)) (lf 129755929673868) (lf 3514795) (lf 100060390441014)) (node (lf 15235113123) (lf 123709622509721) (lf 3383707) (lf 963875879145439290)) (node (lf 11879702699) (lf 1892455) (lf 963853888913047576) (lf 8855401031261475225664)) (node (lf 136902151184537) (lf 811091) (lf 8412697176895033917484) (lf 1117021358502264916))) (node (node (node (lf 9731940489) (lf 828759099465662500) (lf 9731940489) (lf 9731940489)) (lf 16175079633) (lf 3359031) (lf 8486367065097252634678)) (node (lf 125905692565637) (lf 794715) (lf 12885590080) (lf 119852807913530)) (node (lf 12953460881) (lf 1630363545429098570) (lf 810742495758942252) (lf 8634112159970596012096)) (node (lf 175926222913568) (lf 1859763) (lf 8633895980591412068404) (lf 8855473103149164445786))) (node (node (node (lf 12147925139) (lf 8781623064364780814404) (lf 12147925139) (lf 12147925139)) (lf 5973385237) (lf 3424613) (lf 1035927976699134006)) (node (lf 1515697) (lf 1843297) (lf 810731500642664472) (lf 1053965465221333050)) (node (lf 1387137825643986964) (lf 16175177957) (lf 94562832302124) (lf 1117012562409111624)) (node (lf 8338874188302428700867) (lf 16712130775) (lf 8043645206227906461748) (lf 9150666053121420951658))))) (node (node (node (node (node (lf 1204357) (lf 16443179144) (lf 1204357) (lf 1204357)) (lf 125357547602052) (lf 1117028512710705334) (lf 8855301945472603127860)) (node (lf 1253401) (lf 122610110881991) (lf 3424615) (lf 8412679167994082541622)) (node (lf 58827831877675) (lf 141302345490649) (lf 819738699897421848) (lf 1080989262411497530)) (node (lf 9002857885867424759972) (lf 1941677) (lf 1035922479140782124) (lf 1080989262411497544))) (node (node (node (lf 13221798021) (lf 138004682702958) (lf 13221798021) (lf 13221798021)) (lf 15772377291) (lf 1941693) (lf 8412697181293080428596)) (node (lf 10335977612) (lf 53332287332425) (lf 3375481) (lf 8634103147273783115830)) (node (lf 1351106279510458380) (lf 15772475619) (lf 7896071238244798824472) (lf 963875879145603136)) (node (lf 106115288719513) (lf 1974385) (lf 1053936877918814252) (lf 1053965465221333076))) (node (node (node (lf 1187979) (lf 972878683977744396) (lf 1187979) (lf 1187979)) (lf 16040730831) (lf 3211553) (lf 1026920777309962294)) (node (lf 12148056227) (lf 136354006220952) (lf 10201137176) (lf 1053947873035026490)) (node (lf 1450033) (lf 131407143297191) (lf 1116976278525345816) (lf 8634058116775067467840)) (node (lf 12953559213) (lf 2007267) (lf 8634085127377715462188) (lf 9150593984532266614870))) (node (node (node (lf 936845489248239752) (lf 936849888971980842) (lf 936845489248239752) (lf 936845489248239752)) (lf 5839167571) (lf 3522881) (lf 981884780365283382)) (node (lf 15503646887) (lf 6510338135) (lf 14362001480) (lf 131948912214074)) (node (lf 3691421747) (lf 131407411962027) (lf 819749695013699628) (lf 9150666030031676768320)) (node (lf 140750441906360) (lf 2007221) (lf 98961684119604) (lf 8634103170363527299168)))) (node (node (node (node (lf 1335443) (lf 2056358) (lf 1335443) (lf 1335443)) (lf 126458200121538) (lf 206716307161176) (lf 1008905279020531764)) (node (lf 118759605084308) (lf 1108007568621101254) (lf 3441003) (lf 9150548930943806783542)) (node (lf 129204361715875) (lf 123709958062288) (lf 8412535036313332006936) (lf 1117019159478976570)) (node (lf 1499191) (lf 7584211047) (lf 864785692092792876) (lf 1080992560946430024))) (node (node (node (lf 1155211) (lf 14496628824) (lf 1155211) (lf 1155211)) (lf 14027415749) (lf 17249018081) (lf 8486511179185817124916)) (node (lf 12617678988) (lf 48933972287513) (lf 3473785) (lf 8855473083357955145782)) (node (lf 103915728511117) (lf 15772442787) (lf 8486367048604578218008) (lf 1035933474257272896)) (node (lf 136901614297241) (lf 202317723467824) (lf 1008900880974118956) (lf 1053967664244621396))) (node (node (node (lf 1302667) (lf 1622200) (lf 1302667) (lf 1302667)) (lf 14966972615) (lf 3457325) (lf 1116992771199549494)) (node (lf 12148121765) (lf 52232909840411) (lf 12214501430) (lf 119852807815226)) (node (lf 106114751783085) (lf 2040039) (lf 8634058094784834912280) (lf 8486511185782886891584)) (node (lf 1548461) (lf 2023651) (lf 7084369478396991160372) (lf 8634085152666482901082))) (node (node (node (lf 12013756563) (lf 7969876242132420296752) (lf 12013756563) (lf 12013756563)) (lf 14430134467) (lf 3473749) (lf 1053942375476953142)) (node (lf 11879637129) (lf 123710025195679) (lf 774702704428941336) (lf 1026940568519524410)) (node (lf 12148170915) (lf 9224444023324234301610) (lf 8264961094718503436332) (lf 128649974677576)) (node (lf 13356277955) (lf 8121147447) (lf 1035926877187293236) (lf 8855473106447699329120)))) (node (node (node (node (lf 9463472261) (lf 2056390) (lf 9463472261) (lf 9463472261)) (lf 1477229061658452036) (lf 2056427) (lf 981883680853753908)) (node (lf 10671579283) (lf 48934106603593) (lf 3408241) (lf 8855419040162426601526)) (node (lf 1053936882281627786) (lf 1859683) (lf 864774695634288664) (lf 105558754000960)) (node (lf 135252279746738) (lf 132507192090799) (lf 8486367059599694495788) (lf 1117010363385823316))) (node (node (node (lf 1155085) (lf 118759604944984) (lf 1155085) (lf 1155085)) (lf 15906414733) (lf 17248821441) (lf 8855464075059188760628)) (node (lf 11476967587) (lf 66526963769369) (lf 3219847) (lf 9150666024534118629430)) (node (lf 8707709976289488486540) (lf 1603336999258325028) (lf 1008889885857742872) (lf 8412679173491640680512)) (node (lf 16711622837) (lf 16175177937) (lf 1080958476085788716) (lf 1080990361923141716))) (node (node (node (lf 1695903) (lf 13289062432) (lf 1695903) (lf 1695903)) (lf 62128917192777) (lf 3391797) (lf 8043645207327418089526)) (node (lf 15369412773) (lf 1126021967331868826) (lf 131950724382778) (lf 128649974579258)) (node (lf 11879686289) (lf 136355549855972) (lf 8634103130781108699160) (lf 8486529200181396406336)) (node (lf 483383) (lf 2056403) (lf 8043600170231632674868) (lf 8855464095949909688410))) (node (node (node (lf 46732801155093) (lf 7969903274725300846660) (lf 46732801155093) (lf 46732801155093)) (lf 5704933445) (lf 3514795) (lf 981884780365381686)) (node (lf 1450149) (lf 1008928926708908190) (lf 8855211858086892765208) (lf 1117012562409111610)) (node (lf 29140480991253) (lf 15906726117) (lf 8855256905078282829868) (lf 1117010363385823304)) (node (lf 13624729795) (lf 7986798679) (lf 864790089333997620) (lf 9150666047623862812768)))) (node (node (node (node (lf 10000375941) (lf 138001058709546) (lf 10000375941) (lf 10000375941)) (lf 14698537163) (lf 2056381) (lf 1053941275965423668)) (node (lf 981871590588432522) (lf 66526963769431) (lf 3539313) (lf 8634085132875273601078)) (node (lf 26941055131661) (lf 15504023779) (lf 1026904284635545624) (lf 1035933474257174592)) (node (lf 106115288719541) (lf 1080995317913796782) (lf 94563637723180) (lf 1080983764853276756))) (node (node (node (lf 11611021453) (lf 1071975467697684568) (lf 11611021453) (lf 11611021453)) (lf 129756332327052) (lf 3383707) (lf 100061195747382)) (node (lf 8338730055520019054755) (lf 136903762043033) (lf 3408255) (lf 981890277923356730)) (node (lf 16040468655) (lf 1612353545167495266) (lf 981868287690965016) (lf 9150548936441364922432)) (node (lf 16711622809) (lf 811059) (lf 8855419034664868462636) (lf 1117024657037197396))) (node (node (node (lf 11879456909) (lf 1071957877390688292) (lf 11879456909) (lf 11879456909)) (lf 15101206673) (lf 3359035) (lf 8633941017687197483062)) (node (lf 8412526040113556504708) (lf 745557) (lf 119859653066816) (lf 123151745450042)) (node (lf 16174817457) (lf 1630363545429098538) (lf 810742496564248620) (lf 8855473088855513284672)) (node (lf 106115557171377) (lf 1728691) (lf 8855256909476329340980) (lf 8855491117547673960538))) (node (node (lf 10268876933) (lf 5704818709) (lf 3457381) (lf 1053942375477051446)) (node (lf 1450121) (lf 6510338129) (lf 810731501447970840) (lf 1080987063388209210)) (node (lf 169328347742228) (lf 1974509) (lf 94563637608492) (lf 1026943867054456904)) (node (lf 1613893) (lf 16712130743) (lf 8265006135112823734324) (lf 2007176))))) (node (node (node (node (node (lf 1335429) (lf 16845832328) (lf 1335429) (lf 1335429)) (lf 127008023044291) (lf 2039929) (lf 9150449850652492824628)) (node (lf 119307280490633) (lf 999917878962176198) (lf 3457383) (lf 8486466144289054965814)) (node (lf 163831125213227) (lf 141302345490641) (lf 819738700702728216) (lf 1117018059967332410)) (node (lf 9002857885867424759956) (lf 1957999) (lf 1053936877918699564) (lf 1117018059967332424))) (node (node (node (lf 7231862348606289805445) (lf 972854494453497868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129207314800843) (lf 1153058959936815292) (lf 8855419039062914973748)) (node (lf 12617728148) (lf 66526963769429) (lf 3408249) (lf 8855464076158700388406)) (node (lf 1351106279510409228) (lf 15504007363) (lf 8043645190834743672856) (lf 981890277923520576)) (node (lf 136902151184567) (lf 62129856716849) (lf 1080958476085690412) (lf 1080987063388209236))) (node (node (node (lf 1302673) (lf 7969786154746709934100) (lf 1302673) (lf 1302673)) (lf 13893198023) (lf 3195179) (lf 1035927976698921014)) (node (lf 15369281699) (lf 136354476007576) (lf 11543199788) (lf 1080969471201902650)) (node (lf 62126769446957) (lf 9076870067985174806694) (lf 8265105198911463276568) (lf 8855419045659984740416)) (node (lf 1581245) (lf 2007251) (lf 8855446056262632734764) (lf 9150621006130030886998))) (node (node (node (lf 10403094675) (lf 1071957877793341482) (lf 10403094675) (lf 10403094675)) (lf 6107603027) (lf 3547567) (lf 1008906378532159542)) (node (lf 1035927981531652258) (lf 6376087639) (lf 1117012563684425818) (lf 136347495596090)) (node (lf 3959857203) (lf 129207851638955) (lf 819749695819005996) (lf 117653516222536)) (node (lf 140750441906352) (lf 991351) (lf 981883680853540916) (lf 8855464099248444571744)))) (node (node (node (node (lf 1597587) (lf 16845717546) (lf 1597587) (lf 1597587)) (lf 126458200178887) (lf 25233924184) (lf 1035926877187407924)) (node (lf 118759605084296) (lf 1108007568553951430) (lf 3457387) (lf 8265123229802647207990)) (node (lf 783720904639398026) (lf 140752589668568) (lf 8633895965198249279512) (lf 1080992560946430010)) (node (lf 170432221601842) (lf 7449960551) (lf 7896071249239915102252) (lf 1117024657037197384))) (node (node (node (lf 1269899) (lf 118756383326240) (lf 1269899) (lf 1269899)) (lf 14027415693) (lf 17249018049) (lf 8634085131775761973300)) (node (lf 14966579355) (lf 66526426865689) (lf 3506553) (lf 9150620988537844842550)) (node (lf 6936768500368374268044) (lf 1876069) (lf 8855301930079440338968) (lf 1053947873035190336)) (node (lf 12953526453) (lf 17248952559) (lf 1026915279752036396) (lf 1080989262411497556))) (node (node (node (lf 1433739) (lf 13960151120) (lf 1433739) (lf 1433739)) (lf 16040714439) (lf 3522861) (lf 864791188845625398)) (node (lf 11611185285) (lf 122610245001371) (lf 123157516910646) (lf 123151745351738)) (node (lf 12953460911) (lf 1974501) (lf 8412724187497681911832) (lf 8634085138372831739968)) (node (lf 4362559543) (lf 2023635) (lf 819754093060210740) (lf 8855446081551400173658))) (node (node (node (lf 14161240211) (lf 972885284000301124) (lf 14161240211) (lf 14161240211)) (lf 14430134419) (lf 3490133) (lf 1080963973643829302)) (node (lf 1450151) (lf 123710025162911) (lf 8264916047727113371672) (lf 1035947767908483130)) (node (lf 12148170899) (lf 9224435015574619766954) (lf 8412535047308448284716) (lf 131948912214088)) (node (lf 13624713411) (lf 974951) (lf 1053941275965210676) (lf 9150621011627589025888)))) (node (node (node (node (lf 10000343173) (lf 16846274670) (lf 10000343173) (lf 10000343173)) (lf 180325813133380) (lf 2056411) (lf 1008905279020630068)) (node (lf 14698143899) (lf 66526426882133) (lf 3441009) (lf 9150566945342316298294)) (node (lf 1053937981793255562) (lf 6913040483) (lf 83568521330712) (lf 963875879145504832)) (node (lf 1107986675685277862) (lf 131407411994831) (lf 8633941012189639344172) (lf 1026940568519524436))) (node (node (node (lf 17985536013) (lf 108864805601348) (lf 17985536013) (lf 17985536013)) (lf 129756332376260) (lf 1157561459784024256) (lf 9150666023434607001652)) (node (lf 11476983971) (lf 66526426767385) (lf 3416479) (lf 105557948629050)) (node (lf 8707709974640019669132) (lf 195719848296484) (lf 1080947480969412632) (lf 8486466149786613104704)) (node (lf 12953526425) (lf 17248952529) (lf 1116987273641623596) (lf 1117019159478976596))) (node (node (node (lf 1695919) (lf 118759604551712) (lf 1695919) (lf 1695919)) (lf 15101206735) (lf 3473717) (lf 8265006136212335362102)) (node (lf 15369281669) (lf 1126021967331803290) (lf 136348770959418) (lf 131948912115770)) (node (lf 16174686381) (lf 1925227) (lf 8855464059666025971736) (lf 8855464081656258527296)) (node (lf 1581121) (lf 2056371) (lf 8264961099116549947444) (lf 9150612001129799385178))) (node (node (node (lf 151738241974293) (lf 7969930296323065118788) (lf 151738241974293) (lf 151738241974293)) (lf 5704933397) (lf 3375461) (lf 1008906378532257846)) (node (lf 1515685) (lf 1008928926440472734) (lf 9150359763266782461976) (lf 1026943867054456890)) (node (lf 169328347856932) (lf 1941739) (lf 9150404810258172526636) (lf 1053962166686400584)) (node (lf 14161633475) (lf 7986798647) (lf 864790090139303988) (lf 9150639029324633423974)))) (node (node (node (node (lf 13221601413) (lf 1130534359763107882) (lf 13221601413) (lf 13221601413)) (lf 15772278987) (lf 2105589) (lf 1080962874132299828)) (node (lf 10403094669) (lf 66526426882121) (lf 3359091) (lf 8855446061760190873654)) (node (lf 24741897609229) (lf 15772459235) (lf 1035911484024504344) (lf 1053947873035092032)) (node (lf 12416639157) (lf 1080995317913600174) (lf 981879282807144492) (lf 1117012562409111636))) (node (node (node (lf 11610988677) (lf 828752500785184780) (lf 11610988677) (lf 11610988677)) (lf 14027448523) (lf 3195149) (lf 963870381587251254)) (node (lf 1351717) (lf 136904298930329) (lf 3441023) (lf 1008911876090232890)) (node (lf 11745452199) (lf 1612353545167495266) (lf 1008889885857841176) (lf 8265123235300205346880)) (node (lf 9150449853405433594008) (lf 679987) (lf 9150566939844758159404) (lf 8855419057754612645974))) (node (node (node (lf 14026940557) (lf 107764488912964) (lf 14026940557) (lf 14026940557)) (lf 16174948497) (lf 3391803) (lf 8855301946572114755638)) (node (lf 12282290339) (lf 794709) (lf 125357211287616) (lf 125351037141050)) (node (lf 132504104607889) (lf 1630363545428901930) (lf 8264952087519248678956) (lf 9150620994035402981440)) (node (lf 141300197695665) (lf 9224480056518695862450) (lf 9150404814656219037748) (lf 9150639022727563657306))) (node (node (lf 12147957909) (lf 12544182333624451366932) (lf 3506533) (lf 1080963973643927606)) (node (lf 1515657) (lf 6510288977) (lf 8264952076524132401176) (lf 1117015860944044090)) (node (lf 101716973740181) (lf 16175177901) (lf 981879282807029804) (lf 1053965465221333064)) (node (lf 55531042054213) (lf 16577781975) (lf 8412580087702768582708) (lf 2056328))))) (node (node (node (node (node (lf 1597573) (lf 138003205914712) (lf 1597573) (lf 1597573)) (lf 117661570228418) (lf 206716307161176) (lf 98961684234292)) (node (lf 119309428007061) (lf 1108007568621101266) (lf 3359083) (lf 8634040096878999814198)) (node (lf 129204361732267) (lf 141302345441489) (lf 7896026202248525037592) (lf 1053968763756265530)) (node (lf 9002857884217955877012) (lf 62129856929895) (lf 1116987273641410604) (lf 1053968763756265544))) (node (node (node (lf 10268844169) (lf 1507464) (lf 10268844169) (lf 10268844169)) (lf 129207314768067) (lf 210014640652382) (lf 9150566944242804670516)) (node (lf 12617728140) (lf 53332287332377) (lf 3424633) (lf 9150611981338590085174)) (node (lf 97318390292645) (lf 15504007331) (lf 8265006119719660945432) (lf 1008911876090396736)) (node (lf 12416639129) (lf 202317723713616) (lf 1116987273641525292) (lf 1117015860944044116))) (node (node (node (lf 1433745) (lf 108864000393236) (lf 1433745) (lf 1433745)) (lf 14966972619) (lf 3391789) (lf 1053942375476838454)) (node (lf 99517413499043) (lf 1794139) (lf 12080070708) (lf 1116998268757737530)) (node (lf 167130062790700) (lf 1892581) (lf 8855401009271242670104) (lf 9150566950839874437184)) (node (lf 12685058221) (lf 2007219) (lf 9150593961442522431532) (lf 8412724223781565628506))) (node (node (node (lf 12013707411) (lf 108864000622640) (lf 12013707411) (lf 12013707411)) (lf 6107619411) (lf 3457353) (lf 1026920777310076982)) (node (lf 1368229) (lf 123710025195735) (lf 7084324427007554584600) (lf 1026938369496236090)) (node (lf 3959873587) (lf 9224444023324234498250) (lf 7896026213243641315372) (lf 123151745450056)) (node (lf 140750441873584) (lf 8121147495) (lf 1008905279020417076) (lf 9150612004428334268512)))) (node (node (node (node (lf 1597603) (lf 16845766704) (lf 1597603) (lf 1597603)) (lf 1035945575865442498) (lf 16711884985) (lf 1080962874132201524)) (node (lf 1269787) (lf 1777753) (lf 3539307) (lf 8486484158687564480566)) (node (lf 8633859947400709554314) (lf 140752589668560) (lf 8855256894083166552088) (lf 1117021358502264890)) (node (lf 101167352135846) (lf 132507192090855) (lf 8043645201829859950636) (lf 1008923970718318676))) (node (node (node (lf 1400971) (lf 108863463424048) (lf 1400971) (lf 1400971)) (lf 13624713357) (lf 17248952545) (lf 8855446060660679245876)) (node (lf 53330676293657) (lf 66526963769417) (lf 3539321) (lf 8855491097756464660534)) (node (lf 8707709976289488486564) (lf 195719848542276) (lf 83568521445400) (lf 1080969471202066496)) (node (lf 106115288703129) (lf 16175194321) (lf 1035922479140995116) (lf 1117018059967332436))) (node (node (node (lf 1695883) (lf 14497022040) (lf 1695883) (lf 1695883)) (lf 16040845519) (lf 3211569) (lf 864791189650931766)) (node (lf 15369347237) (lf 120410684874907) (lf 1116992772475125814) (lf 125351037042746)) (node (lf 132504104607919) (lf 2040037) (lf 8486511163792654336024) (lf 8855446067257749012544)) (node (lf 532539) (lf 2023603) (lf 819754093865517108) (lf 9150593986731289870426))) (node (node (node (lf 945853788618653843) (lf 130855172767854) (lf 945853788618653843) (lf 945853788618653843)) (lf 14698569923) (lf 3539285) (lf 1116992771199664182)) (node (lf 1515687) (lf 122610245099727) (lf 8412490000317058220056) (lf 1053962166686400570)) (node (lf 12282388643) (lf 9224444022773874507946) (lf 8486322023603420708908) (lf 136347495596104)) (node (lf 14161584323) (lf 974935) (lf 1080962874132086836) (lf 8855491120846208843872)))) (node (node (node (node (lf 11074084997) (lf 16443179174) (lf 11074084997) (lf 11074084997)) (lf 1477229061658452036) (lf 2105595) (lf 1026919677798547508)) (node (lf 14698111123) (lf 48934106603545) (lf 3457393) (lf 8412724203990356328502)) (node (lf 1417261) (lf 7181475939) (lf 963853888912834584) (lf 1008911876090298432)) (node (lf 135252279746726) (lf 131407411994799) (lf 8855301941074556616748) (lf 1035947767908483156))) (node (node (node (lf 2195469) (lf 114362497957968) (lf 2195469) (lf 2195469)) (lf 129756332376204) (lf 3482023) (lf 864791188308705334)) (node (lf 12013887651) (lf 136904298930391) (lf 3359103) (lf 105558753935418)) (node (lf 8707709976289488437388) (lf 9003074083391570215076) (lf 1116976278525247512) (lf 8634040102376557953088)) (node (lf 16711688377) (lf 9445818464107209818288) (lf 8265123224305089069100) (lf 1080992560946430036))) (node (node (node (lf 927837191354318986) (lf 828755800930730020) (lf 927837191354318986) (lf 927837191354318986)) (lf 16174948559) (lf 3522869) (lf 8412580088802280210486)) (node (lf 99517413499013) (lf 1126020317460381850) (lf 12885491776) (lf 136347495497786)) (node (lf 106114751766673) (lf 61030076604459) (lf 7084360466799689891884) (lf 9150611986836148224064)) (node (lf 4362477601) (lf 1859795) (lf 8412535051706494795828) (lf 8634112174264247173210))) (node (node (node (lf 10268876947) (lf 8191327254005001420868) (lf 10268876947) (lf 10268876947)) (lf 5973385285) (lf 3391845) (lf 1026920777310175286)) (node (lf 1351817) (lf 1004422578034032798) (lf 7084360455804573614104) (lf 1035951066443415610)) (node (lf 169328347856916) (lf 15906726061) (lf 864785690750566444) (lf 1080983764853276744)) (node (lf 15235375299) (lf 7986667575) (lf 7896071253637961613364) (lf 9150666050922397696102)))) (node (node (node (node (lf 11074183301) (lf 138002266783818) (lf 11074183301) (lf 11074183301)) (lf 14698504387) (lf 2105581) (lf 1116991671688134708)) (node (lf 12684845197) (lf 48934106505241) (lf 3391859) (lf 9150593966940080570422)) (node (lf 26941055082509) (lf 15369789635) (lf 864774696171208728) (lf 1080969471201968192)) (node (lf 136901614297269) (lf 1080995317645164718) (lf 1008900880974020652) (lf 1026943867054456916))) (node (node (node (lf 1155205) (lf 828755799320117260) (lf 1155205) (lf 1155205)) (lf 14027448519) (lf 3178773) (lf 981884780365168694)) (node (lf 55528894341157) (lf 136354476007638) (lf 3473791) (lf 1026926274868150330)) (node (lf 16040452267) (lf 196820501119079) (lf 1026904284635758616) (lf 8412697187890150195264)) (node (lf 1414162721943142426) (lf 1666396739890462770) (lf 8412724198492798189612) (lf 9150566962934502342742))) (node (node (node (lf 11879456905) (lf 118759605190744) (lf 11879456905) (lf 11879456905)) (lf 1080987069898670224) (lf 3473723) (lf 9150449851752004452406)) (node (lf 15503515811) (lf 1826911) (lf 128655746220096) (lf 126450682986554)) (node (lf 8855301943827497320592) (lf 1630361895557480490) (lf 819749694074175532) (lf 8855491103254022799424)) (node (lf 106115490054320) (lf 2040053) (lf 864790088797077556) (lf 9150666044325327929434))) (node (node (lf 12147925125) (lf 12618104422856315822162) (lf 3539301) (lf 1116992771199762486)) (node (lf 828759099600830600) (lf 6510288929) (lf 819738698957897752) (lf 1035953265466703930)) (node (lf 99517816152213) (lf 1941733) (lf 1008900880973905964) (lf 1080987063388209224)) (node (lf 15369543875) (lf 16577781943) (lf 8486367063997741006900) (lf 16845684872))))))
set_option maxRecDepth 524288 in
private def p16312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246641f8916913b0fb41c5889c91f7072c48c418388a605da02cc8fb0305004e009805900510936126820883ef07dc1ee496784360bba4b2c08f04320b524b1c039046d25862438450920310bc12c831088df129423b832e88d710041ee43b983fa11ac13e83b9077a0ccc4a3817688d711ac237847b08ae24024afc1fd12bb0c5c197495b883e07924acc223047123d647a8176920b0e2418b890506b1255e1c3831906b104ce0e58383008204ca221c031005e110a4aac1e102860ea24a9c465092923f618b8331107f23f423f411f823e20fa4a8c031005a0b524a7c2b71261252e018802f076a00ac004800106ea252a1b7c36d06de0dc41cf494d894a114c466493f86f624fa4a5c20304712526198894788f611524a2c02b005a02a24a1c1c5092d012e027804b006200b449c82f505a925062528453118924fe018802b04b208da22fc103037e0d6c246845e927b0c5c19848ed87c623b249dc25f046d24e6018802d04d20b5a49bc1c5014d24d60e281e29267108c05348b387c622ca498c3f9082124be0e1888885770fe415d842d082124b605b80b907b9005e00b802892570cd4494c8850811249e18b8332924b008c250492391320d6a490c3a9123f10dc25541e786ea0da2035c06b0135051e0118010820b051c0f38104923b0a0c125820c920f0914483491b82d207240c24919808202aa145c24f0515245e18a8330922b0cf4489c48108e922b618a88ac92230af4186490f80fa0612486c0cb0305242e2168424896b09a4169442987be10a425a490986e21092483c1f304112416197890388ca122a480c17911ff0eec19948fd88ae05d247dc3d9066d23e6111880e91ef129446148f587760cba479c1fb113d23be1f2831d04460b44477836691e310bc21248ef870a0b7c21348ed83821092475c1c1030923a611182d691cf0b7c16948e5807608da471c31d06cd23860e4843303c5237e11182d091bb10c40ad81e891b70f8422248d98862109246bc1fb065d2356190831f0021233e0a28122914f05940df48a18166043a44cc4a7091522260a881e0903f129c2054813862e0d7a21ec32306cd0bbe177826905a102c61c18238806b00d421e80b0901f09a417382d0876b0dcc1da480b8082029a220c32b088120260e48182900b08fc10447ff82d2060a0edc1db084916fe1ba836c89730c5419944b586f61092254c39f073a110e191836c87230e4402b4037816200dc21ec43d088512860f78202876b0c741b6414186e20db2048c14101210ece1da83b3084904c61bb812e825b04c4211812c893b0dd4212449986ee04ca0f7c1f103de0f72241c11f0b7d065e00f8080832310040c8418f831e0f3c0cb447989521282239c4a9090511962548478888f12d4223446388ca118a22bc46508ad1136232844c88db11cc236448d89321232242c4990909119e24c846688f7126423d43bf89720efa243c4b9090d120625c8480877f12741df47fd805e229a258c02f1141061e1f1818686d3104c1b44115805e0452086c02f0219043e017810e822300bc088444f805e2222089c02f02250b4e20a82d286db104c1b642d5882a0b5216bc41505ad0b4620a82d0866f0f8419b436b88260daa1b7c41306dd0d9e2098366830b0f8c0c2418987c606220c1c3e3030510461ef8410889707cc44c444586fe1092220c32900210d5e22a84990895079e227844483bf079c21081de828312c422040e9828203a440f40eb848608da074c0e90282105c20d81e11016202440781d701d5050607e87fc81d7233c20984df102605041ab40e98ffe03a4075880491a300b405688d0828309340a048d180c2090402b47ff81f61ffa40ac14d00ad203607c81e286af20541ab880c8937126c232846303b1194e468865291a700bc09c8056868710542098229806208a20a0c14108260d0a24fc4b5093e0efa468c1d111a1194e20a83a18ca6074c35d434386860e82468c415039e18fa467c02f0826233a22ec4b508b911862538460919f02d409e8114887310e423644a78952129a234c4b508d123360b281769197073c32d46918d220b6c33d48c983a21b0a463c259076d23160b2817491870f9420448c18792065245fc24300ad116e25c845a916f22d420444b3916e102221ec4b3087922b619885ad877e16b423a45bf806a051c21e844f8966113a2d6c4b90939125e015802d014d122625a8488886f10dc24b409b805a026a25bc8ad08b512b62d685be887310e4256443b887612da45ec3e7080d11c6238845a9177059445cc40b116f05dc45ac4a508a712d4229443b8876128c20548b38392109213fc3f304fd22c61fd83df085a069420848af87ca102a22cc4b908b122b625c84509157058c0bb45ad85ba16b2454c42d07be06dc20844a189420efa238c4b90945057625c8470829f05740a78056914f02e409f810e914b00e405348a387a20f0c44548a1827a043a44fc375044608d244ec427074e12dc25c849091370f8c0d681c1030522661228206912f090412f428b82760e7a142c28b079a0a1244ac3050849224e11f81eb041122461c183d3078a223e0e58424911b0f4c1e2888b838a1092444c0b50219221e2048331110b129423bc4b508ed220e0718194910312e425b487f87d20a84205487d828a0eaa072c0b5027a039243dc1450241) (ReplayFast.packedGroup 6 0x73c0e8863c8e4f24ec33f47178e2e1c8439882a30ea11c5e39382a9054a1c5a530c6b703a6193a52fc1d1039e192a52ec09505ad019e033806907b929261f28a48928305940b18640901b2504461479384e20b4a318c5cb03a6177a30fc61f05ba18c2253c4a712e51dd63b582db0ee91dce40681e48a6f0a842a0429f853e14dc15582970ee5152627d82b50c0d09de1f28277125113a62a482a9055a13a22a4c59b056a13aa29cc2a9056a14e22a1c713053a1c8a14fc7930a860a7c3b745378a6e0a4c2a44983930605d21afc10104320d7a52dc0dd032907ae0f5820a94b30c5c1ac4a57835a237252ac145149d294e16d85ba94a30b6c3124a4f87122484457433b870e0cea4dac4771369293616d858e93ab0b7c4ea4a4b83520aea524c3ef07e21a2a132c26504ce1e4a523c25b04aa015a522c3fd07ba264619289909487129c50441dd83ba0cc2520c2dd0f2d28fe06180d1002128f60da88dc94770dec11d4a398fce0b743d741dd88f607724dfc9bf145528d651a840c946f101c51ac885127928ce1a587e88f9b28cc3e643b980e60ee2519c2db0f49249e18b8263077e11d4228892704f605e22dbc5b705b616aa518c0e7032928be01f80aa8f570b743d54a2d82c601cc0bb40af828a02ba2d4c2d905ba16a2515c31706b528a601f80a68f2b0b743ca478f85ba1e3a513c0bf11f9126e24d83aa8c370b7430d461385ba184a3cac2d90f29006e05280a70036020214cc3e90531289602482f49407280c3d142b185621dba511c1b111c528861c48a06943f08640fd8234943b05141d444918902124250dc38907e2109a50cc389028a281a50bc10106b5285604780a4821f02cc08740af815e0762509c389074d1e063c0855093f70a9415482ad0a65248e49184088d1b0b6c16e868c93df27bc4fd49af87d60f9c33c499f86fe00fc4cf494f86320e341ad4781854e0aac3c040f381ea03cc0ef493b8d3e0a8c3374439887209f2393c93b0e4d18464a786110c620a8c30f494f935e253c1578606935f182c154861492770abc38947c38cea0aa4332473d85ba0b6c39e45518aa214dc1518542808700ac0188043009e24ea3b8ca130c42184e16c861285330c641c389ea85231dc414889af05311e3e16c879a8ee31e3c3b887c28f1f1e3c3d3829d0ecd1dc614a82a90ee1284e31086148f871e0414987c285331e4c14c876e94230c840628336941f0c641c3835a941b0acc14d82af0a6115162a282a1056a1dc22a2c533053a1512505c3eb07d21942114c2290471017611c805d04bd043e09c810e91730f9445c4a09871225ca503c921118528161c583a694032804501c2dd05b21e62500c7cb0f4527fe05f89e587ca279245ac8b502f527964f288c2864f0ffc19383dc85c30b9417087c293fb221420346738ce60b6433a4929925225724e4c9c90e4927ee3ce82d90f4d27e63ca82d90f3d27de13187be93eb01cc4d647cb85b60b743e549f384b2269a4f8c38d07da109a4f7c2dd05b61f3a310c2db05ba18821dcc2ab077127ae14e89eb081527b624084a293d712ac242833a929302fc18a894903ed27a605f831507ce221a4f3c319071a0cea4f2c4a508a605d41dd888693c7251c0bd49e187fe06524efc2dd0ea11fc616e87f08963056c258483f817e0c540b1883f0665277605f81f782c605d20fac1f503ed276e05f817a93b30c641c6835893af02f444349d584a20c224e9c23d04bd2746466817702c6190a4d1c1c3134526b64d6840a916b22d42064229845208f411d481f87ca207a4e7c1a1031d26fe245846512b901460288053137d273604788a693970034003808093930b6439349c787be10ac21249c584d600424bbc31907ce25da4e1c46d08f9270646688b5118526fe08a800f045126f64d984a7894e12f24ddc2a505521df24dcc2a505521dfa4dbc489136b124c1d349b387da0e2c21349b18f6e0e2c3d8478987120e343c447eb87120e343f547b387120e343d949af85360abc3b2446188c207624d6c975094926ae13683dc93530b6c3e349a7885e0c3a1e0c3c10849242e1ef890a896f229c25b88c486c30c641c6836088770e2421d49a5839e1c124d1c151026d1e1e3c3878a9343080406c8336894f129c461499f840208ea4cec1a3031d1e1615182a50f0924ae0fe892a85230a8c15282910ee5261e0a98136929f0a8c152861091df0dd4477490f87da261a140c3e905010b3605682cc91c7072448747fd86e6238a15dc42b129d06e60dc82ba889f0d8c3fe413d827a113a4cdc34904112666127813f00ad265e001800d040526561d5891f0819264e1ed819485030a5413182808f0f0e2c1c4878693230c9c008443b87ca10ea258c431076d09361a0824c816b02d425842cd848e0b324c0c375065208841b3439b839610bc4c04399873201541cd498f862a245c1c5891488df0f9c18a846f081125de4bb8408931b1084055443b8876109a4c5c30708491186230840c931301c405541dd895610320edc1dd03b5261e1c5833a887310e4206430d885e0c324c2c0bf02f6260e4a3833493030df4212497f87d625f645b88aa92f70d0c074497985ce0b0a4bbc3bf094525d6229817a92e70f94213497184460d9a166c2cd05e525be1c18041047525b618a832e929b2534206496b817e0cd24b4c26304fd)) (q (ReplayFast.packedGroup 6 0x23f241cc1a9126120de1e783c707aa0f6c299483587da279a3e1c1c311110ec603083b08f4f0dec554424588260912316c41312310e3e1b8838e832b25cc3d3417182e2065230dc37114d914be1f489ea8837106c3e1429f8a5e0a7a193c16f064d084641c8835042220da1d5c14304a20eaa0f1c1c503c517662ec861b0c5924860d28ad48c032484204439d849e0e722f6c071142917662f681cf03a618042ec8b0583422b52581c0e3139d2c060cb8136953b06dc56a47f98542213a3fbc203003a08da3fac7f50fee0e343fc47f587120e2c3fa49b586fe087c0ff82388763090c1d842ef85de089402b82f185e229d23b2c389136a257229cc36d06ce04fc1cf453187162a72297c52f053a14e2297c52f05420ab43b2452f8a5e0a542984aff8042080a57ec16502f11ffe4f18916833f067c3ff4afb8716281a4fdc37313f52be6239890e902f02fc23b8453102e0cc257bcacb07ae23a20a7c14f086226ea0a0c44102812bd637282dd0df91eee3dd82dd0fe5260e0b2898295e700844e58202823700cc08d811e95e301fc03c899095df00742504aed871228aa0f1c1a303c527160818a0e80d301a44e24aeb834e03840c74ae9885e2422573c0e3031d2b963a8865095c70bac53a497186ea25c2570c00f021a044c09f898095bf06c449d4add86f623c2484c41312110e461c9839095b701c447d41c7838e032c5554ad9883e108c0f04ad7815a026a56ac43312692b4e46e835295a30c8c18e83528b3b167c16c859c953b0c5454e435786ae05d2567c381066d2b360fd821901610bd61ba83fd079a23a446f8095048e0bd2565c2230b7d298e1c18a6285c30b8421348d9838a236227fc4ff03a2144e0e9851284930e641cf824906d92b2610e88be80c7050c03149fb863a0cda09dc061027522fe1ba843c827704ec45f453d800e00a21d8c3b104bd14ce4968114828f07bc0a342b1856214cc4fd82b5055e14f23cfc2ad05661e7a4d2c9a50ead2b1e39481cf0db92b16562865703a61afa562c1d11587073c32146c18d8207440e7864495032a042b081d30aed13b632a81d30d790a9e27682a6958307b410144ff89fe140255fc5d50ad602fc34b4abd839e07443204a0d83a22832254c4a906d5010e1bf804291db10c4476436f809e0134018802f06dd234e09a88d3026d2aee4fe895c920b08ec11b81fb0432241255cc21b05d20b4248cc4150ddd0ed60178031076922de1f588b703ed205e1dd81748ff7205c07e87fa902f200c07888168b5b16b419747e7817e24623d7c01d01551e163d787850fcd1dee1548ab88ed31dec3c2876895730abc3cf4ab787fe066255ac165020606fa559c32306d1248e18c8387124522260db88889523050c54842838506112a123c24f048e10f2241c1d709052ac620a8424955f257c15489fc955b0e241ad42d380ca01a41694aab833a1ffa554c25904690e3e1c7843c93270f344c946c18d82074c32c4aa7847e0832552c92d02192a8e10c82d0820b0464082424583960ddc4e3420f88560c42040c015010107ce12281f3041d28f600980fe830701cc0c145c7838a28f227ac3e7071a109a276caa309da0a9427542a78b6a171c15384f495470acc15685aa9543104c1ba890a953f0e2c48b847712ab124c4aa4a9d874e254c1974a998dea074c34b4a5794ae281a0e0c1c11531089e11382d09537068c0ef4a9983361ffa548c31708f612345488330936f0e240f28143140d0d664db8358952f008c53947498e920b7439440b98222043405c8366952b0bec1d34a9382ca0efa548ca2b017a04040974a57828607824c7c3ed131d02c602080b09277072449d49a18382295a4acc433061d24461c189a0911f0dd44ac41ab885624420abc3fb085606ac447414b82ae052c02b49bb838a0792486c1c71219223e15e84108f470e0c447476b93761dac15787a2951f007401080a2951b00ac0188238951700b401882d69513073c2f040bb8642031406e816f0175064e1ec83cb03252a1e06e80ba8e4f071405544ff839e13fa177c2d105ae0bbc05680568497092c39341978156029c0328196950b008404042e3812e01dc05442e185c20b8c3e74a83839202ac053807910c1048608181208a87150c14a82a90e2912d617384b492c325841ad49ab87fa26aa430c02d0021215e16e85c6823f218408f885694e700c4539446b882a11aa540c1d1039e157a235c76708d529fe2c582dd0b2129f612082f486c3040c1b04793812e1e4a53dc139022111ae134846a94f304e409d836894ef04e408640b38166044a3e1c0a7015600b43e18065004203a4539c1ed002129be53786cd05521b6a537c2a514dd27de15285148f87003c00584150136014c4bd424b8f860abc5394209849608223cec21f0469099613289f70f3929d604a82d294e7198433282a50cdd29c61ff876707b9154652f8550941b073c31c49df93be1cc22a2ca0d0a8929be15786c894db0db41c9810c94d701e40084a698b3e0a942cd47bf82d605b4008476782de1d9a2d3c5a70b8e0a8c2da476782e20042299c5330a5e0acc3b34533855a0a9429947a7884e0fb43858781839e1d722a8c6c703a6197a171c2e30f7d0ac63c0855105621e9a533c40104da05c41ee426784ce0b9413f4a6585be129a531c041046d24ee03e81888ea3) (ReplayFast.packedGroup 6 0x1a8a082c8af094a12241f28389149e2b145408a2b146e05140818104864b22bc25283e5158a0c945c58a61966224aa51fc1af14330aa4501c7250c76073c32748c983a21cb2392c1d114c10b6603784050c720b642a388af094a11dc4648ac51196257c3928564919322bc2528ac5064a14560e988c8864b11dc4af87ca85b30aa415a82c98a0a074c28a406f96a201ba057c07d168a2b7a037c3fd080a0b1403781ad12862e14007820500d101be0e48405058a0ac41fe8639092e02bc134806f02d62e041028a6b145e1efa037c4150392125c1f183dd064a2bc40c3806f147d07360688021031102be33985a907d6101c25284af08ee11742448463039a28044af82c90d6e145405786da839b1d240e686f505b21baa150c2a11197232c32342a187ca10141508407094a122452a863716ae195a3e5c1d116f51c9650c864e8593059c0e68103037e0b2439246758cea141432780af0ac91b662d486d90f96040c37446d99406040c346c6d905b21b6a339c68d0ce52ab61f58407094a122451b8317149e2ab40e981049717074c3704955871225525c4c389143923ae1f28928913719ec2e78565156a18ea34bc69705ba19da034cb81035a226c47580d100d12e0e34e82dd0cf91e7e0e986e28f230b9c5c14547835a2b5225ac097096914de29b8791055a151a340c79f054a0acc282429b85361a0433a429b854a0a6c3384b878baa0a942e74b798a1607442944681852a1a0246cc3e716f11e7e28482ad0ce915363cf854c86f30de41f088d88a27144c2804b8596fe03440618b7c8d371a6c16e867a970709a4146406980d20a225c0c3db05112dfe0e48809031201fc3df4b7d839229ac3df818496f7074c35b4b7987d20fac3424b77819e2c625bac67905ba1a625b9c6a50e0607343aa4b7181a62b7a561cac30cad288e16f8251061527461f18a2303920f5456e47e583a61b723d6c5d70a1619dc03989d08b6f1eb416e87e48a7f0ad4154853e8b5316a42db4b6f8bde25960e7860286bb040c55a896506b9222e219888a96db034c5554b6b8dc60b6c3784b6981aa03140084aa393b2299e16f8aa28f4b0abc3d248f1839223c212ec3e108260c74533425784ba095c02b4a4185b229022a6c54d054a14fa4e1c9c3066518ae31582dd0c311f863a582dd0e551ea63d487e085e309a417840b981720daa179c04500920bca512c04514492bbe11a8aef046d1ba616d82dd0dd113e615682a909f12b06560862896cf187416e862e96cb1cbc16e874e80df025c03747a985ba1ea2560c2dd0c2d291612c8b1914c625bc0118ac08eff1dfc16e876c84d709ac5224b5b8c0e0b6c3044b1b836a2b52366c0bd163518e60af866a850f0b9c143415f8c72074c0af86cd05ba1b224d0c66105ba19920afca0d16b6057a31cca0d02be268431c4b5b82b60fc24d0c5c707ca2d6c4d085cc96c701f45b0c1b101152d7e0e5880a964f0ab45934b5d8c72073c3264b5b8cc2198c593850296b3105456e4b5782062bb24ddc15107e310cc4dd415f8cd60fc45ad83f103a62d5c0af85cd05ba19945068433137627fc0a8856296af2d641f8c15f0d9e18e42f083f102c627fc2598adb0af1057e0af866b8cde074c36b415f96ae057c506866b03a619b2335c66b16b7074c330466b83920f8c16e81d3082a199421989b7093a19aa5acc1d30ccd2d5e0e4815f07c61b2436a841505ba1b345ab8a0c8d970e243654b57886626dc24e86d28cc71984156850282bf198c0e9815f0d912d5603e808a96a7032c58f46638cc20b6c3314397872a0e5c02b4b5195be01f40d88b44941b28343268a0d03a61ad25a7c92d0225204e0818a2a85930b24409448788ea121c5154b4d8206204a5a5c14902a6015a5a4c165144d0eae1d5896e968f02fc4c14a35946a1762548c1cb15212d1607b808896872bcc055481582b220525a0c0bd16392cfe1108afe967b094443e4b3b817a24f259cc0bd13452cde0e28428966b115423d891696670af41074aa1838a2a82090c12112792cc605e8ade95230e0c02081348d9710dc54883a882bf0b6c3654121824211fa02dca7900b6057a3fbc7f7113d2cbe2498a1c844f2c441138010965b06d40ef4b2b86ea223446f4b2986ee1092535c07f14d5238618c833a835f06bc47041e9838a07a2593c073117523b61bd88ec964b040c4df4b23870e2872590c0f5163f03e458c4b1d82aa2c6258dc1431633072c0208383026d021e04388fa962f0c5413183f303fa16b2552c315065e244c487483d92e20f5c46f47f383f609f21b6c36706da04fc5524121889a04823d2c7f313721e923e4c11910791e863e482db0f411cc62a1873b05261cc258ac1d30d892c4e20a83dd162309c41378010887b10f429c435b88121294244860102320d6a491c3e712452c3e1f38600961b1c7c585c1cf0da92c261bb832b02120da24ccc7eb0fdd14de14a853680df09c403748bd805e266244cc04500a6097a2cfc8bd1132283a288c2a9054a167a143c269050d0a861508b090a220a542834b09852e0ab434542a18a0a19c4150867e80c3018412f491b833a246a583c1fb159f033c5674a8782120cac5434aa9804e03fa536c223117d28561c2897088e3229c2388406887b0e5c21e497381820334008491983a217260e785c891fb11740df488982ca))) (q (q (ReplayFast.packedGroup 6 0x57c4af8ac482cf03941f5843f05020724052808f11f6150c20386b7099612940b388fc850303942a183eb087e23ec20384a508a60a0221fc3eb00e201f44be85f48123024421f44fd96e2039227dc2dd0be9039607284fb09fa1414154850289fb039415a866309f7074428981d101ca0ab45bd42a589f60a9427e451188121294244831712521444443445982c611621d5c37f03fe1e72186c96f14e6298a072c30d01ca232a19dc3ab1631060e0fd807111e9039618680e500d2060c292833b0a5b151452a8a808677158432e8659067618da292c53701c90d8633e8a0f0cf1060e1a6830d01ca060c39a80690a4a0b6c1b0881f09150d8617c81c907c62b7438a841501d21a3c31f821906c114962b286790cee18ec2068103094a1224297418381ca01a418685250306145420684ab095e10dc231852d05ba15ac34e8b230d31060e18680e50392060c065855f8ce601041c189670a8e0bc44694525869a0c3429280e500d210342528ac30912280c16e856b0d321904081852f871a28aa292c73501cb0c3407285250ae2172420684ab086e14bc0e78b890abd14be28786490a5e19f22b8c5cb0a02193c039894d0c6d14be039894c8a5b19d433e4525869a0c3407287128a43103425284770d2e0d7c49e827f85ba2afa072c405037a0c340e5840d094a122413f8521019e0e041a380e50286293c3558a9106320e3450b4521861a103425284530e4a1eb213fc155069a29141a681cb04fe1a5a28ac65505ba193a13fc317080a09fc0ee44df8dc20b7437c430d83a20c3426f427f817a0d2413f430d83a20fac28a8407061a01a458a86c1095612141f588e08a1b162c397872b138a1ada186c515061a060c286834707d6101c252848908a61364292880f043214844ab86c08a1b0fac20384a508a614345bd452585b617e451685248a1b0b7428685fa8a4314b43018b270d8914561a6830c8a1b28b429344cb8d6e040c2c5445982ce177a19dc1030b3d0c3656287cb07d6101c252847712be057a150c40506a509fe0de827e853321ac4ae42818e52162c4ee85f484ff05541be80e48307060c13f80690502196c28686870d5221fc2558437053214542b8812f069a1aba14cc27f0502060c0e480690d5223641f182990ae21a4434d841515ba0a84357429981962c640a181550d5e0e2c300428183060a6413f806911b2060c20384a302ba0a04464429983a21cda13fc1830bb209fc33d850d0d0e01cc1f488bb0c8d09fe0c185d907d6058c203818d894611640c64183867614840c1806911b2101c255843704fe0a641a687f911b2101c25584370d0a0c343558a550add0c3618c852e853309fc28a818284ff060c03488d9080e128c0ae84ab090a129423b8521080a0b0c14c815f0996257c34186a104c609fc16f830d0d2d0a6646c815f0d462abc14c41838a42101419d81bd081a12ac21b8183068e0d3414c86610d0a1034251815d05011fe63348563164619b2330c347019e0e0420282c30cc2072c072466181f620ca14cc6610ce219e414c867c830714840c1871386be1034252845308ee057c4af87ac86bf173c33b89ff0ac9060e20684a5091211dc20282c3037a14840af871312be175c285868300e6060c1f489ad10920eec05e8af306bd1c4e33885cf0cee0fa438945158a2a034c58f452f871a14ba39ac0cb16391a1634486851646159a38ac56b16b215a2389c40d094a122451b8317157627fc05e81fb06be1592290c1d1067710145058407094a0b0c23b833b00d206f41a3815f0a421fe4391895f0e651486290895f0a510cee5058407094a12ac24284770e261c54391873512be0c64399834d06761ce2389ca0b080e128c0ae84ab090a1c4c140879f8e561e7c3974713869a101c251815d05021ca43958713062e0e344f5487987c623c243ac51112b921ae0fd835e825f0e2c50e40e5825e04dc0728a3c8d471a9435086a30f3e1a0a3e1c41509391e9612c8a3a8b4f10b43e142ef84d20bba08dc14302350abe15785a68f3f0fcc4704725881a12942448477062e2574365c93d0a2307ec05e835e82bf10140af435f95220d7c05842af94d2144415785aa8a3f1b2c15682a90a3d1b2e29082b50e251b0e3a682dd0e59151e1c1803b130d01a6034853781962c7c28ac0cb121a05ac28a4115826e045409a451595222c6408ac14902290e9643a886b074a21e2192c8c30d9612aa034c347069201a2012c03f004901a65a8806880df10143d24069820a01bc0348515064a0b742a381ae8a2b0f9429b832516e6145432e8545839e192228ac515080e128c1df816703a21b121dfc317125209cc1df4069880a15140d68ad5128606b41fe8b85001e081416280688a8b01bc1f28405064a2dcc31c8aaf0d5e14560e9870c864b1e7c33e41af8d3a074c37d406f80de04160b483ff033a220a037c4050c7201bc0828325035e06c420282bf16a90c961f28325053a0aa439286708a0f2cec56f410580de151420286390a8e141c08288cb0a0e041428a4507853a0ad428b81d30a0d151603784050c7215141f28407094a122423b86c303aa28fc34d8697149e2bb44af8a370232159251fca3f17160b740e986f8947f2ab43f282dd15311b0e082851511950b660e986c280df101431c806f05b206bc51f83e5064b0c94082867b14c2) (ReplayFast.packedGroup 6 0x4574804305761542000c007001a000403e82bd01150006006800705760d3c06b8001001200540c2400981ae003400382bb00020d3c0158071101202f4004402b801a001c15d834f0002035c00ac16114062b143608511162e2832003c52d001a104c0038375138d00265018ac5141a07f414b4007800e000400480150806104c1f181ef03ea1582004c009002b252c5c24009800e2024068818500f2002420980d304d5001e00083d906de2e14003801500020f641b78b85000e00340158245096500ae00083d906de2e1402c800106a5005606584b280030054471800106960a7c161884e802b035c1a580af002a2e144a58542802b00540c480f7104d00561a580d70a8605fc0038009079e0f541ed84b3002a209a000c00110120344061800d0576035c0d78009005506be1f184fd0a85000600081af01ae003415d8464835f0d1c1fe800d068200043c8800700120aec0b683d507b60ff4144828d06060bb4459809b126608cc11881f8800305ac5c28001005700ac541400d875a06bc00680d706a211962a8898100850ec61d882dd13321fac23243b18f6626c20d7c0d7001a0ec44c0852d069e2b143608315141a280c0fe896d08ea120416e890f035d0ec606b800d1302010c1d842979406144427f82970a4914b606b854287630d2c2a843ad892e2e120f8c0d313f5003629680e9001a0dec1d688b2801b14b42a2800d039b0d2c1cc400d869e15840e68203001e00340f8850501960c341d88b188ac30dd454680b10abf2e142aec329035b2b840d6454581ae0f8c21a849d0a87010c2a8452d8a5a0d440188b8501ae0884021821f13dd14b606b8031170a088402183990696035c2a84525958a280c360851104c60c544e1827c8a43011c024839e89930ca4264451195ca074c3a886b88a1b1da43bd87848a0f28642a8450586ea16fc093836686db27ec1b98a7306d907e60fc899106a510462158410893b104c24e405f923a0c3a00ac3e3002a004c02f8047025912ce3df8ae1096513261b8861b06cd12ce1ec81ad0f7d11961c587e8873b11941dd8330821b043412441ad844216fa014c2dd0fd9005e52985b2802b005c01480150311035e0d680d6825b04b409b83770a65035e25980d701ee24ea06bc943170a001c26484b2818f2dfc06380d716f909ae1f1835304d62e121a2c39d07fa26441a244fd88260c8c266c9ab04d60042264c02902b2077a143c1f1001a003c5708286896706b441344598d2a0b6c33f43698cfe0d8616e869e86bf040c491435b8f121e1a171c20303da08da14ac37713450a1e53985be84ff10c4484424984920da2093c13f021901661bf81ff00b1043e093810e84ef1fbc16e87b680df26e4037424b88020ae4143406f80de1db20eec9ed081106362be82db0af5058e23b848912ba287c52c40e587ca0e241ad406993b2299c4f840438086058c465404380d20d1c125804301ca063415c816303ba0f941cc8409095610dc13b827f10e203f441d427f87120e34355424b80d20d1c02180e5031a072c47d807b00ee125c0b182b903ba092c034427784ee09fc15487f90c9909fe3278565164619e213bc67d055219b2125c8d507ca10242528489159e07fc00880c915222c6408080f901f60d8441982a916b906360c684fd00d10636034816301ca06340ee824b07ca1024255843704ee19442b38b890d1109de0b182950a5a1322125c64f0ce219f42b283e9028a0e2430041dd869a01a20c6c8fb039601c403b807b092e23541f28409094a114c0c681dd0ba2233431e41dd852a098c5838438831b173c466863a80d30394021818d00d20ae45b14069958a01a40c6c18d02c62b0a0c6c16301220d7c0af81fd11d502461f2851080d303940c683171662221a021c06901ca2dc40b184050496010a03ac56505ba15aa021c16300d203940218673058e1034252845d08a6020c03a82dd0baa19044a088cd04ea0d1c4bb869880eb173c31d889b00ea2332021c673069a072c0208043136a024406c80c905c60042048c34d17062c640a189951342094c26640698122058c0ee869704ee0c5c0728adf00d2275a0eec0e502c6024434b831716620772048c16308b2024434b8b8706be09fc4f2409188b2058c2904075812201d222cc16308b21a5c5c3829b0396279405e855e88b31034252848908ee1a5c18b887503b90b6605e89e480d301a44d7418d80d223620b1c1d102c5059e2e182dd0b61058e16c81d102ce13f40b1416782c6059c072807d031a0ae45b0418d81ca058c1f58409094a11dc283874882c714940b380e502c60ae41f584090a0a2c520b1c525031a11640b183eb0812129424484b305ba16443a786bd068e27143a544b387d610242528489068e14320b1c3eb02c6102425183bf0e91063602081cb015601c41f58459096618c20b1c5f502c60fac0c684088a6f0c5c36589288a4b0d34292452f8e7a2722292c16707d60394289840908b2128c3a483bf16f5144e15c89008a0b128c44084ab086e0e2450d8a23074d140e4fc87951351132e2ad82dd0ab910fe0aa8a4482cf07440b342818bc60b742f3416781ca059c5b8816705020fac2a18407094a114c22c843f12ee0d1c360443f84ea098c45585f685031c8c1f5834d0a86101c2558485068e1e7a0b3c16707d6150c20384a508ee)) (q (ReplayFast.packedGroup 6 0x42c005832d00861574101428b84660ae4196815f0016010c1ba823508960a1e41480fd01e209ae005800910b90416005804303ce04045018a8105b627fc09181450bf1005e00b89ff020906561c28194830b06141b3424f84420042119c00b14060b740454085810a23ea108c5a913fe1dc2063c375151a02c411080c68017000400541ad8f2606b20f2c04106ea268c0e28196836b0bc44b38814815f0dd4057419d80ca2a12095c0fd0422057a005c00b00820e0c095413b800a0452095c1c502a2268c0ef81b5032d02761bd84311145002e05c819d0172002c09d809d025607142068389094a11dc4ae81fb095610dc2448a59074e0ea410c82510286256c11a409d813a2d9a0e1c2bf10e105b6202815b865a0d4a0acc3c9078104ee21881c502b60792085c07b145d03be01c816d0e4d02764ff805880af0a9415682b30c29006e1ba822312e207bc1cb85388017070c00580450072056459682328017070c20e894301de0dd420980b9038a015c00583d707960cac191801b036a077c073828b06d60b340528a2900ee003200dc0b9013a0f5c11188e914ba025c119803f0881002e02b81c3083a03bc05c81c5065a002c0da81df013a0dd4209822312e22b2c282824f051602dc17a806115dd002e04e822312e22b2c28288bd001602b400d4057838602e402b81b503be042c4a180b9065a027420e83750826088c4b888df03de0f341ed813b15dd015e05c810b00ae02740f7c223012a0b52085c3d711be027613581ee80af070c1198943017203bc0e2810b00ae029400d800b05a6141405c828680af015c04e81d30d01015e0478375081a129422e8057043a08d42df836703f604041cb828d13fe229c2378582851b11bc315405786ea015c21e8223050f07bc111826b93fe16a20f7c62103de19ca085c375045a16fc28283670216090c1cb839e8467263449b8065150a223c04d41c3838a1dca077c0b901dd05062bf82dd0af503be0e2827f080a171c0ce82c5104203bc40c40b995aa03e41f8409d813a02e2095c5d913fe059a094c431038608ca04cc03b05b617d40e885ce8077174c0e885f8803b24fc12c842f06ea088c119889f046e007401d812b02520edc57b814101320e42133c26704d6158a133c287053a099a143c58d03a2159a133c28703a2163c2c982670b190a1e2b4856f04ce159a135c1d10b11095e1c2816284670e0c11187c3078a0f0c16882d712e202b41c9839104ae2392118c165077d089e1e181f083f3178c4ff857a83e325c446f838514c907be0e985e283930c8c53841c78bea27fc2c541b3862a243a0d7c4f90a9106b64a88226833f251c4b5419d880a18444ff82ae83270714558417d899a00441ed8205051905a605b8ab681130684044410d851e0ac40d1808c820b294430e40e7925a29dc0ef40d391aa2c4a061c4871279027615989f680f301e434583f30d5901e61fa83f70f89000603c8105000101e603c81b3039200040b483fb1462067a03fca47046d01e6000819d03de072406980d70002071c0ce891b16da2aac03f8079017a030c0c9810d06f6039c24b8b8513de2c4410f82d705a2297404e8a7d046d039e1bd81c9155605a40ce887901ce2302086c10d0ec6073c388410d821a16643ab875d0d8e1d8448b810312062bb2086c7f5039e161c0868953143905b657f888e821b1c2c48b870481c3080419b40dd81ba038408640d381a6071c00040d382da034c0d6416d835e0d240b6800102fa07be2008169146220220bec1af080a05f41478901052105f60d7840516a20b0c480817d000205a40b680d712360724404807f092e030c0b48809017a0f9420384a31102129424481f10f52140c3a48b1100d207ba0f8c3e5080e129423b893d122e1b0c0e7870683df073c380419383260036220800c83632aa402b419383260dba0d7c00102d205b40c482a082fb05b40be41ad800205a40b688088313038c4f04187862a0cf20c2c24f0a7105fe128889e82fb072424b855e82db0674000416b85ba1bd20b0c6fb05ba1b8a068c6bd05ba1ada065ca410f4100963c787cc800300941a680008173146415686da81172af427640158446258c1774001804a0d2406b8001036618e40d88014804b035c00081b30a86035c04580d7000206cc0128550815f259c1118538804b02bc06b8001004a0d1c1f280d3081212ac21b80f901722c6454040b9943a073c0e8838b0c8902be000802501a607c407c83e3015e07240c383db079e05ac0b68b19063a104c100836c815f035c000802507ca10242518881094a11a40f881fb036201c428f8a0305b609f413088ef0741022e04581cf03a21922045cb150cb901f60238521017101662e282dd0b65009600081b306a6000407e802501962c7c0004025804a072400081b301ae03d403e81870a8607244a2805880fb01fc57f82870a8500960008b530002035c01281b30a85009603e800101ea07240c38945004a12ca03ec00102fa01c406b81b30c720f8c04585510a22280c131807c811701c4191841307fa0f74130855100fb2b14501850703fa10e202cc1c90f5e12ca015c00f099100565018ac503fa1b042a884ff158a25b41f282b513f900060e48000801b06b4008400983fa280a003c9d304710006006800113a2001c1a882c31201001e06b800d07c6) (ReplayFast.packedGroup 6 0x24ba0e0c1a111ba0e64432410f8336070408781de84030f8419b841907b906c62218396829b13ec2fd400f84aa0ed40d880f104ba08040d083b5036203c412e8401000a003c0a641b186e60c741a6834701ba26720b6c81503610536008876714b5015e02b854d13fe0a9a052c16d0f1a2c2c38f80d7051a2c2c38f80d70c1e07140b6878d1186129422e83e506fe1b544e080710eda2c9c29a88fb014a169404781d3114e2ad433681010f162a6c1a3814d045905b60b6866d03a61b520b6c6d50efe292c271876d0002183c21583df07de0b6c3bb84150f4616940e7871f154207143c588db02da1e0a146c3e5081212943c1860f13fe169414680bd15b625d2146c0410706268c586426587c20992137c16504de17b422f426f82062584466426b817e2cd44624263902e2cba11bc721039e1b5a06cca890be5032606c80c9002108d62ea82dd0b9d080e144828504d20bca01fc237046a00fc101414f93ca28d2051c00b008501e6267867f00f21acc1bd8431111a0b6c16e86950d3e2ae4571814e80f301e401c845880f309bc2ba40398cfe0d8411180390d660e3c3568375082623e4217801d0f4e1a2c03c88b30aea07ec2ee867f0c96098c1a686a705160c54549847480730e8c1b4822306ea133c2098a5f0cbe222c13583c305d60ba4051803884df1ac41b4867f0712045c16d869504de297c135865e84af0964217837b04ae0eda145c0bf097109be2ba826f0976105432584890206073c515865f0d4e0714143c43311b509be16f82e71492109a135c67f082a07142198959165627cc12886b10d6619bc46d86a703fa1d92133c50903a2149a09ac1070269083627384f713fe14a2105c20d0416012429e425b87f61042078c9cf01e2096a132c1c50889096e0b7834f03420b0c14f883284ab05445bb416f82de07140d08b0315a505be0d08ad502dd09360e58b00822b0e044fd811484930e0419080c9066d05c62008170848f098406d826483e70fa414e8407095612141c5833e83d707cc55381eb046908ee2098373111508ce1c48319138a117c245848d011e11e425f82611366239c170422d863a092210bc8af094a122422e821684230e1410883b0843f22bc48f838b0752050c54d4205843e081210bc43b07120b7c1ae42018aba00445b4820113f5084618e8970840f07fc1008766840b09bc3ce8a7d05a1042e1be81cb0082096408582e30f4907b60fd888e83cf1fc43dc40e7882a0dd44b8822307ae0f0c1e580e706d507263b28acd06b100561ba801482df0b0445840df82de037a061c0bf018506f618a889d14ce0d62095c12b12d906761f9895f1226279a0bec221016104ae095847c82db02fc0b2892682b70714085400d801a00440be8205068904ae236827c820b07b401a40df81822a1a056c8df12e22b2c4748a25015a22f206dc37511be088c0c240a3887a291a04cc4050c21021e00f80da810b2be424a40638826072201dc1090359009e1ea83c70f45004e2098b288007004c0e580030016010c20981551632009c1d980f501ee200a013c0130006002c02181551632298c10e8221133603d407b88308027002c02180030026230c25284770076088c20983af12e20f5c18983c305ae0ecc04f88d7111d004e000802700260cb400580430002157402d83e5080e129404c88171501009e0018349004e000c480828f0016000402183e5080e128c0ae84a50a260cb42ae805b0132205c133403584062bfc51740278016010c0008375065a157401a8203007e009a01ac00b0086227c1084027846e088c1084019800225bc00bc041039623ec0ce80a6802713a44ff81ae8007000c0058405065a141c0af400982122a42001c009000600040058405002606f402081cb11f6029c03280811065004e00480030082045c11982f901062c84421803510a90026001804103960004119800b00860dd42098405065a23ec0538065001206f4542896f1022262a004c04103960dd42098087010a004c401898a8007002c2028001004e06f40018043065a00240af401386ea08dc11d8b3f01550026196855d140607f44368203003220ca001c00b000210140218233004e056c16183e50816129422388f9002e0c8c001800b065a057c1f2840b0956119c12880090425000e00580430aba08cc20282c311f20dd419680130476018c57982030842028c0018ad7061d004e00580430aba10140de8033002620c4126810480c72d0c11d403b8002002c5018a8105b627fc01d403986ea08dc1b385bf007222f2013c2330016010c19680270446252c2ae805b04aa096c0b68323117e006c175839680b7088c1ba87f6804f009c005804300020cb40af816d002e1034255843704a20e9c1c2832303ce22fc1168995042e0f9409e885f01fa20b44128a03090624aa013c21700020cb40af800b008608cc0b6801707ca0c8c1ba83110616108408580df05da009c4c082030476016c00483a4804f0dd42218385072e180401c802700c5037e119821706221084085816d0016010c1ba830b048e0bdc05680a500ee1574103800b00860dd4221832d02be1574006820301be04ac1354217865a057c20684ab08ce0a1c128821703fa002c501428784660ae4196815f0016010c0b6837505161084187855d048e081c17b80ad050e2a3c101428b8516)))) (q (q (q (ReplayFast.packedGroup 6 0x45c02c8aa1008e040c20a8b370b6e10b40e2838903c229ec0e68864808f1eac3f14015838a009420a80471216001c57a80151692079a00ac015004a001c08b80470aba03bc01281c5082a242c029805115a225c2029cad11595014601281c5082a242c1118007022e2bd40b2802f027a04fc227812705de02dc0288a5d079a06640e9807880a3001c05f81b1052e091c1f688ac802b07140128415008e242c0038af5086202744468a8b1692079c4b880ad07260ebc00a40498fd20b743d84047800e02fc023837515ea22240f340479542001c20f80bf06f6011c0248051062e24f423f845700a607dc1a5867880a70b744a0817904f601cc13a85ad0696153c34c81b907ee1f02028c05305ba28ca024c007017e069440b804908aa11ec49e833500a2014e1a587b080a30b740fe877c80930714462816112aa137a023c007017e0dec20f81c5036e011c54f8276808f06dc00380bf009205840238120809306dc00380bf122e11dc24983870752011e0a18ad8806b18ec16e8640804b00043b88007008e27bc01280cb068e27fc281402580021dc402389ef000e009450089e90a06003c33981d3011900960008771008e27bc003811706aa1b6401a892313fe00941bc8502806b011c4f78a0100021dc40e28007082e00d405f8503069a26dc012404780021dc4003811715420d2c50086d906a20d3c1d880c30a0500d600080350ee100f6088805512f500d6406808c800f000403f803513de001c02382550a0601041c187711672279201ac051000e00d420e81a1126900d600380470706071455880350862014c024821b14c602c444b803c80a7001c02383830082014420a80530346066c0ed824c80a7012c0e2880b03be02540a5403580a2001c20a804700820e0c0e28223006a223c531804b0252014c121809900ea2c0c29c4099883a08b203ac3d907960cac1b181471521014e020888f006a088c20a838312e22c241b583d707b20f0c1e5810711d2014c0a3812c80a301fc003805100162bd403f80070016074c1b44051800e011c12a80510d2d01660b586dc80a301fc003804704aa28e400088fb00e225fc56040478282011c0e98074808f001c0d0800700fe01442188059008e16a40ef8143140e28841c280e702cd01ae1c48a951411014603f80470b52001c46184a509461224440809900b202741bd888d03e2059c028834900d5026603f80470b52001c0e28a57070a0e2c1c4806b14da059a03fc007038a0f7c550842d013216a40b3807f0282105402c8445095a0c5c1a5806b070e00040db84cb02ca0fb44aa8477093e0cbc1308273037a16ac129859a8133169c003403b815204044e64007800e00ec037c10513bd00ee0a98007007604e4020800100de02645a089e5022a184a04ccb4113ca0262037c139008204cc03780bd13ca026408ac40d110a053a037c13905ba04cc58c814300de2d9438b840d132a1294128847712de298c0fd822312ba1cb2037cb1902860b7409881150c3a01bc09d8160826714bc3b8802513ca1b340994153800e054c37e81cf13bd054e003803b027201040a9852f02b20f9446184a508ee122429b874d0446223c1c781fb08de1d2a0acc1390a5e10541c180010bf6279405e8b1902862d940e58435064a281c3d1874d070a0f0c4b84153800e00ec09c81cf02a605640bec001050105665a089e482a7023420a81390706072c0678435064a1e8c44882270df1053e19a81ed029d04e600b87490272073c37a413b95b6253209cc2dd002e28e428688fb0dba01c44a681378002185a099c11502630c0417e8460822b265417f849a820b073c57a40eb919a114422d816503962a4408081bf011e202a04bc0010c3d011e42b85b4800f001c01dca7f039e050201ac09704e223a2003c0c906a2001a00dc1d101a1001e02083830096006c0e583df006a00ec44c8a7d0f2600f4003820512e6151a01ec0410706005c0e5841504560b441e683db124a04ec250403b802e072c4b7810514c500d600b804b003610541ef82f104d2259c1fc8b4b02662c644968533019a011c12f896f132e0c3200dc34f069600d400d803b019a03040d6403b86ee072c09b8131007a00ea00dc04b02a603ac1eb8223107a006c1218a6281d70b4453a8225169500d61bb81cb0082088c4478185065200d2067cb65039e0582064c52f039e0236374868c80ff16a41bd8ab080d7170416e85ae80a32a8c27a4045852625a2016c21d01d61ff2013c7670321005e1c083e10396010400b87a31122009c0ac83d10836033c1004017851e011420b88fb0396202c0328115005a01041f08017019207fc4da80b103ea01440354017869a23ec0e5880b00ca045458c807f01f6005a03fcb190272072c405802d11f601940228417022a01041c083e1012a14cc13482cf01f601fc07c834f057e0a4441940458396202c01683cd051e033c58c8139008a0254029821b1695014e53188d105a101161a6828f0396202c47d8065019e2c6407d8115002f026c022805300a2000407c8a63053a005c183808c822b045418e8911076a03240048010822b07fc0be40178396010400b824902290a7612f8a6281b7110406d4297851a1c2a147c0cf15210a36014878084bb0d3421f40298e1600a40e986ac84770f8411d40298f6a2c14014422d8342) (ReplayFast.packedGroup 6 0x51435f4111949a1362064c11f01921f24420410d801e2702082c38b062a003207fc001038e1ca2078c0e3156d03be0fc86dc810315e419680810b0a09642ae805b0319039e2bc80010dae015c4ff85e08107076401b812480a7074c2f0401d831601aa00ac01d160a005405f825d0b1200ae0e78578802b00541a480010c1a096423788f316b500561a4801d0002230c25284ab090a005405f802b04ba168a015c01d017e20d402985a0802b230c25285d90c1a0e341bd8014803b020c196800101ce181c0d783e5146e176412c82db0c120074111802b00b5039e461880d094a25d403986c881a72acc14b40d18c4a16ec4ff87d2819f0d5c43d40cb8f2a1f1a064c11f0236047442c400f80e2003a027c88b00090136143800480630dec463402f805e00c4026804f0951031e018824e8187219c0eb8852816f260c26040b5833e2772057c1b7013102b64a3896c813f09b4144409d83fa2a9204ccad5000901fe000807e812f24f42ec408d80021862009c1cb0025014e0aa8256808f0d4404680990b4e025c1c184c3069607ac023851d039e14aa023c0470a2e073c291404780a626cc1c58aa5008e0b9443781fb03fa09441cc889f0a75026604685a7035213fa04bc42b07f20adc41c88a909fd0236261835109e613ac0fe8aa5069613c2045c351014902264f1828a809710ac025402d86e600b2043c377026902061f48aae80ff009431a407d872a2b2203cc3e101a501ae02b806b00eb0d3c0028075069a005c03e834d014a01e40e784d680fb02940e28433047606841a3835b14ad01e635a8579028a2bec1a386d080eb1dbc1f0837f05b61de420a888b046d01ae035805680df0714485406b869a0d3c1a380a50cde19a446189bd095610dc16f838b002e158c50e8a050c9a094417d89590cc9015e03587190d9e015c002406b839e1b3a02cc2b71071015e02b81d31242199a02bcb050c71014e18a8af90979014619d818311f5012e216808a8093073c3b14047871606cc24883a6807f10ac002403b87122c9201cc00b006b2c14002400787120e0c00340278002176a012c61d14a217bc012837f082a0f8430e82dd0c5e222c4b2402596de00143198b050005006e0328860802b09640b14009816208840638181001229aa007c1cb008200ec548400d87ce077419e4007862e010448282510391001600381d3000e001400d4007801a01240038025001a003c5c181450ce6001401383690086000c11186970ffa0d1c1c28b0f0029009e013834b0029009e0068007006a05943f3834f0d2d009600680050a2900560068b74801f00341a6869700060d441b4400d800a003c0678027000e045c0068223002a038c1918acb02d2141200ac027001a088c003811706ea001400a807d0446001c08b855d06ea00fc44b825f048620f200ac22306ea0f8418e834f030a14e421a82d5005a027c24e400d800e009c000800500720344012800d002a011c1a589df0e2e085a023c0050fc100560028007022e009c01c80d1000200340b280250712040c20a833907da0c644e289230732005424583df07f606a423c886504c22d3a01cc007000205140e784df050228841c48af504c60d3c02c4027800a0322012c0050d85003e0028351069a00041a48025000e003c57a828d04d6187a012c749039e016200ac00500dd003e00389ff0502073c006c14d000b00141a4800f000a009c071800d133a05ba006c027000a038c0d0800f004a012c20a81c5000e045c178826912ce06d40b88015083a0c9c0068039145e264200ac1a103d100360028027004a012c13480e3034200040078015000e045c2028415064e003402b82c510bd00360d080e302e20ffc0ad8aeb001900e60d081710002021c07f808115d605b2013c0150016009c007c347000b00940028431038a0dec5588015082a23b41bc8007022e10142e38057058a20840d08038800b00141508014800b005400283eb004a08440038001008e003c20488b7095610dc02881190752074c0b0405187d61024255843703a6058426f8923074e1b4412986f6801f009400a8405063a02bc15f8291109e03f44154005800a003c024c0010469003e0038015001e00045b3862b05020d7c2ec4005804a084400a840500a2003c1cc81a1000a03dc05e810d116a21c40388089058900160128007022e003c0d083990422012c42d804900d62194089800500a501ae0128007002a101408c8869020606d453781c280930e64024827680a70f840898ae114f60c842358a9b01e1012600a840500921dac438821f05890146012821106fe005401a8b8300a601441f280070d36102408184ab0946248c21b888100d61a62029c035038a001c189831d04de1a6a028c22307ca02bc565818505aa0a6c080808f08e1011e0e982808073002c013c69703a6016200ac015012e00040db8025038a1054485837f166e2a842168027002a001c2ec8b6702060e2401c82dd0c2e28ac24489548073040c3148615137e07f4305402782fa00560128415038a00541f08027008e2bd2013c025082a00541bc80510f76009c0f381d3001e00e2013c00702060d5400a8051004a012c0b281c5022e0e240e9836903420d1c14681c107da044c05a8ae1046600140134051804a10541f081c5008f10b42224015802a28e40db8025000e)) (q (ReplayFast.packedGroup 6 0x1a3a015c04f0056018c05f803b00b201541dc801480ab00ac3cd80e70f2d00ae002802b00a901661a58008805700241a58067001210ac02c87fb00ce013c01580090856004c1a880150fb61f643de819d0f3500ae3fd80090856004c1d183990056001c3eb402b8ff600241c5802b0f45019e3fd80090856075432987a280c7073c260404f80120d3c033403b86a20026004803b009e27fc04c404f809e0d34037403b8076018c03580170dd501ae01d800911861294229808100c60004035804e80c700ec0318091001100ee2be803b039e163a031c03b0116018c004804f01460d340378371082600ec00289ff10f2023a051c03b0e86073c377408b8ff6013c045862d07360012045c08b0002028a045c08b0011028e01d81cf0bf1022e461808b0949003e46288cd017a003a031c0550b1d013e0048001009e018c068800100c6189400488c3094a1bc4045c453010305940ba80bd0101018e01d8009011602644ff80a30b1e230c252845d00c6043435d40a38012022c04c89ff00aa022c0048099118612ac21b84a508a611dc0318050813300ec000808f80da17e2045c04f00df00ec39f8067839e1baa031c0bd0002013c031806700db073c2f24067801220344f286ea80c70024027800100761cfc4f285f8809f013c01d84da809f013c0e786f0809f005c1a3804f00ab073c2be404f801205140e78afb0dd900ee01d804f019626ec01d804f0b7200143fd803b009e1bac000862300120714219849d007a1f42027c039001101360a880011536079201dc0230076002412a832d000207141a686250b761f6c037803d9186129422e89c10bda2ad201dc0050012000401483e5038a10cc4db854b0bb21bbc593879880532c6c002402384760012004c0090fbe008c1a687d480471bcc03380090fbe008c2188029045a16f2014c7fb004600243ef81c504fe1f74218837b084a1bcc0818b490c4e043c0cd881a803f0d2444082df0329002600487d50076005c00f81ff06fe1f741c485bd07461bcc0818029068e0e6401e881c80531fec014401f8ff600ec3ee80090faa005c2de837f003e0f4418f831b04520a5c01986f3138a040c247844d000a233c4458746803f00243ea803b0fba005c2de837f066e013402a88a10de6040c07b8801003e008e01186f2809b1bcc00487d5002e16f401d87dd02060dfc19b80b3017a00043138023096e071404780f5114a071400a80090faa0e8c07b8801050e1f3c12f825310c500ee3fd841300121f541bf86f3005300144458022803f071402640098de6007c24480090fba2d5c00385bc8013007c2298477001216f400088170c4d002600480bd0051002627280090c4e2b6c57e402980820a540114009866a07ec00488fa8047073c3a3401f8926008c014800701620cec4b787dd04a20e9c1c28b0911f6007c063806516bd00a600086270b7a1fec3798165144e073c3ee874708260dd402740238de607ec01185bd168e028a011c02909260264379800714c61f741b2810900760e2c14b802300020204313402394c6088410e83430082072c2728023152e018c033c1d30d29018e3fd83ff00c6019c03680a8807700a400387dd0212124c04c8a63044201040fd86f30752050c58c80bd0046260c5418626805307ec01480bd0de600044c18626805307ec3798493152216f401d87dd06ea022c01481d3143a0ea411786950e8e050c0d080c880531bcc25d8493011616fc0e983a7143a0c8c34a874700522c144d982fb0f9d028e0008626813307ec128822b14260e9c29887dd070a22fc14b408b870a0e2c069408195b603aa03ac1fd002901be375834d0de101ae1a6862280af0b6c26c40538e220e24387403f81f2062200ec10714f2126200ac015015e028c00e871b039e1b42015c1a91045007600e81d300a615e400e818b00ad007600e8053007e15e42b1802b0b1201d400a806b00dd00ae029803f005501ae00a84150b3a073c4908588807f0e2c1d1833900ea00541ef803f0396004c2128399104606a402bc0150b4e283201fc03f0029014e02b808b014a014c03580bf131d015e0008053002a17342f081cf0be6069404c40538102015c000894900a501d603a80e100020362070c0e1070601d4085858906ea1c7451381650d69042e20c80150846042c21480a48217042c1c1802a8217098c0e7838906ea1b4a073c38b04c503861bf805681470d2c00a408b86a20052040c34f002901d60578014803b022c00ac0e100ea0004002801d00ae230c25284770912005404b85d907ca0c5c29b855901ca039c0528813039e0dec12c8385096217ca00ac0e100ea001400e805707ca27944ff88c3094600542d1859b0462039a00ac0bd00ae028c4ff88c3095610dc252845308ee005402880a4803b038403a8005069a02941f0832d06fe020400e8042810310cc0e28193136e1dd203ac00501c201d40af8b0500020364070807500ae02044ff810b00ae02944f280bd11861294255843708a611dc028408180ea015c070800301c201d404080048217039c0e785888103045400ac057002a130c21785130216138c2cd8081039e078c2c4411591861294000837100ae045c002881716b60964111855d0fed01d603a800504762832070c6d701c20014582866a81c3073c39040d581aa0382089c5810e06) (ReplayFast.packedGroup 6 0x10dc252846913ea02f4593807300061c0c45c83bd0fe60cea009c00f00062b1a007c00513760032005c00d002e230c25284530022002c0bd807111f60032005c00b034e003405e8b1901da063a006c005003a00ec00782df001a004c1a6801a801f004c006831d142a129a006c01d002600340108042801b00740098021003a004c1a682db0012003426884c51186128c44084a50912003c269870d06fe0d1c3848069129e0f341eb83db04e2040406a80bb00f1003e46184ab086e04bc0a28a21068e1c1a006c01d05b6002446184a50946114c1f28013069a004446288cd039e02f413a8279068e2a4c00a837f0626035419b81ff001e01bc01280230b2a00342c940258eb60c643af4023842e07cc3ac402188660b6c004841504c9007600e84d9004203cc0114021803a2c1426c401d80260d340098347118612ac21b81cf0dbe15ec09786e2803310bc01840138002006400980030e52073c0774019800a2c1400180590027002c0028b050026000c26e4013803200440028013002a073c00188c3094a16041f281a700e612bc23184a302ba111c17c82db04ea002412586e7003a0764041803702e6048c24f810106262b2c380897715ce1bfa00ec003022627cc1a482df008a1bfa00cc0030022004c03980010a36073c1064013918612942298011119a11a40bb817b07760ef400e82db04fa00240fd8013000a000c202858100321c0c2178259134e25e41884019918612ac21b800301ca1c04582889f167a1afa009c8c3094a11a400e82db00121054008845302ee0ef413e81fb077605ec46684ab086e001400181a70b02004c3818b1b01ca1afc380817f10f9004e02a87a5120227cc3d380a10506211a008c0050002004c00b80110ab6006401280210bb228840a1814507e21362010c0010032009400980170022156c11d84d9028a2bec1a3808c802300ec002801300020064012801105be290c2ec831d142a004c002801914ca0046000802500361764008801d8552005200dc79312a2005c1b9831d01aa06b40628a11068e008c10380db01ba0f340cc4011915e12ac21b879312a200041aa838914420e9c0a1825107e2010c4cf83ab068e004405d81010b3e17ac0e785fe802700140018001003217a4009801b0866019a00dc001004a000c2ec8a2102860fc42fe81cf0bd100660018005069a04dc217800105b600241bd85e900d6004e0e785fc801f24e425a88d50079000e00188c3094a122418b80570036279405e84770531000e00d89e51186129423b8003095610dc22e845300ae003c00e400380360b6401080390036230c252845d08a6015c009800f152223ec084800300ee01ec371830d04a2005446184ab08ce0aa40fe82128027015c1c18021005e00e400d88c3094a11742298405039601040078013010e10d40018019148e0c140f78b6a80432c7402b401d817a2c640aa80510e19006e00088c3094a11dc00d8097017a12242ec8057062e0a6200dc05708260134202800300fe018c002400380ae000c06f88c3095610dc25284770746015c209804f0082072c1c18405005e10d400e80bd16320cec0a183a9070a260405580a70042006a00ec04103960e0c1988335062607ec00e896f067608e452380cd018e024c053404d8002000c46184a508ee015c0a88b19017a013404b4067838a019a02dc2d10011015e01c800100ae02644ff81cf098d015e000809900ae002404e800311861294244805b004a177c0828b570bfe176419181f107b603c204ec9ff0133026408880990002155c2bb80031186016c251859707ca04142c980e309b20274593832309ce07c40d389928133073c262405b8132131404c805b1186128c00081cf013b15dc2ab859509b20f9411840998002001447b881700b6122423b85d912ba07ec3d38219169a27641a485ea80b7001404c82590aba0cb402d800905b6073c07f409984b21574209837110f20cb40fc805b007502461498014811f269451c81d5011e1a9c0e98704811f2c143ab408b8d62074c38740898396065a040c0bf011101b6002806d0102055c28840818a4601b42158015000217dc037873309b20ee405f82db0b1a002420a804e80df0d3c036c015000217dc39d806d0a46020425284a308a622040378733069a0dfc00b87390b1a136439882db00121ae44628217017a1cdc1a38023034e0c7447780dd132501be39d8081094a117422980010bee27fc037858c8103005439d8731115d01be00786b880db00042fb88c3094a114c26c8073119a1ae2009c7fb002501ae3fd819280cf1fec24e40638ff60e6a02ac7fb15b9013e3fd87a2807b1fec235402b8ff62252006c319070e0032011c023001600143fd804306fe222c1e983c907a20f54100841b045e03a2011c3e50812002c0158023140500ae00a82a90956119c00589fb03f6085400a400b8006002c562402983a219da005c0150056013c01487fb0016071402a84ef000a10cc24e8553007a146a02ac00b0a7e002c02a80598fca19da02ac3e5001622bc2528453164e28b4321404f9376001201dc2db001100ae06b800b0bae074c2f440098056001454e80088057002400a802b00b21d041a8874509b20d3c04e873e8057000403681d1001200ac01d8157000900ee015800500122ccc0d583510696094416f8693113a))) (q (q (ReplayFast.packedGroup 5 0x18601d884d00120184061405d847e241c02e40678062080c44b828480cb00ec426800b154e030c07d803b109a002c553882880c70244016403b84a200ec002405b80720012029c0530009013601980048097012c0268040808f00cc40282090611011602080750089001e0038b148007011c001404b8096000a02cc00704cd015e0038b7880a7096c0014045800e2b12020c007140500fe12280028077083c00140398576000a01bc931000500d615e8002806710ac001403187f2000a017c00700d900b600384d88057001c3aa4025800e14aa011c0070ea500860038658803f001c280401d800e195a00dc40f000500660038592802f001c2cb40138376000a008c007123218c2007c1a9000500361a7800280170d2c001400986a2000a003c0b90009000e00280b90006073c01840038002003c01780190022008c0038013001200ec005834704c6000a005c00b005e00dc18c8085025d00260098023005e00340198017006e0e2c1318003063a0514097849305b6111c00480210245005e1ba802f0026005c011400d802600bc011800d06ea005e1a3801b000500361ba80370716098c001831d005a14e416d8008800f008c00881cb002e01040018007006e0fb41c589890ffe02f458c8143075212542398186800f005c001800f002200d40068005003a001c005401d8182033407180410706072c2098b5f11f6022403281a7061a031c4c9802b05b6016a006c035001e003458c814915222d7c01f883700fa0b6c0228b4a8023006401c80108033001400e8059003a000400c81cf004500661a68003003a014c00c845508f6073c02b896b0025006600e81cf003a0d34001805300ae004c05f801902ea11fc47f4019889a118c1a6800305f202fc4ed817500e60eec0418333028611d44f9801f003100760008025005e13640298005069a000c16d803d00c62d1c00e405380ce014c26c406780a601660e7800e80af018c16d803c80a70d34029405590e621dc165885080a701d400140438086016a00ac2ab002901461298014809b0a8c00a4049858e026a004c2230011011604a8008808709a4004403d882a0022010c1010b7d006e05f8263070a2acc080887b019e0e74224400b801600840e7801a8007000c047403b8006014a01cc003009100de0018296806b000c2a8403180061382017c0030d8d009600186048047000c2f8402180061d8200ec0030b31006e001870e8027000c2c3401180061c42007c0030dc9003600184d48017000c01a808a8007000c00b800c8007002c0078003002214a40e7851a802300441f2801305b6002420a8005001a018c15688af0956) (ReplayFast.packedGroup 4 0xb40158075016a013c00b4005800600d401b8009001a003c00980110a82143c2aa8075107e2c642794003801a003c0098011000e0074014801f0a16098c0018004805300a400e800d001e004c0088057001e004c03a89490a62000c02880588053007400780130591007600d802f004e201c026800f002200740148075006100a6003802d04c6013c0e88564803b001c026801b001a003c0088005005200b400e8a2d08aa114421b8881074e27544d94029804e00340078339005200d401b802f001a003c009801100e6074401c8145163215b201cc0050036211441789cb008d00c6039812b077a00e2013c027002a0034007801300ae001c1f680750061009e00780408023003c0084007801e001c1c6838b0026002400680270a1e1abc352867d00e601d40408573007e0012003c1d107160024003403984ea09cc0568176805f03f4017403781f200ba01ac0f5005d006e00d802e8027004c017400f801e00ba019c985017e01cc05b403192da0c5448a402f800a002c01c802f006a00c4105884a806300140058039005e20c40198aa700bd00be029805b006200bc0188063109d00c601d884d0016002403280390062224c033403180ca00dc20f80090076213401c889900620034005805d00c208f41208043013e0124025804500a9)) (q (ReplayFast.packedGroup 2 0xf400380330add00260e88004800f01340274005809a001401680030022006c0058013001e00bc012802100ea005405a8807009e0062002c0030016008a001c00d001e004400d804d001200bc01388070006001400386a50cfa01cc03a8081009e15ca003c003003600bc013880700120134006801103a2) (ReplayFast.packedGroup 1 0x800d0016001c0018005001e074433c4007801e0014001800703a21a82003c0130022000c03a800905b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16312 : (runProg 6 (evenMask 217) (s16312,get4 s16312 0) p16312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s16312 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5984 u4 4),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u102 Z1757 102),(R u121 Z3060 121),Z5348⟩,⟨(R Z490 u106 106),(R (R Z2213 u11 11) u35 35),Z3784,Z5474⟩,⟨Z1023,(R u46 Z2469 46),Z4800,(R Z5573 u93 93)⟩,⟨Z1328,(R u126 Z2816 126),(R Z5229 u93 93),(R Z5691 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6554 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u102 Z1903 102),(R u126 Z3203 126),Z5390⟩,⟨(R u78 Z695 78),Z2252,Z3837,Z5494⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2542 121),(R Z4828 u106 106),(R Z5596 u100 100)⟩,⟨(R u84 Z1425 84),(R Z2877 u127 127),(R Z5253 u100 100),(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z6982 u28 28),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,(R u71 Z2012 71),Z3441,(R Z5424 u93 93)⟩,⟨(R u84 Z891 84),(R (R Z2290 u100 100) u106 106),(R (R u3 Z3993 3) u93 93),(R Z5516 u93 93)⟩,⟨(R u71 Z1174 71),(R u116 Z2645 116),(R Z4865 u106 106),Z5627⟩,⟨(R u126 Z1539 126),(R u121 Z2949 121),Z5293,Z5797⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7633 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z2083,Z3616,(R (R Z5444 u100 100) u106 106)⟩,⟨(R u84 Z948 84),(R u63 Z2404 63),(R u3 Z4461 3),(R (R Z5547 u93 93) u106 106)⟩,⟨Z1235,(R Z2745 u61 61),Z5209,Z5648⟩,⟨(R Z1654 u95 95),(R u126 (R u121 Z2996 121) 126),(R (R Z5328 u93 93) u100 100),Z5838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z6176 u11 11) u75 75) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1814 u67 67) u100 100),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5355 u100 100)⟩,⟨(R (R Z593 u75 75) u80 80),(R Z2239 u75 75),Z3803,Z5478⟩,⟨Z1056,(R Z2501 u110 110),Z4806,(R Z5578 u93 93)⟩,⟨Z1340,(R u63 Z2827 63),(R Z5235 u100 100),(R Z5699 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R (R (R Z6757 u4 4) u11 11) u35 35) u75 75),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z1923,(R u126 Z3301 126),Z5397⟩,⟨(R (R u78 Z703 78) u110 110),Z2256,Z3861,Z5499⟩,⟨Z1110,(R u121 Z2550 121),Z4832,(R Z5611 u106 106)⟩,⟨(R u84 Z1429 84),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5269 u106 106),(R Z5774 u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7133 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z2019 71),Z3530,(R Z5428 u93 93)⟩,⟨Z897,(R u46 Z2304 46),(R u3 Z4317 3),(R (R (R Z5522 u93 93) u100 100) u106 106)⟩,⟨(R u84 Z1209 84),(R u116 (R u84 Z2699 84) 116),Z4874,Z5632⟩,⟨(R u126 (R u78 Z1545 78) 126),(R u121 Z2954 121),(R Z5313 u93 93),Z5818⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7696 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z2121 121),Z3708,(R Z5449 u100 100)⟩,⟨(R u84 Z1001 84),Z2429,(R Z4772 u100 100),(R Z5559 u93 93)⟩,⟨(R u121 Z1265 121),Z2767,Z5214,(R (R Z5666 u100 100) u106 106)⟩,⟨(R Z1658 u80 80),(R u57 Z3021 57),(R Z5334 u93 93),Z5843⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z6194 u11 11) u28 28) u75 75),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,Z1829,Z3120,(R Z5361 u100 100)⟩,⟨(R (R (R (R Z621 u5 5) u9 9) u14 14) u15 15),Z2243,Z3826,Z5484⟩,⟨(R Z1073 u93 93),(R (R Z2506 u80 80) u110 110),Z4811,(R Z5584 u93 93)⟩,⟨(R Z1389 u95 95),Z2854,Z5240,(R Z5758 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z6841 u4 4) u28 28) u35 35),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u102 Z1960 102),(R u126 Z3305 126),Z5401⟩,⟨(R (R (R Z780 u8 8) u14 14) u15 15),Z2260,Z3866,Z5504⟩,⟨Z1125,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4840 u100 100),(R Z5615 u106 106)⟩,⟨(R u84 Z1434 84),Z2914,(R Z5273 u106 106),(R Z5779 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7373,(R u71 Z330 71),(R u71 Z330 71)⟩,Z2030,Z3563,Z5434⟩,⟨(R u84 Z904 84),(R Z2342 u110 110),(R (R u3 Z4369 3) u93 93),(R (R Z5527 u93 93) u100 100)⟩,⟨(R u84 Z1219 84),(R u116 (R u84 Z2710 84) 116),Z4887,Z5636⟩,⟨(R u63 (R u31 Z1560 31) 63),(R u121 Z2958 121),Z5318,Z5824⟩⟩,⟨⟨⟨Z440,(R Z7765 u28 28),Z440,Z440⟩,(R u121 Z2128 121),Z3716,(R Z5464 u106 106)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2440,Z4779,(R Z5563 u93 93)⟩,⟨(R u121 Z1277 121),(R u126 Z2800 126),Z5218,(R Z5673 u100 100)⟩,⟨(R u65 Z1695 65),(R u63 (R u57 Z3031 57) 63),(R Z5338 u93 93),Z5848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6434 u19 19),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1871,(R u126 Z3197 126),(R Z5377 u106 106)⟩,⟨Z638,Z2247,Z3830,Z5489⟩,⟨Z1077,(R u57 Z2518 57),(R Z4819 u93 93),(R Z5592 u100 100)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z2872 u127 127),Z5245,(R Z5764 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z6865 u4 4) u35 35),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,(R (R u102 Z1975 102) u110 110),Z3337,(R (R Z5419 u93 93) u100 100)⟩,⟨(R u65 Z856 65),Z2275,Z3881,(R Z5512 u93 93)⟩,⟨(R u71 Z1158 71),Z2613,(R Z4859 u106 106),Z5622⟩,⟨Z1439,(R u57 Z2945 57),Z5286,(R Z5784 u106 106)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7512 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u102 Z2070 102),Z3572,Z5438⟩,⟨Z909,(R u62 (R u46 Z2351 46) 62),(R (R u3 Z4429 3) u106 106),(R (R Z5543 u93 93) u106 106)⟩,⟨(R u84 Z1225 84),(R (R Z2740 u54 54) u61 61),(R Z5196 u100 100),Z5643⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z5323,Z5829⟩⟩,⟨⟨⟨(R u78 Z472 78),Z7814,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u46 Z2149 46),Z3778,(R Z5468 u106 106)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2454,(R Z4787 u100 100),(R Z5568 u93 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u126 Z2809 126),(R (R Z5223 u93 93) u100 100),(R Z5685 u100 100)⟩,⟨Z1706,(R u121 Z3047 121),Z5344,Z5869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5990 u4 4) u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1762 u100 100) u106 106),(R Z3069 u127 127),Z5349⟩,⟨Z546,Z2220,Z3787,Z5475⟩,⟨Z1032,Z2486,(R Z4801 u100 100),(R Z5574 u93 93)⟩,⟨Z1336,(R u126 (R u102 Z2818 102) 126),(R Z5230 u93 93),(R Z5695 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6568 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u102 Z1905 102),(R u126 Z3208 126),Z5391⟩,⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z2253,Z3858,Z5495⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z2544 121),Z4829,(R Z5608 u106 106)⟩,⟨Z1426,Z2878,(R Z5254 u100 100),(R Z5770 u106 106)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z6997 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u71 Z2013 71),Z3470,(R Z5425 u93 93)⟩,⟨(R u84 Z892 84),(R (R Z2292 u100 100) u106 106),(R (R u3 Z4001 3) u100 100),(R Z5517 u93 93)⟩,⟨Z1182,Z2658,(R Z4866 u106 106),Z5628⟩,⟨(R u126 Z1541 126),(R u121 Z2951 121),Z5294,Z5800⟩⟩,⟨⟨⟨(R Z386 u80 80),(R Z7647 u28 28),(R Z386 u80 80),(R Z386 u80 80)⟩,(R u57 Z2086 57),Z3619,(R Z5446 u100 100)⟩,⟨(R u84 Z952 84),(R u63 Z2407 63),(R (R u3 Z4477 3) u100 100),(R (R Z5548 u93 93) u106 106)⟩,⟨(R u57 Z1239 57),Z2758,(R Z5210 u100 100),Z5650⟩,⟨(R (R Z1655 u80 80) u95 95),(R u126 (R u121 Z2998 121) 126),(R (R Z5330 u93 93) u106 106),Z5839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6184 u11 11) u19 19) u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1815 u67 67) u100 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5356 u100 100)⟩,⟨(R (R Z595 u75 75) u80 80),(R Z2240 u75 75),Z3805,Z5479⟩,⟨Z1062,(R (R Z2502 u80 80) u110 110),Z4807,(R Z5579 u93 93)⟩,⟨Z1341,(R u63 Z2830 63),(R Z5237 u106 106),(R Z5702 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z6760 u4 4) u11 11) u75 75),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u102 Z1951 102),(R u126 Z3302 126),Z5398⟩,⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z2257,Z3862,Z5500⟩,⟨Z1116,(R u121 Z2551 121),Z4833,(R Z5612 u106 106)⟩,⟨Z1430,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5270 u106 106),(R Z5775 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R (R Z7250 u11 11) u28 28) u35 35) u75 75),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u71 Z2021 71),Z3531,(R Z5429 u93 93)⟩,⟨(R u84 Z901 84),Z2310,(R (R u3 Z4329 3) u106 106),(R (R Z5524 u93 93) u100 100)⟩,⟨Z1210,(R u116 (R u84 Z2701 84) 116),Z4879,Z5633⟩,⟨(R u126 (R u78 Z1546 78) 126),(R u121 Z2955 121),Z5314,Z5819⟩⟩,⟨⟨⟨(R u65 Z430 65),Z7708,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z2123 121),Z3712,(R Z5450 u100 100)⟩,⟨(R u84 Z1002 84),Z2431,(R Z4774 u106 106),(R Z5560 u93 93)⟩,⟨(R u121 Z1270 121),Z2769,Z5215,(R (R Z5668 u100 100) u106 106)⟩,⟨(R u65 Z1689 65),(R u57 Z3022 57),(R Z5335 u93 93),Z5844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z6208 u11 11) u35 35) u75 75),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1839 u35 35) u52 52),(R u126 (R u121 Z3155 121) 126),(R Z5374 u106 106)⟩,⟨(R u78 Z626 78),Z2244,Z3827,Z5485⟩,⟨(R Z1074 u93 93),Z2507,(R Z4813 u93 93),(R (R Z5588 u100 100) u106 106)⟩,⟨(R (R Z1390 u75 75) u95 95),Z2855,Z5242,(R Z5759 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z6844 u4 4) u28 28),Z247,Z247⟩,(R u102 Z1969 102),(R u126 Z3306 126),Z5405⟩,⟨(R u65 Z843 65),Z2261,Z3868,Z5506⟩,⟨Z1126,(R (R Z2585 u54 54) u58 58),(R Z4842 u100 100),Z5619⟩,⟨(R u84 Z1435 84),(R u116 Z2916 116),(R Z5274 u106 106),(R Z5780 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z7446 u28 28) u35 35) u80 80),(R u71 Z331 71),(R u71 Z331 71)⟩,Z2047,Z3564,Z5435⟩,⟨(R u84 Z905 84),(R Z2344 u110 110),(R Z4412 u93 93),(R (R Z5528 u93 93) u100 100)⟩,⟨(R u84 Z1220 84),(R u116 (R Z2713 u100 100) 116),Z4890,Z5638⟩,⟨(R u63 (R u31 Z1566 31) 63),(R u121 Z2959 121),Z5319,Z5825⟩⟩,⟨⟨⟨Z456,Z7804,Z456,Z456⟩,(R u46 Z2141 46),Z3763,(R Z5465 u106 106)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z2451 u127 127),Z4781,(R Z5564 u93 93)⟩,⟨Z1296,(R u126 Z2803 126),Z5219,(R Z5678 u100 100)⟩,⟨(R u65 Z1698 65),(R u57 Z3032 57),(R Z5340 u100 100),Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6456 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u102 Z1899 102),(R u126 Z3199 126),(R Z5378 u106 106)⟩,⟨(R Z651 u93 93),Z2248,Z3832,Z5490⟩,⟨Z1079,(R u121 Z2535 121),(R Z4820 u93 93),(R Z5593 u100 100)⟩,⟨Z1421,(R Z2873 u127 127),(R (R Z5248 u100 100) u106 106),(R Z5765 u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z6880 u4 4),(R u102 Z289 102),(R u102 Z289 102)⟩,(R (R u102 Z1976 102) u110 110),Z3341,(R (R Z5421 u93 93) u106 106)⟩,⟨Z859,Z2278,Z3882,(R Z5513 u93 93)⟩,⟨(R u71 Z1165 71),(R (R Z2634 u35 35) u52 52),(R Z4860 u106 106),Z5623⟩,⟨(R u84 Z1440 84),(R u57 Z2946 57),Z5289,(R Z5786 u106 106)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7530 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u102 Z2071 102),Z3589,Z5439⟩,⟨Z915,(R u62 (R u46 Z2354 46) 62),(R u3 Z4437 3),(R (R Z5544 u93 93) u106 106)⟩,⟨(R u84 Z1226 84),(R (R Z2741 u54 54) u61 61),(R Z5198 u106 106),Z5644⟩,⟨Z1643,(R u121 Z2963 121),Z5324,Z5832⟩⟩,⟨⟨(R u78 Z477 78),(R u46 Z2154 46),Z3780,(R Z5469 u106 106)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u46 Z2456 46),(R Z4789 u106 106),(R Z5569 u93 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u126 (R u102 Z2812 102) 126),(R (R Z5225 u93 93) u106 106),(R Z5687 u100 100)⟩,⟨Z1712,(R u121 Z3048 121),Z5345,(R (R (R Z5962 u4 4) u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5992 u4 4) u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1805,Z3071,Z5350⟩,⟨Z587,(R Z2237 u75 75),Z3789,Z5476⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2488,(R Z4803 u106 106),(R Z5575 u93 93)⟩,⟨Z1337,Z2825,(R Z5231 u93 93),(R Z5696 u100 100)⟩⟩,⟨⟨⟨Z87,(R Z6727 u4 4),Z87,Z87⟩,Z1911,(R u126 (R Z3210 u110 110) 126),Z5394⟩,⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z2254,Z3859,Z5496⟩,⟨(R (R Z1102 u30 30) u54 54),(R u121 Z2547 121),Z4830,(R Z5609 u106 106)⟩,⟨Z1427,Z2888,(R Z5255 u100 100),(R Z5771 u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7124,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z2016 71),Z3519,(R Z5426 u93 93)⟩,⟨(R u84 Z894 84),(R (R Z2294 u100 100) u106 106),(R (R u3 Z4197 3) u93 93),(R Z5518 u93 93)⟩,⟨Z1197,Z2665,Z4869,Z5629⟩,⟨(R u126 (R u78 Z1542 78) 126),(R u121 Z2952 121),Z5295,Z5809⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7651 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z2089 57),Z3620,(R Z5447 u100 100)⟩,⟨(R Z969 u67 67),(R u63 Z2413 63),Z4644,(R (R Z5549 u93 93) u106 106)⟩,⟨(R u57 Z1242 57),Z2764,(R Z5212 u106 106),(R (R Z5663 u100 100) u106 106)⟩,⟨(R (R Z1656 u80 80) u95 95),(R u63 (R u57 Z3019 57) 63),(R Z5332 u93 93),Z5840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6188 u11 11) u75 75),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1816 u67 67) u100 100),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5358 u100 100)⟩,⟨(R (R Z597 u75 75) u80 80),(R Z2241 u75 75),Z3806,Z5481⟩,⟨(R Z1070 u93 93),(R (R Z2503 u80 80) u110 110),Z4809,(R Z5581 u93 93)⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R u63 Z2836 63),Z5238,(R Z5705 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6789 u4 4) u80 80),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u102 Z1954 102),(R u126 Z3303 126),Z5399⟩,⟨(R u71 Z746 71),Z2258,Z3863,Z5501⟩,⟨Z1123,Z2560,Z4835,(R Z5613 u106 106)⟩,⟨(R u84 Z1431 84),(R u116 Z2909 116),(R Z5271 u106 106),(R Z5776 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R (R Z7252 u11 11) u28 28) u75 75),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u71 Z2022 71),Z3534,(R Z5431 u100 100)⟩,⟨(R u84 Z902 84),Z2336,(R u3 Z4341 3),(R (R Z5525 u93 93) u100 100)⟩,⟨(R u84 Z1213 84),(R u116 (R u84 Z2705 84) 116),Z4883,Z5634⟩,⟨(R u31 Z1554 31),(R u121 Z2956 121),(R Z5315 u100 100),Z5820⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z7744 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z2125 121),Z3713,(R Z5451 u100 100)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2434,Z4777,(R Z5561 u93 93)⟩,⟨(R u121 Z1271 121),Z2770,Z5216,(R (R Z5669 u100 100) u106 106)⟩,⟨(R u65 Z1692 65),(R u63 (R u57 Z3029 57) 63),(R Z5336 u93 93),Z5845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z6232 u11 11) u75 75),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1842 u4 4) u35 35) u52 52),(R u126 (R u121 Z3156 121) 126),(R Z5375 u106 106)⟩,⟨(R u78 Z629 78),Z2245,Z3828,Z5486⟩,⟨(R Z1075 u93 93),(R u57 Z2509 57),(R (R Z4816 u93 93) u106 106),(R Z5589 u100 100)⟩,⟨(R Z1391 u75 75),Z2863,Z5243,(R Z5762 u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z268 u2 2) u5 5) u8 8) u14 14),(R (R Z6856 u4 4) u35 35),(R (R (R (R Z268 u2 2) u5 5) u8 8) u14 14),(R (R (R (R Z268 u2 2) u5 5) u8 8) u14 14)⟩,(R (R u102 Z1971 102) u110 110),(R Z3315 u127 127),Z5415⟩,⟨(R u65 Z849 65),Z2262,Z3875,(R (R Z5509 u93 93) u100 100)⟩,⟨Z1127,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4846 u100 100),Z5620⟩,⟨(R u84 Z1437 84),(R u116 Z2921 116),(R Z5275 u106 106),(R Z5781 u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7449 u28 28) u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u102 Z2058 102),Z3568,Z5436⟩,⟨(R u84 Z906 84),(R Z2345 u110 110),(R Z4416 u93 93),(R (R Z5529 u93 93) u100 100)⟩,⟨(R u84 Z1221 84),Z2719,Z4891,Z5640⟩,⟨Z1606,(R u121 Z2960 121),Z5320,Z5826⟩⟩,⟨⟨⟨(R (R (R Z462 u2 2) u9 9) u14 14),Z7808,(R (R (R Z462 u2 2) u9 9) u14 14),(R (R (R Z462 u2 2) u9 9) u14 14)⟩,(R u46 Z2143 46),Z3775,(R Z5466 u106 106)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z2452 u127 127),Z4782,(R Z5566 u93 93)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 (R u102 Z2806 102) 126),Z5220,(R Z5683 u100 100)⟩,⟨(R u65 Z1703 65),(R u57 Z3033 57),(R Z5342 u106 106),Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6492,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u102 Z1900 102),(R u126 Z3200 126),(R Z5379 u106 106)⟩,⟨(R u78 Z683 78),Z2250,Z3833,Z5491⟩,⟨Z1082,(R u121 Z2538 121),(R Z4821 u93 93),(R Z5594 u100 100)⟩,⟨(R u84 Z1422 84),(R Z2875 u127 127),(R Z5250 u100 100),(R Z5766 u106 106)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z6949 u28 28),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u71 Z2007 71),Z3373,(R Z5422 u93 93)⟩,⟨Z864,Z2287,Z3883,(R Z5514 u93 93)⟩,⟨(R u71 Z1167 71),(R (R Z2635 u19 19) u52 52),(R Z4861 u106 106),Z5625⟩,⟨Z1443,(R u57 Z2947 57),Z5290,Z5793⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z7589 u19 19) u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u102 Z2072 102),Z3591,Z5440⟩,⟨(R u84 Z945 84),(R u62 (R u46 Z2360 46) 62),(R u3 Z4445 3),(R (R Z5545 u93 93) u106 106)⟩,⟨Z1228,(R (R Z2743 u54 54) u61 61),Z5201,Z5645⟩,⟨Z1650,(R u121 Z2964 121),Z5325,Z5833⟩⟩,⟨⟨(R u78 Z478 78),(R Z2160 u58 58),Z3782,(R Z5470 u106 106)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u46 Z2465 46),Z4792,(R Z5570 u93 93)⟩,⟨Z1317,(R u126 Z2813 126),(R Z5227 u93 93),(R Z5689 u100 100)⟩,⟨Z1726,(R u121 Z3058 121),Z5346,(R (R (R Z5964 u4 4) u11 11) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6016 u4 4),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1813 u67 67) u100 100),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5353 u100 100) u106 106)⟩,⟨Z588,(R Z2238 u75 75),Z3801,Z5477⟩,⟨Z1053,Z2497,Z4804,(R Z5577 u93 93)⟩,⟨Z1339,Z2826,(R Z5233 u93 93),(R Z5698 u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R (R Z6754 u4 4) u11 11) u28 28) u75 75),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1914,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5395⟩,⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z2255,Z3860,Z5497⟩,⟨Z1103,(R u121 Z2548 121),Z4831,(R Z5610 u106 106)⟩,⟨(R u84 Z1428 84),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5256 u100 100),(R Z5772 u106 106)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7130 u28 28) u35 35),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z2018 71),Z3528,(R Z5427 u93 93)⟩,⟨Z895,Z2295,(R (R u3 Z4257 3) u93 93),(R Z5519 u93 93)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R u116 (R u84 Z2696 84) 116),Z4873,Z5630⟩,⟨(R u126 Z1544 126),(R u121 Z2953 121),Z5296,Z5817⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z7690 u28 28) u35 35),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z2095 57),Z3656,(R Z5448 u100 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2428,Z4771,(R Z5553 u93 93)⟩,⟨(R u57 Z1248 57),Z2766,Z5213,(R (R Z5665 u100 100) u106 106)⟩,⟨(R (R Z1657 u80 80) u95 95),(R u57 Z3020 57),(R Z5333 u93 93),Z5841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6192 u11 11) u75 75),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1817 u67 67),(R u116 Z3117 116),(R Z5360 u100 100)⟩,⟨Z599,Z2242,Z3809,Z5483⟩,⟨Z1072,(R (R Z2504 u80 80) u110 110),Z4810,(R Z5582 u93 93)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2852,Z5239,(R Z5754 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6832 u4 4) u35 35),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u102 Z1957 102),(R u126 Z3304 126),Z5400⟩,⟨Z777,Z2259,Z3864,Z5503⟩,⟨Z1124,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4839 u100 100) u106 106),(R Z5614 u106 106)⟩,⟨Z1432,(R u116 Z2910 116),(R Z5272 u106 106),(R Z5777 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z7253 u11 11) u28 28) u75 75),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u71 Z2023 71),Z3546,(R Z5433 u106 106)⟩,⟨(R u84 Z903 84),Z2339,Z4364,(R (R Z5526 u93 93) u100 100)⟩,⟨Z1217,(R u116 (R u84 Z2707 84) 116),Z4884,Z5635⟩,⟨(R u63 (R u31 Z1557 31) 63),(R u121 Z2957 121),(R Z5317 u106 106),Z5821⟩⟩,⟨⟨⟨(R Z436 u75 75),(R (R Z7753 u28 28) u35 35),(R Z436 u75 75),(R Z436 u75 75)⟩,(R u121 Z2126 121),Z3715,(R Z5452 u100 100)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2438,Z4778,(R Z5562 u93 93)⟩,⟨(R u121 Z1276 121),Z2771,Z5217,(R (R Z5670 u100 100) u106 106)⟩,⟨(R u65 Z1694 65),(R u63 (R u57 Z3030 57) 63),(R Z5337 u93 93),Z5847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6410 u19 19) u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1844 u4 4) u52 52),(R u126 Z3195 126),(R Z5376 u106 106)⟩,⟨(R u78 Z632 78),Z2246,Z3829,Z5488⟩,⟨Z1076,(R u57 Z2512 57),(R Z4817 u93 93),(R Z5591 u100 100)⟩,⟨(R (R Z1392 u75 75) u95 95),Z2864,Z5244,(R Z5763 u106 106)⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38),(R (R Z6864 u4 4) u35 35),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38)⟩,(R (R u102 Z1974 102) u110 110),Z3335,(R Z5418 u93 93)⟩,⟨(R u65 Z854 65),Z2274,Z3880,(R (R Z5511 u93 93) u106 106)⟩,⟨Z1128,Z2611,(R Z4847 u100 100),Z5621⟩,⟨(R u84 Z1438 84),Z2928,Z5285,(R Z5783 u106 106)⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z7502 u28 28),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,(R u102 Z2059 102),Z3570,Z5437⟩,⟨Z907,(R Z2346 u110 110),(R (R u3 Z4421 3) u100 100),(R (R Z5530 u93 93) u100 100)⟩,⟨Z1222,Z2735,Z5195,Z5641⟩,⟨(R u31 Z1614 31),(R u121 Z2961 121),Z5321,Z5828⟩⟩,⟨⟨⟨(R u78 Z467 78),Z7812,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u46 Z2147 46),Z3776,(R Z5467 u106 106)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z2453 u127 127),Z4786,(R Z5567 u93 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 Z2807 126),(R Z5222 u93 93),(R Z5684 u100 100)⟩,⟨(R u65 Z1704 65),(R u57 Z3034 57),Z5343,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z6548 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u102 Z1902 102),(R u126 Z3201 126),(R Z5380 u106 106)⟩,⟨(R u78 Z686 78),Z2251,Z3835,Z5492⟩,⟨Z1088,(R u121 Z2541 121),(R Z4826 u100 100),(R Z5595 u100 100)⟩,⟨Z1424,(R Z2876 u127 127),(R Z5251 u100 100),(R Z5768 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z6972 u28 28),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,(R u71 Z2010 71),Z3412,(R Z5423 u93 93)⟩,⟨Z882,(R (R Z2289 u100 100) u106 106),Z3884,(R Z5515 u93 93)⟩,⟨(R u71 Z1171 71),(R (R (R Z2638 u19 19) u35 35) u52 52),(R Z4862 u106 106),Z5626⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5292,Z5794⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z7593 u19 19) u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z2081 u100 100),Z3594,Z5441⟩,⟨(R u84 Z947 84),Z2401,(R u3 Z4453 3),(R (R Z5546 u93 93) u106 106)⟩,⟨Z1232,(R (R Z2744 u54 54) u61 61),(R Z5208 u93 93),Z5647⟩,⟨(R (R Z1653 u80 80) u95 95),(R u126 (R u121 Z2992 121) 126),(R Z5327 u93 93),Z5835⟩⟩,⟨⟨(R u78 Z483 78),(R Z2210 u35 35),Z3783,(R Z5471 u106 106)⟩,⟨(R u84 Z1017 84),(R u46 Z2467 46),(R Z4799 u93 93),(R Z5572 u93 93)⟩,⟨Z1322,(R u126 (R u102 Z2815 102) 126),(R Z5228 u93 93),(R Z5690 u100 100)⟩,⟨(R u102 Z1744 102),(R u121 Z3059 121),Z5347,(R (R Z5980 u4 4) u19 19)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16312 ok16312)
