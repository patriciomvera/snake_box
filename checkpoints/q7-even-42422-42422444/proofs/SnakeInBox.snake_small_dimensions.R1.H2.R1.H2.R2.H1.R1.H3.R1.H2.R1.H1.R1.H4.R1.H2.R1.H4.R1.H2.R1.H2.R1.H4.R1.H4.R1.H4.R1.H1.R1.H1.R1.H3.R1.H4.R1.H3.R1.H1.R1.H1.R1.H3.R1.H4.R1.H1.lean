import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s29612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080021515) (lf 90117) (lf 90117)) (node (lf 35736342732817) (lf 900818887560986676) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624713411) (lf 1130517866685792292) (lf 13624713411) (lf 13624713411)) (lf 7449960551)) (node (node (lf 9887652990688889487364) (lf 6715389545532692463640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1368103) (lf 12885639232) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1044949471886704648) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 14161191059) (lf 8486511163792654336024) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 1035933474525855808) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 1071961172301512766) (lf 66526963769417) (lf 66526963769417)) (lf 3293463)) (node (node (lf 10805780617) (lf 9150593952646429409308) (lf 10805780617) (lf 10805780617)) (node (lf 30239992635415) (lf 1130491476795719692) (lf 30239992635415) (lf 30239992635415)) (lf 1603336999258325028) (lf 3375461))) (node (node (node (lf 1597579) (lf 13422362631) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490495621) (lf 1130517867088445482) (lf 13490495621) (lf 13490495621)) (lf 1657386792661942320)) (node (node (lf 647175) (lf 8264952076524132401176) (lf 647175) (lf 647175)) (node (lf 15637733541) (lf 123159664394326) (lf 15637733541) (lf 15637733541)) (node (lf 16040845519) (lf 6272568606372032331796) (lf 16040845519) (lf 16040845519)) (lf 210014640652382)) (node (node (lf 99516339658901) (lf 7896017197248293535772) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 1117002666804592712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510338139) (lf 3211559)) (node (node (lf 1946378261) (lf 8486322023603420708908) (lf 1946378261) (lf 1946378261)) (node (lf 16711606425) (lf 1130500273425743892) (lf 16711606425) (lf 16711606425)) (lf 15638257831) (lf 3408241))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 7896107283534492270646) (lf 11476967587) (lf 11476967587)) (node (lf 126458200178882) (lf 138001460691006) (lf 126458200178882) (lf 126458200178882)) (lf 974899)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (node (lf 10994466657705893576714) (lf 131956697071716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8855446076609906933904) (lf 127553415872534) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260675)) (node (node (lf 118208171548823) (lf 109961632350236) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686383) (lf 125351439925338) (lf 16174686383) (lf 16174686383)) (lf 1843297) (lf 3260721)) (node (node (lf 846764701413228684) (lf 8265042159511796252716) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211743) (lf 1130525562327777302) (lf 35738356211743) (lf 35738356211743)) (lf 132506789388489) (lf 3187075))) (node (node (node (lf 9740205143287027277830) (lf 1080989262411497483) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348923200854310916) (lf 100062672404534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 16846225496) (lf 58829979607107) (lf 58829979607107)) (lf 8121147495)) (node (node (lf 11879456905) (lf 900803495471939608) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 8486466149786613104704) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 8781505953182282924068) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 18143619751945) (lf 7896107269240841109532) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 1130485978969063432) (lf 12148170899) (lf 12148170899)) (lf 140752589553824) (lf 3473729)) (node (node (lf 12819112095) (lf 105565196386356) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 1130494776672829472) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 13355938164155175485482) (lf 10469212167)))) (node (node (node (node (lf 286727) (lf 1008905281906409524) (lf 286727) (lf 286727)) (node (lf 87045020344130017658339344) (lf 9150485879449511854132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728707) (lf 1130496976098770982) (lf 1728707) (lf 1728707)) (lf 7449960495)) (node (node (lf 11611021453) (lf 7895981166252251250712) (lf 11611021453) (lf 11611021453)) (node (lf 10847144912192639614982) (lf 12885770304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (lf 25233924184)) (node (node (lf 12013756563) (lf 1035911484293300248) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 1116998268758081600) (lf 7449468967) (lf 7449468967)) (node (lf 6376087635) (lf 127557308186704) (lf 6376087635) (lf 6376087635)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 1080949679992946716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578662) (lf 1130500272888872972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1062977070778040484) (lf 3539301))) (node (node (node (lf 873787397950750852) (lf 1138778) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7084274890716363292816) (lf 125356540198966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1876165) (lf 1130534359763107882) (lf 1876165) (lf 1876165)) (lf 132507191877809)) (node (node (lf 81605370723245044590002182) (lf 7379517368183718068248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1908903) (lf 15301640282) (lf 1908903) (lf 1908903)) (node (lf 62128917192777) (lf 6493947549655459119124) (lf 62128917192777) (lf 62128917192777)) (lf 17249018097)) (node (node (lf 10537312389) (lf 8855247889082935050268) (lf 10537312389) (lf 10537312389)) (node (lf 35737416605713) (lf 117654858448982) (lf 35737416605713) (lf 35737416605713)) (lf 6376087639) (lf 3162411)) (node (node (lf 10477894764999764770828) (lf 11543461932) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581209) (lf 1130525562193559572) (lf 1581209) (lf 1581209)) (lf 16040911015) (lf 3539313))) (node (node (node (lf 13221601413) (lf 1026926277485690944) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 8486403093894271664182) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1130525565414785092) (lf 48933166948361) (lf 48933166948361)) (lf 2056439)) (node (node (lf 5435957261) (lf 131951596797976) (lf 5435957261) (lf 5435957261)) (node (lf 95669055742090) (lf 136354877866086) (lf 95669055742090) (lf 95669055742090)) (node (lf 12470404365078690807826) (lf 1044931880908357658) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3326211)) (node (node (lf 819742003801809042) (lf 125354795368476) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 106114751766673) (lf 131948912394330) (lf 106114751766673) (lf 106114751766673)) (lf 53332690018385) (lf 3424565)) (node (node (lf 2214846491) (lf 8265105209906579554348) (lf 2214846491) (lf 2214846491)) (node (lf 4228309039) (lf 1130493676758532122) (lf 4228309039) (lf 4228309039)) (lf 15638241481) (lf 3383707))) (node (node (node (lf 106507) (lf 6715317487938654404632) (lf 106507) (lf 106507)) (node (lf 125905692565667) (lf 8486511180285328752694) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 138004683096174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974935)) (node (node (lf 14027202705) (lf 8412679151501408124952) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511117) (lf 1026926274868363328) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151126) (lf 7453340383171314171946) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 10330573015638421454868) (lf 9150485866255372320796) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1482805) (lf 1130494775062216712) (lf 1482805) (lf 1482805)) (lf 6778806339) (lf 3342661)) (node (node (lf 14966579355) (lf 123157382692916) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1130511269347491872) (lf 106115691323553) (lf 106115691323553)) (lf 1941733) (lf 963856091493089308)))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 548899) (lf 548899)) (node (lf 88521357631641) (lf 8855401024664405458996) (lf 88521357631641) (lf 88521357631641)) (node (lf 1459205866317692932) (lf 1130517866820010022) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 131957436235982)) (node (node (lf 6346382602072256233604) (lf 8855211858086892765208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503515811) (lf 13422510152) (lf 15503515811) (lf 15503515811)) (node (lf 1712335) (lf 8781343810401557757964) (lf 1712335) (lf 1712335)) (lf 2056429)) (node (node (lf 29139004465171) (lf 6715389547731715719196) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 9150548940839411433544) (lf 12819243183) (lf 12819243183)) (lf 52232909905995) (lf 3178785)) (node (node (lf 711654513434574986) (lf 7379508371979579588652) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819292311) (lf 1130525561656688652) (lf 12819292311) (lf 12819292311)) (lf 61029808365607) (lf 3457383))) (node (node (node (lf 2483101701) (lf 15301640203) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 136351656640566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794371) (lf 1130517867491098672) (lf 15503794371) (lf 15503794371)) (lf 141303419117745)) (node (node (lf 1695889) (lf 8412535036313332006936) (lf 1695889) (lf 1695889)) (node (lf 1908901) (lf 16643981402) (lf 1908901) (lf 1908901)) (node (lf 15101206735) (lf 720658409657204758) (lf 15101206735) (lf 15101206735)) (lf 17248821441)) (node (node (lf 1237015) (lf 7896026204447548293148) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 9150593984532266614870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6376054815) (lf 3309867)) (node (node (lf 103914386186389) (lf 11543593004) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 1130493676490096662) (lf 12953559213) (lf 12953559213)) (lf 136904835916005) (lf 3252619))) (node (node (node (lf 73735) (lf 123151745499143) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 8265105215404137693238) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 1130525565817438282) (lf 15638012101) (lf 15638012101)) (lf 2056419)) (node (node (lf 3288604689) (lf 8412580072309605793816) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 7896107289032050409536) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 792721501253402656) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 963870386419851410) (lf 136349911810076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16174817457) (lf 1117015860944126048) (lf 16174817457) (lf 16174817457)) (lf 141302345490641) (lf 3408183)) (node (node (lf 2080595991) (lf 1035922479141044268) (lf 2080595991) (lf 2080595991)) (node (lf 105565935485086) (lf 1130507970409906202) (lf 105565935485086) (lf 105565935485086)) (lf 16712016073) (lf 3539327))) (node (node (node (lf 1155211) (lf 7895909108658213191704) (lf 1155211) (lf 1155211)) (node (lf 15369347237) (lf 8486529194683838267446) (lf 15369347237) (lf 15369347237)) (node (lf 13624713357) (lf 5903633718300100444168) (lf 13624713357) (lf 13624713357)) (lf 7986667575)) (node (node (lf 1812111379) (lf 9150548914451132366872) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 8412724209487914467392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967038103) (lf 1044939578966261808) (lf 14967038103) (lf 14967038103)) (lf 3293455)) (node (node (lf 88520954929301) (lf 8486466129995403804700) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 1130514566271811592) (lf 169328347742228) (lf 169328347742228)) (lf 15369789603) (lf 3244363)) (node (node (lf 8191210140627843104918) (lf 131953475846196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 1130525562998865952) (lf 141300197630113) (lf 141300197630113)) (lf 62129856929895) (lf 85769020735495)))) (node (node (node (node (lf 1335429) (lf 1026920777309929479) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 8412724202890844700724) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369543875) (lf 1130534359494672422) (lf 15369543875) (lf 15369543875)) (lf 1974385)) (node (node (lf 385041) (lf 7084360455804573614104) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 13422641224) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1044931879968833548) (lf 14966972619) (lf 14966972619)) (lf 1941693)) (node (node (lf 10268876947) (lf 774704904928591900) (lf 10268876947) (lf 10268876947)) (node (lf 16040452267) (lf 8412724213885960978504) (lf 16040452267) (lf 16040452267)) (lf 794653) (lf 3195173)) (node (node (lf 1286173) (lf 7896026213243641315372) (lf 1286173) (lf 1286173)) (node (lf 12282405017) (lf 1130491477332590612) (lf 12282405017) (lf 12282405017)) (lf 15638257891) (lf 3457387))) (node (node (node (lf 2483200005) (lf 868363) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 8412580088802280210486) (lf 2885984291) (lf 2885984291)) (node (lf 117661570236610) (lf 1130534360165761072) (lf 117661570236610) (lf 117661570236610)) (lf 9445818464107209818288)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (node (lf 1908873) (lf 131956428636256) (lf 1908873) (lf 1908873)) (node (lf 16175079633) (lf 8191210135125922136086) (lf 16175079633) (lf 16175079633)) (lf 3195139)) (node (node (lf 84023517546408279848181778) (lf 819740901202378780) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 11216124835161333678096) (lf 1080981565830152278) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 123160269340878) (lf 3522861)) (node (node (lf 103914654638221) (lf 864785692495446060) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 1130507970141470742) (lf 12684992669) (lf 12684992669)) (lf 16175145191) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 7114276871) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528894341157) (lf 9150548930943806783542) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 1130525566220091472) (lf 114912455598217) (lf 114912455598217)) (lf 1859763)) (node (node (lf 10805715085) (lf 7896107267041817853976) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458380) (lf 9150485886046581620800) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1720468) (lf 8191210140623480274976) (lf 1720468) (lf 1720468)) (lf 3211529)) (node (node (lf 48929945346069) (lf 8412580074508629049372) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187619) (lf 9150666050922397696102) (lf 3557187619) (lf 3557187619)) (lf 140752589668560) (lf 3244351)) (node (node (lf 6375596055) (lf 1035922479409578028) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1130525562596212762) (lf 35738356162593) (lf 35738356162593)) (lf 1630363545429098570) (lf 83568923705351))) (node (node (node (lf 1155085) (lf 8486204919017992585240) (lf 1155085) (lf 1155085)) (node (lf 99517413499013) (lf 8855473083357955145782) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362766885004) (lf 1044923083607244808) (lf 114362766885004) (lf 114362766885004)) (lf 16577781975)) (node (node (lf 5570256915) (lf 83569997987864) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 8486529200181396406336) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348761) (lf 1044946176975650878) (lf 53332287348761) (lf 53332287348761)) (lf 3277077)) (node (node (lf 10805780631) (lf 8412724189696705167388) (lf 10805780631) (lf 10805780631)) (node (lf 12148056213) (lf 138004279656456) (lf 12148056213) (lf 12148056213)) (lf 1876069) (lf 3359063)) (node (node (lf 35736342749209) (lf 864790090541957172) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570601027) (lf 1130496975964553252) (lf 5570601027) (lf 5570601027)) (lf 7584211047) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 8265042163909842763828) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1130525563267301412) (lf 14161584323) (lf 14161584323)) (lf 61030076833871)) (node (node (lf 9887652997285959254020) (lf 94568200896536) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 127552476348424) (lf 5436465227) (lf 5436465227)) (lf 206716307161176)) (node (node (lf 10403111059) (lf 1008889886529028120) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 8855473088855513284672) (lf 4228243499) (lf 4228243499)) (node (lf 53332287234073) (lf 1071984267414585406) (lf 53332287234073) (lf 53332287234073)) (lf 3490073)) (node (node (lf 720660063086346376) (lf 1026906484061798428) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 1130493675819008012) (lf 34638307581975) (lf 34638307581975)) (lf 195719848296484) (lf 3391845))) (node (node (node (lf 1335443) (lf 13422362635) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 117659958689846) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576645) (lf 138000118513706) (lf 15369576645) (lf 15369576645)) (lf 202317723467824)) (node (node (lf 385055) (lf 8412526029114077249560) (lf 385055) (lf 385055)) (node (lf 1450151) (lf 125358687682646) (lf 1450151) (lf 1450151)) (node (lf 1712209) (lf 7453160227091591118868) (lf 1712209) (lf 1712209)) (lf 210014640652350)) (node (node (lf 10537345173) (lf 810733700873879580) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 9150666034429723279432) (lf 1450033) (lf 1450033)) (lf 6510338135) (lf 3227943)) (node (node (lf 2214830101) (lf 819749697295401004) (lf 2214830101) (lf 2214830101)) (node (lf 1581237) (lf 1130507970007253012) (lf 1581237) (lf 1581237)) (lf 16040911075) (lf 3441009))) (node (node (node (lf 13221568645) (lf 16644137080) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 900819987072614454) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1130525565012131902) (lf 1646665) (lf 1646665)) (lf 811059)) (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 136354743648356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 7674611231267590848538) (lf 1728595) (lf 1728595)) (lf 3285391)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953460909) (lf 1080989262411497562) (lf 12953460909) (lf 12953460909)) (lf 6510338137) (lf 3309873)) (node (node (lf 846763051944411276) (lf 8486403088396713525292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 138004279771158) (lf 4362592311) (lf 4362592311)) (lf 16175145189) (lf 3219847))) (node (node (node (lf 13490135177) (lf 126450951569415) (lf 13490135177) (lf 13490135177)) (node (lf 11611185315) (lf 1080963973643976758) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 138004682096728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147479)) (node (node (lf 14026940553) (lf 9150485864056349065240) (lf 14026940553) (lf 14026940553)) (node (lf 95119232770189) (lf 963875880487796800) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 1044939578295173158) (lf 52232775720983) (lf 52232775720983)) (lf 3244301)) (node (node (lf 48930482233365) (lf 900805693421453340) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388643) (lf 1130488177992351752) (lf 12282388643) (lf 12282388643)) (lf 1859683) (lf 3522881)) (node (node (lf 14966595743) (lf 109963242962996) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 1130496975696117792) (lf 175926222913568) (lf 175926222913568)) (lf 16175177957) (lf 10469212171)))) (node (node (node (node (lf 286731) (lf 1116991672963498036) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 963869282344288308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1859779) (lf 1130500274633703462) (lf 1859779) (lf 1859779)) (lf 7449927759)) (node (node (lf 10537246853) (lf 8264916047727113371672) (lf 10537246853) (lf 10537246853)) (node (lf 10847144912193109417990) (lf 131954281152576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 7010456379322219577356) (lf 7449731147) (lf 7449731147)) (lf 17249018089)) (node (node (lf 14161240211) (lf 1080947480969691160) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 963880277460566088) (lf 7449600047) (lf 7449600047)) (lf 6376087627) (lf 3277083)) (node (node (lf 10404368998033204142090) (lf 1116978477548781596) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11437512784544503578646) (lf 1130507969470382092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1062975421309026468) (lf 3359079))) (node (node (node (lf 1089541) (lf 15033171975) (lf 1089541) (lf 1089541)) (node (lf 8264866511433774596240) (lf 126456051843126) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1613957) (lf 1130507971886301232) (lf 1613957) (lf 1613957)) (lf 132507057856721)) (node (node (lf 1187979) (lf 7896026202248525037592) (lf 1187979) (lf 1187979)) (node (lf 1450149) (lf 15435874394) (lf 1450149) (lf 1450149)) (node (lf 12396644407632502259728) (lf 720657310145576980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018081)) (node (node (lf 12147990677) (lf 100066027552796) (lf 12147990677) (lf 12147990677)) (node (lf 62126769446957) (lf 1080981565830021206) (lf 62126769446957) (lf 62126769446957)) (lf 6376087631) (lf 3195179)) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (node (lf 2040001) (lf 1130534358286712852) (lf 2040001) (lf 2040001)) (lf 16577781927) (lf 3359091))) (node (node (node (lf 11074183301) (lf 105560230330379) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 900819988146356278) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1130534361507938372) (lf 48933703852041) (lf 48933703852041)) (lf 2023651)) (node (node (lf 2214731785) (lf 136349643374616) (lf 2214731785) (lf 2214731785)) (node (lf 94569476931722) (lf 16107044970) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761491) (lf 7453340374375221149722) (lf 1761491) (lf 1761491)) (lf 3416479)) (node (node (lf 963857191877664914) (lf 126454307012636) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 132504104607917) (lf 136347495776346) (lf 132504104607917) (lf 132504104607917)) (lf 53332690018337) (lf 3473717)) (node (node (lf 2214846487) (lf 8412679162496524402732) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 1130494776270176282) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 221195) (lf 85772107743256) (lf 221195) (lf 221195)) (node (lf 125906229436579) (lf 1008906379203444790) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263322349706) (lf 5534689829625983565832) (lf 113263322349706) (lf 113263322349706)) (lf 974903)) (node (node (lf 7674638256168252833928) (lf 8486466127796380549144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 6936768500368374268044) (lf 1035933474257322048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419557713788950) (lf 855777393594843178) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211535)) (node (node (lf 10330573011789929414664) (lf 963856088204754972) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 169328347856932) (lf 1130496974085505032) (lf 169328347856932) (lf 169328347856932)) (lf 7181492323) (lf 3408201)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 1130514567882424352) (lf 106115557105825) (lf 106115557105825)) (lf 15906676909) (lf 85771235835932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1008905279020679220) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490495683) (lf 137999850078246) (lf 13490495683) (lf 13490495683)) (lf 131957436235950)) (node (node (lf 139275) (lf 9150359763266782461976) (lf 139275) (lf 139275)) (node (lf 12282355879) (lf 123158724870216) (lf 12282355879) (lf 12282355879)) (node (lf 14966989007) (lf 7010528436916257636364) (lf 14966989007) (lf 14966989007)) (lf 2056381)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 1008916274136957000) (lf 16040468655) (lf 16040468655)) (lf 52232909840411) (lf 3211553)) (node (node (lf 86871888846986) (lf 7896017206044386557996) (lf 86871888846986) (lf 86871888846986)) (node (lf 105015642742935) (lf 138004279689228) (lf 105015642742935) (lf 105015642742935)) (lf 65428391780391) (lf 3359083))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 7379562420672666271798) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15503909065) (lf 138000521166896) (lf 15503909065) (lf 15503909065)) (lf 9445818464107210014928)) (node (node (lf 1302667) (lf 8486322012608304431128) (lf 1302667) (lf 1302667)) (node (lf 1450121) (lf 125359358771296) (lf 1450121) (lf 1450121)) (node (lf 16174948559) (lf 1044923084546768918) (lf 16174948559) (lf 16174948559)) (lf 1157561459784024256)) (node (node (lf 47832447000599) (lf 8264961085922410414108) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124835161333678124) (lf 1026938369899003990) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 105784551419033653416149022) (lf 3375405)) (node (node (lf 103914386186381) (lf 131952938975276) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 1130494776001740822) (lf 12953559197) (lf 12953559197)) (lf 128108608659657) (lf 3375481))) (node (node (node (lf 188423) (lf 123154631229530) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 8412679167994082541622) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 138004280197194) (lf 13490495625) (lf 13490495625)) (lf 2056403)) (node (node (lf 5436088337) (lf 864774698452910104) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 8265042170506912530496) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1044931881311010848) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 1253401) (lf 7896071240443822080028) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 9150666047623862812768) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123710025113761) (lf 3424567)) (node (node (lf 4228112411) (lf 94565114265644) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 1130514567479771162) (lf 864796144030826654) (lf 864796144030826654)) (lf 9150666052579048063176) (lf 10200743947))) (node (node (node (lf 1269899) (lf 702645110793535512) (lf 1269899) (lf 1269899)) (node (lf 12148056197) (lf 1026920777712959542) (lf 12148056197) (lf 12148056197)) (node (lf 15906513093) (lf 675614716802023432) (lf 15906513093) (lf 15906513093)) (lf 16712130791)) (node (node (lf 5570207763) (lf 1008889885857890328) (lf 5570207763) (lf 5570207763)) (node (lf 8707709974640019669132) (lf 8486511185782886891584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951382) (lf 8781505959779352690736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326223)) (node (node (lf 84122774184073) (lf 963856089278496796) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058227) (lf 1130517864806744072) (lf 12685058227) (lf 12685058227)) (lf 15504007363) (lf 3178833)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 138004279853088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7584211051) (lf 85769020735499)))) (node (node (node (node (lf 1597573) (lf 1026920777309929483) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 9150593965840568942644) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543875) (lf 1130500274902138922) (lf 15369543875) (lf 15369543875)) (lf 62129856716849)) (node (node (lf 253963) (lf 7379508360984463310872) (lf 253963) (lf 253963)) (node (lf 1035927981531652258) (lf 131954818023496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 7453340366678639755276) (lf 16040714443) (lf 16040714443)) (lf 140754267504828)) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 1008916274808094792) (lf 12819226791) (lf 12819226791)) (lf 191321466421276) (lf 3227941)) (node (node (lf 18143888236565) (lf 819749696221659180) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581239) (lf 1130493676355878932) (lf 1581239) (lf 1581239)) (lf 16040927463) (lf 3244399))) (node (node (node (lf 4630683653) (lf 1138794) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 8486367065097252634678) (lf 2886000675) (lf 2886000675)) (node (lf 126457663258818) (lf 1130511271360757822) (lf 126457663258818) (lf 126457663258818)) (lf 9445818464106941382832)) (node (node (lf 1695903) (lf 109961363914776) (lf 1695903) (lf 1695903)) (node (lf 1044931881714614408) (lf 136354475212896) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15101206673) (lf 1044939577221431318) (lf 15101206673) (lf 15101206673)) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 8855256896282189807644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702701) (lf 1026943867054456922) (lf 11879702701) (lf 11879702701)) (lf 123160269340830) (lf 3178801)) (node (node (lf 103914386137229) (lf 8265006130714777223212) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044384964764) (lf 1130514567211335702) (lf 864795044384964764) (lf 864795044384964764)) (lf 136904835915977) (lf 3473785))) (node (node (node (lf 9739988966106397196292) (lf 9329000538) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528357404677) (lf 1008906378532306998) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044949476249731208) (lf 138004280246352) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1728691)) (node (node (lf 11879456909) (lf 900803494398197784) (lf 11879456909) (lf 11879456909)) (node (lf 1351104630041640972) (lf 963875879414054976) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14094467220) (lf 1044939577892519968) (lf 14094467220) (lf 14094467220)) (lf 3227913)) (node (node (lf 18143619768329) (lf 8486367050803601473564) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 1117024657037197418) (lf 3557187603) (lf 3557187603)) (lf 123709957996704) (lf 3350935)) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 138004279803930) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1630363545429098538) (lf 1008889888743620632))) (node (node (node (lf 24740152582149) (lf 702645111867277336) (lf 24740152582149) (lf 24740152582149)) (node (lf 125906229502117) (lf 1080963973644107830) (lf 125906229502117) (lf 125906229502117)) (node (lf 129756332376204) (lf 855758701897170952) (lf 129756332376204) (lf 129756332376204)) (lf 16577781943)) (node (node (lf 10134659219) (lf 1080947480969560088) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 1026926275271098432) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 8191291221909447508030) (lf 66526426882121) (lf 66526426882121)) (lf 3162391)) (node (node (lf 88520954912905) (lf 8486511165991677591580) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 1130534357481406472) (lf 846776247694688404) (lf 846776247694688404)) (lf 195719848542276) (lf 3178845)) (node (node (lf 18143888220177) (lf 8265006135112823734324) (lf 18143888220177) (lf 18143888220177)) (node (lf 5570650179) (lf 1130500274499485732) (lf 5570650179) (lf 5570650179)) (lf 62129856897103) (lf 900814488306286599))))) (node (node (node (node (node (lf 286725) (lf 900818886352863239) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 8412616116499787612212) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 138004279885860) (lf 15235326147) (lf 15235326147)) (lf 61030076833839)) (node (node (lf 95118293082253) (lf 7084324427007554584600) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012479320070) (lf 125357211287616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (lf 25233924214)) (node (node (lf 12013723795) (lf 8855446045267516456984) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 1044949475913236548) (lf 66526963769369) (lf 66526963769369)) (lf 3162395)) (node (node (lf 1269787) (lf 8855464061865049227292) (lf 1269787) (lf 1269787)) (node (lf 65425170161687) (lf 1130494775330652172) (lf 65425170161687) (lf 65425170161687)) (lf 128108474425541) (lf 3424613))) (node (node (node (lf 1597587) (lf 14362435670) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 12214550582) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495621) (lf 1130525563669954602) (lf 13490495621) (lf 13490495621)) (lf 132507192074449)) (node (node (lf 647199) (lf 8855247886883911794712) (lf 647199) (lf 647199)) (node (lf 11879637129) (lf 14362165334) (lf 11879637129) (lf 11879637129)) (node (lf 53331750412361) (lf 675621313871790100) (lf 53331750412361) (lf 53331750412361)) (lf 210014640521278)) (node (node (lf 10268876933) (lf 8264952078723155656732) (lf 10268876933) (lf 10268876933)) (node (lf 35737416622125) (lf 1008923970718351446) (lf 35737416622125) (lf 35737416622125)) (lf 6510338127) (lf 3260711)) (node (node (lf 2214830093) (lf 105564659515436) (lf 2214830093) (lf 2214830093)) (node (lf 1482905) (lf 1130514567077117972) (lf 1482905) (lf 1482905)) (lf 15504007335) (lf 3457393))) (node (node (node (lf 10000375941) (lf 105559156588555) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 8265042165009354391606) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 138004280098878) (lf 48933703852101) (lf 48933703852101)) (lf 679987)) (node (node (lf 2214731789) (lf 126454038577176) (lf 2214731789) (lf 2214731789)) (node (lf 10994736874783114616842) (lf 15435907174) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6107619411) (lf 765696604954247194) (lf 6107619411) (lf 6107619411)) (lf 3293443)) (node (node (lf 118209782145171) (lf 10469720092) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879686289) (lf 126450951569498) (lf 11879686289) (lf 11879686289)) (lf 6510338129) (lf 3375413)) (node (node (lf 846764701413179532) (lf 900814490588217388) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592303) (lf 1130534358420930582) (lf 4362592303) (lf 4362592303)) (lf 136904835899593) (lf 3416479))) (node (node (node (lf 900803498022609028) (lf 131948912394247) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12148056227) (lf 1116992771199811638) (lf 12148056227) (lf 12148056227)) (node (lf 12175328513094792527882) (lf 138004280361054) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447)) (node (node (lf 11879587985) (lf 963853889181499416) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059277) (lf 8855401031261475225664) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470487) (lf 8781505954281794551846) (lf 52232641470487) (lf 52232641470487)) (lf 3260685)) (node (node (lf 48929945329673) (lf 8265042150715703230492) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388627) (lf 1130491476527284232) (lf 12282388627) (lf 12282388627)) (lf 6913040483) (lf 3547567)) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (node (lf 12953575601) (lf 1130500274231050272) (lf 12953575601) (lf 12953575601)) (lf 1974509) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 12214255623) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 8265105214304626065460) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 1130507971215212582) (lf 1613893) (lf 1613893)) (lf 110620845065368920025317422)) (node (node (lf 11610988677) (lf 8486276976612030644248) (lf 11610988677) (lf 11610988677)) (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 7453178237092054122508) (lf 7449862223) (lf 7449862223)) (lf 140754200477928)) (node (node (lf 7748434236364146507923) (lf 1116976278525526040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 8265105225299742343240) (lf 11879702699) (lf 11879702699)) (lf 6376087579) (lf 3293467)) (node (node (lf 10404368998033136959498) (lf 9150666010240467468316) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512780695877238806) (lf 1130514566540247052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1062977070777794724) (lf 3408231))) (node (node (node (lf 872488965) (lf 15033171979) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624773784) (lf 12214681654) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15369543813) (lf 1130511270421233712) (lf 15369543813) (lf 15369543813)) (lf 132507057660081)) (node (node (lf 1302673) (lf 819738701105381400) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 868442) (lf 11879620745) (lf 11879620745)) (node (lf 12396716473473078771728) (lf 1044939577087213588) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17248952545)) (node (node (lf 12147925125) (lf 7084369465202851627036) (lf 12147925125) (lf 12147925125)) (node (lf 62125695672337) (lf 1117010363385856086) (lf 62125695672337) (lf 62125695672337)) (lf 6376087583) (lf 3244331)) (node (node (lf 88521223397517) (lf 125355869110316) (lf 88521223397517) (lf 88521223397517)) (node (lf 2039961) (lf 1130488178931875862) (lf 2039961) (lf 2039961)) (lf 9076870068535266394278) (lf 3391859))) (node (node (node (lf 13221666949) (lf 1008916277022687304) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 9150485880549023481910) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 1130517869235929162) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2023635)) (node (node (lf 3288473609) (lf 864774697379168280) (lf 3288473609) (lf 3288473609)) (node (lf 95668988559498) (lf 16643981418) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 738678305724858400) (lf 1728707) (lf 1728707)) (lf 3449251)) (node (node (lf 963870386017198226) (lf 10469851164) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030833297) (lf 1117024657037197402) (lf 132503030833297) (lf 132503030833297)) (lf 53332689952801) (lf 3522869)) (node (node (lf 4228128799) (lf 1008900880974168108) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 1130496975293464602) (lf 105565935550638) (lf 105565935550638)) (lf 16712081641) (lf 3441023))) (node (node (node (lf 352267) (lf 7084252369413516525592) (lf 352267) (lf 352267)) (node (lf 12148121765) (lf 8855446061760190873654) (lf 12148121765) (lf 12148121765)) (node (lf 14027415749) (lf 5903624711100845686792) (lf 14027415749) (lf 14027415749)) (lf 7986798679)) (node (node (lf 1204243) (lf 963853890255241240) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 105560230543424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856315822102) (lf 1044939578563608618) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3244303)) (node (node (lf 10330573015638421454856) (lf 8265105201110486532124) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 169328347856916) (lf 1130500272620437512) (lf 169328347856916) (lf 169328347856916)) (lf 15504023779) (lf 3162443)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (node (lf 12953460897) (lf 1130517866417356832) (lf 12953460897) (lf 12953460897)) (lf 1941677) (lf 1008892087766876188)))) (node (node (node (node (lf 1138821) (lf 900819985864507399) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 1026919677798596660) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 1130525563401519142) (lf 125907571876035) (lf 125907571876035)) (lf 131957436039342)) (node (node (lf 139271) (lf 6715425574329711493144) (lf 139271) (lf 139271)) (node (lf 15503646887) (lf 125357748158536) (lf 15503646887) (lf 15503646887)) (node (lf 16040730831) (lf 8191120057635816423436) (lf 16040730831) (lf 16040730831)) (lf 2105581)) (node (node (lf 83417800140907063963435012) (lf 7895981168451274506268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 109958277054536) (lf 11745452199) (lf 11745452199)) (lf 794715) (lf 3244321)) (node (node (lf 85772310036618) (lf 100067101294636) (lf 85772310036618) (lf 85772310036618)) (node (lf 9076653868811560468630) (lf 1130534357749841932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1612353545167495266) (lf 3391851))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 7896071254737473241142) (lf 1335331) (lf 1335331)) (node (lf 15503909059) (lf 1130525564072607792) (lf 15503909059) (lf 15503909059)) (lf 9445818464107210014896)) (node (node (lf 1433739) (lf 819738702179123224) (lf 1433739) (lf 1433739)) (node (lf 1908913) (lf 126458870415456) (lf 1908913) (lf 1908913)) (node (lf 15101206729) (lf 738672808166719510) (lf 15101206729) (lf 15101206729)) (lf 3162371)) (node (node (lf 84022336846697872777953286) (lf 8412535038512355262492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 8855464093750886432854) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123710025162959) (lf 3440941)) (node (node (lf 88521223348365) (lf 136350985551916) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 1130496975025029142) (lf 12685058221) (lf 12685058221)) (lf 15638257893) (lf 3408249))) (node (node (node (lf 319495) (lf 125351037190151) (lf 319495) (lf 319495)) (node (lf 55528357404707) (lf 8486466144289054965814) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638077641) (lf 1130534361910591562) (lf 15638077641) (lf 15638077641)) (lf 2056371)) (node (node (lf 5436219409) (lf 8855301930079440338968) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 900825485704495168) (lf 24741897609229) (lf 24741897609229)) (node (lf 14161584277) (lf 7674701306558673305632) (lf 14161584277) (lf 14161584277)) (lf 3383707)) (node (node (lf 18143619768341) (lf 864776896402423836) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 1080990361923174502) (lf 1466419) (lf 1466419)) (lf 141302345490593) (lf 3522871)) (node (node (lf 6375596059) (lf 1080958476085837868) (lf 6375596059) (lf 6375596059)) (node (lf 105015575691422) (lf 1130517866014703642) (lf 105015575691422) (lf 105015575691422)) (lf 61030076604459) (lf 10201686040))) (node (node (node (lf 1400971) (lf 8264843990133075312664) (lf 1400971) (lf 1400971)) (node (lf 15369412773) (lf 8855464076158700388406) (lf 15369412773) (lf 15369412773)) (node (lf 14027366541) (lf 1044917586049024008) (lf 14027366541) (lf 14027366541)) (lf 16712130775)) (node (node (lf 1812127763) (lf 1026904284635807768) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 1008911876761583680) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348809) (lf 127555160703024) (lf 53332287348809) (lf 53332287348809)) (lf 3178773)) (node (node (lf 10268893333) (lf 1026906483659063324) (lf 10268893333) (lf 10268893333)) (node (lf 12148170901) (lf 137997836812296) (lf 12148170901) (lf 12148170901)) (lf 15504007331) (lf 3342673)) (node (node (lf 18144022470681) (lf 7379562419573154644020) (lf 18144022470681) (lf 18144022470681)) (node (lf 1597507) (lf 1130534359092019232) (lf 1597507) (lf 1597507)) (lf 62129856929871) (lf 11543085063)))) (node (node (node (node (lf 1204363) (lf 12885426183) (lf 1204363) (lf 1204363)) (node (lf 106113677893785) (lf 8486529193584326639668) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646789) (lf 1130507971483648042) (lf 1646789) (lf 1646789)) (lf 202317723713616)) (node (node (lf 385035) (lf 7896017195049270280216) (lf 385035) (lf 385035)) (node (lf 11879637157) (lf 136352864600136) (lf 11879637157) (lf 11879637157)) (node (lf 1827023) (lf 1044939576550342668) (lf 1827023) (lf 1827023)) (lf 7986864191)) (node (node (lf 10537312403) (lf 7084360458003596869660) (lf 10537312403) (lf 10537312403)) (node (lf 16040452263) (lf 9150593976835685220424) (lf 16040452263) (lf 16040452263)) (lf 1826911) (lf 3309861)) (node (node (lf 18143888236557) (lf 8264961094718503436332) (lf 18143888236557) (lf 18143888236557)) (node (lf 1499289) (lf 1130494775867523092) (lf 1499289) (lf 1499289)) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 4630814725) (lf 16107044871) (lf 4630814725) (lf 4630814725)) (node (lf 6644129827) (lf 864791191127326774) (lf 6644129827) (lf 6644129827)) (node (lf 126458200129730) (lf 1130514569895690302) (lf 126458200129730) (lf 126458200129730)) (lf 9445818463007429755056)) (node (node (lf 1695919) (lf 117657945423896) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 882787996242837526) (lf 16174948497) (lf 16174948497)) (lf 3227907)) (node (node (lf 84023517546408279848181766) (lf 9150404801462079504412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 123152416637018) (lf 132503030849709) (lf 132503030849709)) (lf 123160269275294) (lf 3211569)) (node (node (lf 720662262378037388) (lf 7896107278036934131756) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 1130517865746268182) (lf 1564735) (lf 1564735)) (lf 16712016103) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 1117015862219309152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 1026920777310224438) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 1130534362313244752) (lf 1663051) (lf 1663051)) (lf 1126035161941164210)) (node (node (lf 14026940557) (lf 8265042148516679974936) (lf 14026940557) (lf 14026940557)) (node (lf 1351106279510409228) (lf 8265105220901695832128) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14094467220) (lf 1044949473497317408) (lf 14094467220) (lf 14094467220)) (lf 3293449)) (node (node (lf 48930482233367) (lf 864776897476165660) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282405043) (lf 1130480481410842632) (lf 12282405043) (lf 12282405043)) (lf 140752589668512) (lf 3408193)) (node (node (lf 10805829787) (lf 1080958476085968940) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 1130534358689366042) (lf 175926223028272) (lf 175926223028272)) (lf 1630363545428901930) (lf 83569997447175))) (node (node (node (lf 80999653353768227677749252) (lf 8855139800492854706200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436549) (lf 109964048269376) (lf 125906229436549) (lf 125906229436549)) (node (lf 129755929673868) (lf 8781505937789120135176) (lf 129755929673868) (lf 129755929673868)) (lf 16577650871)) (node (node (lf 10403094675) (lf 1116976278525394968) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 8855464081656258527296) (lf 4228259887) (lf 4228259887)) (node (lf 48934106505241) (lf 999903577189843006) (lf 48934106505241) (lf 48934106505241)) (lf 3227927)) (node (node (lf 10805780629) (lf 1008892085552283676) (lf 10805780629) (lf 10805780629)) (node (lf 1499191) (lf 1130485979237498892) (lf 1499191) (lf 1499191)) (lf 195719848542244) (lf 3277151)) (node (node (lf 35736342732825) (lf 8412580087702768582708) (lf 35736342732825) (lf 35736342732825)) (node (lf 6644392003) (lf 1130507971080994852) (lf 6644392003) (lf 6644392003)) (lf 62129856897071) (lf 94567328989228))))) (node (node (node (node (node (lf 548869) (lf 98965375369268) (lf 548869) (lf 548869)) (node (lf 53330676293657) (lf 8486403092794760036404) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663171) (lf 1130534359360454692) (lf 1663171) (lf 1663171)) (lf 7449960527)) (node (node (lf 10537279629) (lf 7379472332187444281368) (lf 10537279629) (lf 10537279629)) (node (lf 10847144907794593103878) (lf 126456722931776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 675616915825278988) (lf 7449747535) (lf 7449747535)) (lf 206716307161176)) (node (node (lf 14161207443) (lf 9150593950447406153752) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 1080969471202246720) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 127556502880324) (lf 66526426767385) (lf 66526426767385)) (lf 3195163)) (node (node (lf 10404098780955983101962) (lf 1035913683316555804) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 65424633159703) (lf 1130496974353940492) (lf 65424633159703) (lf 65424633159703)) (lf 1062977070778040516) (lf 3457381))) (node (node (node (lf 1597603) (lf 737291) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 138004279935018) (lf 125907571875973) (lf 125907571875973)) (lf 132507192074417)) (node (node (lf 647215) (lf 100065759117336) (lf 647215) (lf 647215)) (node (lf 1368201) (lf 15033172058) (lf 1368201) (lf 1368201)) (node (lf 62127843434569) (lf 6051225691885624573972) (lf 62127843434569) (lf 62127843434569)) (lf 210014103650366)) (node (node (lf 12147957909) (lf 8412526031313100505116) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446959) (lf 1026938369496268886) (lf 62126769446959) (lf 62126769446959)) (lf 6510338079) (lf 3309863)) (node (node (lf 1946329101) (lf 109962706092076) (lf 1946329101) (lf 1946329101)) (node (lf 2039989) (lf 1130517865612050452) (lf 2039989) (lf 2039989)) (lf 16577847527) (lf 3482023))) (node (node (node (lf 11074117765) (lf 1008911876090232843) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 8412616117599299239990) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1130534361105285182) (lf 44535120437257) (lf 44535120437257)) (lf 1666396739890462770)) (node (node (lf 3288473613) (lf 10201415704) (lf 3288473613) (lf 3288473613)) (node (lf 10994736874783047434250) (lf 131956831289446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839151123) (lf 8191120065332397817882) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 118209782210711) (lf 123155772080156) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686381) (lf 1080990361923141722) (lf 16174686381) (lf 16174686381)) (lf 6510338081) (lf 3391797)) (node (node (lf 1302559) (lf 963864884297777196) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1130491477735243802) (lf 4362592287) (lf 4362592287)) (lf 16712016101) (lf 3359103))) (node (node (node (lf 1138699) (lf 6641530511643681980440) (lf 1138699) (lf 1138699)) (node (lf 15369281699) (lf 8412724203990356328502) (lf 15369281699) (lf 15369281699)) (node (lf 12175328519692063694858) (lf 1130534363252768862) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 974951)) (node (node (lf 14027071633) (lf 8265105198911463276568) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 1008911876090445888) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856315822162) (lf 127554489614374) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3293453)) (node (node (lf 48930482233353) (lf 900805694495195164) (lf 48930482233353) (lf 48930482233353)) (node (lf 819754100241744018) (lf 1130493675550572552) (lf 819754100241744018) (lf 819754100241744018)) (lf 7181475939) (lf 3227973)) (node (node (lf 12819095707) (lf 12080332852) (lf 12819095707) (lf 12819095707)) (node (lf 12953575585) (lf 1130507970812559392) (lf 12953575585) (lf 12953575585)) (lf 16175177901) (lf 864776894657298439)))) (node (node (node (node (lf 548883) (lf 12214255627) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 8412679166894570913844) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530236715075) (lf 1130514568285077542) (lf 55530236715075) (lf 55530236715075)) (lf 132507192058031)) (node (node (lf 11611119757) (lf 774702705905336344) (lf 11611119757) (lf 11611119757)) (node (lf 12282290339) (lf 117661166649416) (lf 12282290339) (lf 12282290339)) (node (lf 14027448523) (lf 8191048000041778364428) (lf 14027448523) (lf 14027448523)) (lf 2105595)) (node (node (lf 1220629) (lf 9150666008041444212760) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 8412679177889687191624) (lf 11879702695) (lf 11879702695)) (lf 6107521051) (lf 3391773)) (node (node (lf 87421711769747) (lf 98967589650476) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292327) (lf 1130517865075179532) (lf 12819292327) (lf 12819292327)) (lf 1892455) (lf 3424615))) (node (node (node (lf 1409359877) (lf 15033524320) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 131953610063926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543813) (lf 1130514568956166192) (lf 15369543813) (lf 15369543813)) (lf 141303419314385)) (node (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 1351817) (lf 16107044954) (lf 1351817) (lf 1351817)) (node (lf 101553901350691461298454544) (lf 693636811892932630) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952513)) (node (node (lf 6641530511650192507012) (lf 7379517370382741323804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446929) (lf 8412724221582542372950) (lf 62126769446929) (lf 62126769446929)) (lf 6376054863) (lf 3260715)) (node (node (lf 86322065875085) (lf 126455380754476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998272919437464) (lf 1130491477466808342) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 132506789404901) (lf 3539315))) (node (node (node (lf 13221798021) (lf 1117002668079775816) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 963870381855916086) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 138002265997386) (lf 14027399365) (lf 14027399365)) (lf 2023603)) (node (node (lf 5435957257) (lf 8265006119719660945432) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 747685504979615776) (lf 1728659) (lf 1728659)) (lf 3482023)) (node (node (lf 963870386419859607) (lf 131951865233436) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12953460881) (lf 9150612004428334268512) (lf 12953460881) (lf 12953460881)) (lf 53332287299617) (lf 3359031)) (node (node (lf 6375612447) (lf 1026915279752085548) (lf 6375612447) (lf 6375612447)) (node (lf 105565935550622) (lf 1130500273828397082) (lf 105565935550622) (lf 105565935550622)) (lf 16175145161) (lf 3473791))) (node (node (node (lf 614411) (lf 7379400274593406222360) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 9150593966940080570422) (lf 11611185285) (lf 11611185285)) (node (lf 14027415693) (lf 666607517547266056) (lf 14027415693) (lf 14027415693)) (lf 7986798647)) (node (node (lf 1543675923) (lf 8855401009271242670104) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 1080969471202115648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038163) (lf 7453340386469849055280) (lf 14967038163) (lf 14967038163)) (lf 3260687)) (node (node (lf 10330573015638421438472) (lf 8412679153700431380508) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1387137825643986964) (lf 1130507969201946632) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15369789635) (lf 3195211)) (node (node (lf 14966841503) (lf 12080463924) (lf 14966841503) (lf 14966841503)) (node (lf 17248559265) (lf 137999447425056) (lf 17248559265) (lf 17248559265)) (lf 1957999) (lf 1026906483658555403)))) (node (node (node (node (lf 1204357) (lf 900819985864507403) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 1080962874132348980) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 138004279902246) (lf 1614019) (lf 1614019)) (lf 131407076245678)) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 126457259802696) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 8781415867995595816972) (lf 1695947) (lf 1695947)) (lf 2105533)) (node (node (lf 10182728842672787832836) (lf 8412490002516081475612) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226795) (lf 1117002666804461640) (lf 12819226795) (lf 12819226795)) (lf 745501) (lf 3277089)) (node (node (lf 86871821664394) (lf 7379517379178834346028) (lf 86871821664394) (lf 86871821664394)) (node (lf 1499317) (lf 1130485979774369812) (lf 1499317) (lf 1499317)) (lf 13208400242012121219110) (lf 3441003))) (node (node (node (lf 2483134469) (lf 868359) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 864791190053584950) (lf 2617548835) (lf 2617548835)) (node (lf 15503909071) (lf 138004279984176) (lf 15503909071) (lf 15503909071)) (lf 8892402629997261095088)) (node (node (lf 1695883) (lf 8855256894083166552088) (lf 1695883) (lf 1695883)) (node (lf 15637815433) (lf 15033253984) (lf 15637815433) (lf 15637815433)) (node (lf 16174948553) (lf 855766398478565398) (lf 16174948553) (lf 16174948553)) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 8486322014807327686684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 1035945569153761366) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 123710025162911) (lf 3457325)) (node (node (lf 103914654638229) (lf 7896071249239915102252) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 1130500273559961622) (lf 12685058205) (lf 12685058205)) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 1122313) (lf 125351037190155) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 963870382929657910) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399305) (lf 138002668650576) (lf 14027399305) (lf 14027399305)) (lf 1859795)) (node (node (lf 9731940489) (lf 9150449835259330035736) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8855337980866691924032) (lf 26941055082509) (lf 26941055082509)) (node (lf 1720516) (lf 855771896036704288) (lf 1720516) (lf 1720516)) (lf 3178761)) (node (node (lf 13745439023113) (lf 8265006121918684200988) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 1117019159479009382) (lf 3691421747) (lf 3691421747)) (lf 141302345375905) (lf 3211583)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 137999044771866) (lf 1581121) (lf 1581121)) (lf 58830516477995) (lf 900803497686532120))) (node (node (node (lf 1663115) (lf 8412417942723020161048) (lf 1663115) (lf 1663115)) (node (lf 15369281669) (lf 1035927976967716918) (lf 15369281669) (lf 15369281669)) (node (lf 129756332376260) (lf 720650713075810312) (lf 129756332376260) (lf 129756332376260)) (lf 16712130743)) (node (node (lf 3422773267) (lf 1035911484024766488) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 8855446067257749012544) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 909831584239665214) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 88520954929289) (lf 85769021243420) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058197) (lf 1130525561388253192) (lf 12685058197) (lf 12685058197)) (lf 1035953273856082082) (lf 3277139)) (node (node (lf 35736342749213) (lf 7896071253637961613364) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 1130494776941264932) (lf 5033730115) (lf 5033730115)) (lf 62129856929839) (lf 11543085067)))) (node (node (node (node (lf 1335435) (lf 12885426187) (lf 1335435) (lf 1335435)) (node (lf 123705863938201) (lf 105565330604086) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369576645) (lf 1130514568553513002) (lf 15369576645) (lf 15369576645)) (lf 202317723713584)) (node (node (lf 253959) (lf 810731501850624024) (lf 253959) (lf 253959)) (node (lf 1368229) (lf 14362034262) (lf 1368229) (lf 1368229)) (node (lf 1958095) (lf 5903633724897170210836) (lf 1958095) (lf 1958095)) (lf 7449862207)) (node (node (lf 12147925139) (lf 7379508363183486566428) (lf 12147925139) (lf 12147925139)) (node (lf 16040583343) (lf 9150611991234194735176) (lf 16040583343) (lf 16040583343)) (lf 53332690034775) (lf 3162407)) (node (node (lf 2214830107) (lf 8412535047308448284716) (lf 2214830107) (lf 2214830107)) (node (lf 2039991) (lf 1130496974890811412) (lf 2039991) (lf 2039991)) (lf 16577798375) (lf 3375473))) (node (node (node (lf 9463472261) (lf 16107044875) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 8855301946572114755638) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178888) (lf 1130517868430622782) (lf 126458200178888) (lf 126458200178888)) (lf 974947)) (node (node (lf 927837191354318986) (lf 10201284632) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 58827026571307) (lf 15301689444) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353737) (lf 936831191771381782) (lf 132506252353737) (lf 132506252353737)) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 1117015860944044122) (lf 12953460911) (lf 12953460911)) (lf 122609909481630) (lf 3244337)) (node (node (lf 846764701413228692) (lf 900814489514475564) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211759) (lf 137998776336406) (lf 35738356211759) (lf 35738356211759)) (lf 15638257865) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 1080989262411497479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 1035927976699183158) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 138003608223832) (lf 58829979639883) (lf 58829979639883)) (lf 991351)) (node (node (lf 10805715081) (lf 8412616101106624823320) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 8412679173491640680512) (lf 97318390292645) (lf 97318390292645)) (node (lf 1605780) (lf 127554086961184) (lf 1605780) (lf 1605780)) (lf 3178765)) (node (node (lf 48929945346057) (lf 8855301932278463594524) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170915) (lf 1130484879457419272) (lf 12148170915) (lf 12148170915)) (lf 1153045214564843680) (lf 3440961)) (node (node (lf 10805829783) (lf 7896026217641687826484) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 1130493677161185312) (lf 175926223028256) (lf 175926223028256)) (lf 1630361895557480490) (lf 83569997447179))) (node (node (node (lf 9887580933094851559428) (lf 9150287705672744402968) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8412526040113556504708) (lf 117660629778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129756332327052) (lf 1044942874816839688) (lf 129756332327052) (lf 129756332327052)) (lf 1117028512710705334)) (node (node (lf 12013707411) (lf 8412724187497681911832) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 9150611986836148224064) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 127556100227134) (lf 66526426882073) (lf 66526426882073)) (lf 3277079)) (node (node (lf 10268876937) (lf 8855446047466539712540) (lf 10268876937) (lf 10268876937)) (node (lf 34638307680279) (lf 1130488178260787212) (lf 34638307680279) (lf 34638307680279)) (lf 1603336999258325028) (lf 3318163)) (node (node (lf 53328528777241) (lf 7896107282434980642868) (lf 53328528777241) (lf 53328528777241)) (node (lf 1614019) (lf 1130514568150859812) (lf 1614019) (lf 1614019)) (lf 7584211023) (lf 1116987274916986924))))))
set_option maxRecDepth 524288 in
private def p29612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4417882f500ea0c5c6fb4349813e1a4c34880ab015a02bc1e883491bea0bc46fcc2f51bef09041664df58112027a6f9c1e10a7e14e405e822307a137c63e186ea87d3078418883e907a137be388820a9bd303d40298de89bdb02a46d487109b9701cc0c94da39b4606740388b94813f36946148dcb1bb22fd404f8c3907ca0f341be8391071e2f1460c805304760c0415582b3050a301c5bd871f0062032c0ad8de78d6e1b5c02d4dd983c20f9c1e8409f9b4a30a404f82d1180e0b4c5ca804700e20be46e58bf51b760abc5bd8de70332024405687a503260df41c8838f17ba2f1460c80f5047637626f3c05101a236ec17c806d1bce07bc0f581e718ce2f145ee8d9f02b637ae07a80a91bd31ba437586ed0d6e1aec35f87110e0e1bf410581890a3e04da6f3c2f900da0f541e88391071e0f5c5e28c1902b608ec6ee4de583ce364a6e5c09f1b4a30a403680af016a02e417b831b0622306461c823b05a20b4c6038b95008e02440cc8dcb079a0f5c1f38bf51bc2378e1578b7a9bc337740a9816102b62eac5e28ddf81f605226eec0d11b76015410487110e2a1c5c35b86bf0d861ba438f86db0e8202a4143806100b60ce42c784a70066317469c8c4a9b9702bc05a8da51852027c1888c3905a2301c1698b95008e024418d8c1904760bdc1be8391178a0abc5bd8ddb17ea06b40da8dca9bb70154142871f0d6e1b5c0668dbb1bb2056c001805a9bb301540ad81351bab0a146e9c6ff0f3a1c926e5cbdd01ea074402a8bab055e2dec0ab802f019a370e09a805b0df61f0436b409f9352369404f8c289b830f9c5fa4da580ea370204fcdc307ae374c6e5809f00da37546338dd7015e02d405e82f706360c4460c8c3900aa36926eac06d1b860f5c6e98dcb013e37546ebc39107a937566cf80b505ee0c6c1888db1183230e45ee80551b5e144c6d380c71baa31526e1cdc31ba5375662e846f1729374e6e5809f178a374c6338dd507a202f418b853f185213846e8cdd11b3303b407a8d989bab374c6338bc500a6372c04f83d71baa02bc05a80bd05ee0c4418b8c39185201b46d2cda51b4e2fd469b8c5c9bab372c6ea4d4580ee35126e9cbc500a6372c04f8d9f0a523674037851317ba01cc0cb8dc101da30a46e883d71ba637561cd83d49ba701cc0c9809f015e02f417b8311187236946d78bf5018e06b45ca4dd180a60f341e8837d05ee0c6c09f8c191b9f1c0411d82850d8e1c9a6e6c2230abd372e0f781e718ce2f746e4c5131b391e563e287949b8f1c9c6e2c0a90d8e1bc26e1c3910799370618b82c8813f36ec5fa809f17ba07445e28dbf872236f61f383cc813f36ec5fa81c70136025c0398193035606640d68bab172a00d403e86e10d761cf46dd8bf5038e028c04b809f07a20f5c1f48331187136ee0e381c903962f745e28db780e636c26d9c23b0509027e0e380a3013e02d405e831b06220c5c6d98c19187230a4633823b0a7e13846db83cd06fa0a1439286c30dfe36ec5ee819701da040c07e8bc5175604ec0ac8c629b7707446dcc391178936de051809b012e36d61eb83310e761adc39482c09b6707640ea8bc517ba36c608181969b5f0cc46d6c0a91b571cec6d4c7c10dd1369e06a83310e761adc37480a9090636726d2c0d106621cec3a086b70d861ba438b80a91b3e319c29e8541041a06646d1819317b9368e0cc819b033a2eac5ca8da1808a02426cfc4891b3b355462a47a5815a02bc1ea46cf8d9e1e926c2c65f1b0a1a8a6cdc4290b0d36666c98bdc9b2f108c26b4d95894611da6c9c073032d364624e853e9a37197c68d4d8f893a15621e7c65f0d090f361e780b907991d5618f861701760f42369c6350c7a125430b424b8da61d52124c249049619722ddc5bb0d1936166c287c6810f021c23f4d8d8cbe1a926c5c6871b130db46c3c7b50e8f1f143a346cd8f6e1b343af83dc9b0b1b543d986869b07107426b4d81821e0db26bfc10f09b116de35485b69afb197c3434d7b848600a26bac4cb1ae935e633586a49aef081c1ef4d75825613623a7c7c90e9d35ce2658d71824613623a4c74907be1b343af4d6f8f8e1f243a24d6d86ae0db2381c13307151b4636887028b6f16dc34645cb8b961a326b5c2230ac135a6366875307151de63e487789acf1ee43a44d658ce213e46b1c13309d13586197820507c5357e2f4842908ed3576355868c9ab71a8430e8d598f8e1f243cf4d578cd60f0c1c44d5580ee125c203846a9aa70cd46a8c71f1a9f1f0439d417b81be05ec0324d4d8876167e2cc82458b3e1972121c243048a19726a5c679092e10ea6a4c4970871351e03b8b771a8b12642354d43894202fa256c483095908ce69b8d3c845b08cc056822c9a83124c2604d3f8c9213cc5524d3d96e2144c5bb4d3b89e619e469cc491089e14ee1ff843a8a7314ec05d85389a6f078c2a984930a7934d6248845708751166071845900c934ce2488457087134c613e826b005134be33285050d0d34b61dc869a9a57194c694c3b30d35349e18c82c89a4b1a142be8d238f6a34863e287829a3f194c68ec5ed0d35346e34286a31a331ecc68bc7c90f8d345633286869a27133426780289a2317d42fb80a89a1f0cac3114d0d848e0c5414d4ad39a1a13dc27d8ad29a1b2b442808adc9a17342c520850114a1342e27b84fb1489) (q (ReplayFast.packedGroup 6 0x17e41fa8b490b9e10ea714cdb7179e387c18480550e461afc3768e29015138be18b8de89c5b01ac0368bcf1836389e6c983171c4b008c1664e019c3e0c2402a80a90dda1afc3918e011b7a028e61b82b10572028a700c055050a36cc11a8c1b062e0b326dec37d1b7936c60388db11c02386e0d68be48637027c70f809518160c2402a8df5171236940348c1b06360f347128e271c3602a41ea80b5017a36c45f28e2b176e38040ec8dcb186a088c29e4db18392072c5e78db1176d38ae6db8bcf1c5307544ee8c349c4f08ec03483090dd61aec3958c371aaa30bc2ea82c305aa0ac45fd4e2586360f345c480c507ce2f9218dc095181637d46d28c1b04762e2404f8e1f061201541be82850e461afc376831b1c3701a40e381e1015203145f2431b9c3630c46058df51b4a306c11d830900aa0df414287250d861bfc39186bf0dda2e240348e1f063602a40618e2396da388615c8c369c3f122c70ecd55185d0c6e18d8db7179e07540e48c351a6e2f9270dcc0b1bea369460d823b061201541be82850e4a1b0c37f87230d7e1bb45c480690192121c05481c7063636dc5e781d5186a0154034848706121c8c35f86ed019202a40e38df3893a2776278853e8637071c1be8c0b00aa2edc70081cb03b2364c6e58be5186a03b407e8df31742138409d81591865025618d8095071f071c6f440a193b618044ee4095813e386c04a831b1bb20c140368df51b4a0c6c14f838f054e0f341ea83d703de07ac05080a300122e045be8b831bc62d72051cbe517f62db46f18bb6801301b416980c700110286050848b1aaa028a70dc0951bea36946dd4e198dfa04d270bc0ed01ea37945e64e159aaa2f4a709c05b000604d219bc33701511b1e363848716e538463e1873c812b0a7c04a4e0f9c1602a2706c7b10df92c0e58386011605382e37e8e098f621bb2363c2ff1b322dcc054861b066f1bc419b86c70e85381e1508bda9c0b0a845bc400985fe0cc46d7873b0012014c35b8bb50e52355416185d51775380e035806d1799366606a80cd16e5106620c8586812b0c6c04a8d989c032f3c0e88bb69bfb2f340e88bb49bd701c40da8da088cb1dbc23240958d261a4418d80711bc20bb404f80ad038e07bc0f581e703c236ec0368305012a2fec5d88bc917be300c068848d1bf637ac0ad82a716cd37ee0388199033602440228b9a812b027c18d80711bc236ec182806d03c207ac0f781c7012a2f945db8c35091a378c1538b6c9bd7014c6f54de380a600c4065815b1b53016c1c9c0a91b521b5a04ac09f063601c46f08dbb04720c1403681e103ce07ac0f781c70d261a4417682d1012a0e3c1e683d706621cec6aa86b70e520b0c2ea8bbb00a6028a04ac09501a203541c98bed08de2faa6ddc2a9184d1c163ce870a87270c14036848b0baa274c161872b0d761bac05480d1178e144c5f840a3860a01b46178bff17d6314416880d1091a36ba04fc6930d22027c38280710726028c18d8dbb05da378612382cc9b77028c1a4c3e51b71028e1c98c07183208dc02a809f059e1a4c3488349012e028c0e38dbb17ea0fa461c82ed062e0f541e8837d07ae37f21a4cc19069230e41888de11bf6027c38282e118520c04036805503de319c6cf80a90dda1afc3918db31bb70df46ed4de1869230e41f48bf501960acc5bd4ddb87ca0f321a4c393180e306411b870500e2027c16786930d220c8c1768317059a008c6f28bdd00d60d246e080d11bb22fd21a4c3170e0a01c41a484811b3e02fc0f78c669b830bec02a80a91b5e1bb41eb86bf079a1c8c1be828487271c1404f82cf05c60b9c6148c3900da0be41c981c703de07ac0f08c67178a2fd46cf805301a202a437686bf0e46370460c8daf1ba336cc1eb837d079937061c981c70e0a027c1718c2900da0b9c61c82f903de319c6cf81eb178a014c0f08bf501a202a437486b70e760b3c19883d71b730e3c1e64393872636d618d8d99871e0f521c9c3930332372c5ee8705013e0b8c6148d9917ea37641f38dbf017a2f140e88dd118c613842718e009b331c1404f82e718720abc5bd80cd05c630a460c823b05f201b41678ddb1b6a0f321c9cdb902a61c146f08bf5035a2f746f1837d055e2dec028809f05ce30e41718c2905f2370435b86fb0e3e36cc60c8393178a36640e881349b8336e40a98705013e0b9c61c82af16f603340288de117ea1b5c02d802f02fa2eaa6dccde306fa1c1404f82e718720abc5bd80cd00a237845fa82e318520be41a48dc107a208a418d81b518322eac6d9802f0e3e1adc36b805b02ae36e26e0cde11b8106b60d68dca9bc737846de8bf49bc337846f14e018a7e319a6f0c705013e0b8c6148de90636306411d82e718720be40368ddb079a0f5c6f04ddb8e0a027c1738c3905c630a411d82f906fa376c6dc4dfd866235441424de987aa0e6c1e847058e0a02cc7004705972a027c6fa83e917ea031403486930d221c1461482f31c0207bc0f581e718ce2f145ee819d1bd2056c6fe4de980a6367c6dd8de901520c0414e8c189c03027c6fa8dff862237ea6fec2ad16f537ee1f283d08e0b2e5404f8df507d22fd40628dbb062201a416782df059a301c0118027006e37945ee819d00fa1b7c35b87051bf60f4405d81ef03d611ac6338bc518aa03d428981889bf7027c1f28df58d26) (ReplayFast.packedGroup 6 0x17e45814e4b97e60ac45ef4dd18476015416187290e561adc35d873b0e4237441984e4587520e741e64e3b80aa0bfc05486e90dda1adc35f873b0e460c6c71d8db29c2f361c3424dfd9c86027c245806f01260bfc7228da51bfa2f8c70b8b6b0572309a70bc1cb1bc6392a6fec09f012605dc037848b1b7a390c7228e511c9e369470b805505fe07846ec83e7015e02f41e6837d073a08a40cc8dfd035a2e1c16b8e4a9bfb01bc6fe8bcd01521bac37686bb0d7e1c1c37e8189027e144c270853f184939466d280c101a2035406680c717c630845b58b8703c20f9c0c0803f00ca12d41184e4f9b4a39440e58dfd1c9e2f8a728cdc1046e392e7258bf89c9f36940f38d9301fa2e7c6e5819900aa0bfc1f381ad079a2e1c1be803500fa1b7c37086b70d761c7c39e828b1c9b17e419a4e458d261a4472282ed1c970ac46134e459bea01c41678e431b7a027c245806f01260c5c1668dd9004608d46f28e451b8203440668e4996ca391e15c8bf29c8b072c0e88bc69c8736f404f848b00de05dc0498e43176a01d418b82c9059a37641678023046a2ebc6f280d1175a07246e04e4380de0bfc2ea823b17860ae41588b61176203341688e09058617e43958e419c220cd271fc2d1170505ee020817a9c7300bc02d4dbd813e025404981771b7a30242ea86930d22305c15882ed17ee0b444d84d899b121a126decbb3091601bc17f8075062e0b24166802304c637945fb8bcb03a237645f08de316d20ae460b417783d636f40bb4dad9aaa303a431cdad06691136237863882ef027c04a844d02ee024c6aa88630f07314c16882b117fd11961be8db2889b05dc0f58db71c06024c04a809f0baa11345e58bdb08ca0b441588bc888cb07ac6db8bdb0476015417f82c30e521cac35b86bb0e761c846d9837d079a0f5c19880cd05722d8a226c09f02ee07ac2328095089a1e0a432c0d101aa2f8469b8c108f0717543c18df318291e0e2c786910d1e194c28985f9169218e42c9cd3909ad113604f81770baa07ac6db8e0308ca024c1de8591089a164c168850f0f051b5636a87c70d491e0e348868f0bf22d2431a85cd0b862d2c5a0857d1b1a345c3c0476b9be63162365cdf31721164e11d80550baa0bfc16187290e561adc35d873b0e4236cc1be83cd07ae17e4199444d88ca027c2c8859302ee175424581eb1b6e380c04986930d221a3c0ea85130bf22d2431a86390b9a170c2e784a316962d0458a8e39019a113443289d2889b194c168857d0f061b2c3b5844d1c7b103426b4e39847637041688d2482ef07ac6db8e0308ca027c04982ff012a30245e680551aaa37cc0bb8c1f184a122c0ea851301521ba437586ed0d6e1aec35f873b0ede1c8c71c82851c770df41e683d70bf20ce271ccd55183e122c5a24e3781ba36fe023809088cb07ac6db809f01260bfc04a8d551be611946df8c09184a2f3460f848d00de05dc02a81eb1be630940ea8e37015236bc37683d70d7e0f34391837d051505de06080d101aa03340638be318422dac0bb8b869c6f07ac6f98c250a26075403780551b6e0b3c71b80a90182035406680c718422dac5c38e2d08ae05ca71bc06f00aa1bac37686bb0d7e1dbc3918287168b0044231446583d637cc6db809f01260bfc04a846510c617547048bcb168a3052704c06d00aa08ec18d8e0185861c843e1872a968b027c04a809303d6119443185d5057a1a4c34886510c92144c5a289d30b5a219615882ec90c701b40f58df31aaa36dc5e98c0f18a2075411d848d1b82030406880d5019a031c5f58c4d16e22e340bbc17710b300fc296c45700c911960368df31aaa36dc17f82cf05a20b4c431861b06560cb42328bd3181e31440ea8055063612346e345279c121c8a232c48b0baa119429380551c722162293c48b0baa11940368e010a4e1afc391831b17ee0ac460b452780e21bb405481d50a4e073c2968bc917aa2cf45e38aed008e0374111809088cb01b45c88c1518b2015418d84750e42312435d83f708c9218e6f98db705fe38dc24585d50c1a1e6c35f872310c6305402a831a90c71a4434788650c6a16e44318e3b168921964328b491c770c6c71cc513179538de16982d1059e01b46f98d551b6e0bfc5c68bd3181e2ffc62880550636011c24681d50e421c8c35d86bf0e0e1bb405480d5189a01c46aa8db717a60bfc06e8491012227740cc8c51091a0754054818701a203c45f58deb174938d65e48e3385622f6a700c06d170a2dfc5c88e01063538c60e4819d015201fc717c6e90f821b7a716c071007e0242715c5f3158905ce3498e2900ca05dc0b981be9c531a4c01f80410385276e4ec85f313b5380639181d50d7e1bb40544dbf83d636f618b8dd69b63126429f46c3846a0b3218dc23b050d024e6d880931c422db40658dbf17c9028e2ea851308cd024e6d880c1012e0c6c04f809518160c2402a8bb7012638bc60d823b1c422db40658be5035a36f45e7828501ea1c9436186ff026a054c0ab8ba107ce06d411440939b62025c049809f1c3e0254605830903c2028a6d8c09f1c3e025460583091b62071c0f581e703c22f3c03580a29b630c6c03880951816027c7168e2f183637a405e8e291b623802714c23b1c3e0c2402a8db7179e38a4143858f186e35547158c2f0152175437586bb0ede277461a851308d2))) (q (q (ReplayFast.packedGroup 6 0x18545e3828b0c3203446a94e73864a04547358bcf1c8a0f5c5e582fb00aa37ac6f48dd9038e07bc5e38bd901a235545e9806f091236ba722c38f1bea01c46f586930d2238d66f0829f05d90c9608a83249baf0ad4622432593620d0c19d8a89064a375c6db86550c920a8c15a8395145a0f0c6224dd7856a2f6a192c3d103ce0c9208ace7302290c961f48bc71bd639141598dd71d0e231a08ac3250ca21a4408a8bd105560ad45e48589157e09644f783a3072e30165448837878628b237bc493093211ea08acdb70646195432886490d220a8c15582b5072a16245168abf022a2a241d18c0513dd04561678e791b6e0f0c1ee8bb9183a30343ae830107021d1c08a43258caa194432486911ce61bdc6db8325185620dc54483c3145a0e541cb829f055227bc5fd858904b22afa41bc2cf1cf2306c6db8bb718561a4c347839b07e628b40ee8e7707060a7c6054325859e39e441d86930d1e0c94544839b07560e8c1d483f3145a2b344f788c703ba0d5c0c981ad044638fc55b82531a5e1b4e6c3836a864b36dc32a86490d1e1a441958acb064a0f0c516839505520a5414986d2864b0ca419282cf1cf236dc41c88371772307473e82d105a630345fe8b8b04760abc73782c716de2e8c3968e7102ae1ec436d805a8def2f3c7398bd110760b3c349868f1c6a02bc05c80bd0dee2f2416882d7179a2dfc165831900322f74048869f17b214f47468acb06562a2411183f29d1b1a3c3488e8b897218e237bce73179e38d441d82cf053e0abc5b180cd0dee2f2c05e8bd1179e0bf441c8837179a0c8411d82c70e5a1cac3d887c30e461cf46d9831b0786163c744c3390c32184271ac83b059e0b245e682d11c6939ce1678da51bd639ac5e68e451bb2375c73988c7178e3a1e5d6815b16c53a0633485230d4939f614f82a317fa0b44615411586fa39f41678e79183a01b46db8bb9022a0b4416a8c2b17160acc5b78e81038e07a40ee8c4317ce378c742c4891d07355461e4e8181b636dc5dc8073032e06b40128be70396378c24080bf08d60c4c73fcc3d0916311a73cc0731cf1045603982cf17fa0dac15782ab16de30ac08a8b8b05a6307437bc241059504560668e711b6e2ee47378ba301de055c6e886f7022939f66f58e7b83ce0f5273cc2cb0592008c05c8d92980b09646024e77857a0fb40d68e3f17120b545fd4e7583ba06b2739c2b3055e2f3c1688bc89b6f07946db411580e639bc5d181150332064c0ca80ad002e0242737c0731cdd39c6039802d005e2e2c5d18e6f81fa06bc0ca4e6d89123852735cdeb03ce37a26f5c31f0622024a6c6c0d91bd51f1e3e487c71b191bde37b87c30db139a65e685d517a534f669e8b629ccf125405f4e6585f20bec604438f9b4a0c8c1c78093063e37646eb8de90176071c0f381ef0c2e185470186190b522ecc6048be1182a014c17c80d11aaa218c2448c0e9cc712246d64dd783d6375a730c0d71c59397e07e8de49b4302b40598da0871f39141c74dc181a22e021c7ce5f071e392c18f8dd91b4a37a46e080ad018e03540688b8110b22fb25cdcb9b02aa2ec272fc38f1c960c7c6ec8da50c1a370618f82fb00aa37a405d81ef0c2a18640f38e031b82218c72e848918490e460f583909b830c7c17d80550476370424086170c2a163c30c8d5306350e3e725831f071d392e191809287230e440a44e3f9c9638fc5c34e5d9aaa307a72dc3d706713966016807e9caf2ed45cf8b6b1cab055c09a4e53819a031c5ae4e4b85ae0b4c5fc4e398f621b6a713cd5516e1374602a8e3893b7019c035806d179630240f38e268f07175460746bf891636b235dc0530152382c09f459181da03d43c14093812a16440498dac8d6f035405440938b22024c1588dd082ef186c62d40938d7616440498095013e1a4434786510c9205dc31a85ad180a1a443498c530d6e0bb435f85f1184e0b444ed46bf81420b4461346b780ee0c5c166802708d602ec6f4417780aa1aec2c88177013e024c17f82b91aaa2eec5ff8b71046e03340188e4b0d7e0cd42f882870e3e1adc36b805b1ca3057c62746bf80aa1cec39f86b70d7e1c7c36d828500b60df40ad83cd07ce2faa725c2cf05a2369460f4e43880211fa6fec06905ae020235dc59102ee1aec6decd5517751aee04a80930b2236f46fe83cd06fa027c0298d550d751e0e6f28bca8d7701b417f8c0f047636cc39086bb0e561e0c1614dfd813e355460f8c0f00ea0c5c16482cd1bb20f44167823517d6071c0f781e701a231445e9848d00d637026dec59102ee36f46fe8bbb176a01dc7214dfd9b7a16440498095013e35546fe4e43862e0b34013846b073638ee05d83d49bfb307c6078075062e0b241668dd9059e008c11a8beb1bca0e6c06881cb17a60f5403581ef1b8212346284dbd8b220f9c6de8dd19aaa314a6dec591012a36b404982b90c1a0ac40368591013e0bfc6e882d10f3735545ff460d81a203345b24591812638ec06880cd0b220f9c72445919c7636f46fe823b013e175402a848b00de024c17f86910d1e0f341be839f1b661c8439186bb0d7e1cac3cd82c305a20ca41968b09160e183432f86350b8616446928afa9c77027c6fe85d51c8636f4245806f01260bfc71d81c7039607446e882d105a6392c72882b1179206b45c14e51972606b45ed4e4f9602) (ReplayFast.packedGroup 6 0x1c9c3bf8e929da302e40598db3050a3b3e3618be29d930144709877f0e4e0a1400680051b85002e04e81dd03d2071c05c80b300a23b041838ec900162fc40ad8e130efe1c9c6d982851d9b1b0c6124e1380a21b743808e129d933b04183809d03ba071c05c80510196030c5c08e6f1d5e2e645f1815701de36cc6e9813480173b04183809d038e02ec05c80511d921e743778725050a0a2c005858f0152185c765c48d1b3d3b26760809d1d923b0c76545278a4e0a2a765c1dd017602e434f8bf51d8a1852764c09d1b6e079c32a864905023b1e1ca8a249d8302740f381dd03d2071c05980511ce22f9c62180cb02b6016c36b86db0f821ec437d8715026a04f407685231d813b165f9862717e93b0e38b86ff038e02cc028815b026a04f4076851f1d8306540cc820a9d7b071c059805102b604d410480ed1d79027604e81dd03ce36dc02886930d1e2ebc5dc80cb060e3b041f98eb707b2207c6f0cdb703ba2ebc0f38bb907b207a45e08dbd038e02e405486e90f821cec19c86191bc13b066db81e9178236f40f38bb9060e07745d780cb038e02e405980511d7e02a437487c10dbe3b045be802d1d8639045cb80fd032a066403f4ec39b6e3b045be802d03d22f046de81e717720c1c0ee8baf0196071c02880b91d7e36a26f3cde70dd13b066db81e9178236f40f38bb9060e07745d780cb038e014405c8ebf01521ba43e086d71cde2e5c017816100b53afe0368069176a3aee7578b7c9b7b12246de409d83ba079c05c80b300a20e0c7388be70196056c02d86d70db21f043e186e90dc23aec04e82fb060230ac60e8e791d5e0b341678b8b004601f475ec19903293aee0f381dd17ce032c0f48c43038e01446aa8c3d00de3ae624480a89d6f30ac1c18bb69d6b03d40e8806d070637c60c38e9d1c1a1c2235cc013015237c435c4eb38de20b04398c77f0e6137de5fd8c1b00ea37da16fc24105bd1d9e3d887669d6309041784eaf80e20b841644ead8c4e1852755ce2f01513aa618986329d4f032c0618be11cea2e12752c0f101de2f2c6db8bb29d4701d41234ea1862a0f8a16fc07505be0b2a720c1571c811d563db87549d3f0144061807d00ba38e43714e9d81ea04d274dc1e71d330c441e84e9780da0b023fec7fd01513a560b2815f172d3a4e37880a91d231224747cd5517d53a3623a8c589d0f014406581cb041204d470687149c8305845d742e780e2036c1738dbe862b0c943af4247848e0c541664e338e62004c6f6c77f0d8937866db80bb03d218545e08bef8d3e2f12425cded04191ff63ce86ee8f6f1edc5d7816716c11ede0af815d16c91d565df8bef02b62dd2394c6290c290c963dc87b685871bc4054429397a236dc5dc419382aa0db208ac115064a1d543fe884b1b6e0a4c6158bb900a61ca45f381cb032602e405d81e918860b0c60e82cd1bc2009c1208c0d08d62ff417d8c3d00de12246f18e079c0e2dba161c2f90586311c30b858f1c1216a460642c3891a0b0a0c9cdb705262ee43948be70396014c61587fd0d26065c0c9802501fa07147198c1d1c823a1c62382c30902122c2358c3c85870be403680d101521bac3e18c450e560aa4161823b18193a1e24f868f0d2202fc30a861701ba16e431e4e419856307417c806d01a202f4743831d181a382411d858f0586184439586191c813a1e1908e3585523112719c08f1cf1381e15c8c448e531ff41498db71772014c61581dd032e064c0d68023004a03f40cc8b8b174601a4063803500fa1b8436f87c30f821bac39e87291c0e0b3405e82f7063211ac19a8c47187a186c2458c3f015234dc0ec8c429c0f2e2c0348c2b183a0be4161823b0472303414f8bfc9a9f30ac349868f07ae0fcc0ee8197032606b401180fd03322e2c5d18069018e00d403e86e10f861cf419882f705f229ae1668c1c852736dc3fe86930d1e1a4414989b115120fcc0ee8197032606b4011822305e20bd416682b1017a14f45568ab70a423192149c7fd0d2619543248691136220dc1ca82931c69212e3aa8bd114d620dc08a875517a226c41928bcf05fa1a4c348884b179a380c70382ed17960abc11d8b63058603343948d4f0661212e3478693064a1d545e88a8907e6212c18c8e3294d7212c05c8325179e1d545e882fd022a1954324837d05262f2c1ca8a6b06322f74722c69f1d0d38ce5ee8bcf0d1e1a4434f8bd91a6e2f5431c8e018c362b2a535c055179a380c11d8e011b65212e3aa8bd1064a0454349868f1c8a2f2c4258e3307e60e6c5354e458ffa3784703c6930d2226c470382ec9c67045419287fd0502212c1cd83a91c651ff6349869100ea01c417887fc94d7077c0f1821b175a2f641c18a610a4229aa719c3250eaa2f4408a86930d2226c45168383175a052401182cd1c660bb2425cbcb064a2f3c3aa8bd105fa045434986911c8a212c5e389b1107620e454483c3145a39dc391839d0f621cb41628bcd059a090417a80d9011e08a273bc0551b660a143618bcc909739143aa8e77179601541928bcf17a20bf408a81cd07b203444258aed1b5e14ac743cdf317b139163aa8e771c8a077c5e34e7797962f4432a8649175a39ce1ca8e6b870628b2722c325179e1d545e88d5387b22a223aac325022a37ac0498e6b179e39145e5805505f639cc1e683d10eaa0df405d81e10b1e)) (q (ReplayFast.packedGroup 6 0x4c40e380ad016601446f8820b187e1ad4015802d006200cc5c58bfd1876024417382cf08e23adc61e82fb090636ba0cac15b019604c400581c700a20f5c0ca837d079a0a041c18bd100d637846f88a6b041630fc35a802d006200cc5c58bfd18760b9c2388eb7187a0bec24183938726018235ac00b17a203d40f9813103e2056c06581c700a21a3c02e86d70f821bec09b84e10ac214e2105cdf100162f4407a806b03e604c40f8815b0196071c05d80b300a2378c02e86d70f821ad437d8013026e0fd4270846b0a7230f42a0820a9bc700b40198de31715082e0058bd100d6032c0e3805100ba1b5c36d87c10f621ad438a801304160fdc7078c3a94d702e40598235047629aa6f8c4431c3230fc6f88c3b0892310270cc44b188137c60058bd101ea01ac0ad80cb038e01446f881370df61f0436f8e0f08ea39645c54e0f833a11d45c54df1817613847074de180160df41e6838317a203d40ad80cb038e02ec02881991be2082c38a87b10db61bf46f081370886138462084491876383e1ff84389be31a4c0f9800b03820df41e6838317a203d409881f102b6071c02885410a72138409b86fb0f821b5c6f08c410a9e30fc2248de388ea30ea6f0c15b0196014403042bf8e121c1c3d887c30dfa1c4c09b820b09c2150429c428187ae06541be83cd078630320cac15b019604c400581c700a2065411f8bcb00d63a7437d86ff0f821e7436b86ef050202a415f8bf70dcb00c402d42bf819602b4059805100b600ac0168b8505ce024460582e31cc90a2601686e4850319543248e63182a07bc1ca8c0d144a20dc22f8dac847f056c065800b038e370c11f8bcf05122f2416f828117990a260ad80cb0016071c05d80b900a208dc7648e1306121dfc5ee8727051108fe0e38dc3047e056c06580511d3a1bec3e086d7057e2e24016805a9b87056c06582fb1d910afe028815b038e3a7437f879d0e4a1bec3e086d7019602ec05c82bf1d92016c1848005006216a4144c2890b1e185a372c19d00f916a661482df180d0afe0ad81c701960a061808ec8832b065434981f30016070411fc05102b6071c11f8e9d0df61f0436b86ff0f3a1c940ad80cb038e02ec05c80511d92016c17d8301061200140188df705123abc2c78617185108fe0ad80cb0016071c05c8ec905f60c045e78eaf17990656005819902b6071c0288bcb00d603d46f8400b838e02ec05c80b30caa19246db81e703d207740058281047e0afc1ca8ea7181a30545f08ed31daa302473c82cd059e008c013819508d60664607806f0b520f645128c0b1d863abc3ce8b850dca01f22d4c15b1da63a9c1048e870e2e3a943ce8b9d0dca39bc03e8b84857f02ec05c8ea31bc616a475f82be8b5301b40378e5c857f3a8c11f828103ba079c0e38051057e30745f180cb02b6370c05486ed0b521ec40018e189b873a8c05d80b906162fbc61445a9850207747518be302b6032c6f342bf850207740f38db7038e02cc02885a9057e39040ad8be710262e64181802d01fa02a40ca86e903321f0436f807d05a6378215fc5a9047e0a040f381c700a20afc0018e71026a0c0c70742bf8b5208fc14081c70166014415f819501da370a2d4c1dd00ae032c30680c30b522f9215fc1dd00ae0afc76081e7057e3b640e38edd80a236a276cc30305f230aa15fc1e7038e02ec05c8051057e16a46f380a91d7b0c0c1828bef188d379e0288de690272e047378b988b53061408a81dd017602e406580cf17da2e04237881317d50afe0cc8185022a071c02880c30b520afc6d445a9818608fc14081e7038e02ec028807d1d3e1b8c37084430f621f0c37e86eb027a02a42708303060a311c2d4843e9bc73a8c11f828103ba07a40f381c700a2310c5f88c25019601b41818de301521ba437687c10f621c4437e8ebd07b20a8c61a4de383d23b6211fc281001607740f481e7038e08fc60a8c4317e23a8c612806d06060a7c6018de31db33b6476dcd5518a13b6605d80b909162fbc6334ed78baa314211fc281001607740f381c7017602e40598051047e3a9c6068be102b6398c7698ed5181239e416682cf0046009c0ca846b0332303c0378ed70f861b8403e8b851d5e302c1ec82fd1b5d3b5e375871301520efc1044ed580163b4c731828103ba2f840ad81e7181a3a9c0e3805100da0c0c6d44ed3805a00bc5c28e6f173908fe05d80b9047e3afe2468bef1b3d3a4e1858c289bc30a8c5f248138baa1ca45fa479b87b20ce211fc23f10260a7c3cd481383ce08fc7418ea31b7601b414081dd038e0c0c6f182a917e508fe7518281030a04540ee81e7038e01bc11f85d5183a2f8c185829f1bc62fe211fc37d102608fc2d4829b853e301a11fc0bb01720a6c30b823f180d204e0378ea3050207740f381c7017602e44098bef8b52185a409cc4717ea30a41818de2850336dc0f48bc103ce2ee40058bb317de2f0c04ec0bb0172167430b400b83ba07a40f38db7038e02e4028809d00162ebc5dc8bc101960c1c6de82811d7e02a437687b10e461b0e05c80b31b660a143618bb4850336dc0f3800b17720c1c0ee8baf0196027432a864905020e5402886930d1e0fcc5db83d910263782005c1dd00ae002c7498ec1819618345f24e93813a07740f48db7038e014476083071d9239040ad8b9917e239bc5c080691da2) (ReplayFast.packedGroup 6 0x1ad24edc69f1851086e0e387270efe1c0409f85230a522a0410d8a5a8e27122c74746b5877a002c0f88c3507da287a1c2c001032a0e0400483830262195432483bd072a0e1402880cd047e1ad4252c383094a0e1235ac06b060e289435a8a2c8dcb02ec05c86170c2a163c30c871305150e16183800b017602e405983371cee1c7c3e0873b0d3e2f7430a8619070a2f3c0668338870b02ec05c86150016189c5ed400980160e145e8800117ce065409880b907b61b941c089db0012355461e8513150136862ea8c1c9aa30c2402880cd01521ba437687c10f621cec3918339050e18642f8858f1c9d00260058bd100d629ac0e380ad017202cc028821307da3adc06682fb1892311c2468daf059e0b2460e800905a22e2c6df8bfc98930bec05d80b90c2e18542c78619050e1c4e6a88338870b02e40008381032a002c05d8dd9178e0e1438982fb06020c245f28be317ea36941a586148e2702ec05c80b300a20f945f280cd07fa2fd430b86150b1e186419c873f0f621c8c143831b1d9d16461668be287fb17bc04943818002002c05c859107b60e045e88dd9178d0f6e0f181ef17cd0e0605c81310002164437283d7032a02ec059838513b60e0417d830106121c4c75b438194d601ac0e380bb00a20e0461f80cf090a02a437486eb0dda1f043e187b10dae1dbc39182870b1e355461e851308c60fd400383878876110c02f438193b60e1c1c08a6b01ea04c402883fd050e1c9c3bf8d55187a12241ed43fd81761924329858f188a1154279843e87b701ac0e380510de21b1405480cd1bc60f6c009875d07f60ff4616c7c50f5b1eb432349db94d6071c02889db050a1c9c3bf87011d3a057c62049db817602e405982fb06020c246158713983a311c38982c8870b065400080bb017237641e6837d070a0bec180830917ca2f8c5fa8da50e270d1c30a438580a204c40e3805707091b966218dd917e116460ca80010262002c32a8649077a0e5441b823f066e12942c846b5838e1ad414587270efe1bc4054845f1db51ad605d80b90d6916461c18307038e02ec05c80510b221dfc393828b0d6b163c300861718cd164602887011d3a057c62f44a587060c1c09881c700a2015c0f183858eaa3a7437f879d0e4a3b4219bcbd903c62f1a11fc383144a147409886490ca614a42798a22832b0004098800b017219543248bcb17c237640f18395181a30540ca823f04170f0c512419580022f840f18c151cc602e46ec8c0d00162f2c03581c7017602cc02881951832185430c820b18120b341648027059e11ac607851315020d2c60580cd05fa0cda105c00117c2078c60a800b1796082c540823f8a2636b2105c0b900022f846ec8c0d060602ec0ca8c190c2a18640f18c151cc6084c10583ed1815082e0058bcb00d6071c05680b300a2033419b82cf05a60b445c28dbf17ed06560008be103c6305405c8dd900c31a7c6064001841601846ed8061032a082c00081ef182a398c2c889db00162f2c0ad80cb038e02ec05c80511d3a3a1c37d86ff033a1f043ce8b850e221bbc757820f015230242a6830518221ca460c40618416065400080bb0172024c30b859b182d00060ad80cb00a208fc35a83850e2a1c5c3d8879d0db61bf439186ef0e82016c0ad81c700a2000c09b84e102b6032c05d80b900a2018422180011bee0c0418d858f087d00060168005000200ac06581c7017602e402882fb0dca0ce40548287033218642fd86151bb90e1611f81ef02b6032c0e38051041e08240cc83850df61bfc3e0879d0dae1cec377872500b600ac0008005005a00cc3728c350a9a1292372c1c7017602b405c80b305f60cc419c80a9050e0b3c30c85fb012218545ca44a5971230b423a8c30870b071c065815b0412083c11f81ef00160144372806b01ea06741c281370e7e1d0c29187b10efe30d45c886db0de20bec02d8061015200cc2528e8d18911b965ec854b17ad1ad611f815b0196002c0e380b9016601441bf86d70db61f043d886fb0e2a1cfc1078209070a2f3c17d8331059e0b441648bcc870b06640f781c701ea066c0ce81370a4630d45c88ba905f60cc41678da0847f376c11f437f80a21b92105c19502b6032c00581c700a2082c1bf8dc3070a2f4461580f51d3a3a1c37d8199033a1f046f88b8b0dae0174173803117f90e160e3820b06fe056c06583071d910dfe10581f30262002c0f8819502b6032c0e380b900a22f2c60680f51d3a1ad474386fd170a06640cd87b1173a1d646d08e1918120c0c1e5420b83e604c400581f10a3a06540ad80cb038e02e4028820b1796303403580f5070a0dfc35a8b851bc206640cd8b9d1b420b3c70c8c09060638e41738bf7006208e460982c10e5a1cac3d887c30db61bf4389805d026e13d41074e3980162f2c6068c0906060b3c5ce806b038e0144349868f0d22302c1f982ed06f227841b6874d0eca1f446d786bf0d41386616780511d5e0b8c6058bf705fa00c4198805b1c1f38e439f4de180162f2c0ad80cb038e014414046b580162f2c0ad80cb038e014415fc19d050303d403582bf030d082e0f9800b02b6032c0e380bb00a21a4c347838317a229ac03580f5041606646f0820907e61c543d886bd0db61bf409b84e105020174009844307ea10e2140c03105562ff2105c00b07062f440358a6b0196)))) (q (q (q (ReplayFast.packedGroup 6 0xafe62181ed17710a0630c800b00023a8c70186db1b720a040f6802d057e0b4c0308bd1177237c40ce8e9e857f002c0f680011d46071c0288bcd057e2ed236dc0510062016c36d87b10e7e0cd43cd82d118390a06000800b038e02b40288db903da36fc5d88bc9170637ec1404dbf854200026dcc2a11805344637480a894d7000453581ed053e300a535c15b053e2ec211fc001017602e45f7406187b22692004c001017602e475f8619001600047518e03038e014434786910012025431a809d1d460a840304009801600047518e03038e0144004809d053e018204eced905fa3072030c0a910c61ba43e0873b0f3630741688bfc8013000404e800b1d46380c0e380511b720f5c00482f91b5602a2004c0011d46309a000c00b038e02ec05c8051001208fc0f581df00c2185430c8d1100022f2c5f08c0d182a398c03580cb01521ba43e0873b14d61e6c6054a6b800201840ca8c168003344405d80b900c2185c2c7823f03be002400580b300a200045358bd917e201ac0658dc71bba30d41ec8c49046a08ec6df4ddd817602e430a862918b2376e6aa848318a1371e0e380a90dda1ec439180b90166129418d8ecc9b7f0b346124a6b9a2202ec05c80610c2e163c11f81df0016071c059805114d62f1c0658e6d1b460b34013823508d612940378bd29b47380c5e6823b094929ae68880bb0172018430b858f0c2a08fc0ef81c700a201ac53585911aa23a442524d51819a033c5f2862917d9164605c80b3046a08ec2c84a6b819601ac0008d11017602e403086150c3208fc0ef8009038e01445358da31aa202a41ec8dab9b560ce26d1c0bb0172185c059848918b60f64624823504760b3472e4d51801601846df823f03be17bc05d80b90c2a35446d14dbf979e06545ed4da39d8a2f926a8c0bb0172018430b823f03be00245358c5b8b3630da535c0bb0172185434781950c52157c62d8d550a9a314c2898aa68003344405d80b900c2185c2c7823f03be07ac0048001038e01441498be714d6310c03580cb1d0a1292688c0bb0172018430a823f03d602cc688830705f60c0460e83851855344605d80b900c2185411f81eb0166303418182fd1812302c1c2c3470591018611f81eb00c2067e0cf8309061630320cfcc19060e311a030c385047e077c004800b038e02e4059805100c230645ee8bf518ce367c03580a90dd21f0436b819f18520b341208c0706fe059c631475986a20fca0cfc00b17ba01ac0e380511b3e02a437587c30e561c1c056823b05820b3c6d18dc9031501861c2800900c230540cf828989163b6a0cfc19f184a08ec0058bd900d6071c02880a90dd61f0c39582c70baa3b6a0cfc00b17b201ac0e380bb017202cc02882cd004e08d4120846b18063144018848b0eb101861c2823f03d60a240cf8d1100c235440f5869f14d5354624681c700a201ac05486e90f821cec0f584a50d3e02e40598c1d18560b241678e4c9a2308fc0f5800b0d3e2f420cfc68f0d2608fc0f581df05120fcc246800b038e01b40cf8bcb17a22f1c5e7823b07b23542144c48d070a002c1448115179634446aa8e689a23002c0e380bb017202cc02882cd1d5e009c11a8b7f00d200b43acc0a9070f1294374858f0f821b5c1c34289847e077c0f582890d3e2f9a144c48d070a071c028806b0152067c37487c10dbe08fc0f5869f00d602e40598c1d05923abc16782891715067e2468385038e014403580a90dd61f0c3b78707047e077c0f58d5500d612340e383810d3e30f428985d5033d1b0e2ea8aac870b08fc0ef8009001602e406580cd0186033c5e38bf117ea2f945c08bed1d5e11bc5f1838197d617542898aac847f0024000800b038e02e40598051175a2ecc5e0806b047e36f41c08bb5059a009c1c28bc506121b0c25280cd01863aec5db46c381761924329858f0d6b13cc22043858002002c5d68009178202cc05d80b907022ed45d982c91b7a08fc03581c700a2185c30a858f070a129417d8347176d12966e38286870300040048bc11b7a2ecc11f800b175a01ac0e380bb017201441808381178a185c30a858f050e1c9c3bf86f101520e1606680cf176e18a45de438180022ecc1808009178236f40058bad00d6071c05c80511aaa2eec28985d50d3e2ee46ec8baf019602a437587c30e0e1dbc0cfc469001e067c0c44195817602e47564009800207b40f78bb903c62ebc00483d9176e0ad45e14009800207b45d9823f00162eb403581ef17720c1c0f18baf0196071c05d80b900a20024143858f0702185c5db8bc51aaa2eec24580a90dd21bac3e087c30dbe1cac0ca8bb50baa0b1a1c0c23f00162eb40358baf0196071c02886930d1e0c8c1f98a8918922f143018d50847f02e4059823504760b345da400980a200040f681ef1772002c5d68bb303c62ebc065800900d60c1c0e380bb01721a4c34787270e3e1dfc3e086f10e7608fc75b83f306722a2430c8d110c2a2f1211fc1ed0002078c5d780cb00162eb40358bb303de2ee418381c700a21c9c3bf86f101521c8c3d8872d0dce02ec05c8195176a08ec1638607178a18543148bbd1aaa120c5dd4195801607b45d6806b03c62ebc06580b901660b2475782cf05122df2004c307038e1b0c39187b10eb20f2a000c6550c9204c40008195070200241de8395070a12941c18131047e) (ReplayFast.packedGroup 6 0x3abe000849d0a7e13840288e7701ea04dc0af8c629d5b1dac5de4ea780a2002a73bcdf31789370e0e9806b1ced0a76028829c9b730144003805e8d77185c2ce863c8b53124c2508c5c848f35540e9850d00020e0435d85a9090e122c6dc8df3189a01d41238dc71a6e1afc1c18beb1b8630bc1868ea48b531aec18581d30a1a01ac000805101521bb43d886fd0b523a8c6f9849d176a14fc07a84e1026e057c61145a98d760c2c03581d300a202a437687b10dfa14340008c130a1e37cc24e85a91775304e00080511be612745d9853f01ea138409b815f182504f60288eb718662edc0af813c9d4b1a3c24e853d017e03a407285609cd70c2c03581d3000230246f9849d0b522ed235dc50d07020ef400086550c9230a462a8075048e306435d845f1be60e547358bc48d7730a403a824718320ef40cf81d300d600046f9849d178a16a629f80f50706138435d437f8dda1ec439186e90f821b5c6148075048e30641de819f000201442d4830d046e0dfc166828502a6008c1be838302922f121c0c4a107023a8c18e8e938c2e16746134381800212840e983811d1a37cc73e8c0918462ed4748c15f1d1f0e0c7644e8d85fa0c1c6054e87894214fc27081d300d637cc73e8c091cee2ed273ec68f0d220c6430a86170b361a7431e4381894214fc270853d03a601ac3478323062618543148df30ac2039405f8075183e30241c08bb5060e120c73bc0f507061aea72cc6011595393e1868eae9c9b0d2404a4c4780ee311a720c4011c73036c23f4c47891e03a405f409f813e311a016c02d0101367e34f8c54870f014403a8247059a303c013823504820c245ff80a900620e1a286cd550a1a143c628400980a2091c1668c1504820c1c0048c029aa303340618b889a7f15344174c37985e307c1de86930d1e1a4407380dd17d60fcc5c1cb8d05e2018616980608d3b1a4c348807505920b3405f82410d390ce630c83388d3b037417a43db80ea0c641668027093611aa14ec6170017163c2524009815200c434e4001817202ec0058009019a030c0678001179e2dfc5ea846f0e520f6a000c001017602e414e81e31aaa30dc5f78d51170631443618c669707354461b8d55053a07845568d3f0d3e2e0a69fcc37017202ec0008bef053a077c5e28d3f153e138c6314d51817202ec0008bef053a078c0f08ea31c7134fe14e81e303be192432984f2986f02ec6aa829d03c6078400080b91b3e2fbc6e48e33053a078c05c80bb0002002406180cf17de37247518c3703c2367c0ef8d510ca6144c2ea8c5f1a7e057c463821704322a2455b883709ee0e845664e39983a276e4ed8c249c671a7c6284d519bba2df42378bbc97d330945c38c210a2611bc60f4381983618a4610429d8012032c0618b81019e2fb42378beb053a0fdc23a8be8853b002406580c31702033c5f6846f17d600047518be31aa22fd42ea80cd17ca02640058e0307022fc40f68baf01ea38cc14e8bde9c67014401882391c660b1a6a8c009019602ec05c8d510c2938665e280f5031937ee5dc8bbb1bef028c14d4df188c639726f1cd55187a119e2ea84669bc31a7c76b4ddd9782144c5dd4dc99b92319a6e3cbc509162eea6dfcebd1d4630745f7823e9b7339742458c2894d708fc5354d9f988635542898c3c986f39742898c249707175461e4a6b983a0c14623473f817602b405986910122006c024846b08ed1b6e054869d8dd21f0436b805e88d301440ad813680130004151800887b70004751800b054304547348bdc85371754234423f86063a4a11ec0f5026d028e181800f0022063423082c68013002461b82a90001002600080bb01722fbc004800b00023a8c70181c700a2025404e80a3047a00047518095013a0024349868f05360a8411f8be307e61a7454442a189160a8211fc1e30012000404a8ea3013a08f414d800b1c06071c02880a90dd21f0439d869f184a0a7c11f8c028537002c0008ea31c06071c0288bf51852078c6338d9f01521ba43e0873b053608fe1688330847b00047518095013a00240058e03038e014411e8bdd17ea077c0f18bc518ce03d46cf80a90dd61f0c3838dc9031908f6028800b0002002404a8ea3013a08fc11e83db0d3b175434f8edb03c63a3a150c713091a0a8211ece03022a08f41edcbe303c60afe34f8c24847b071c34e869f050208f439587c30dd602a438982a183c63b6a11ec68f0d220b1c162823d04720cac56586350b9a170c5668d25157d0a062878aac847f3a8c70181c701470f6c5e88c47183a310c74280a90dd61f0c3b780a31d05002600080bb0172002430a8095047e0f6471a423f8012000405d80b90c2a0254347869303e60fcc11f82811d4602740058e03038e014434882bf054201845408a8905e236bc6d3845f18ba11bc62a42a1801600047518e03038e014415042bf801600047518e03038e014462382a18bfe36ba140c32b151202ec05c861500023a8c2f98c2905a20a6a11fc68f0d2607cc00080bb0172002430a809507e608fc5458ea307b239f460e423f80023a8c05d80b90012185404a809d0d1e1a4c0f983f315160f64623823f09163a0a11fc00b00023a8c70181c700a2218a004c1f300023a8c349868f0d22002411f80950c6a0fcc04e828105420bb2140c0011d460a040ad8167057e308c03082d114d5)) (q (ReplayFast.packedGroup 6 0x1bac3e1876f1aaa30f41bf80bf061a119a1bfc0751b42216a14ec3130e510a26004805d0147124461f405d8012025400086550c92074c0518481051214f402e85411aaa37cc1ca8dc704160a7435f83830c0e298214ec05718ba3abc6318d370df61edc5fa87c11dcd0a2614e8ecb0512319a14ec481062618546aa862918b2122462640a383a60254035800100a2028c02e819f01521bb43d886fd1826028c004849d03a601ac0288001012a01740cf80a90dd21f04388853d0a8214fc270851d00ae19543248dc31d5a34dc6f98395175e1d54105820e8147074c035800901460a740cf80951aaa0dfc1c38de115590e1e000829b8d3e316461280e905350dfe0e9806b00a202a437587c30ede1cac383809506fe00446ce429d80020c4c30a8629069a3044610830704760a72051c009093e124462c869f18b90046051846280130024008848709063b7c6ce401180220024035800100a2127429f8edf09c2067c1c94011801202540008011090e120c02e8d9c8023074c00484a3012a01ac00080510d1e004429f853d09c201740cf80a90dd61bb43e187b10e0e1cac3b786fd1d5e304c6aa8df31b8637ec2b08e6b01ca0a6e03a830d017d017618988291d49004624e8009812a01ac0288009048e01746218c0d03aa355461e829b033e02a437486eb0f821f0c36b876f08c60fd40088db908860e1a14dc31307fa1852123c4851bb501760048db5033e3afc6aa806b03a6014405486eb0f861dbc04a805d08963104123829b18c5091e37587c30ede025403582469883110c03581d300a20fd40088387801610ea02ecd550dd61f0c3b787070dd21f0436b81d3012a01ac0288e65070e062c0c68199000601740a9829b000236fc62043879aaa1bac3e1876f03a60254035837f1be20c3423183869b7f03946df4db58626185430b8d550c4e163c6da8c1703a602540358051060e02a437587c30ede118c6294db59b6a305a1a6c07505920d3405f4db58022074c0358051060e1292004c09500d6014405b80bd0902002462181d51aaa127c61e819f013e02a437486eb0f821f0c36f876f08c6001c6da846788ce30726dace4f059236d45c5429b853638ca123c4a30d22118c1238e5c8013014424f848100d6074c0cf80a91cfe0024225869f18bd39fe37587c30e561c1c0e9806b1b3a0dfc0518e7e9d7f305434f8c188013355437587c30ede399473f869f03a6120405e80b7012a01ac0044e7f8dd61f0c3b78481012a01ac2318d9c80130024628829b1849399637487c10dae36e26dfc3ed045136d616780809883128c347855f012a319c5f7cbf50a1b153455343fd8c4e31121a4c7c30ede118a162cb8b1c9e3072123ce4f08f50256000850d048e025406580cd019e3b3c6ff8e50812b000404a8db5058a02547518ebf048e30ac6aa8c57013a39fc62042c5812a0d2475f8095061e2fbc00082c5048e39fc6df4095812a399477083fc9dcf1c441074ee581ea11a2770ce651d9b00046ff4e65812a17bc1238ee507d3355473f4095848e027c04a809f05ef0c7c0008de8812b14341238ebf000214fc29e809505ee13840358c0d18563b3c6aa8df31cfa39940e48c3d17723074620845f01ea08ec23486ff0f3a1cbc16342f78d1e0c4c76686150c52158204acebf048e0bdc62b809f090e0fa404a8c2b05fe31021f4cebf0a1a000429e82f709461a3c18783e9048e3afc17b8c57013e121c6dfcdbf18810bde251850d00023afc12382f7013e121c7728ee101253b960cf8c409dc314f434783e987d21582620c50d00023afc29f84e1048e01ac02883939be62ee462080f503a2057c0548e0b026d0bde2518ebf0a1a1a3c3488edf07260bdc77043938a1a091c75f8edf09463b8c1c98d55090630f2771c68f0d220c7c770c6151d7a185a1c9c50d0002091c03580511be62ee462081d102be112c1c94edf8946000434883131aaa3b5e7528ed580e211ea767cc3f1a6e2f9a766cd3707d230fa761c07708d512ae3b984aa9d7f12742864e739c5617e45654e2b9c562b1a123c50d0002195432483bd048e030406580cd0186033c7288e391ce601c424e8e8f1aaa3afc69b8beb17c237cc75d8395175e2fd4760c3830baa28b275fc3bd0a3a19543248c4d0ed63ab4608839507063aec51685d518b93a3e18780be9ce72e3c69b8b809ca32f9469b8c309c73313c69b8be31c9e2e02627cb8f1c9e308241dcc291c9e2e52123cd55048d20de34786910946121c6ce86bb863a1aec30a42c580ee11ac2008691061e311c71c80be848f091c0e9850d00d600040288e51090214fc29e84e10a820b146f98bbb189e03d40af81370df61bf43e087b10e221c240c3883718ae31542438c4d1a6e2fac107819d07b22e346178071061e3a9241bcbbb06063a3c60742c58a1a091c7288001090214f42a0830303a601ac02b848b0906117c41d883718ae3abc62e8df30df61bfc69b84b909761f043ce8bf50eaa2b2c05f87110e5e0c3c10782c5065630e262bc31d17dd20de41d8001090214f41de86550c9220dc75d8e77183237cc7394837877a147400086930caa19243478df3072a20dc54483f3044e34dc4638ead02be315a75ec59b0c793aee1898ea49ca3091c18181d30a1a01ac000805101521bb43d886fd0a1e37cc24e8bbb0a7e03d42708e51026d) (ReplayFast.packedGroup 6 0x82c54041c9800e002404a86930d1e07241c0cecb05120e0422a848b1db634dc1f987131aaa0e4c61e44558d261a3c04f8c671a6e0fcc5fa839387b22a021c0c007001e3174245830b9aaa3132144ce1f187107260038009000204f460e8e5d08ba12241c08c24827b120473e40a39862306c18c869c800f0024003809305ee001e09e800f00120254035800100a207240038ea3013a02a437587c30e0e1cac3b7830b01460a2404e81c900d620a40c6818b0726003407880f503320b0416782d305a2355422a8dfb0d3e37cc1c3445597562e54603804b0bad0e4e556868f0d2218e42938c5c81470c2c00781c900d6014409e8009000e3a8c04e80a90dda1ec437e8095183a30840518393184e11542d0843e872730a404a839308cd0c2e00781c900d6014409e8009000e3a8c04e80a90dd61f0c395870706160c740078009012a01ac0008829031a062c00680f103320b0416782d305a21ca424a8617017e167406e8b928e532e9c5c78c010d76012c058809086170c747518c21092a3a4a003c00f039201ac028830b033e02a437486eb0dda1f043e187b10dae1c1c3918729000d1e0e69c8c3a8e5302540cf8aad1aaa1ca43c18c188e53003c0e4806b012a063400180ed000201446d9831b00b60df441b815302923862003c00f039201ac028830b033e02a437587c30ede02540038c3f181a355461e87291a7230ec1fb84628e5302a437587c30ede163c5a284a4800f003c0e4806b00a20c2c0cf80a90dda1ec437e80071832304c6d04007801e072403580510616067c09e8009012a1e343d687290b1e001c41bc6011559001e035805101521ba43e086d71b3a001c69c805f1896112463147ad861602546148e6b08cd1e363478691184218e462e87290b1e17e41fe472980ea02a437487c10e760174252837d046a082c16582cf0661175e06e809086730b2c16788628617003c0e4800900d6127c1858ed90672175c606823b1d4e18443128c448baf01ac02880a90dd61f0c3958707093e04f404a8829031a062c006819905820b3c16982d10bae1b0e02880a90dda1ec439186e90f821cec6d98ea707863a2219cc00f039201ac028800906163b6405486ed0f621c8c37487c10e76127c09e8095182230fc11d8db31d4e0df4308820b06710c2e24f800900020c2c73e8c1c86170c2c00781c9093e04f400482fd0f5a397460486c30c4a309a361c06b00a202a437587c30ede127c04a8611168a3a9a0e4c1d303923b3c0ea45d7970a38dc5fb430b827a003c6088c21187e0c1c03a8319059a0b240e98235059e2ff209ec009027a024c17b813d801e0024618809500d6014461581d30bae30e418580a90dd61bb43e187b10e0e1cac3b786fd1c3a04f47518df7183504f62488c2b1872074c09e8c0a801f002404a80010caa1924251800f0902121c24182471b3a20dc7718d551be630f46078395177603e61c18a24801f00240078093094600243478691001e18e404a86c31b5a003c07c8ea314d601ac02880950946002434786910c721b0c39481d301521bac3e1876f0e561c1c3c640f990b6000407c800f0d86128c004868f0d2218e404a89dd1b5b186c55749dd801e067c035805101521ba43e086d71b3a001c02f844b18c5001e035805101521bac3e1876f012a001c231485b8d86128c004868f0d22003c31c809513ba3a8c535872903a6216a394c09f183a186c6aa872890b701ac02880a90dd61f0c3b7872b0e0e3a8c0078095093a216a4eec49d03aa025400784a300121a3c34886390d8635540cf80bd016e01ac02889dd013e30f430d8b4910c6175416782c918392776007849d017a02dc4ee82cd059208d41678bfd1d7d368634f8c1497fb01ac02880a90dda1ec43918daf07860a124eec06b00a202a437587c30ede1cac383800f012a216e1c3869f0f1b36740088c288d87128c004868f0d22003c31c80950d8504f642d80010a7e13c4270813c801f128c0078009093e3b8a007c4a30012003c24f86ba801f000424f800f01f3074c0e881d513ba2ee2007c5d7093e002404a806b000201440078c0d1cfa0bec60e80a904761bac75387c30c2e184438380b5015e186443182cf05a60b445c58bfd008e024407bc1990315003e25185d70bde002404a806b00a21a3c34882fd01521bac3e18707001e18f4556818d01f203dc2cd8aab0ad6199c2ca8c2d0f191eb60008e7c801f01ac02885d705fa02a437587c30ede1c1c24f80950c220634007800d1d4e118c6d645d78bde002404a806b0002014461581d31aaa127c73e8c2f18ae306c6058e8d04762ab475380a90bae2aac37586670f861654383878d031a1f1407c80f70f5931066158b479872216e34f8c348d771a3c34886ba8e5330f42ea8b488d8730e455685278be62aba1fecb490c022d1a051c49d093e0ff405184678d3e0e1a1fec49f092231721a4c0a906921baa1f4c5610a790e4e270805109e22ed461180f502be04da1c3cc2518ce35543618c5086ff01c403b847a8513378c04f41d583a607546214009854600046ff800880bb149c05440098012017461f828909020a741f442898012017461f806b000201441448c431d9e124c0e4829d0a7e067c27080a90dda37cc3d88bb90dfa3b92144c00900ba30fc074809500d6000402881d505120a740cf809f0152))) (q (q (ReplayFast.packedGroup 6 0x10ec25f85cf0c79029e24f8001018214fc2708033027601cc6db8dcb013a065c07e80cf063203b474680510b1e029c18d806d04761c9c753877f0dba1c0404a8bbb03930e0c09f40958caa19241ca8033000e0454349868f0906117c04a84671a6e0fca060c033093e04ec0398db70002372c04e819701fa033c18c8e8d00a203046048ed317662e7460a806d02ae398c6d440c18066127c09d80731b6e00046e5809d032e03f40678319004a3a34053834d039203021a6c6490ca61ad20e4c23b00da01442c78ea7063612243938bc117521dfc1c181571c25033e000868f0d22185c30a80bf1d7a1a4c06740a7973e029c5da413b9d1a001c0008bcf17a62f2c066813b0a7e13c45d68bd703ae3a4209dc007000239f45e6823b00de2f3c066800f17b239b436140cf81ce03740e240cb981e03065dd8ba5014f0e0c0ab8ec8813b000406580cd1c36354204bced9013a306a04ac0a718222ef45d381571ba100ce0038115012e025404f80330baa3a0a019c09500660c3460e4095812e0004348809502763a8c18780c1019e0b14251807708d63904747413b9aaa025c0cf8095000e04540008051069a01cc6db8dcb032e03040cc80ed01fa0c340e4853f09c20e1c23485d5181e2eec5d28383005e055c09d86fb0f821bd408b44699b6e307c5da81d707010e1e0288bc5185230640eb83831b9e0c2a0e4c30d000e003c0e483810d3e3b6a1c0c0730002065c07e80ed1b6e001c08a805100de122c2ea8c09173e2ed40ab8383026a1bfc3ce86ef0152032c0618be3035a2e1a0e4c007001e01cc000819701fa03b46db80511852319c185806d1d961bfc3ce86ef039202a21a6c001058a01d418682c906830d1405f41c98196030c0e440c18d260302162c007054102561518094819f001c08a800117aa2f746238e68812b001c06782c5001e02f405b80970002067c1a08db7032e008c07680fd059a355404a8491014d0d062488bd4858b02f405b8007022a000424985a909322f5462681970baa008c1668c20819f0a8c003849d001e025c0cf80cf017a02dc00082c51b6e065c01180ed01fa0b346aa80958902001c08a8051012a01b405486ed0f621bf418585d5181e2eec1238ba4861701445e28bab048e306204ac481017a02dc0288057012a30245da806f070602a47058e56858b033c24080bd016e001c08a805117ba35547348bd305be393c164806f17922dfc16780a9006238bc040429d83ae2f145dd829b8baa2ed2123c3831ca907265fa81ad172903de348837e81470c1c60440978626001c0008693012e2f440398dcb032e03f424f80a2812f0264189800700021a4c24f809717aa03060398dcb032e03f4051c0a3017d025e04c86911aaa3b5404c80a7093e355418986150c4e025c181806d000e00040288ebb017e003c12380e501521ba43e0877318a6189c30c8099014e17bc2568c650a9a3b12053c0070002032c06180cf17da2e3c0d68bd4814b00bc02dc15700b5028e06d80e50389026624a829c8067001c0008bd1183a01cc01940978626000424f86170c2a166c1a68c26812b001c0008bd3183e00ce7128196801f075c0ed8bc11b6e2f62003c00701960334007803317ca024c18f8dd880673b34007c007019e0334065800f0132025c0008095000e033406180cf001e00cc06580c101462e2c04f807108de30f42ea8491017e0cec1a0833f13a62d2457683e10ec61d943d48d0e8147025c15e8095000e033406180cf001e00cc0658aad1aaa028c34f85d5070e34dc5f540a38002001c06080951052032c067800f019a030c0198491017e0d0419f8aaf150218843d487650ec60f8a04bc007019a033c00780cb012e02667288c40812f001c06182c5000e030c06580cf1c72003c41d80010536025400380cd0186033c0078491006730c462e8c4f155a1754185400f800e033406080950002003c24a829d1aa230ac03880bf063a302c0198467144a3adc1d488bf029203ec6198165174100ce000800f092a0a7400380cf019a028c04a80c11aa201c405f831d1816032c5f28097013201ac02886550c920df41ca8db3073605e407b8726801f001c06780c3019a03040008c31171e0c4c0388009893e02fa003c009000e024c17b8007800e002404a86930d1e0e04003848118ae16840e48007014a029c240800f0002014402b85251d0a3034621853f1d9e34dc27884e117721d5407a84690df61bfc3e0879d0dae1c9402d831b0066163c3c145258b42002404a80010d261954324868f0a4e149234ec4670b3b37cc1ca45258a4a02540e485a10b3a001c0008c150d3a2894233838317820ea445f814901f6317c0b28ba88d3b025460a80a5014e01ac000805106fa36cc1cd839d0e4e2a043bf83d90e1a2fc40c580e7033208a2292c5a11aaa072404a80070a4a2a9c2978a9f0912398c28e82bd00120004349868f186e1a74512846707060fcc1118227074636f44a288bf13ce052408980fb17491a7604a80a5014e01ac00080510caa1924347837d072a36cc0a1839b0e4e157407bc77f04521c3407b45d785a626a22d0c0070902003c0048095000219543248c3f0d7630446aa8c4d09123ab43b583831d8d1676003848118ae0024615800f1862001c04a80010d261954324868f1c3a122461a85279a6e37cc1f9839508cf) (ReplayFast.packedGroup 6 0x2d945b38b5d00aa122c01b80c51c6102760408e4f00b5020632a864901f20e5402e86510ca6020404e82b70b5a164a0cac19d1255027604086510c921a3c34882b70c6616b4613809d18d1029632a864901f20e5402e802b017202cc32881f1014a393c166802700b6033c09dc2b70b5a34d2052c9db014a28b451285d51b9103e601581ed00ba03e204bc5130d3e025a02ec02b032a017462940a7870603d41838055047628941468529014e1c9a02ec02b017602e430a80b3070a1954324813b072a00ac05c80bb0c2e163c30a809900d6071c01781cb03c6016c02e81d5176630445f0805301ea120c06980a90dd61f0c38381870332084e1a3873e83ab078c00081d507060acc5b041d58476015405c80bb0c2e163c04c81c7015a1a445168a25051a11dc22f87270e460ffc024877f0f621bc439680a90582015c16784530e7e01946b9843880bb078c03581c718422f8c6048bb50906034c02a838300b9072e32a864902760e5404c802b01760004348865303e2016c0e584671a7a11dc22983ff09e610e20e5c0bb0172185404c821306961cfa09dc02b03da02640ef82b301971a3c2af80011a7a2ddc5b9850d16c9020600080cb16d500ae000800d005601d41868e4f0d22020423d80e9092602fa040c08101f30acc067c00116f6030634f8b76810300ac7278691013211ea02dc69108f500ce7558080805700ac01980cf17a100ce0e981d103aa37cc5dc402b9c060004019805b0542030400686550c920e54017802b181e2eec62a8055047603d41c18a2d0d3e1804628828d093a14fc39384e1014f1dfc380813e805719543248395005e032c070802b0a1e2ab405385d507063062052c0a500f7144c6ee8383182900ae4068811144a28b422f8513014e175423080f51832319c24e823b0a7e13846e1813f0dfe1bf43ce87b10d821cbc38480130582061c015807b059e06640488b9481ef24ac1e1893e819700045b48b611d822dea060c05b054200cc017800116d630746048bb51852015407a8383057e127429f84e1027e1bfc3ce8725055a2fe411b828480b7026418980330d22127c76b809906261a4404a80e100b502961f68466812b1954324839500022da45b08b6f1a7a03e202dced5017d00ce019805b0129025e633868f012d028e19f80be812f157c04b8c5c812b0acc04a409d8baa39ca04bc69f17dd02560008b7116f617545568df31a79016e189805b01ca127c05f8df30566000469e882880ff00041598b7080231dbc39587070a2600040088b6e80b70264189800100b62d8c070849f01ee02fa02dc099062600cc0178e03093e185c6f9858f00b630546288bf118b2015411d848301a6129202dc0990d1e37cc2af83130002016c69e851301c231345f58d3f017d016e04c868f1be6157c04c8313000220a455380bf01c22dd42a48b7280af00045b280d316e500ce00082b316d500be017830306023032017c0a3183900365b782b71889001e160800d0476063460785131829001625086ba8003001400080070125003e3ce86f8800f0bdc00040059d9a00060028e83000e00141498bd100e600040cb80fd1746055c019809d1ce20454037800f181a3a8c60e80970baa027c0178edd03b2072c6218be7094234dc35d402f8902315a007c06f000e00141498bd100e600040cb80fd1746055c6e58199006602747388dd10db21f0c370800f03962f9c0d6807f1715003e01980051856001c1498bd100e600040cb80fd1746055c04e8dd10dae1f0437d86e905f601bc0768051015204dc240848909c214fc62140059aaa001c08a8095000a3a8c1628db7053a02540028ea3058a01cc000819701fa00cc04e8db7000e045411f8051001e36745dd8ba5183e00bc0ab806d1bce181c054400f812a001475182c500e600040cb80fd006602746db8007022a026c11f805100ae1a4c347806f014e003c05484890916117c2418bab18ce31740ab8d3707e62fd40c183d91199003e00381151d46029c02886e90f821b5c00785d5014a2e7a007c6e90f821b5c02880a51755001604a8033000e0004348819f018236dc00281d7039a003c5d78d37035a11ea002c033012a067c06080730002065c07e809d1b6e032c04a819f0066030400381150276001414484890916117c241845518b9001673c806f00e600040cb80fd01da02746db805101521ba437687c10f621b5c37e830b048e00147698bb300b62e72002c06f00a202a437687b10e461ba43e0873b0dbe0b3c0038115066a17c4252828b000a08dc1c1808117620b8c5be424780a22edc5d08247181504ee0398001032e03f40768db707020e1a060c00700022f741628bcf17a62f2c037848b0182033e0eb800f1be62eb2060c0cd00ea001c08a805101521bb43d8872301822eb41c1805d050a17c411a83388183001c0008e44814f0a6c5e2409b985e306c2ea8c38812b127c62b849f0066001c000813b00e636dc6e58197033203f40678319012a026c0eb81db039a003c5db8b97176a2ebc01781ad1a6e2efc5be8ead1d2a0b4c2258e9e812b00cc24f813b00e636dc0008dcb013a065c07e80cf063203b47468051018214fc27080a718122ecc5ce8c0f00da055c09b86fb0dfe1f043ce86d70dde025405440a7893e0004060853d006604ec0398197004a1a3c34880a70c22)) (q (ReplayFast.packedGroup 6 0xc05d80b90c2a185c056802b0caa192434786910ca601740ef81e3072a016c04a803f0b7218f422b85b709e6019410b821908ce144c03d8c5f1a1628c202dc02b00c203e40a5805a80c31a4c34882f10caa19241ca800116d6306c6048c25176a144c1c180c91335017600180bb0172185430c86170b1e02b40158e8d03a601ac34986550c921a3c34883f300ba07b41ca846700c2027409d803f0b7218f422b806502a605e40c48be110ca2ecc1ec879b00a62a243a1845f1b8906260e9806b00aa08ec18d87270e461dfc3d886f10e5a0b1c160845f059e02a471680d103323ad45d741799d1a074c6058bb71d6e015418d8dd31d3904ee0008b6916da2d945b083d901e30e0c50f409d83da0272030c68f0d2600ac1f986550c92000c05d80b90c2e185402e81ed072a119c2c78e8d03a601ac34882f103820274078813b17c201845c2413b80aa0c6c11d80550e4e1c8c3bf87b10de21cb416382c108be0b4c6e080a881e31954324839518162f9475b8195171102767468c1b18122f8c5da805507b203441c186e480bb1a3c349802b07e61a4403f85b90c7a01e47108007982a144c09d400380563a340e9806b00021a4c348800316e2303c60f8055047601740c48007094214f469b809c800f00045b8803f181e01546178e8d03a601ac62880070f861bac0788c4d01be05e2078c0d5090a02a2003c00116e2037c03587070e56001c1678e2d1b1a06640788ba48313307c61786930d220bc45c682d3018e26a4160872b0f861bac054852b18a234dc23d405d983e303c02a800116e230bc2f78e8d03a61a4c34783f317d60f64068800b01ae00fc008851d094214f42a085610946115c0328153041e1c5438b87b10f3a1c8c3a0831b0f36199c6ad401195021a3c62885210aba2a0a005cc1f185e1a4c3488b82800700ac02e800b1a6e039c001814b01f2004401f8179830214b2008cd3700563a340e9806b00022da404a8d3d16ee015411d8489002205e43e187210eae062423284668313074c03580010ca21a441eb83cb06fa0524011801701da0634385879d0e5e0b0416782d116ce11d415883a30b0e09fa07cc02b1d1a074c03586930d220bc40c480f905a6031c4d487f51362144c22f8c15015208ec7594189800234f42eb8b5c8297039c69b80010d261a443298b6d186a144c0c082af05da2fec4d482d5171200fc6c180648007039c69b8e8d03a600045b58c1b1812309402a84890a26060442c800116d6060469b8c2501ce01ac5c380c701521ba437586ef0f821f0c3ce86df0e0e1df4001822b0a8214cc61184e109c62ed40a580251a65000e063806b0332062415780031c7e01f2005c05d092a00ac74681d300d60004349868f07e6002c5b48c0b17c2038c1ec80d1103a2a24540845f0a2602a460a86e90a7a1f042a084b50e220834107819b033a054c5ce8b85008a0192005c68f0d2600ac1f9805d092a3a340e9806b00f214f40ea823b0426072c0058495097218442cd8bf28517370c6f98bae8017015424a83d901a22a2422f84b900161842123cdc31be62d82109c02b00ba01e424a82130a7908fe25a80648427125425c8c5b0c2108466e18df3176d0756347869307e63a3460d8be307b203440e58a8908be3a1a0e5c6550c921a720e3c1d300d6306c5c38be3033a031c1ec819f841a25744aa871708be1ff20c5c6ef015101e602a868f0d2600ac1f98e8d03a601ac03f80a500f2388409d851317e20f640688a8908be02a437587c30e0e1cac00382d1055e300a09dc68f0d260fcc54083d91c8d01e603c868f0d260fcc2518c1b17c62fa41c940a58d261a4417881c1014a04ec0b9851317e201845c84173950226a41ec82d3170104ee5f28b89186a06742898944814b306c5c38be3184a06741ec851312a901fe0008b6d16ca34f41c9405d805601fc09d805c813b05cc04e405d814a00ac60586930d1e0fcc5f083d91502144c02e8c14814b00ac03f813b0149061e24186b6813b00fc06f86911c5a087c04e4173855e0bb209dc05b007e037c3488181013b027403240f181e2061a07cc6930d220bc45c48b910a2626a4064c2af1c7d0296015807f1d1a1a4c34783f300b60174040c0d700aa074c03580810476032437587c30e0e1cac16082cf1c5a02940cc818b030e03d46ee40c9819230c45f68c5901a23ae2064c483015203540698be4814b035c3488e2d02e60276229847681031a3c2af8c1b17c6309461083d90a261534573407f9d1a074c035800116d22dcc5b58b6d00aa0354241823b01521bac3e187070e560b0416782d305a22d745b38071008e01fc6c680d916be02440788199030d01fe34780cb00bb12841f4402b805602cc05c81c700ba2f445e98bcb00de0154183807f05422f7416f8e4f0592122c5e48b7f059e00dc01980c50d3e0cda03fcbcb060e01545e9806f038e02ec05c80b30132185c5ea858f0906020472782cd16fe08d403f408197a602645ea8483017202ec30b858f179600045b181c7015a02cc32a86510ca6029406480d316fe2f1c01f808103be0272052c30700aa368a02ec05d1bad027610881b500ca0ab4086843104a200a2040c0bb0172185404c821280ff0324252405d80fe01740cf802b017202cc3288649014a078c04082df1c9e0b34013809d027601ac0008b6916f6) (ReplayFast.packedGroup 6 0x18045458a870b7218d203cc0d1018a2e2202dc00300561a3c34983f3054e3a8c0008b6d00fe016c18e84a10d7618543128b788057000c00080790056000c1528ea300022dec5b585d5050100ae001830f0056128430a8627054a01ee0008b788057000c000802b054a2dba03cc2a516e100ae001802b054a033a015c00301320a940654011893e315a004c0751a4d000e001800116c60ae45ed400780861162001c0030002381a001c06b005600040e98e8d0006001c03d81e31a6e00245b88c0f185e31546268055090e035430d80a90dd21f0439d87730022060406f8229046238a42a0809c8023396c61740098056000c003807b03c634dc0088079012e122c34786910c723a340e9806b000200245b488651822037c0c0861b045208c4714854100ca110c25787750eb61bcc41e8186801301ac0e9802b1d1a000c003807b1a6e1a3c34886390022078c03c848b0012025c04086930caa1944324809b01be060415782b9045216b40bb868d014206d41bd859d075d0286349869100ba0bd405e80a10a7e0ca42708dc30149026e69b80010caa19245b9861b01360e545b08383145d026e0f18df281031944324809b057216b40bb8b02801300ac001800700f6002469b868f0d2218e403c80610ca2192415c85ad02ee020204ec065088612ba008c68f0d2234dc31c8e8d03a601ac328864907ae0044245809701360ae42d68177013902966f98bc2813b3964715409b80022da46cc8b7300aa02a430d8daa812f000471140818a1e0ff2030c00116d62dcc2ea8e0080230f5c69b81e300022dec61c8c1918ba037c157848301aa301c0088061172a0b3c1688e2d1852088c040853c812b0004060407b800601e406782b90d3e319203cc00116f60ae46344011980e031c16b806080170b444d44007800600ac34986550c921a3c1f980070016303c6178beb07b2367c62881ed072a03c45dd400b800e00ac00581ed0021018660c80551b5d004632a8649072a1a3c34983f30135002e015800300f22d1a003c68f0d2600ac1f980031d1a074c0358001000e2dc46078c2f18aa2fac02a83d901a2002c6cf8c510022018429e8561012a1c5c3ce86ef0e8202a42ff879a80c3120404e4011985e2fac068806b0d262e340e0805d033a02f44ae853d0c0e1504425400b985e2fac1ec800116e23154347869307e61a44190800b00e2035c5448011017e17cc24986391515001e347869300560fcc001800700c201e403d80970002392204dc50f08cd025e74681d300d6000434783d901a2025c60c8b690d7e127429e8561012a1c5c3ce86ef0152014c6f98bb2812f03441ec81d300d61a3c02a8097091602a437487c10e22026c04e853d012a158204ec05500ea02f416482cf1b5d026e0e9806b01a2015424583d90002026c29f84e1048d026e03a8001017a124c16482cf0d8d025e02a80d107b2074c03580010d1e2dec040853d0a7e13842b080950e2a1ec437e8e7701ea072204ac54101ae00fc1078153047d020602a8075017a16a416482cf1b4d01ee28e8e8d0d26070402e80bd0a7a14fc2a084e100f62f845fa87131702031c145407b83a601ac1ec80d100f62e140ce87e7033d01ee0e9806b00aa067c0ce8b950916370c3658b7c80f300ac00180cf1c8e1a3c34983f30a1e0e4a030ce8d03a6302c5f282891872015434f8c3500c2127429f84e100f237cc5db8eb701ea375409f407980ea08d411b82cb05c62fea030cb89018a017405e853f09c2084202ec0750d261a446fc82c8800f1a3c349802b07e6000c1908009000e016c02e807101ae127405f405d8056000c347869307e600240e0805d0d220bc4287817280bb3a346048be3170e01541ec819d038e14544aa405b80022dec5b58b650baa354a003c02b00061a3c34983f3001201fc02d8079000d016e052807f1d1a020404b8c148013026c140400380121a44015800300ea0c64166805b046a009c74686550c921a3c32980bb03be078c30b8615072a163c02e85b90c7a13cc699405d83c6077c0008b691a7a2ddc5b0805504160a1c07a83830435002634886930056000c03a831905920b3412082f500b60364004405b80060c6403a82cd046a0b24167802b1d1a074c035805b181e30bc5f5805507b203446d78c490279016e347802b0d22000c03a831905920b3411a802700320b3c746805b015a02ec30b86150b1e186402e81ed00c201ec2dc863d08ae34cc03284e102a6305c0e98055050e1c9c38f877f0f821c0439d833307b208f45d7407b80022da45b2860d00aa0f6462440618b1e08d401380191d1a074c000868f0d222db46058bb71d6e16e402a80f5051a18f439384571a661dfc03284e10e02054c09c405d815a1a3c34983f3004e006474681d300d61a440f8806100ba16e431e84571a660504032405d80022ddc244805c80c3009c000868f0d222db461a85b90a2618f423381471a65016e348869300ea0c6416482cd04820bd41678e8d03a601ac000813d00b6128405f80d700ba2db202dce8d03a601ac02d805d01ae002202ec00116d22d94306805507b236ba02dc0010d1e2db45f28c3501ae144c05f84950abe1434618400383a600ac32a8649000602e405d86170b1e016c6078c1f00ba077c0f183951776029c628405d983e08ec02a8c2f17d60f640688c4880b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1362204c5730cf61972008c2f90662004474b41e583ca040c0a84393892e0e4a202cd670ebd100e04781c487fb15942be43f18be61a8a1f5c4d707d3195c2c343cb8d52086a1c9c40708750e2e32684d6870f190c2c0438582960daa1c0c1f30ab90d3620e84de8673190c2bd43378b82161a199c4cb09b50c86356869a86371ab425f8560862b0d5c1e1838a861f132c26c430b8852137a183c41f09bd0c0e10f855a860310a42c5409b81fa026a17bc5f30bb90bbe33e814309e50bae031845a85c70c5c1e842d985b20db216fc5710ade00a216cc6410d0d0b3618a83de859704ac1bd42c986560b62163c42909ad0b16037806d056d0b061928796857f0c9434342b78ace177a156c3171cf50a9603880d9017d0a8634c8476853b390c761422b81ce08aa14dc5ed08f90a4e05880af0c290426084809a851b023c0e0428b8b46169c32e42898aee1972143c40b08121972142c3f107d61a6a140c4cb09ad091e0f083d0847f1274220423d88a210ea11dc175025d08d6318862d0d3508ce2b285808457154c117421b8bca1a6a10bc1ef042d08662658d82842f0c7c6a14213892210e2108c36b0e8e1d741ee420f8c5e18ac34d420d815e02b41e8420b82ee37ba104c117001f003c06241f1848609fa0f6c0cf0e8907ae248844080af12d402b41d583d6377a0e9c2ef0d320baa0e5c1b9012107260b883de838f1014201865c835b1d3c3a2419f80aa12920cdcd4b09e500b6034802c832f0c04704405f80a2017a0c6c06b031904fe029813e832b01bc23141918f721e3a0c4c7b90ea5061e3dc878483031f1438740c18f6203020bcc7b10e3505de3e08d1082e71f043b641718eca1d8a0a5c7650e9905063b28738827b1e9c3cc413b8f4e1e4209cc7a70f0d033e3e480ce826f1f243c941358f921e2a07cc75b0ed103d63bf871c81931e7406440f18f3a1df2077c7c30e3103b63d78646819f1eac32340cb8ef6146a064c7770991004e3648012818b1b0400940c18d7a004a054cdeb1bd1029e35485ca814b01d416640a180ea0b2204ec075059502460388090813701cc0c840998002389a04bc6730b6d02562038d48810700045ba408180022db203fc00116d501f60008b5c80f300045b740618bd21a6a02ec1df02e2377a02dc7a70e6d015e356863c806b0ec41764033876a17b4176402f8d5600ae33a868c80233844395400d8d620ec468e400b83c614fa002c4b708ed000e00280031b6e00040058b71187a30bc5dd82a7055e3a340298c0f17fe0e0c11b82850e4e1dfc373800d03ba06b46e58b8d033201a406382d7006e01f2006c003000a002c0008b71054e303c61e8db717760e0c32a8649072a30bc349868f07e62fac1ec8a1e8017061408a8db700e61a4c32a86490d2200cc15382b9055e0e54008800b03ba06b40c08dcb05ea06640d58e7906f600bc5e1800d1c7e00ac1eb82231a9e01bc0eb80351b5e1204244845f0a7a30541c1899a806b031c5c9402b8c921a3c34683ae801b00bc008806f18162e845c48bfb18363adc01c82d5046e0a14393877f0dce020a005cc450d1e1a4c1f98db7002219543248395006601bc0c281151d1a119c22f8461006a075c02d80b9015a002c5f28be117be0e0c2c88ed10e4e1dfc37886c50152031c40980ef0019002e0eb8e8d1b6e00440058e6f005603441ec80a91b5e1ba416787c11cf238b4388819900ad002e03c805d00160f6471f8dae80172e245fd8c1b05aa002a02dcdb700223a3401a8073032e03b407e805b17c22f7c5cc8383046e00e414280131bda1c9a02dc073032e03f46e5819903ae3a346db8011005603441ec80a91b5e1ba416787c11cf21c4402bc20902aa2e6c1688b9e805700446058ba117f63adc11b8dd5005500d66db8baf176e2ec40e680d107b236bc16782d11cf22ed2019c06f030a04546db80010d261a3c5b78b6d16c200d417e805303ae0fcc3068b6500660f6473c82cf1b5e117c1c9403580de07746e581ab033206b46db800116da2d847298b5d16be0bf402981d7006a015c03e86e10f861bac0c380a916e6122469b8b7680af000416782d31cf22daa019c06f1b6e00045b6860d16c22d9402981d707b200cc5af80ef02aa015c0f48b77091202a437486ed0f821ec438886fd041e04d409b837d0a3e119a02bc0011b6e2d84029806f1b96066410487150e2e1ec43ce86fd0dde04dc05484e10902122429f8b76806700045b58b6d0d261a4473780fd16ba0bc46c982d3137207a42858b76805703bc0aa8134800b0a8c002400d8072004a002c003000a07746e581ab0ca61362002c001001a000c15980048023014c02a8bb2800b061408a8db700e600045b48b7116ca2d8402a830700de07341c1800516f6122c2ea8b6b1cf20b7c72782cf16ce2d74062800b806e00ca002c06f00aa0004189809916e6015c24180a90dda1ec43918005051a08d411d82cd16d5001618980010b1e184c3138b78800700040018005054e2d8a002c003000200ac00182a700fe016c00880031d46000403080051c0a00045b686930d222d9c176800a800b000469e8233000901860008b6d16e21a3c3488b7b012a34dc31c806080ff000c7518dba80b70a8c0014011802238d4001402b854e2dba008c68f0d2600ac1f980030d22016c6178beb07b22a240088c550be6) (q (ReplayFast.packedGroup 6 0xbdc28586ba9077117c1e748378bf21872414c3cf0f66345c2858790904b16b424f8438903b17a42c848138a521a82408cd8109b9203626582c68c7f17cc2ec863f0d45200e13089d8870b197c1c242118656096410847578eae0dc21c2c3cf1a4a1ed432186b486df09641b7810f070a160e20684de870b096423385830c820e12022c04501211e6640185190f31200e59e851712f91ff609184de8ff3268c28d888e8fcf0f0c74047d5822607f439247c98a52148459847c7811610ac23f47c58f8a249428b8a128f8b145428c89228f872ba428a8af08f83103423247b99a461a0a3b7c6ff0edd1ec60878d6c8f5f15c413385888b5f178c2b685af0b0d1eb633c865c88c71e1c23147ab8a9a0dc20cfc0d1033d1e9e1e18d150e821ecc2a38d171af11e8e027804b09b91b3636686848f3b17bc19186388f370f0c108446588ca172a3bdc3230ef51e6628a89768f271f2c3c8c6010cce1a82361c3570d851e3e27d86870f7604ec2ca478d8aca1984692478b89721cc239cc5ef0e7218e23c3c52506e11e16754863c8f07170c31e477f817208a2369c6d31a29184e1a886128efb12e42af477b83e60f8a3bbc4b90c651dd633086848ee709643b8c35706d51dbe2b586010bb1126e1ab849a8e4b0f0c392449b84a60daa247c48f093618e23b6c49b0c2d07260e487d08da70d5c369476b863e18e23b4c46d091e135c3b3c4cd1d851d9627d88de8ec7123c260475b81623b0a38dc3b10e351c7638e86868eaf361c34447559d86123c23f4753840621ea3a6c1fd0e810afe32f82be8e871e5c0c385ca8e830f0c22a473f8046009405280bd1d851cae05c80bb0e551cf60f383d08e771aac34d44d189a200a239cc32307c51cde75086868e631ab42ac472f8cd60f0c351472b814a1bee0138ec28b53198437d85a88e531c7c386c70d0f99164620f85908e4f1b4c34447258e9235b2391c49b0c291bfe32f86ff0f2d1c863d0861c8e3f199c2fc86a08e3b1b043da446988d21a1a2f0c56b0c02178238dc34305e91c6625a85588e2f16d42c447158be63612389c14b06d91b1e3638d148e23052c6b6470f827a1f3c351470d864a0f3a240c5f909011c2e3da83ce858309c42c6418385820bda031c06303050d161a282f48dc3199c370448387ee120a383c0371bf9124e018849284570f0c6bc40c383c608aa016c0c3005900060008d468e0701ac0378e148e0307a4085459b876a166a16dc25905b51bfe19286848dfb03ec18741cb81b2072a37dc2c10d0d1be60f7853c8deb19f433d843c89df13bc6c846f38cba071c378c57500511bbe1ff82128c271abc31c410b8216364a081c1030721184630880bd0c251776024809084c319842b285dd0d0905e6371817904c11bb6087830e85873a5c39882c28dd70cac1f141b983721a6a374c4290b0e1b9e32b84dc8dcb1a5423f46e18bf2165236fc5f90786120236cce4b01011b5e23483ce866b0cd4077c0ef0e791b2e33286c99c2e35b2363c7b50d8b1d1c6b646c38d06033c3d946c18e8e0dc2273c6450c82139a35fc15b19491af62ee86888d77197c35042378bda023c23f419f846e067a35bc2b50c711ad63a3836a8d3b15942bd458384b2160a108c357042107b60f6836a87fb0e141fe46719c1e0cd2323c3bd072918ee1ee863782e21f42201c3b90805067e17d819e81af195c32d8250807f00fc06b80648c63006c01080270c5f344c26d4483890618b60ca84110ece1dc2315c6370d2a18ea313c2cd0d1118961dc81c1038a03f46c9462188ba1762306c6ad0c0f12e42b045dd8f6a34842bd45d7899619f432e41eb83d6116a2e5c5670af516de33e84f286df16dc09c857d0c7e190c3428d8706dd16de3a587bb06de190434245918ada164219cc33906d916ce1b0811f06f516a62f8856b0bb1109e1dc85ed011e0bc220ac415084e00a22d3c3c307bd16860c387a28b3b159c2be8385870a1e222cdc07100ea17ac13d82f28b2709b40e945918b66161a2bbcd170d45154e13a85888a5b1794296454d8afa149609c874a82a30eac42188110cca0544286c7b50d0905460a887f90756210c408850d0fca1d1c1d483a30faa200c28dc35702260db2286c5130a1a20bc129851b021e0de4401835706de052c3df8d2f07521f5228dc3b105ab01c403981c282a30eac421815105aa2042289c3b300e201cc29242d58cca01dc00e801500ea0ea41d187d510060d5c28d812f0fca044c1b687450ef220a4187882509fe04cc26284e91942328c28982d48a37200c1ab87d500e201cc1d984ad044620bc69787b50e8e146c1b642d580e201cc64282d305aa32a41558ca68a5b01dc03884b908f514ae2b3857c8a4f02d4059807707aa000a292c2230381146e08781c28a1f19c4381450d876601c403a807303a60fb40e04175876a05d2278c5e705e105d613682f282a302cc00e815102ea0c3a271cd690f991326260847a82eb00740598175029112be25a8560895b01c403981c0894b108c140424f8a2e20a2126c24d049e1972161c06d05f20b0a11ec3ff0479124e11b825e8903199c351446b81ca078c05f44698f8e1eca233c58308cb348c34244638ace1602230c2c10bb5117e30f84598d9e1eea22ac2cd1a29114e22584471979045e1ff84d6807700ec08b445180ea0c5c05f440b8cb6) (ReplayFast.packedGroup 6 0x1ad25f1c6651c2e1dc25f0c64306d518ce111855c8b131994166425f84be18ca250c67b072910b62b585f1085911ae1918bba866316d42b685e91b350be613885eb0b11097e250846a84730d641b640ef819a0be411c803105a20cc4077825e88031d2420080028477132c18784d7009a08ea177c4cb05dd2f7e32f846497bb0c3c5edc04d09ad2f662f985da97af17a42c64637897211da18cc31901491166248843e85af18dc2d340e78ab2039c2ae417988b2188a01bc03705ae05e40634bd5863e185207fc0ff025d2f4e1d981c0889f113c377423b81f608ea5e8c06d00d63222008c23905a20042173c97b10f2081c4ad42e185ce0b841284717892e101c220438d8ada1c5a02ac05300aa0e3201ac5e700692f3e07d814c8ce30334338805e809f013c13f42bf89ee0afa22ac50508a92f3625f87308a1317cc284852a8b4318742d0857a8f9f04ec3e743c983b60f2406a84851b5d2eee2b38139027a2eec2be438f8be60e3c1f9832310752f2e02786be835b19ac0d644e38cd6138c6bc4bc983ba0a9236dc0510db52f1e33484e31d01165e1e186d685070a0c2cb4bc58d020eba5e1c5450c392f062118336977f1abc10d4bbd8c3e116622c868497772d1c12982bd05d916462f1859097730934052429b811e0a6a383c6b11b990c062f48300818f031c3834b2d8bd62cb25dbcd5500052ed602080648b0f161c3d7841497670ed468e4bb1876a1a6a5d7c3b91a390b36166868487c30cac1f04bad8226362a235c31308d5154e2b685528f0b02e405d86148edb10a42f186ad09721e1431985af0eda11da3edc7db0bc6170c3d784290832161c32b84dd023a00a403bc07100ee11f25d5c14512ef063c279484d853e0e52412c67b052a209220cc56f08311f6e2f1842f12ed1f5e3ed85010a0a1f5a3edc7db0a0e21325d4c3b3044607125d3c51d0ab92e960f783d0967f0b540918858965b15c413485888f93183c052458183ba364a19ec7c9165a2cfa0dec2f305ea0cf4052411b8246087c2ae81bd0e021362040c3b7038a070408d8ba480ff132c2c0407d810201fc03e4631883618c25d2c07300511afe03b86be97470f0c4ca4ba18cf202525cfc30d01412e7633c8438871f0ef468d407f9b4a0e3c169807e81fb07040e28073173a03f472f804d00061afe200802882c3058465586bf18dd05860ab8c7302c232c20abc15502ae31da5cec0270046364c6f280bb0e933b0c00146178e920daa25dc0ad0975077e18f8616831f127421d410d831e06fc0ef810c862b19ac18a41ad8ee206b418a4b9b8cf62e5c32e4b8f971e2a3242dc3ff1731153e42d854e97330d7c1b08028972f0d8c1b28028965b148c5964b958b660dec1af802897272b343008ac89723344c014811d09b1239e047847a8a431484479852911cd2e3e1e18a30971706243e640ff81fe040432e4a598cbe2962386c357144d021604281c08d771c3435d4b89894607cc2b047ab84b21eaa14ec29d08f5221e44389bd0a0e2222443c4fb09fe221a0f6c66503d92e162618d7e8cf319e42d64a3d947a234c0998ae2836b107425a8d8309be13345c2869508fe11dc0da8d450ab52e162b08559036a351423c45df857a11742ef43d3815e02b41e94b8387fe10f25c0c5670bb104c63348130898b14a42624b7f8a3a08aa5bec3c307b9117e2f9845f1af913162628d6296f710341304b798be21652390c5cd0d191426690872081db0964335877316ba0d5c0a5850901d9029e33b80a696ef0cac31d4a598cd219ac52c429d89320a722ddc3c303921cba29fc6730d5616ea25dc0b10a7d12c625d84b1017d23fe47f84ff165d2dd627b850511d11bc632b86a5899a2092323c6790cba13a62b986f0800b179420e800482631de468b84c50a5213a435281310c8d212e206884a96e71c3440845818cf21bca234c65f08d10afe74082bf0f9907b612c81ed098609641ab836b0e9604e471e858096e3133426c4b6f89ee14144724b6d882e13725b5c26504e600a25b4c5e508fd2d9e06a80108e871d0c5a345778aee1a22161c2f905852d9606a861b05fe218a361c6650d851e7e34185779a4614aa299c5770f3d03c60c580f10a6507b61ab81ec96c70f0c52d4b618a5208aa5afc40d05012d761158d6f0ee11486290852311c91c3e3878b478ace176a5a2c35704b2167259ec51513f110166bb840506d92c36095834c960710743fe45258a4a1602535c6cf0ec1041e083814c942711746ca48298be620ea3b7c8290edd283622e840d08ed012602481c28a3f131428f8d6493bf17cc39749dd8656187a0cfc1cf033d276e2f9832b10750cde2f183368e5b08e4060872d1d2d27662f1858c937317cc30e49778b86118613b858c885b1184342408b8bd2006c045842d0ea924962b586010bb50e261ab86650711132602e8d3a816f01c403b80ab016e1322491c57104ce162a47ec11d09b92376332866313bd0fa626b869507d1236646c88a109fe283246cc50509ee22720f0c1e1037d219647e84f91659216e28284f70a02236242cc0ab016608c4256454f8a9e13fc2838b0c8a9f237427d88e68a97152c67d854f19b1152e2a5854919a91d563aa847c902317cc35d46a38cf60a542b685b50b5919162618645102118ee31d86a29097130c26b483d8be61ed43d987951a2e))) (q (q (ReplayFast.packedGroup 6 0x2dae1dc808f0bda0bd2589cccf070632c2110c5e71761021611080848093013402446e98982340a2fac5e90dd10fa62e2842307d21a32253c5f5094e1872588c64d1b2d2b1e6818cf90baa33b2555cea305d92996034806f191906766698c99033a332202bc5e700ad25de2f68c0c927f15840f185588e33360c38c84cd047d176e34287b50f2a2ef416885da8eeb19842f88775085a1e345de87bb00221b3c06a861c885b198421648ef8a0e13ec477493d9a2a346439744f989c2153c58e84f911c5227e35684b90c7a11ec06d85dc90cf196c26684cf16d60b2a0e4c1c909011f962a788f11622140c598465983d212646c980251d85193e32786590b59177623d85dd08ed1eb604785ed0ea91dae267812e8e4b133c46a46ed858e195c18046358a2e285a2ccc5171429157626584d70aba0bba2cbc9650a2e2c4a2aec3ff031d14d6265830f092b045c3e44491928e044c460423d8a3227a2061c3b901862faa0e9c271068e276431a8b2d092a11d40e940c389221a5c061823d127e0ed43768535061e132c14084c90a3a165a29ac9f30e4a35b40f987450aba345c5bf449181860ee461943d1927a145c532423d818600bc34b828116b614d42de823c84bf14dc5fb424f82ba31aa112c3d106221daa0a3c6970922363a073c8670a2e227a061c39f0772030c12787e481870e7407386970186158428e867d07720ed42658b65061e0a0411d8c0f172e34e45e883bd0dae2ac428b89508187051c11283b101ce08341dc80c30a6a147433e83b50d261a5c34c84cb16ca0c3c140823b181e103461a8599172e097c5e889770f5a2aac563826115812aae35d85f91296145c55547ad959e2b243d68ac2828f051c1dc83b1073a08a2073c3b9028e0ec434b839d01cd051e34b8537028e2f542ac4c358bae0ffc5cb493f87620ee449f8bdd8a2e2a024bbc64b0996129416f80fb12ed24765ee891c9867289428b892a9863098c137802897bb145c4fc40e781ce08a42ae45998b3208f25eac4cb1a76135a5d3c1f3174d0b661ef875d0ebe1d1c19282d8832f338c0cb8cec97a31a4c2d2839492fb171c17c4905840e07f44a348d5811a04ba3a9c75315ea25f40fe890290fb241446a820310f90c6632c864f0caa196c1268ea3063216b23e4c119024a00a23c1c5cd0f9112562f1878281d303a424a46338d6218ca160c5ed058109e61da827880fb37d403e46378bca18da01ac34b00692dbe0348bd096cb132c5ee4721893e35545ea8002837b179c0de46a98d521c82243c48716c92196331878e81fb1a4c07e44c58cd213120accb6f10c9055e0ac81568ddf0254377847a985f012c6bd445788ae20260bf88089857158434a8476985304a408e84e8883f17a425a841f08ed1d4e3a981ff040e25723a9c75311a517f6093830e864f0c9c2fe861e984f0c8c311c4a30c4530962f38d2c984710a43fe4c138266304a610c241063130762de8d5c882b172420a456d8ada0c02160c41f0b920b025f0c5c918392d6e18784cb0992135a5acc4cd181e2db23bec6ad0ef916be21485ae96af1734017483b8aca16523e7c25907f913062608b590c022d6a260c5f30bf22d5a24ac4950981074e18c81d28f5b159438f87cf0dc114ce299861c8b4317e42d0425f84be18f2264c559099215721b3c56d0f590396072823082db17e441d405384b234843a38be10af90146029805102d9092612483668f931aa43e44c1d883e2f5a143c28708711dfe057877e983717cc5a34c019526081c53e422f815602cc11744d1820213425cac2df04f630023d7c3b504f62e52006c6490019161e2f2832088c3132c2668824882b161c3d782df082a118260cc7711ade1cba60bc42b09b930560fe862698271a240b486d10f7930461a385e714d712e431e43e186560f84535861e981f009400d812e981b12d423f4c0b938214544df45a18aca1682604c3571759301e2f8861c980737ac1e844db8846136c32b8336980317ac2c542cb876e0b2a068c0d110c509e613c812d06f52ffe34a8bfd88ee11f406e809091cf17b4473438d8bd609c41c64177890a076c0bb4bfb914e0f0c45c46dd87660fca07ac0f50db916ae0748bfa8b4b16942d5865c97f70c4c733462980360192260c62909812fe62038d328ecf12643b3409b89b235c404d4be58bce0d1c5f24a87950a0f0c5144a2b950e0f0c5154ba3974626920b2c15f02ca059c64f4bf7828e16da0c9c19307bd214e1e18a269013038c5da480787862882278c1fd0b7509fe26587ac803f005400f827f17ea13c22a9c5e90aa51fb62f48bf682eb01c403a8174810301c40108015003e214c40380810fd614543f64807900e145429688088fdb14b43f648538a32145c296885297a701c40398bd297ef10a403b4bf5802a007c5fa44f1877213c216ac3b702560b5216bc2d704552fd61a3827e97e71a5c42c47c9868e18d2278c07100ea13c20a8c39b02a1006614a83470bce16e415d839d007e0bd40e986970c7a18d407187c900320192373c4290dce0c02389c5cb08ca1e24320871297e3198c3dcc7b90b952fbe2f9865f0d06117c23587ba97d72fac5f6caa70a3225125f5c5170a2a251a5f4c123080509a62b8826906012f9e2148769846e1da414d4be5876a09b4176411186b604441b646b588ba2e021c3cd21070e) (ReplayFast.packedGroup 6 0x1a0400d82310daa318c2dc831a865b145c530431b8cbe0cb434187bf02e21ed43ca86ad0bca1ddc44f86070bde1174191831b150a2e04544431b87c6117c1ee423198c61ab425f831b0ab22c7c005401b8d5a35d41e68d550006006a040c0b506d2020462d86b9016a16e411883cd045a33fc66f8bfb01ee07fc0fe8a828463329c2a74081815602cc11880808d7302d42dc84330d021b5435c886688bf117c5fd486789960da4630830f09ae2f6c08f812b045a020466946b9879a10cc26587d70a0e0c3c26b8bdb17f6047c6228cd287b3337c1ec8cfe898f131c35c40b5816a197c34287b51a422b044a782d50256219c26e840d0b962b2a4a7c94f0a2e2aba22dc5bf08b509ce55c8519129d0996132827306f23152447cc0d08260b2a05ac397074a02d45ba8cc88c370f0c30d8d0f123230544474cc98d02067c19683a3002228b432f86830f7e05c45448cc91361117e0fe80f6865b13ec28388bc816b17f405a40119afa1ed43ca865f0e2a17cc22f8a8717462d1c196879f0656004205acb7509960c3c5b284d7023e10d421b83a3079a100466980ab016a01941a9837506f216946a682ba99a7216c3234b6d926a145c52e499d9226145c4d44911922214644ce435f86be0d841ba8c1716da00a2664c32b16f9186e5be861b12792dd658685bf17d6116e25a841d08b63554730847891ff2dd447f427d8be624f2135c12b181a137413e826a997b05345e784cf09b129b65368519127532de49385191431235620e85ed1b060d3426684cf11aa1d524ecc42313b12aae55582ba94ab198452a48fd8cae23f416f4c6b843231aa209c42508262e62655c6d313f532a60fe88ae994f35540024ca588522f5a651c3b50bce2f9413683471a1a0bd415d83a5007d2956331866514a9126e24d8b6a990b24dc430c51914d1074e2f381d284d709ac68945758522344a205c12b0c62102c26c84cf1a6115ce13f85750ae5217e34086d481a329d442f8861059e0342110c22117ca0f6c00145378a6e2d6a3d3c9590f4e25e25d4c51915e10f563c283d48c130f0c1f8446988ea03f464241cf9ad611d45d440d1878624f423486091a2a1efc0b8893d091a1d045be81cf01a1328627485ac993f134c4804c9984ea1bb21f5c5e907d5323621184d717ae1334133c4cf04cd10562fa811d082907ae0f58c89899a135a642c6b11a5109de38b847684cf09dc13380288ae315bc2b88a6a98f70edc1904bab94d61eba579c4cb04bd183e21187fc853319ec30782990b59240633e8baa85cf0b9c0fe8203120112f628c8af287d710a41f544b38ae21f2205fc4bd096602fa310c7770bca188444f4c118d5a3042637c6ad023531ae38b80048c4317bc310400980120942634cbdb0051319e06182f28ae7195c2b98a6b09b1319627f8507151d29ae0968a6a892b316424a84d898b3133468987c90856137a5edcbdb09b10e061c083de8eef1ab42f28776978f1ab43034057868e015a58ec517164923ce28b88f2962f300c3a44a918cae30a426c4a6b823e00a2510c96f0a2e2c9a3cec9590a2e2ba236bc11d0c5d0afe15f8ade8bff1cbc3ce8b7c88ab1ec4187419f8daa17fc36a86d7033e1b5422a86d7963a145458b44558daa11542ff46d58726313a303c5e514d50e4e1c984c99526145454843938726067e0cf86af0446181a22acbc7033d0e4e0cf8807144229f41c98a93057e2a3c6b988bb180211521c9ca7d0cca1ab408d88bb0dae13fc54784cb1aea0c3c14089e3021e13241ab836d0a3a1b543a2419b833610d41c946d78e8211a40f986d6851b0ee41464bc78d5a046c411cc63075d1b5e28e877c8bff25a428b8b168b1304cc5e3419f833e2a721c4c1330a52138a0cfcc4f18b2067c54a89e306de0e1435a89a6833f316454a83cf0f661d3c68b88071536208c51089e314fa346c332838507121b5c24085890d9a17fc0cf4c6385aa316e0958c5a98b331646274c5f8be62a6262cca210cca316454a46dd8d62088c36e4c598256102c26f825318b111ae2f9846a900f201c53e4c5d996e31ec0ad8cd694071464501401b8036161a62dc86709b107b62b381ec98b310342334c578996191a62acd1309b1314e0fe86ea98a3250428c8a92948724bc28b8a42989f250428b8a90833b0cac0ce434186760d0218ec0af063a313603282ba963f02c405d82288b0316040e14a0984a61dea4ffca09113613fc4ff48df963e237c27f8b0e9897105c0144c27984e08da624c7711ada094c087877a8c8b103432286c296172c5c46d84ff1615311e1268c3e8ef7100c3bd8b6a8aef15dc4f74c3f877230fa230c65708c10d3e32d828683c3079c0f0411b8236048c10f84df08ea1582051c34f01451ad61298c468bbb17bc35a41218242100a14ec2530e35072e1cf8a20803712e42f2878b0ac20a7406c81cb0bba006c6a24c4786862daa4dfc36f137d310610f8402987f17b404782f288d71b3c235861e987b023c0e147838bce1e0a06dc0db06a51f963d089dc89f313e43f245818b0207120dec08f0806070c0de80230b0130ee2b58b7898731ac46b54c1389fe304a61bc2530da52fde5fb837a981b04ac606440b8256102c1654c3588160dea619c5f113b930361658bf78cb613725eac5eb1a592f4609584de976319845d84bbd868e2daa5d8c5f11779)) (q (ReplayFast.packedGroup 6 0x9b42d9814d03f208140fd895911a204cc5d4826d076a0da41108c35196a2bf4087842d176203bc0b541fb84da0ed42218a550d061ed43ca8d210a56172c162840d007a130c0fd886d0a32233a0fdc6830f7604ec25e82830f7a1b443d98779041e1fe40fac133182605ac0fa81fb0db5083e1078956898708843ba8a8a840b254c56f82050a322b72102c2210eea2b920fcc26d076a295434187bb02760a0c1e084bd0692230c2d9814d0d061ef43688133088630d465a810f182605ac0fe81f9040a00c43f786da869329541a444bd8ad6180c2ca43498d061ed469085cb081a135c2618349089b22fc28b886a850715ac302828287832a7c28b8942877f235406843358b0629545628335157a1a0c3da8d210b96103426b84c3069221e428b88f686931a0c3d98779026613aa19acae112e21d34475432794a60dbc4cc43218b32172a0a7c35f13c903460688681104504365b8843c820b05340a781050219034634080d1075d0bee21485c317ad0b9e0d186ea84b7170c3b640d19932034212ac3010fda15c4373420f8a3e2552068cbeb01a2160c52a86830f6a1e541078a2d04aa1ab412d8a33147228ec51a85670f1e17bc25c85e50d6e188212dca550d0628b449587bf02e21ed43ca8d2104b6217c2b586ad05ce22c452984b90bca07f439c886485cf172c20688a70d5a07f41f183230972179431b85dd0c71096e4598a2b1829095652a86830f7604ec433825504b628ec44f8a3e84b7295434187bb02761efc0b8851704b6227c531425b934222cc6298a7884ab24ec4988645126d083e0688583041e09545ee825a84ab217c12d82550e9a230a12aca550d061ed43de86d10f7e05c412d87951a4214ac2078517117e0b140fe8c1507c601441e083bf04aa2e8a12dc94b10be15ac4a1860110c9095619482d1056e2d1c2458348841f03442c18a550d061ecc3bc820f04aa2b8c5808afb147a098427684eb081a147426187150efa363426e4255929a231c52a86830f661de40fe8ac5157e2a94130813318261034275810f09861372107c0d10b06295434187bf02e21eec367885f041e095412d81fd13621bac565425b8c36242a12ac7bb02762c0457d86e1160d083e34187bf02e21ecc3bc87bb0d9e1ed4690895d131221ec3f887f3130e25cc4c189190dd60c9c6b085650f1a04cc432840f04aa096c0fc84eb0bf6131a068c5830d02034410785c319460eba107c681075e03441a385e70b06295434187b50f2a0da41368ca317ca0ed415e8d0d05ea00fc17d822101060b9c107892510c1083e4988935125e19e415b840d08ba083c23b42e781a2088413683b50b6605342c18a550d061ed43ca8be5057a0d1c1b48d0d05f624943d98d17064208b425e82e71626189a190c97b12e21f9c4ad42218bce09b41a383b505ea1ab419083cd0006088422642fb8bce0bd401f8619059e16341168753199a33446678c7705f6124c06683348b1b179c1908c050b0b0f3403c442f92be081c4bf40d18d020ebc06885830d0209c42c6859b0cfe19b420d842f0b0a1ae45cc84d50cba0ae4041466d876a16cc336812d17ed16362cd85eb08322cb42c6842f1755034634083af0b06295434187bb027603443d7886794ea29c4539864514a51ebe52a86830f7604ec3da8d2110ce29dc53d86e18aca1b82068c26d0b06295434187b51a4203443d78867924e172a3d7c6810ba60ed42d9814d198229543418a3d10ce1ebc099890904c2249e2068c890879034652a86830f7604ec55f80d115f223be57e864515bd034613e80d0913f17c441d486796aa242c4c48b3904c207f42068c130ff3043c5fb47af8f66345c36f8b3683a7170c0e941bd877206f2042c3b1010909ae16a826a8e4317044ec453795e614da205c2d50815015e2e780568e2b12e45b446d580d6299235cc59b0f5d1a963328c088137042c04d467989f62fc2336c59b172919163368c3a8c0f0dbc4ca45df8a56166620682530aa5160e00d8bc48ad329cc1b789a28aa730fc2ef829a881f103c2b4857a88bf117c28c8ca888bf24cc10388688707159c310435f8d121ed43a38d210ace19142e543458ff2246219dc5830b950c6e2cc892685ef141c27d88ec80370e9400d40898bda02241a24279822e29aa052c1fd0b4d006e1d1801a80ff0bd4179833b0149006e00d807f072e0f341da826d0b6617b40ba80f704f22edc62b407f8d0201fc2dc801b072e197c1c685bf033e09b415a86850f66345c17b88ef0a0e13ec5fd83f111d90bde1da865f0d0a1ed43ca803316d60bdc206835f15961ee418d42f7857a17b426b84cd05ee1174109847686bf17b41518bef150e1c5217bc2f715960adc18dc0d10f390bde17b82a3955a08c628b894c81ef196c1af407f8746006c07b82a30bda05d41da826d04620e5c1c686810daa16cc03f8bf7025a0dd4274831b09960e0c323431b89ae193435242a384da3a8c151803280ff17b40ba83b504da16cc1cb838d081a105c2158b99005213a4148831b00fe0e0e39086788637053432f831b0a0e13ec474846511d90c6e1e68cc119ce33fc1c18a870f7228b2118c5e7068e2aac01f82f481ef0e8c00d86810bda02d407b8ca70d6503de5d986531b0502d620e84b51aaa11da00dc01b0b6a154a00dc397074a006a040c51901ed006e1d18081016a) (ReplayFast.packedGroup 6 0x291a01dc4ff0a0e141401d80c9836a290202ac10f081a1c4a01dca6714a22914219828116f629a200dc77104a62f82009c0050192004c01d880d00aa326400d40558cca1a143da87470846135c1838101099a039c3f682208077004c064800508160cec0da880d0037006c01ccbe304a61bb200dc89d09f6226a009c0c90cca1a143da8d210026132c26b840d0b96230a009c0c9000a03e402a80050026032407c803b0072360c266834d025a107425a801b0e2e08fc5ff85588077199434287b50e8e067c27d80e7007621ba073c34d021e35b407340f981920014631833b036a03e43b288e881f3003c44b40c9819220340028c65000a004c27f8505019203e40fc86650d0a1efc0b887b50e8e0c1c211810f09ae35b432b8101099a0cdc0da81fb040a09540fe85170dd62caa12ac7e9044334c412a4205938e145c48a41fb92422844629899283f3203455041ed963a25b207cc0c9000a141c27f80f9094a29f207cc66515a20c1c0878adb0d0a1ed43a38d6d13ee318c28b89528193001428380c90432217a064c0050192318c27f83c08193199406486850f66345c3da87471a42001428380f905020c3c206810f0b9635b450284330e5e180450e40f9800a141c27f80130d0203e44de89ff03da2c3a07cc00501f213fc0da819e81f310b400240c593ee26dc5a28ade80ab0ce401dc6810a2e2c2c27d88e4802700ec00982048077004c01d886a807300e428c88f2807321d427b88708027015400285070026199406286850f66345c07c80390036088454d86df152d03e6002850710be086407c800509fe145c54f40f9800a13fc01d82191285031600980c501930014283885f0432001427f8a7e80ab0014282850709fe00ec02a83be818b09ec12a40558cca1a143df817100aa02944b2405584322a8201cc27b084619b2009c03b000a07ec0fc400f8cca1a143da87471ada2f8c01c87b30e9e0d5c02a87950ace0b142328257001e30b4088851707f2031400980c901f213ec20841f98cca1a143da8d2103f2235444d84fb113a0a04406845483f3199434287b51a420d5c6c4810f061e137c20685cb085207e219cc87109f621ba0fcc7470d0207e427d88d511bd07ee002850709fe00ec33286810d0a1ed43a381fb101a0b044ff851b12c107ee33286850f6a1d1c690819f05020c3c206810f0b9635b446a8a04833f199434287b50e8e07e4232840d09be043c6b681fa8077318c19c819f0881003e01c86850f6a1e542b382c508ca095c61680f307f2003c01d44418cca1a143df81710f66345c3da87471892110445187db0c122292220c6850f6a1e54220433b8cca1a143da8d210676228446c85010996226c26b842308ab10342e588a28677199434287b50e8e34846b6810f09be0c3c2a7833b084623fa220c56708ca1664692419f97ce00142838681085a06d40cf442d8a0a199434287b50e8e348421684cb061e135c087840d1ada172c50c442d8a0a13fc33286850f6a1d1c69088d9165e35b4087833a867310b444c83570cca2f9c19c88d0885b00142838665085a1f6c34286650f66345c1608ad7100e0fc2216c0050a0e1a040cf81b5077f00142828a8286731a143da856708ca212c61642fb83fa10ba068c2370d7e239a002c0d1000a28b2168cc2716d507d6206810f06710016002880d01a207d400286890f6a348413ac281081a172c5b641f5800a35d45e240d185a2006c13a80d103ea199434187b31a2e0bea1a4c987014a242217dcacb0dbe2b1213ac0d10cca1a0c3da87471a420014469834912ba146c4f7801b16020a04206869d19322bea0fac2750cca1a0c3d98d17000a07d43568b7f16b507d6068827503ea00146ba82d084eb0344168801b0cca1a0c3da8005077e09d417d43bf9602348457d8b5f0d390d2616880d100362c042058bd1066b2dec57d42d18cca034434187b50e8e0014141c45513dd07d63a9874081a30344406800483d727ec3b989ba81a32f1400d800501a234543da8d21050210342e5893d0c022af2068c01b000a034457c876f15d105ae049800281a3199434187b51a422d7c2e5400581a207ac0b58a2d02d607d45b681f5178a0a0c0b580d10b06295434187b51a42172c206800509ae133425a84411aaa0a8658f8c2a806712d426b869705421d9c2ac400594aa1a0c3da8d210a561efc0b887bb0d9e1e5464280331222117c61983e305a20adc22e800514d900ce1da82cf14aa1a0c3da8d210b961034295803d04a6110c3df81710f7a1b443ca87bb08be2fdc2f683e307be043c19182fd00662eec15e85f1056e19c422e816f000a22da190c56706410a0e0b58a1e841f24b428b8a3682d705ac0fac0d10d022c341d7414f9546172c0a7840d17a105ae068816b03d717242c1842303d60abc5eb416b81a2160c52a8335054605ac1a4879d0d061ed469085cb081a14ac01e8795058a1eec09d84bd0506110c3de86d109be32f40878775041e07d428b88cc841f21b44af8133041d0d264a9851715b505ae0b5858301a20cd41518a5507820d2434187bb0d9e32f41df851711ea32f409981fd182632c40d381a10efe2c7c6438bc9195d0efe48b8877186604cc4c2820f8b9e3302102c517117d07ee4908517141507e6507896f0a3623a20b5c58301a20cd415183bf14aa1a0c3de86d1076a)))) (q (q (q (ReplayFast.packedGroup 6 0x83e32d84cd14d60dea0cfc19f131507ee27c854f03f5082e42f88e281eb03d4249415b99be320c0ad8cc084030c7c1ea41fb83f6140c27a88f083f7241c27e8b3083d7241c0998a6e839b02f471d419f8a2e2d2a0cac5c9191905f616f8b970bad05e63f6842911f9011e02386e681bb12ec2ad40478fda10a42f486310eaa011c3178269012202c406e8ec31abd05ce356878b097218dc49f8db08243135c35684bf179a24fc277411b8a0e13ec47440d3896a0482065cd210f2a172c5068b808193197c2f985da814b032c0b98194806710242748b9a80272dac61f830d1771004615b8b4707ee122c316400f96d6109c11b88e704821cfc5e54005801e0044002832d127100160028c23000a0e94008800f0192001410f89ef17d215a2008c013000a0e94007800500220f3c3da8d211ae609d2008c011001e2db4002800f0192004452986630d0a1efc0b887bb0d9e206c40c8a390a82054c0cc8c6f036a081453a8a47133e1bac25389dd1a1e0cac2fb80d302361b32008c011050210345ef4011801e00cc05287b51a42172c20680c9000a080426f8123033e290c3038a2303f613ec00840338cbe003c0648005040a083c2f685670d0a119469287bb081a094c26f807709ae194c32b865b099a31643aa83cd02f200cc17282e91486094451184fb02fa0aa41ec8cf482f317b42c3846b145d048617585ed0b7e09da08dc1cd041503260078a250a2a289a052c6850cc60c9c46e400f81920014052800f13de199434287b50e8e1dc412983571b12043c37380c98236003c06489ef157e0dbc4d840c9801e0a8c0078665000a032434287b50f7e1d1c0b88c49074a27ba064c0051ae6003c332800515c605e457a821f02420324201417989ee003c0f58b070cca1a0c3da8747000a2c0c1d28ad513de12a40bc8323093507ae0028d73001e00145718c6f001e001457a84f702460e940de8c3713dd003e007880d000a003c0f585fd0cca1a143da874709961364140810f081a35b4232831a847f01d403882f28443159c2ef846483d7003c6b98004833f18346c687148243087c090414f858a2e0415b83050e59003e007811b874a001202ac81d0e2e107a007c00f00270314002400f8026001408d81eb029e0154007831b0cca1a143da87471ada043c1a6885f09f62882007c0050026046c0f5814f00aa054c00781f680ab199434287bb0d9e048c02a820509be217c20684fb08ca2cd44e585f313b9053e33286850f6a1d1c0a9814f033e0d340878d6d0f89053e33286850f66345c09184df081a119420e814e83d707ac08d801304fa199434287b31a2e2cd45b08b42840b048c62041eb800a046c33280130d0a1ed43a385670f7207ac20684df024609f40fd420189be0494091845b0e321c5c5ff41fb8c6a24a20fbc91b0a2e279a08dc01302361ab433286850f7e05c43d98d170bca12e42ff41eb9ada2e14361411b8236004c0028153194e067c0f58cb70cca1a143da87471ada07dc4bc81a30e8107de28c87a683d7054c0cf835f0f890796501891e833f199434287b31a2e053c00787c4829f053c5978501161d053e27d87e71631046e33280050d02048c08d8393029e13ec26f87c11545053e009800518de199434287b51a42053c0cf86650d0a1ecc68b87e71565067e1af812793d214544f3411b9606001207cc7ed04d231641634013800a004c062c5e90fda10a4163892318b10296093830a80171ab425f84af08ee1e2c24c800a802702940098005024e137c33280c4814b004c05240e78ace15ec42580ce814b1994052810f09be031620684650f39029633286850f6a1d1c6b6891c80270014611801280c71a5c08d4013800a0e9400280130246015462080c500c613ec42f40638cca048c34187b50f7634843a3813b1ae231bc26f840d0b9621244fe8afd15d223bc1ab836b15f2094c62c829101ae0af441e4055843e018c0f281bf0d2e12ba009c665000a015456980130a19015600280550246029421486e704d6094c65540a5824610a4373826b04a61b4c59e40558cca1a0c3da87950e8e348402a8af10ace172c295840d04a630342a981ea80ab015454382be80ab19941af879f08ca094c2068515181a27e2009c7fd081a34842e5860f0f850016002801300aa22d427f850714ae292c1408433094a103453b826114e5015605284e10cca004c02a88d30d0a1efc0b887b31a2e1ed43a387dd0fbe0014073887b01f215042d3872f04562df40fb8201091a0bfc28b80f081f3240c280821911c1039e6318282814b1994009805511a61a143d98d1711da2d8447c405581ce015400285070026199407c86850f7e05c40cf80a512cd067e140840d0cca1a143df8171086612941a48261014a260a07cc01315aa10cc1408b01094a0cd2073c055002619942658c6309b203264f7810f0d91015600284ff002619943408ae30d0a1efc0b88823014a25ca01dc5171651004e009880d0191004e009803b1162032407384cb18c60c3c26b805511290326009803b0192039e43485171159032601d8013000a22ac27b88af09f606d4454403b8076001400980e7101a0322073c03b000a141c00980e7019313fc4988517149d00ee002801309fe141c282803b01f2203406440f994a21294522403b800a004c283803b01cf0a042068bdf0432) (ReplayFast.packedGroup 6 0x187430f845d09460c8c23b869507e5021e0718086806b00d4002419f896a10742ac84d709be15843b38d8d08f105ae2f780ca806b197c0d08465081a067c1d883cf0f7617b4235803504e60ec43588d1f09ad00d61e787b51a4206842958253033e0ec42f687950f761abc1a5803517760af42f782b708ba05ac10d41a180121e644f7894d033e0ec41e787b50e8e1ac428b8a611ada068408a8d1c833f00241eb81cf033e145c06489d303d70f3c3da8d210a56159c3dd86cf0f2a26cc4c785f310522f6412b8b670c3903261e787b51a420dbc4f785670a5603244f8419f8012067a0e7c009039d048620e8120839f073c0cf81eb0a3226aa0f5c36f0479073e2f284b9039e17bc30941cf897217941e787b50e8e1aec065851d13de1df41b782270689067e489836f12350426084836f11b1067624e86f8832f009464f4117899a045a0c8cb1107d105d66aa800306220f945d2415586260c720a4c00903e1051e35881ce825b0c3c5b284cb181e240409740e181c20bd208fc1c7023d04ae095865c81f712c407d82a50ac104ae1288d12823f090c14441098212141427b88888213222c27f89c8817f02fc31540fb896211ea004c397001103de39e8247038103d6055806481df00a426880fb09e5037e6018002816b301c50985a880f3187425180ca80bf12e435b877680130e8c00483a7000a2e3a004c05f07460f3400480b50bca1ab463d807909720ae4159863c816b0e9c10783d101de037c1d3820f0012017c4a881fd0b7617bc05a8b9281df0e941d3820f1195037e1d183a7041e2a3205ac5b90eed017e1d183a7000a2aec1d183a7000a1454558404390a62a0a020cb6315cd00c61e68cfe801332641d183a7000a2b3c00483a3000a0e9c26083cd171e1844020804304da3384167844306d202d468182b505520ae46798ce518fa0cbc01880f500bd02d61d383a306d22c245828aff0cce1c3c68182b5057233cc0778c7c8087001402180b518c6263205ac5171699010e5c78043151902be33385f9090215943e681910b29010e56489b50bf212046ac89dc8013002402080430bda02d2021c3a3074e00145c783cd0086002435983b51a3a14e419e8c42808710cc020400980120de4057400987460e9c0208283111e0e8c1d382830082002432d837504ed00261d183a705060104021837700120a4426c84df084a344a004c2830b7e136426f864d0cae1334267842519420024014404387460e9c141804106f6010c148843114d5010e1bd83a3000a0e9c5c783cd008216fc1d280df086633fc22d8bcf171e0f3422b804281bf0dec1d183a7050601042df82bb173e047c09684e904a2067a057c34d0081010e11681eb0a72152a020c3a707460afc07b83a5028e00fc1578041076e04ac0e281c306f608541b08d928083051c15782b3074a00fc15c804100860ed40ba859280870e8c1d383a5028e0ae415982af054e00140208b8f079a00fc021837b06c2193c3c28293021208a40a480af0339010e1d280f7028e1a5c0aa8043000e019406f856082ab051c02083a5061e1a6401f847d17f211fa057ccad1976055466d404187460e9c1d2814705720acc15782a7007e01041ba83771012019405580af01620f4c1498275011200142c78b8f014215cc04a8196828f318c0a3417586320dea0a3c175028e083c22783a707460c3c1ba83cd171e0a0c03c857282eb051c14084d7099a084a0a3c0f70406051c13683b503f630d413683b50b660e941d18375025a13541ff80890bda0b940ba868f0ae613a453585a50dde0b8415d414781ee083c10183a7074607ec10583cd171e01e40a3420b874e0e8c1bc8375025a047c26a83ff079a2e3c14180790ae613a453585a504aa10e20fdc20307460e9c1d2820f0482082c591896915b2293459085f309e1067643f890f11ae06744494147861e13640fd864d0cb60a7c143814706f5083e1d1800484070aa415883a3074e080c61a837309b2133c26686570c9a30d41da8693061e137c21582830052094405080bd069d080e15880f7074a0e9c1d1837506ee0f3409685b3000a2e3c03c82830ae613a40cf8027042601e410184d50489080e6aa82a10871067e107827881ef0e9c1d182bf01ee0abc0cf82cb17a20b54021885a833f03dc15c82a7033e0ddc0fdc4d9061e1934378419f87460e9c1d280f705720abc1538c350b660f3401f86b300820dd44048065015602c4274827504fe07ec05783cd17660014149819f01422e3c5d0827c81ef318c07b4197958e065a07bc3a3074e0e94116820307460f341d383a5000a2e3c03c86b3176603dc141826484070ddc18784d903f6133c13d814d02c103de1e6822d000a080c1418b8f01ee0dec17481fb179e3172174c4cb079a0dd408f812d000a0a0c5c780790c8d0b9649f82290ac10b7e0a3843e857f184400283cd057d0a0e0028842832f0a0c0cb42d38ec611f213dc3cd04f50afe5c785d30dd10a0e6768cf105a632720f5c53916620cf40f58cb884fb33dc67585d51a01080e5fd8005121a224c43f890f120e235c2f9820307c109ee5fd85390a4233f213bc41309b909d6348840108fd09ae0c7843b04d309a42794241848209ac2248445190109ae63f844b1a0909a605d8dde84c332fc2298c7284ab02f405082508483341c68484471905)) (q (ReplayFast.packedGroup 6 0x1d1c3678171019a2ae41c2840f04a6097412b80c702130b440fa877a818f1a243df81710f7a1b443da8747030220ac4168947120a044c0888c1507c605a406081d70a2e1b8c38480c7031a06a2066c61915262acc00489e901062aec28380e301da2a0c34487bf02e21ef436887bb02760dbc4d5882b105a197c1a3810904a62dac00c8947120a2ad40898c1507c605bc1e383c5019a218c305883a82131a243da8d2106de26ac41787270eae190c08781130afe2dc44a3840d021206f2113c36f135503b60418abb020e2aca058c52b156d020e559800913d20e7c04183ad0756077a041c3ad156a00244f4870d01da174454980b10f9e0ff44d5825301860eac00488c10d160ad415c808316d63474116823b0f6d020e06180831a3902c64608a27154213f405840ed956a010e1d6800907560f340218a83118227a45138cff044e03b455c42278dbe07243e581630d89084634e8d210f421e0468b85f90902168438f86df0792187a076c211075600244f48a2715062adc07689ab0f060d1c11389470faa0eb446040ed8ace00244f4882b105a0964076421181c62aea0efca83118219cc513882f0486132c04b8ab9008608443ea89ab128e030c14084d90b7a105c08e802b03be17b40478c310d1e093417942438e1a23045138aa10086090a018c0430061090e1c48aa6841f178c1074241890a0bf406a817683b3002444b41d38ce630720d6c5b103a5041e1cd809a8203012c0804105822e31a207ccbcf020e0412048c047085217a4092811701f21d54048875b17f902562218281012a18da078c3c30c7503b63b987470eba19ac1ab8745019e1d3c0768c190f3606b45ae8d570b4e0c2419481d909ca12342a380f0847b00240974101825e040426b42338be62f0c40841a1844e0c4c0d0422796d6308421341d38ce61a3207bc0f710f9053613886ec812717ac32986490ca21954349838d03a609c417c8611029a024c0018471056a0bd2049c2b5012505de0bb84aa84371cac6c942138d5e3092107c5c10829082e33485f3102505362c586910cb902c61be81530266110c0588b83087a1164012814d04c1080e099850f09c6062428e875f070107fe2de818e838b0d5c1e184048387132c33a828109b2106c13540f580a61f9200ac01501e906de0db83ba81ef10bc0ff80f682bf17cc68140f785f62bda074c0e30cf6007a055c3850aed007e07185790bca007c32b80ab00ee30a426e40ab8af2038c00f86571ae21074206857901c6007c2b18a910a5a1f5c35e401f8b720e6c14a829902be16b420e842b082e127c41284611ae6007c5cd869300f6100401f80f6803f00242f280ab0a5a0dfc00f806501d20aea0afc5b909ae329c230415d82ba057c63c416b879a000a0b2c4b90d5a17940b5863882c30964119414b8d62018209cc12300c6087c0e24119827204644c041398012286c26584d7081a0c3c087880d169e35c40b08a6f02ca1c443c4411989962f6c08c8009061e043c0cc812f02721e240a581c3073a29ba0e1c0091ada286a09cc4cb0385046618781190996241c0b08a6f0012286c08e89810a361d2c09c81c3901a135c2068b4f02cb172c5a841618012286c26584d7081a0c3c087880d169e2f6c08b821910ba19f45cb816100461bf40cb80ef052a12840f7849d16a20e6c6018d4d08c6094c12c89d701860d040448c4c82c3002450d84cb09ae1034187810f101a2d3c5ed811710ba04bc5a8816113ae30c40b28c3f16a60af42f9874282c309640b04165868e30c45b5416188c62d420abc16102ca070c0ab816318e1070e0b2824f18d903960e280e5038502c621f843d016218a2100cb590879077670b837081cb077407241fb8e2e11645c1847683e3178c2e08bc109b6106425941eb8d061eec36780b483c3045c3768267058d0126094804909b9077e08b8b91085604a426f41cf812a1bbc23e41cd8a32145427b896a80eb01d403882f0830b0234210897680f317cc03c41159b061dac1a640d38012086420e8d83069a25dc06987248213098c13786d71861038e002809b8012026a064c4831701026e1e787b5021203242068d210b9600d404d85ed011e0ecc32f80e30386061408a828516d6094c23340e3821e038a084c03501360f3c3da8d210806043c064840d0b96038e2f6808f13de0a7436040c9806a1da404dc0350766026c06485e50d5e086c69584d707ce0fb4001848f080103261eb83cf0f6a073c06481ea813700d404d80e3187211cc23440e381360a043588035033e045c21c8213093a1c1a06bc1170879021e04380648137026c1e7840d0f6a34842e581ce81370a0404d80350766035c357875881af0f3c3da809b039e00d41d980c9136617cc071409b806a0ecc04d81cd0cbe042434187b51a42035c0e785e50d5e172c6958e3c839b06fc0f0810b09b1035e32f809b02121a0c3da8d21039e172c206803517a607343cf8253071630a4094811d0402369406b8e4d0aea092432e40d789ae035c68941cd839a00d41d981df03e21abc10d8351012507c604d865f02121a0c0f8865f021207ec341409b806a0ecc09181bf03c2026a0fdc56514aa1eec09d87b5039e2de43da89b300a627c20f8c7b513da014c4d741cf93de014c4d841a18f0a16ac39188e681c71ed469085cb081a1eec36787951702) (ReplayFast.packedGroup 6 0x8c07781ef093a065c053836501ba013c12d86f8809f16e42698025003a008c0278b17018617b4178828b062e02fa06ec67d004a007400b802301de07bc24e8429009e2c5c1cf80c31a3a17b417882af08a203ac2a886b2814f02440a28365002e19f4004812d052a0e541cd80a7041a0192053c365001204b40a2867d09a600941cd801d002e008c077849d052a0e540f78b170b3e0aec0f78e9880c7056c0ae80628123008c00e80250f91018e63a816719650046607843b031e132c134400b8022029c00581b5022e00ec0318507012210345e887ad112e0dbc4434091814e002c008803b036a018c5ef82f680c722ec27f8a8e80771ff410f813900c635c40918475037e1c041814011814e002c0da80cd152a13ec08d8b33075231bc1028adf166a276c4e5400b8016029c1e0866309f61a143d98d1700222534232840d0076258c0b9820b153500ee26f80d3003d004628b8aad0a2e198c34287b50f2a348427d84ff08ca14ac162803d00220af401d87d911b6048405888fa807700d43318465081a137c27d83990076007c4df8a008077198c232840d09be049434287b51a4214ac12984d70cae194c32687b301ce0d542f68077092a0a3c095400b801600ec048896e8077145c0488b26801700ec05384fb0016145c0488a9510aa215c09080b11685002e00587eb12c606544ba400b81222a5420e800b130a14a45b940918122015600480dc8077029c01d84ff09f6015428b8983012221ea02acb1500aa2d0201dc03b12e5029e053801b0d02145428084f7151e2c0c0ac40a7814e07340f684fb0b2e1aec3cc85f3194e09ca053c5430035018629589ee80af03cc021c1350756002445c813500c2225c02188c30202232425f80a70e62229c28e805716ba09644414101826a018429f88c50bf222e433386ab073e2fec0e48b890a65010e45c81350a7e231435585c504b61a34464864b0cee229c4be8043110501860048061112d0376214804702021bb2030c8bf118e04d4355851710d60184461816d04b2058446480dd029905860b08d210f4217cc28489dd094630e445c4061822e17a421482c709be1d5432981bb00c105b6017813482c314ac0048259112d053604b88c4827700241d74135827604d4461413b82c21eec0b688c9118e053445e813b0c8a0cc4462416d82da096c079416d82da03ce079801a82db230c46588c702ee05b4441417782c21ed41a3816482db0dbc0ec4161879e232a0a6c135101a230a09ac009089a232c44b836f11060f3c3da87951a42197c11088c681e7145445f402f81e600bc2f681d303f500be2f6802f01861cec1cf83ab05722fec2c240f381e222440e9839f111a220407987810e8a1a7420687b109bd03ce09a86e081e31734079802f111219a45e38777064617bc1d5839f110a03c444040f38b9a3042076c5f30786277c1ab866b0f961f443a38795185a05c46b685d907f603cc1ef81a3041102c61e785f310521eec28c8d1b0d760bf436780b10c39037630085e509721e2c065851d0f2503563c3816080bf179402f40cd8fda0782005c5e50015017e356805e81271a3c04940c7952a01141cf80cd029a0e6c0638a9b079e1eec3678a7d134e0cac4ee816d0bde1a8c54b40cd909e0782063c25b0fb6314205ac5191281011654a83eb102e20542e185c70b6a2a6c5268a49079e1ca43dd86cf008a24bc1e787bb0d9e17e468d872902da20dc28c8240816303542428176808b14742fc8be7132e277441b8a33094615143838a44808719bc2fc83c316ed00c6018825906560b7402181a706e1010e3a3875d034a1baa018c2590e6a016c6b3876105ce0dc200fc41d043212d40cf86e5008a363406e401b803e00244f4803100362acc0718abb075a02d42e8804303be2ad200dc0310162007c513800913d200c433286850f6a1d1c00d40b5803e026c1d58aba8163064455d401f803e0e6c541401f816200c400f867b18d5007e00f803118d602c200fc00913d200c405880a7157602d40638ab3079e1ed42e7836f13560e74460874706da19043df81710bce0f5c415882d003e08b44828ab7096e0b341f183c70196121c66e40c7806202c40538abb001227a42c88721156a094c33081dc816b02c400489e9006220bc05a8ab303e2083c24840b5821e00c405880a7157600244f4838504a602d2058c0b1073e2aea058cab9001227a401880b10432107455086630d0a1ed43dd87470d9e0dc41298be115660dbc4d582d117d502d61878aa10cc61a143df81710dce2fac559800913d20dbc1c28a09135502c6087834d0063020c1988083156a02d455c85c300622aec05886610d061ed43a38ca504a600244f48371021e17d205ac031157602c404186610d061eec36785e9085202d455b4031873e020c2e380b1075600c2058c083152602c446084fd03f102c605883ad157502c60418a9309f607e2041ca93105e2acc0418abb01c6031c46080b109f6125455083630aba050c1778297033a1282058c009156627a40418abb018e23045f580cd021e03b4541836f0d1226ac3da87bf1a4205c43bd8253016103b610e8403044d03360668a83079e0dbc3da89ab0d6a1b02066c75706de1a2412989ab0f7e05c4091877a818f0024559808315762a4c4f4850701da2a0c1b7868913561ed43dd87bf1a42))) (q (q (ReplayFast.packedGroup 6 0x1142bc8039018d011612d8a9b001220144f7804500ba247a022c00913de096c54d80450d620ecc111838e808b00245f3899113de096c54d89db13e90096035802506fa031a012c06b152a2a7400283a3008a199434287b50f761ecc3a386cf1a2e011c3ed8a9b007200944f4404783ca1ec4023406b953a038c1e787bf02e21eec36787b50e8e3484004806b153601b42f68001001601e40558b1b13de094c28c8967011e042438d8ad480db0f3c3d98d170f761b3c00a89c504662702035ca9d002a302c54e80e3079e1ed40048001151e002c33180ab04a601ac58d8519177a259a035c7951a4215e411080b50105004e2f7801280d32b0c12c89f280cf0c3c08d4063934e002454e8a9506de278a00bc01701d9017600b80b080b7005c243404f802e062a026c01701810066027805b009a00241e787b50f2a27bc2b385b9003203a4310404d80b6013402782590b7200641e787b50f2a2714074838280b70f3c3d98d170f6a3484004805b13de281c2e58791081a0a0454785291401016e1e787b5009a09642f284b900b627144e186010195016e1a381651531013e129804d8e1634842958a98809709642a6877080931dc4512403f811605e418040338422005e019801710720b143cb8325030e1a242e58b5f001500ce41c80170dfe00cc41f803f106a16bc418403f80de01b42f04033802e01bc0368183079d005e00b8517104d005e3f18841007e01241cf8033002e01ac037806900da05ac1e6804b0fee203c1e18ccb19d2326c0d983cb107e0cac677830d01b5012e4238515108900ce40f80330a3a0e7c00d880f05ae081c1d687d28067005c3fb8033106a016c037806900da207c04b883f05921ccc68b81370c7e20e2019c04b009a013c0258033009a19d4034806d00b6324c1e681e70742042c08184f280b7016c1cf880e80b70f0c40f404f835e0c3a026c58f0e2d00ce019804b802e012c050809d017a1bea025c06b00da331c5b7846f1986006c2a48cc4802f012c04785ed08f60a6c00b844e8097023c027804b077201a40368b8700ce0f2c0d0404b811e2dbc0258e9b084d012e047804d0095013e1ed872b05c600cc026808f00d601a46478c910d3e322a026c08f077201340f481e30381013604785ed0dee14f2025c06900da325c64a869f192501263558049175e01bc034806d0e06023c5c3803317190126355806f00d201b402487031cf22e1c60f8e7508de19642af4049807e002402486ab033d012640080490fee1cec40f804b0282016c3d48761009a179441f404d8d560cac37581f30c461582025c06900da0b6c41882c904b620fa024c0490d560c3c14081b7037606c42b0846d0da901260e982de807f0eac42040338e7e086a012c23313dd0056004836f024d004e2f28e8a801b030c00a8c3d1ae6005c000813b022e05442658025023a00346178012801b003400a80010066017414640338996135c10c80331a76066c47340338066005404282191a8a350447340339ae6009400b8001042604ea00ec08f003900966b982190002132c29386491aaa000c3d281d5176a13cc0ba82170db1005e00083ab002e00861e68bb6802f0a046b9830f099619d41ff811d075635d40618015009202fc3558bf3004a30bc6234015899601cc1878129023a06bc0d580150cea0a0407e83ff017e00a4617869500c500566b9800102760d0c2138d73000204ec18781af068606ac03980c3055a0fcc34a8015002d00761698236802f04742658104802b3ac417a40018432000415880150002013c010867d09960a0408f82af00f50056000826f00420054019801d061e005c1404033802a030c68e85ed00420e7462b837f00ea08d405b830f0aae12b411e4015899610d421b84d70d220e740618033002a01d415a807a806700243a48d5500661be426580010f4619f426c826301dd00ce26580010f461a3c348839d04be0c3c07d804b06220c5c21340018066050c26582190bda0a0426c842b02fe0002019c219061e17b45b2804d018600fc1408001818608fc01084cb0b6e0ffc28e849d031e005c34781750e92000417683170df207bc07d40178996175c0198c29002d0136061823f004219f426581450502013403881c70052093461f8009009501c66aa83910005018e1268c66809f0b045b280210996024c1b385d70ade030c2f58271047e065c0be404b802e04ba010c35d06c60d9401085ed00ee012c29a8333005204bc203829a8043013c1b18365004201c46254021809e00841b2835d0996018c12f830f0c4a0e74097406386c60d741b280c3099608642f681050fda01fc05b8bf500e9013e1b1804a80430d8c010804b8186132c2f6808d182e012c03f40218caa030c68e836506c60d74010830f0aae155417780d1025d00861b2836301860fbc02780210051013e59f822e8043013c20b83ef06c6008429a829b0459013e1b183650d7e0a0201fc03f01c20192012c02910b204ba00bc41d014e0aac1cd867d004a007400b802301de029c0cb806303de02442698365009e05ec11480d9045a01f42aa8367029202fe0618d1c80c705141b2867d1099013e04880a7028a19f40cb80170012007401284d3004603bc24e836503de013c23a803f05622c5c1cf836702920a2c0618d1d0c561acc0318042809f19f4012801d002e) (ReplayFast.packedGroup 6 0x4003851712860a3c09840238bda0ee4047802516e216043aa8023081a01fc1298386804b023c1dc87471a4217b408786c104a601fc0138755081a172c012402d881a172c118402584a62dac1a38343159604245444021879e1ed4690800900c2094c3ca89ef002a159c2e5840d0aa607da00ac10700120094010801506de27c4195882913dd0096012800913c100961b78021934a00244c78015070a095c1e787b31a2e1eec36787b50f2a26cc3fa89b10cbe20a45b989b907e2306c19781db090a0b0a00ac0210e1617940048025002a014c25c89ef019617bc02f40258026005c074870b1a42003c012840d012900962e588028043009401082591339009600481f6804300241e787b50e8e3484295857d0c860dac4f7401f8026001200ec25901a9004e007801301a60072009c1b5001d0016066800480231e8c0a44005800a0ea4008809b002e004c28380671162043c365401380220ea404d8d7d00261b1c08780070f661de418786811546131409a400f801e006a009c09b145100461d1809b13d5003e28a8007801e0eac5408039000e0eb40074007800e015c0098011040e0964010800f073e2892009c0570022004c1ab83c3038a162400f4013805e00b2008c011005e00b40088057001e0d5c1e180250d56004c1018d6d003f043c187801e804b033459d40118036003c355800704b20094008839f001e025c3548a5f0c9a159426c84d7021e103429283708023001c00786ab004a00bc0e98010804b004c3b94011800e298c0228a5e800f26a4008800d000d00861ab83c30c2d001e007839f004200944288b25002226a41dc805707ae296c02083570266143c27187510496062407c85310e8e1f443af8d6d0e5e0f741ef810f00b607cc0b184df02ae001c65f402580420f5c00889a90772015c103802f004a293c1ab83c3038a185c0878253011e03945b54025840e148c16b8a248043003c010802513aa00c45ab89c680630084017899b07860d5c00786ab0406015a012c021005e266c1e18025139e003c05781d313a10086017800f0d5600441eb8021175d00960078011004a1aac0188bd50ca225f2018c02500ae00bc4cd835713360f0c00786ab0322080c0d681c3138d009602b802f004a266c4e68357078607142c4810f061e271a017c39f001f2ac4017800f06de00e2007c00f00221f6c554402f802226a40178be7155100be00889a9155a2ac41e787b50f2a348432f8220804b2f9c008400f802200bc5f3800f005e2ac41e787b50f2a3484008800913de00c41908a14801f00440178ab1079e1ed43ca8d210cbe003c5a482211685003e5588025002200bc1e787bf02e21eec36787b50e8e3484540800f16820e141298108801f2ac41e78011005e1eec367882913720c8c251800e805f2abc5588aad10522abc4d4832b005d00c60308a14805f2a04012c0251552041c5584025804a2ac400883cf0f6a1d1c01f825307360122012c011004a00243ed8a16804b2ac41e787b31a2e1eec3678025003608cc5564025956200441d986b104460e3c5564011802200d45584011875a0042009c3c30e8a1d1c68b875d004a08aa008c0110026015447a401397da004409a86ab006623340048897007a22b401788fb006209643cd8c190646004a018c011005e23ec5f680f1026900be00480330022225c4668bed026a21cc0188037005d00f6008839f026900d65f68011008600f41ce8034807b2aa400880c500ad00465f6800902a6004400b8037803a061408a402d819a2972008c0111562251401c81130cbe141c016803d03fa1c7416c87370d0e1a945d682fd0f6a1ecc3de835906b606043bc86d100a205bc0b4803700b2075c0d4818d0e121c14706804f027e14bc273403d97da197c0198ae904b62bbc38e82530ada10a42f48aeb03d62bb2016c507128a00e40898033079e1ed43de8d2103021d1c02986c10da2044411c825d005a07f4540402d80a205bc0b4802d081e0132016c6e30e1200b40d481d1031900e600489e680232fb4008830f0886074c086401197da110c004815303a6080433a839f002100ce1cd8033144a00f4004803913cd00f601a8009142a29744ba86cb02260ea447a403387562ac200fc0cd164d007600f834c80332b3c2f98acc802f005c00e8018804b2e9c1ef4017802e2a5a00ec1d30991005e012803d134e011c01e8c4f00962a6c2fc882106fa163c00b805d003a2f9c54a401d87720d5c1fe803304a61034044801c80bb0ee400b80190e7618441d58807013d012e00c85cd075a0eac3c188bb14fa17bc2dd8c11180100f601e80478396006201ec0cd152a15940258024802f005c012c00913c5005e01e802514fa1a4400c8699002e0f2c54d40178bda011c3fd89c50ace17cc02e899706ae005a02ec39f0031011e62f80f4808b17e407a401793be0f0c60c80450f961f4412e82570e8e05c40c98016808b277c5c58314807b17a454a40258756006654e8009004a011454a83cf0f6a348400c806113de172c01e83cf0f6a34842e5840d0f66345c3dd86cf0f2a0a04547806302e62a6a00cca9d008a2a5407183cf0f7e05c43d98d170f761b3c3da87950e8e3484012838504a60974627805d001a2a3c00c839b1536011c031c5cb0be626e410580c880bb0114031404782122b52022ca9d004a)) (q (ReplayFast.packedGroup 5 0x4238860d0d5a08540dc8225000500062f280130002073a008c013000217b404781ce801b009c005c033001d0026000801301ad001e00480248003001c00a8007001220340068001000a004401280170b3a002a008c0310041001e18784cb17b6045c26b80010cea0eb400486a9002620341d5800709e61bf40ea8ddf025e02cc05c80ad017600345c8835300ca14ec3a48011052216f415d4007822e00742658bdb0cea0eb43548013101a12740c780070b7a1a34347801b001a2e44614801105222e740aa8614803719d408b801d00020eb4009818f09962f6c00486a9075600ac2d183cd003602041168cdb01ee057c3a9401d800219d400986ab1aba07fc5ad4007816614f2000c80d00120e7c187810f0cfa00042658005002a047409480070016159c011802905022bcc2068417172e00b40178025003a0082016c6f301be125c58b4029800a0c3c087800b0ace000409387ab0041008e01187ab0051001e003830f002a047401a8515005900d61d9828115e6088c61c84751b260702019c0330c660e6c28e803700120eac01a803307661b741de81ef01522efc00c86a7004a1f2c3a3801706d900de35880370a6e0eac00a803701760d4400483ab006a15040cc83b300160e6c15a82b314b201ec0a580050ace004c21c83f50032009400b836d0e961d1409e8d17019e176435084890a22029201bc33f075600e42588037075600e424e80a28073144c00a40378e0e005201ac10f09be051c019c3ab002900ae187802b0d1e03fa00ac0070a2e005200bc357002d00160028ac28033001400c4031800a01a2017c005159100b60028118805300144054027800a2a32012c00513e5008e00287fe804300144da401f800a2b3a00bc00514610056002895080172b34002c0cd000a005400385171291001606680151066033400a8abf000a2af43b78006800b004c00280170856105c5cb800f003e0a540038a910016175c5798d5501bd002e01180cd002600141e787b3001604c40104023802e105c00986f50009005e00787690026005c04a8023004a033400a89ac804b033400a801f150a0f3c3dd86cf13ba033400a85f3157d008e06680151581007e1cd801e80432a8c00ac0070026005c01080e3079e1efc0b887b30ef21eec36787b50f2a1d1c6908015059e00040058023004a043c360825d004e103c28b836d0fc2250c1ad814f0a16139a013c021079e1ed400a87bb0d9e1efc0b880230545009600a83cf0f6a1eec36787bf02e2008401180071a4200b40108b71002a038c1e787b50f761b3c3df81710002002c01187b30bda137403b87550c9a196c267808d0052) (ReplayFast.packedGroup 2 0x12000c0028001000e003a000c68d0001001e3558000800b19cc00040038b7a00060668015000e003c008803b0026008400185e50d5a12e400087c708ee1c54043845d01321a6c0dc81bb0efa1d9c26e4003801a001400f801901e9000600585e50972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29612 : (runProg 6 (evenMask 217) (s29612,get4 s29612 0) p29612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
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
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4259 u29 29) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z772,(R Z5355 u109 109),Z772,Z772⟩,⟨(R u65 Z1692 65),Z6384,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2836 63)⟩,⟨⟨(R Z270 u38 38),Z4769,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z917,(R (R (R Z5513 u29 29) u93 93) u109 109),Z917,Z917⟩,⟨Z1977,(R Z6876 u52 52),Z1977,Z1977⟩,Z3071⟩,⟨⟨(R u65 Z422 65),Z4884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R Z5643 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,(R Z7793 u108 108),Z2259,Z2259⟩,Z3428⟩,⟨⟨(R u92 Z589 92),Z5040,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1355,Z6044,Z1355,Z1355⟩,(R (R Z2585 u54 54) u58 58),Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4373 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,(R (R Z5419 u29 29) u93 93),Z798,Z798⟩,⟨(R u102 Z1751 102),Z6476,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z313 7),Z4792,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1000 84),(R (R Z5552 u29 29) u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2023 71),Z7041,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z478,Z4943,Z478,Z478⟩,⟨Z1177,(R Z5703 u117 117),Z1177,Z1177⟩,(R u63 Z2404 63),Z3500⟩,⟨⟨(R u46 Z659 46),Z5217,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 Z1430 92),Z6128,(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u99 Z2649 99),Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4415 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z5445,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6588 u108 108),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u57 Z2941 57)⟩,⟨⟨Z334,(R (R Z4819 u29 29) u93 93),Z334,Z334⟩,⟨(R Z1044 u29 29),(R (R Z5574 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2081,(R (R Z7288 u52 52) u108 108),Z2081,Z2081⟩,Z3323⟩,⟨⟨Z526,(R (R Z4967 u29 29) u93 93),Z526,Z526⟩,⟨(R u84 Z1215 84),(R (R Z5824 u109 109) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2454,Z3548⟩,⟨⟨(R Z702 u110 110),Z5251,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1559,Z6224,Z1559,Z1559⟩,Z2704,Z3866⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4683,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z887 u20 20),(R (R Z5484 u109 109) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,(R (R Z6696 u52 52) u108 108),Z1888,Z1888⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z366 71),(R Z4845 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,Z5620,Z1105,Z1105⟩,⟨Z2189,Z7538,Z2189,Z2189⟩,Z3373⟩,⟨⟨Z557,Z4993,Z557,Z557⟩,⟨(R u121 Z1271 121),Z5964,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2506 u108 108) u110 110),Z3617⟩,⟨⟨(R u71 Z739 71),(R (R Z5327 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6300,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2745 u61 61),(R (R Z4065 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4288,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z779,Z5361,Z779,Z779⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6404,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u63 Z2840 63)⟩,⟨⟨(R u102 Z289 102),Z4775,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z941 u20 20),(R (R (R Z5517 u29 29) u93 93) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1992 7),Z6920,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4894 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R Z5648 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2296 46),(R (R Z7844 u52 52) u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3445⟩,⟨⟨Z621,(R Z5051 u117 117),Z621,Z621⟩,⟨(R Z1363 u28 28),Z6060,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2608 u122 122),Z3783⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4392 u29 29) u93 93) u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z805,(R (R Z5425 u29 29) u93 93),Z805,Z805⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6492,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2914⟩,⟨⟨(R u7 Z317 7),Z4801,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2047,Z7057,Z2047,Z2047⟩,(R u126 Z3301 126)⟩,⟨⟨(R u106 Z484 106),Z4949,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1196,(R (R Z5792 u109 109) u117 117),Z1196,Z1196⟩,(R u63 Z2413 63),Z3517⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5227 u29 29) u93 93) u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6160,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u99 Z2658 99),Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z5449,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6620,Z1833,Z1833⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4823 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5579 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2105 u42 42),(R Z7351 u52 52),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3327⟩,⟨⟨(R Z540 u67 67),(R (R Z4973 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1222,(R (R Z5832 u109 109) u117 117),Z1222,Z1222⟩,Z2459,Z3566⟩,⟨⟨(R u7 Z707 7),Z5278,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1571 63),Z6240,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u84 Z2708 84),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4736,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,Z5489,Z897,Z897⟩,⟨Z1897,(R Z6712 u52 52),Z1897,Z1897⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z370 71),Z4870,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1116,(R Z5626 u109 109),Z1116,Z1116⟩,⟨Z2212,Z7654,Z2212,Z2212⟩,Z3382⟩,⟨⟨(R Z569 u28 28),Z5000,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1288,Z5980,Z1288,Z1288⟩,(R u57 Z2515 57),Z3641⟩,⟨⟨(R u71 Z746 71),(R (R Z5333 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z6320,Z1640,Z1640⟩,(R u126 (R u102 Z2815 102) 126),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4316 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z785,Z5387,Z785,Z785⟩,⟨(R (R Z1734 u38 38) u42 42),Z6432,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z294,Z4781,Z294,Z294⟩,⟨(R u84 Z947 84),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6931,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3197 126)⟩,⟨⟨Z446,Z4922,Z446,Z446⟩,⟨(R u71 Z1163 71),Z5678,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2306,Z3469⟩,⟨⟨(R Z646 u93 93),Z5196,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1373 92),Z6092,(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2626,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4399 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z809,(R (R Z5429 u29 29) u93 93),Z809,Z809⟩,⟨(R u99 Z1794 99),Z6516,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2924⟩,⟨⟨(R u71 Z322 71),Z4807,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u102 Z2058 102),(R Z7198 u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u126 Z3306 126)⟩,⟨⟨Z493,Z4957,Z493,Z493⟩,⟨(R Z1203 u20 20),Z5800,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u63 Z2420 63),Z3524⟩,⟨⟨Z684,(R (R (R Z5231 u29 29) u93 93) u117 117),Z684,Z684⟩,⟨(R u126 Z1541 126),Z6180,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2694,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4621 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,Z5474,Z859,Z859⟩,⟨(R u99 Z1847 99),Z6664,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z342 7),Z4832,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5589,Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z7440 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨(R Z545 u67 67),(R (R Z4977 u29 29) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u84 Z1226 84),(R Z5848 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2488,Z3574⟩,⟨⟨(R u7 Z716 7),(R Z5287 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6260,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u84 Z2712 84),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4742,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z903 84),Z5494,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1957 102),Z6749,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z392 1),Z4874,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1126,Z5632,Z1126,Z1126⟩,⟨(R u99 Z2233 99),(R Z7703 u52 52),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3388⟩,⟨⟨Z573,Z5024,Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6008,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),Z3665⟩,⟨⟨Z754,(R (R Z5337 u29 29) u93 93),Z754,Z754⟩,⟨Z1652,Z6340,Z1652,Z1652⟩,Z2826,(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4345,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,Z5397,Z791,Z791⟩,⟨(R u102 Z1744 102),Z6448,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2878⟩,⟨⟨(R u7 Z305 7),Z4786,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z961,(R (R (R Z5528 u29 29) u93 93) u117 117),Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z6990 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u106 Z470 106),(R Z4933 u117 117),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u71 Z1171 71),Z5687,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 (R u46 Z2364 46) 62),Z3489⟩,⟨⟨Z652,Z5213,Z652,Z652⟩,⟨(R u92 Z1423 92),Z6112,(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R u99 Z2642 99),Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z5437,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6532,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2928⟩,⟨⟨(R u71 Z330 71),(R (R Z4813 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5569 u29 29) u93 93),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u102 Z2070 102),Z7262,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3319⟩,⟨⟨Z516,(R Z4962 u117 117),Z516,Z516⟩,⟨(R Z1207 u20 20),(R Z5811 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2448 u109 109) u127 127),Z3534⟩,⟨⟨Z692,(R Z5239 u109 109),Z692,Z692⟩,⟨(R u126 Z1546 126),Z6200,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u84 Z2699 84),Z3861⟩⟩,⟨⟨⟨Z159,(R (R Z4633 u109 109) u117 117),Z159,Z159⟩,⟨Z882,Z5479,Z882,Z882⟩,⟨Z1857,Z6680,Z1857,Z1857⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z362 71),Z4840,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5596,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7458,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3352⟩,⟨⟨Z550,Z4985,Z550,Z550⟩,⟨(R u57 Z1244 57),Z5866,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2501 u108 108) u110 110),Z3609⟩,⟨⟨(R u7 Z723 7),(R Z5303 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z6284,Z1614,Z1614⟩,(R (R Z2740 u54 54) u61 61),(R Z4017 u109 109)⟩⟩,⟨⟨⟨Z247,Z4746,Z247,Z247⟩,⟨Z907,Z5500,Z907,Z907⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6791 u52 52),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z4879 u109 109) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z5638,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2249,(R Z7785 u52 52),Z2249,Z2249⟩,Z3417⟩,⟨⟨(R u92 Z578 92),Z5036,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1328 92),(R Z6024 u52 52),(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2560,Z3716⟩,⟨⟨Z764,(R Z5344 u109 109),Z764,Z764⟩,⟨(R u1 Z1668 1),Z6356,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u63 Z2830 63),(R (R Z4200 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4260 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z5356,Z774,Z774⟩,⟨(R u65 Z1694 65),Z6392,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2837⟩,⟨⟨(R Z272 u38 38),(R (R Z4770 u29 29) u93 93),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z935,(R (R Z5514 u29 29) u93 93),Z935,Z935⟩,⟨(R u7 Z1981 7),(R (R Z6879 u52 52) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4885 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5644,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2260,(R Z7796 u52 52),Z2260,Z2260⟩,Z3437⟩,⟨⟨(R Z594 u108 108),(R Z5043 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1358,Z6048,Z1358,Z1358⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4375 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,(R (R Z5422 u29 29) u93 93),Z800,Z800⟩,⟨(R u106 Z1752 106),(R Z6480 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4793,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5553 u29 29) u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2030,Z7047,Z2030,Z2030⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z479 106),(R Z4944 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1182,Z5705,Z1182,Z1182⟩,(R u63 Z2407 63),Z3501⟩,⟨⟨(R u46 Z665 46),(R Z5218 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6136,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R u99 Z2651 99),Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4416 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R Z5446 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4820 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,(R (R Z5575 u29 29) u93 93),Z1046,Z1046⟩,⟨Z2083,Z7338,Z2083,Z2083⟩,Z3324⟩,⟨⟨Z529,(R (R Z4970 u29 29) u93 93),Z529,Z529⟩,⟨(R u84 Z1219 84),(R Z5825 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u46 Z2455 46),Z3550⟩,⟨⟨(R Z703 u110 110),Z5253,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1560 63),(R Z6228 u52 52),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u84 Z2705 84),Z3868⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4693 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z891 84),(R Z5485 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u38 38),(R Z6700 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z367 71),Z4847,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1108,(R Z5621 u117 117),Z1108,Z1108⟩,⟨Z2196,(R Z7603 u52 52),Z2196,Z2196⟩,Z3375⟩,⟨⟨Z559,(R Z4994 u109 109),Z559,Z559⟩,⟨(R u121 Z1276 121),Z5968,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2507,Z3619⟩,⟨⟨(R u71 Z740 71),(R (R Z5328 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6304,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2809 126),(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4308,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,(R Z5382 u109 109),Z780,Z780⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6408,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u102 Z291 102),Z4777,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z942 u20 20),(R (R Z5518 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z6923,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u65 Z431 65),(R Z4898 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R Z5672 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u46 Z2297 46),Z3446⟩,⟨⟨(R Z623 u29 29),(R Z5052 u117 117),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1364 u28 28),Z6068,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2611 u122 122),Z3784⟩⟩,⟨⟨⟨Z35,(R (R Z4393 u29 29) u93 93),Z35,Z35⟩,⟨Z806,(R (R Z5426 u29 29) u93 93),Z806,Z806⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6500,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2916⟩,⟨⟨(R u71 Z318 71),Z4804,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z2052 u38 38),(R Z7078 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u106 Z485 106),(R (R Z4952 u29 29) u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1197,(R Z5793 u109 109),Z1197,Z1197⟩,(R u63 Z2415 63),Z3519⟩,⟨⟨Z679,(R (R Z5228 u29 29) u93 93),Z679,Z679⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6168,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u99 Z2659 99),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4455 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R Z5450 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6628,Z1836,Z1836⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4824 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5581 u29 29) u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7364,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3331⟩,⟨⟨(R Z541 u67 67),(R (R Z4974 u29 29) u93 93),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1223,(R (R Z5833 u109 109) u117 117),Z1223,Z1223⟩,Z2461,Z3568⟩,⟨⟨(R u7 Z710 7),Z5279,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),Z6244,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2709,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4737 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,(R Z5490 u117 117),Z899,Z899⟩,⟨(R (R Z1923 u109 109) u117 117),Z6731,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z386,Z4871,Z386,Z386⟩,⟨Z1123,(R Z5627 u109 109),Z1123,Z1123⟩,⟨(R Z2213 u35 35),(R Z7656 u108 108),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3384⟩,⟨⟨(R Z570 u28 28),(R Z5021 u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5984,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2518 57),Z3653⟩,⟨⟨(R u71 Z748 71),(R (R Z5334 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,Z6328,Z1646,Z1646⟩,(R u126 Z2816 126),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4319,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z5390 u109 109),Z787,Z787⟩,⟨(R u106 Z1740 106),(R Z6436 u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u7 Z302 7),Z4782,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z948 84),(R (R Z5525 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2012 71),Z6973,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3199 126)⟩,⟨⟨Z452,(R (R Z4923 u29 29) u93 93),Z452,Z452⟩,⟨(R u71 Z1165 71),(R Z5680 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2310,Z3470⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5199,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1384,(R Z6096 u52 52),Z1384,Z1384⟩,Z2631,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4400 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,Z5431,Z810,Z810⟩,⟨(R u99 Z1799 99),(R Z6520 u108 108),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2925⟩,⟨⟨(R u71 Z324 71),Z4808,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5566 u29 29) u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z2059 102),(R Z7200 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R Z3315 u127 127)⟩,⟨⟨Z503,Z4959,Z503,Z503⟩,⟨(R Z1204 u20 20),(R Z5803 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2423,Z3527⟩,⟨⟨Z686,(R (R Z5232 u29 29) u93 93),Z686,Z686⟩,⟨(R u126 Z1542 126),Z6184,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2695,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z5475,Z864,Z864⟩,⟨(R u99 Z1848 99),(R Z6668 u52 52),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z343 7),(R Z4834 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z5591,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z7442 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3339⟩,⟨⟨Z546,Z4982,Z546,Z546⟩,⟨Z1232,Z5850,Z1232,Z1232⟩,Z2489,Z3575⟩,⟨⟨(R u7 Z719 7),(R (R Z5288 u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),Z6272,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2713,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4743 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),(R Z5495 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1962 102),(R Z6760 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z396 1),(R Z4876 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1127,Z5633,Z1127,Z1127⟩,⟨(R Z2238 u108 108),Z7704,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3390⟩,⟨⟨Z574,(R Z5025 u117 117),Z574,Z574⟩,⟨(R u92 Z1315 92),Z6012,(R u92 Z1315 92),(R u92 Z1315 92)⟩,(R u121 Z2547 121),Z3689⟩,⟨⟨Z758,(R (R Z5338 u29 29) u93 93),Z758,Z758⟩,⟨Z1656,(R Z6344 u52 52),Z1656,Z1656⟩,(R u63 Z2827 63),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4347,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z794,Z5401,Z794,Z794⟩,⟨(R u106 Z1746 106),Z6452,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2888⟩,⟨⟨(R u7 Z308 7),Z4787,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z969 u67 67),(R (R Z5529 u29 29) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2019 71),Z7003,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨Z472,(R (R Z4938 u29 29) u93 93),Z472,Z472⟩,⟨(R u71 Z1172 71),(R Z5689 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3491⟩,⟨⟨Z653,(R Z5214 u109 109),Z653,Z653⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6116,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u99 Z2645 99),Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z5438,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6572,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2929⟩,⟨⟨(R u71 Z331 71),(R (R Z4814 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1019 84),(R (R Z5570 u29 29) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z2071 102),(R Z7263 u52 52),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3320⟩,⟨⟨Z517,Z4963,Z517,Z517⟩,⟨(R u84 Z1209 84),(R Z5817 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2450 u109 109) u127 127),Z3545⟩,⟨⟨Z695,Z5240,Z695,Z695⟩,⟨(R Z1547 u93 93),Z6212,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2700,Z3862⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4636 u109 109) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z883,(R Z5481 u109 109),Z883,Z883⟩,⟨(R Z1870 u108 108),(R Z6684 u52 52),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),(R Z4841 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5617 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7459 u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3353⟩,⟨⟨Z551,Z4986,Z551,Z551⟩,⟨(R u57 Z1245 57),(R Z5869 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2502 u108 108) u110 110),Z3613⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z6288 u52 52),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R (R Z2741 u54 54) u61 61),Z4024⟩⟩,⟨⟨⟨Z259,(R Z4747 u117 117),Z259,Z259⟩,⟨Z908,(R Z5503 u117 117),Z908,Z908⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6852 u108 108),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z415 65),(R Z4880 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R Z5639 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,Z7788,Z2250,Z2250⟩,Z3422⟩,⟨⟨Z583,Z5037,Z583,Z583⟩,⟨(R Z1339 u122 122),Z6028,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3742⟩,⟨⟨Z769,Z5345,Z769,Z769⟩,⟨(R u1 Z1677 1),Z6360,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2831,Z4205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4265,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,Z5357,Z775,Z775⟩,⟨(R u65 Z1695 65),(R Z6396 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2838⟩,⟨⟨Z287,Z4771,Z287,Z287⟩,⟨(R Z938 u20 20),(R (R Z5515 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,(R Z7810 u52 52),Z2261,Z2261⟩,Z3441⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨Z1360,Z6052,Z1360,Z1360⟩,Z2589,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4388 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,(R (R (R Z5423 u29 29) u93 93) u109 109),Z802,Z802⟩,⟨(R u106 Z1753 106),Z6484,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2910⟩,⟨⟨(R u7 Z315 7),Z4796,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2035,(R Z7049 u108 108),Z2035,Z2035⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z481 106),Z4945,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1184,(R Z5789 u109 109),Z1184,Z1184⟩,(R u63 Z2409 63),Z3503⟩,⟨⟨(R u46 Z667 46),(R (R Z5222 u29 29) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6148,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u99 Z2655 99),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4439 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),Z5447,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z6596 u52 52),Z1829,Z1829⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4821 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1047 u29 29),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2095 57),(R Z7339 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325⟩,⟨⟨Z535,(R (R (R Z4971 u29 29) u93 93) u109 109),Z535,Z535⟩,⟨(R u84 Z1220 84),(R (R Z5828 u109 109) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u46 Z2456 46),Z3563⟩,⟨⟨(R Z704 u110 110),(R Z5254 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1562 63),Z6232,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2706,Z3875⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4709 u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z892 84),(R Z5486 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1894 u38 38),(R Z6704 u52 52),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z368 71),(R Z4868 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1110,Z5622,Z1110,Z1110⟩,⟨Z2202,Z7604,Z2202,Z2202⟩,Z3376⟩,⟨⟨Z561,Z4995,Z561,Z561⟩,⟨(R u121 Z1277 121),Z5972,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2509 57),Z3620⟩,⟨⟨(R u71 Z742 71),(R (R Z5331 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u92 Z1637 92),Z6308,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u126 (R u102 Z2812 102) 126),(R (R Z4068 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4313 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,Z5383,Z782,Z782⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,Z2848⟩,⟨⟨(R u102 Z292 102),Z4779,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z943,(R (R Z5519 u29 29) u93 93),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6926,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z436,(R Z4899 u117 117),Z436,Z436⟩,⟨(R u71 Z1158 71),Z5673,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u46 Z2299 46),Z3447⟩,⟨⟨(R Z625 u29 29),Z5054,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1365 u28 28),Z6080,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2612 u122 122),Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4395 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z807,(R (R (R Z5427 u29 29) u93 93) u117 117),Z807,Z807⟩,⟨(R u102 Z1757 102),Z6504,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2920⟩,⟨⟨(R u71 Z320 71),(R Z4805 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2054 u38 38),(R Z7143 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u106 Z486 106),Z4953,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1198,(R Z5794 u109 109),Z1198,Z1198⟩,(R u63 Z2417 63),Z3521⟩,⟨⟨Z680,(R (R Z5229 u29 29) u93 93),Z680,Z680⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6172,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2661,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5452,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1841 u35 35) u52 52),Z6656,(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z340 7),(R Z4830 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7407 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3333⟩,⟨⟨(R Z543 u67 67),(R (R (R Z4975 u29 29) u93 93) u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1224,(R Z5835 u109 109),Z1224,Z1224⟩,Z2463,Z3570⟩,⟨⟨(R u7 Z713 7),(R Z5285 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6248,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u84 Z2710 84),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4738,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),Z5491,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1951 102),Z6733,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z387,(R Z4872 u117 117),Z387,Z387⟩,⟨Z1124,(R (R Z5628 u109 109) u117 117),Z1124,Z1124⟩,⟨(R Z2214 u35 35),(R Z7658 u52 52),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3385⟩,⟨⟨(R Z571 u28 28),Z5022,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5988,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3661⟩,⟨⟨(R u71 Z749 71),(R (R Z5335 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u92 Z1649 92),Z6332,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u126 (R u102 Z2818 102) 126),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4321,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z788,(R Z5391 u109 109),Z788,Z788⟩,⟨Z1741,Z6440,Z1741,Z1741⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u7 Z303 7),Z4784,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z952 84),(R (R Z5526 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2013 71),Z6979,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z461,Z4928,Z461,Z461⟩,⟨(R u71 Z1167 71),(R (R Z5683 u109 109) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u46 Z2351 46) 62),Z3471⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5208 u29 29) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1393,Z6100,Z1393,Z1393⟩,(R (R Z2634 u35 35) u52 52),Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4403 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z5434,Z811,Z811⟩,⟨(R u99 Z1805 99),Z6524,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2926⟩,⟨⟨(R u71 Z325 71),(R Z4809 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5567 u29 29) u93 93),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u102 Z2067 102),(R Z7211 u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3317⟩,⟨⟨Z514,Z4960,Z514,Z514⟩,⟨(R Z1205 u20 20),Z5804,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2432,Z3530⟩,⟨⟨Z689,(R (R Z5233 u29 29) u93 93),Z689,Z689⟩,⟨(R u126 Z1544 126),Z6188,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u84 Z2696 84),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4625 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z871,Z5476,Z871,Z871⟩,⟨(R u99 Z1850 99),Z6672,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z344 7),Z4835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5594 u117 117),Z1082,Z1082⟩,⟨(R u106 Z2171 106),Z7456,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3341⟩,⟨⟨Z547,(R Z4983 u109 109),Z547,Z547⟩,⟨Z1235,(R Z5863 u117 117),Z1235,Z1235⟩,Z2490,Z3579⟩,⟨⟨(R u7 Z720 7),(R Z5289 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6276,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2735,(R (R Z3996 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4744,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z905 84),Z5496,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1963 102),(R Z6762 u52 52),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z398 1),(R Z4877 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1128,(R Z5634 u117 117),Z1128,Z1128⟩,⟨Z2247,(R (R Z7728 u52 52) u108 108),Z2247,Z2247⟩,Z3412⟩,⟨⟨(R u92 Z575 92),(R Z5030 u109 109),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1317 92),(R Z6016 u108 108),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u121 Z2548 121),Z3696⟩,⟨⟨Z759,Z5340,Z759,Z759⟩,⟨Z1659,Z6348,Z1659,Z1659⟩,Z2828,(R (R Z4197 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4369 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z796,Z5403,Z796,Z796⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6460,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4790,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z997 84),(R (R Z5530 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7007 u52 52),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u106 Z473 106),Z4939,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1174 71),Z5691,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2401,Z3495⟩,⟨⟨Z654,Z5215,Z654,Z654⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6120,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2646,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4409 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z830 1),(R Z5439 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6580,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2930⟩,⟨⟨(R u71 Z332 71),(R (R Z4817 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R (R Z5572 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u102 Z2072 102),(R Z7268 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3321⟩,⟨⟨Z518,Z4964,Z518,Z518⟩,⟨Z1212,(R (R Z5819 u109 109) u117 117),Z1212,Z1212⟩,(R (R Z2451 u109 109) u127 127),Z3546⟩,⟨⟨(R Z700 u110 110),Z5249,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,Z6216,Z1553,Z1553⟩,(R u84 Z2701 84),Z3863⟩⟩,⟨⟨⟨Z163,Z4668,Z163,Z163⟩,⟨Z884,(R Z5482 u109 109),Z884,Z884⟩,⟨Z1871,Z6688,Z1871,Z1871⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z364 71),Z4842,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5618,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7481 u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3357⟩,⟨⟨Z553,(R Z4987 u117 117),Z553,Z553⟩,⟨(R u121 Z1265 121),Z5956,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2503 u108 108) u110 110),Z3615⟩,⟨⟨(R u71 Z733 71),(R Z5307 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6292,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2743 u54 54) u61 61),(R Z4033 u117 117)⟩⟩,⟨⟨⟨Z268,Z4748,Z268,Z268⟩,⟨Z910,(R (R Z5509 u29 29) u93 93),Z910,Z910⟩,⟨(R (R u102 Z1975 102) u110 110),Z6855,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z418 65),(R Z4881 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5640,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2251,(R Z7791 u108 108),Z2251,Z2251⟩,Z3425⟩,⟨⟨(R u92 Z584 92),(R Z5038 u117 117),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1341,Z6036,Z1341,Z1341⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3754⟩,⟨⟨Z770,Z5346,Z770,Z770⟩,⟨(R u1 Z1678 1),Z6368,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2832,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4284 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,Z5358,Z777,Z777⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6400,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u102 Z288 102),Z4772,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z940 u20 20),(R (R Z5516 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6913 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4887,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R Z5647 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,(R (R Z7813 u52 52) u108 108),Z2262,Z2262⟩,Z3443⟩,⟨⟨(R Z620 u29 29),(R Z5047 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1361,Z6056,Z1361,Z1361⟩,(R Z2607 u122 122),Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4391 u29 29) u93 93) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R (R Z5424 u29 29) u93 93),Z803,Z803⟩,⟨Z1754,(R Z6488 u52 52),Z1754,Z1754⟩,Z2911⟩,⟨⟨(R u7 Z316 7),(R (R Z4799 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2036,Z7054,Z2036,Z2036⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z482 106),Z4946,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1191,(R Z5790 u109 109),Z1191,Z1191⟩,(R u63 Z2411 63),Z3505⟩,⟨⟨(R u46 Z670 46),(R (R Z5223 u29 29) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6152,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u99 Z2656 99),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z5448,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6600,Z1831,Z1831⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1049 u29 29),(R (R Z5578 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2099 57),Z7340,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨Z538,(R (R Z4972 u29 29) u93 93),Z538,Z538⟩,⟨(R u84 Z1221 84),(R Z5829 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u46 Z2458 46),Z3564⟩,⟨⟨Z705,(R Z5277 u109 109),Z705,Z705⟩,⟨(R u63 Z1563 63),Z6236,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u84 Z2707 84),Z3880⟩⟩,⟨⟨⟨Z194,Z4735,Z194,Z194⟩,⟨(R u84 Z894 84),Z5488,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1895 u38 38),Z6708,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z369 71),Z4869,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,(R Z5625 u109 109),Z1114,Z1114⟩,⟨(R Z2210 u35 35),(R (R Z7628 u52 52) u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3378⟩,⟨⟨Z564,(R Z4998 u117 117),Z564,Z564⟩,⟨(R Z1282 u93 93),Z5976,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u57 Z2512 57),Z3635⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5332 u29 29) u93 93) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1638 92),Z6316,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u126 Z2813 126),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4315 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,Z5384,Z783,Z783⟩,⟨Z1715,Z6428,Z1715,Z1715⟩,Z2858⟩,⟨⟨(R u102 Z293 102),(R Z4780 u117 117),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z945 84),(R (R Z5523 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2007 71),Z6929,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z440,Z4901,Z440,Z440⟩,⟨(R u71 Z1161 71),Z5674,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u46 Z2304 46),Z3452⟩,⟨⟨Z626,(R (R Z5194 u29 29) u93 93),Z626,Z626⟩,⟨(R u92 Z1372 92),Z6084,(R u92 Z1372 92),(R u92 Z1372 92)⟩,Z2613,Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4396 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z808,(R (R Z5428 u29 29) u93 93),Z808,Z808⟩,⟨(R u106 Z1758 106),Z6512,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2921⟩,⟨⟨(R u71 Z321 71),Z4806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2055,(R Z7184 u108 108),Z2055,Z2055⟩,(R u126 Z3305 126)⟩,⟨⟨Z487,Z4954,Z487,Z487⟩,⟨Z1202,Z5796,Z1202,Z1202⟩,(R u63 Z2418 63),Z3522⟩,⟨⟨Z683,(R (R Z5230 u29 29) u93 93),Z683,Z683⟩,⟨(R u92 Z1443 92),Z6176,(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2693,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),(R Z5473 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1845 99),(R Z6660 u108 108),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z341 7),Z4831,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R (R Z5584 u29 29) u93 93),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7419 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3335⟩,⟨⟨(R Z544 u67 67),(R (R Z4976 u29 29) u93 93),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u84 Z1225 84),Z5841,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2472,Z3572⟩,⟨⟨(R u7 Z714 7),(R Z5286 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6252,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u84 Z2711 84),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4739,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),Z5492,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1954 102),(R Z6744 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z389 1),Z4873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1125,(R Z5629 u109 109),Z1125,Z1125⟩,⟨(R u99 Z2226 99),Z7699,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3386⟩,⟨⟨(R Z572 u28 28),Z5023,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5996,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2541 121),Z3663⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5336 u29 29) u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1651 92),(R Z6336 u108 108),(R u92 Z1651 92),(R u92 Z1651 92)⟩,Z2825,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,(R Z5394 u109 109),Z790,Z790⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6444 u52 52),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R Z4785 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z958,(R (R Z5527 u29 29) u93 93),Z958,Z958⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6981,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z462 u42 42),Z4931,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1169 71),(R Z5685 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 (R u46 Z2358 46) 62),Z3472⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5210,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6104,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R Z2635 u52 52),Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R Z5435 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1808 99),(R Z6528 u52 52),(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2927⟩,⟨⟨(R u71 Z326 71),Z4810,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1015 84),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z2068 102),(R Z7261 u108 108),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3318⟩,⟨⟨Z515,Z4961,Z515,Z515⟩,⟨Z1206,(R Z5807 u117 117),Z1206,Z1206⟩,Z2434,Z3531⟩,⟨⟨Z690,Z5238,Z690,Z690⟩,⟨(R u126 Z1545 126),Z6192,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2697,Z3860⟩⟩,⟨⟨⟨Z141,(R Z4627 u109 109),Z141,Z141⟩,⟨Z873,(R Z5477 u117 117),Z873,Z873⟩,⟨(R u99 Z1851 99),(R Z6676 u108 108),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z361 71),Z4836,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5595,Z1088,Z1088⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7457 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3351⟩,⟨⟨Z548,Z4984,Z548,Z548⟩,⟨(R u57 Z1239 57),(R Z5864 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2500,Z3608⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z6280 u108 108),Z1606,Z1606⟩,Z2738,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4745,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z906 84),(R Z5499 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6789 u108 108),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z404 1),(R Z4878 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1129,Z5635,Z1129,Z1129⟩,⟨Z2248,(R Z7783 u108 108),Z2248,Z2248⟩,Z3413⟩,⟨⟨Z577,(R (R Z5032 u109 109) u117 117),Z577,Z577⟩,⟨(R u92 Z1326 92),Z6020,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R Z2556 u117 117),Z3703⟩,⟨⟨Z761,Z5343,Z761,Z761⟩,⟨(R u1 Z1666 1),Z6352,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2829,(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4371 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z797,(R (R Z5418 u29 29) u93 93),Z797,Z797⟩,⟨(R u102 Z1750 102),Z6472,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z311 7),(R Z4791 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7038,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u106 Z476 106),Z4940,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z1175 71),Z5696,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2402,Z3498⟩,⟨⟨(R u46 Z656 46),Z5216,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6124,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u99 Z2647 99),Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4411 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z5440,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6584,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4818 u29 29) u93 93) u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1027,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1027,Z1027⟩,⟨Z2073,(R Z7283 u108 108),Z2073,Z2073⟩,Z3322⟩,⟨⟨Z519,(R (R Z4966 u29 29) u93 93),Z519,Z519⟩,⟨(R u84 Z1213 84),(R Z5821 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2453 u109 109) u127 127),Z3547⟩,⟨⟨(R Z701 u110 110),(R Z5250 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1558,(R Z6220 u108 108),Z1558,Z1558⟩,(R u84 Z2702 84),Z3864⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4681,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z885 u20 20),(R Z5483 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R Z6692 u108 108),Z1885,Z1885⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z365 71),Z4843,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z5619,Z1103,Z1103⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z7484 u52 52) u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3372⟩,⟨⟨Z555,Z4988,Z555,Z555⟩,⟨(R u121 Z1270 121),Z5960,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2504 u110 110),Z3616⟩,⟨⟨(R u71 Z736 71),Z5318,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6296,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2744 u54 54) u61 61),(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4749,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z915,(R (R Z5512 u29 29) u93 93),Z915,Z915⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6861 u52 52),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z421 65),Z4883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),Z5641,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,(R (R Z7792 u52 52) u108 108),Z2252,Z2252⟩,Z3427⟩,⟨⟨(R u92 Z586 92),Z5039,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1353,Z6040,Z1353,Z1353⟩,(R (R Z2584 u52 52) u58 58),Z3756⟩,⟨⟨Z771,Z5354,Z771,Z771⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6380,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u63 Z2833 63),Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29612 ok29612)
