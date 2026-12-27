import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s20837 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1103500665089097736) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 7305676353091263610912) (lf 16040452267) (lf 16040452267)) (lf 8120967257) (lf 3277083)) (node (node (lf 9731940489) (lf 1103500669920936016) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 7305766430581369323562) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 123710025179345) (lf 3408225)) (node (node (lf 1286173) (lf 7674512144379207122956) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 936856481612562500) (lf 14161584323) (lf 14161584323)) (lf 130857051963562) (lf 139648446742556)) (node (node (lf 6778363941) (lf 7969903248337021779988) (lf 6778363941) (lf 6778363941)) (lf 972891882211819656) (lf 17114783975) (lf 9371783753541599313964))) (node (node (node (lf 4630585349) (lf 134700241584150) (lf 4630585349) (lf 4630585349)) (node (lf 450611) (lf 7969903254934091546656) (lf 450611) (lf 450611)) (lf 121510733439179) (lf 3178801)) (node (node (lf 14161191059) (lf 5903633718300100444168) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 7969849220534656024624) (lf 1564735) (lf 1564735)) (lf 1892579) (lf 3309935)) (node (node (lf 8117288054694580748428) (lf 855785093665898508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 7969930299621600002122) (lf 125357547602052) (lf 125357547602052)) (lf 16040911023) (lf 105565330604086)) (node (node (lf 100067236438178) (lf 7969741119849947774998) (lf 100067236438178) (lf 100067236438178)) (lf 5436465223) (lf 1007675) (lf 123157516910646))) (node (node (node (lf 109960827576452) (lf 1103490771766001706) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512784544503578646) (lf 8781541981979301953572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 761885) (lf 3277119)) (node (node (lf 1237015) (lf 747672311913824264) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 972881985465417790) (lf 140200686117047) (lf 140200686117047)) (lf 61029942616103) (lf 3416479)) (node (node (lf 35736342749213) (lf 8781541968785162420236) (lf 35736342749213) (lf 35736342749213)) (lf 57729259987013) (lf 974947) (lf 125357211287616)) (node (node (lf 26941055131661) (lf 7674728322658879438870) (lf 26941055131661) (lf 26941055131661)) (lf 14966972615) (lf 140204243271902) (lf 9371981919621785370682))) (node (node (node (lf 647199) (lf 1103492972131467326) (lf 647199) (lf 647199)) (node (lf 135801968320663) (lf 1071957877524906022) (lf 135801968320663) (lf 135801968320663)) (lf 123710025195727) (lf 3195211)) (node (node (lf 5972860937) (lf 7969930263337716285448) (lf 5972860937) (lf 5972860937)) (node (lf 106115691421873) (lf 972891881070067792) (lf 106115691421873) (lf 106115691421873)) (lf 66527500755045) (lf 126454307012636)) (node (node (lf 123158188531856) (lf 828753600833699860) (lf 123158188531856) (lf 123158188531856)) (lf 57729796874249) (lf 1108019663920054450) (lf 125359358771296)) (node (node (lf 3288719403) (lf 8781623039076013375510) (lf 3288719403) (lf 3288719403)) (lf 745555) (lf 3227913) (lf 126458870415456)))) (node (node (node (node (lf 1161964990027153412) (lf 134702523580428) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1450033) (lf 891813892027105312) (lf 1450033) (lf 1450033)) (lf 15034163400) (lf 3162407)) (node (node (lf 10805715081) (lf 134704670769240) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 7674737340853250474026) (lf 105015911211163) (lf 105015911211163)) (lf 123709890961569) (lf 3375461)) (node (node (lf 18143888187405) (lf 8781316788803793485836) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 7969903275824812474438) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 8486529180390187106332)) (node (node (lf 94569074278532) (lf 7969687076654419230742) (lf 94569074278532) (lf 94569074278532)) (lf 13893198019) (lf 2039929) (lf 9371810775139363586092))) (node (node (node (lf 11074084997) (lf 1103486373048336416) (lf 11074084997) (lf 11074084997)) (node (lf 12550856883) (lf 7969786163542802956324) (lf 12550856883) (lf 12550856883)) (lf 122610245001371) (lf 3375413)) (node (node (lf 12013756563) (lf 7674521149379438624776) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 882802290967740464) (lf 35738356211743) (lf 35738356211743)) (lf 1876069) (lf 3506547)) (node (node (lf 8117414157133615890572) (lf 936849886958714892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113812943986883) (lf 8781623067663315697738) (lf 113812943986883) (lf 113812943986883)) (lf 16040911055) (lf 125356540198966)) (node (node (lf 1035927981531652258) (lf 7969759134248457289750) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6375989323) (lf 2007261) (lf 8412697182392592056374))) (node (node (node (lf 109960827576452) (lf 1103492971191943216) (lf 109960827576452) (lf 109960827576452)) (node (lf 101717107957911) (lf 828755801064947750) (lf 101717107957911) (lf 101717107957911)) (lf 123160135155868) (lf 3408193)) (node (node (lf 3691241495) (lf 882806691161735176) (lf 3691241495) (lf 3691241495)) (node (lf 864796144299327662) (lf 909834889216999492) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407143526599) (lf 3539325)) (node (node (lf 35736342732817) (lf 5903633724897170210836) (lf 35736342732817) (lf 35736342732817)) (lf 44535120453641) (lf 811059) (lf 1638472)) (node (node (lf 97318390292645) (lf 8191246163922941165590) (lf 97318390292645) (lf 97318390292645)) (lf 6510223433) (lf 3187075) (lf 8412724209487914467392))) (node (node (node (lf 1695889) (lf 1103490773510832196) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 7674737338654227218470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123160269373646) (lf 3244369)) (node (node (lf 10404224882845128286226) (lf 5534689831825006821388) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691323553) (lf 999917876880851032) (lf 106115691323553) (lf 106115691323553)) (lf 13282196222757368004680) (lf 100066027552796)) (node (node (lf 2886000675) (lf 855785094202769428) (lf 2886000675) (lf 2886000675)) (lf 110514274869385) (lf 8121147495) (lf 126459138850916)) (node (node (lf 3154468903) (lf 7969759136447480545306) (lf 3154468903) (lf 3154468903)) (lf 6376071191) (lf 3244301) (lf 139653412798566)))) (node (node (node (node (lf 1335443) (lf 1103472078591655956) (lf 1335443) (lf 1335443)) (node (lf 106114751783085) (lf 7305766425083811184672) (lf 106114751783085) (lf 106114751783085)) (lf 136354476007624) (lf 3309863)) (node (node (lf 14027071633) (lf 7969624018563054534664) (lf 14027071633) (lf 14027071633)) (node (lf 846779546229620890) (lf 7969930282029413957674) (lf 846779546229620890) (lf 846779546229620890)) (lf 1013431976714698912) (lf 3539301)) (node (node (lf 121506840682651) (lf 828747003226963980) (lf 121506840682651) (lf 121506840682651)) (node (lf 6778560579) (lf 7969930297422576746566) (lf 6778560579) (lf 6778560579)) (lf 13503584176538181550126) (lf 105564659515436)) (node (node (lf 1026915284114751620) (lf 7969714098252183502870) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5436432453) (lf 206716307046488) (lf 139649520484396))) (node (node (node (lf 13221601413) (lf 1103503965234642976) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 7305766427282834440228) (lf 12550824083) (lf 12550824083)) (lf 999920078253801626) (lf 3522869)) (node (node (lf 1946329107) (lf 7231844327605877866504) (lf 1946329107) (lf 1946329107)) (node (lf 69823216705567) (lf 891809490222497840) (lf 69823216705567) (lf 69823216705567)) (lf 13134568226422339960868) (lf 3424633)) (node (node (lf 6375612447) (lf 7969849200743446724620) (lf 6375612447) (lf 6375612447)) (node (lf 113263121064130) (lf 1071978764487688286) (lf 113263121064130) (lf 113263121064130)) (lf 140203773452495) (lf 1523770)) (node (node (lf 102816082665643) (lf 7969786155846221561878) (lf 102816082665643) (lf 102816082665643)) (lf 7449862223) (lf 2089087) (lf 105565599039546))) (node (node (node (lf 95118293082253) (lf 134703329247300) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 855785095410728998) (lf 101717107859607) (lf 101717107859607)) (lf 6510338127) (lf 3547567)) (node (node (lf 2214780949) (lf 999900281473581064) (lf 2214780949) (lf 2214780949)) (node (lf 1144019321196298414) (lf 909835988728627270) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 135805726941351) (lf 3441023)) (node (node (lf 106113677893777) (lf 7969669061156398088212) (lf 106113677893777) (lf 106113677893777)) (lf 48933703852101) (lf 2007251) (lf 136352864600136)) (node (node (lf 103915728511141) (lf 8191264178321450680342) (lf 103915728511141) (lf 103915728511141)) (lf 14027448521) (lf 3318163) (lf 125357748158536))) (node (node (node (lf 1140957193) (lf 134703328591940) (lf 1140957193) (lf 1140957193)) (node (lf 12886417590) (lf 999890383721447462) (lf 12886417590) (lf 12886417590)) (lf 1843297) (lf 3408215)) (node (node (lf 102814874558611) (lf 6124985642184786214924) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194305118384) (lf 891817186803892286) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040878283) (lf 8264979100320919928860)) (node (node (lf 15235063971) (lf 972878684514615316) (lf 15235063971) (lf 15235063971)) (lf 119311039013061) (lf 1040503) (lf 139653412798566)) (node (node (lf 7449468967) (lf 8191210137324945391642) (lf 7449468967) (lf 7449468967)) (lf 12618104419557378146326) (lf 3244303) (lf 9371972933313251541088)))) (node (node (node (node (lf 1089541) (lf 134700107366420) (lf 1089541) (lf 1089541)) (node (lf 12953460909) (lf 7674737335355692335136) (lf 12953460909) (lf 12953460909)) (lf 104576584825608357357961290) (lf 3244331)) (node (node (lf 1812111379) (lf 7231790284410349322248) (lf 1812111379) (lf 1812111379)) (node (lf 12685107357) (lf 909828291610361904) (lf 12685107357) (lf 12685107357)) (lf 15504023779) (lf 3162479)) (node (node (lf 121506840682645) (lf 7969732107153134878732) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571875973) (lf 8781623065464292442182) (lf 125907571875973) (lf 125907571875973)) (lf 1958095) (lf 126455380754476)) (node (node (lf 1324114369164140578) (lf 7453223278585886048278) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 7315529741) (lf 1121531563521802424) (lf 8412553067204515938358))) (node (node (node (lf 1122313) (lf 134702523793446) (lf 1122313) (lf 1122313)) (node (lf 20669825044) (lf 882795693897973796) (lf 20669825044) (lf 20669825044)) (lf 6510321755) (lf 3522871)) (node (node (lf 10470203538) (lf 7969732104954111623176) (lf 10470203538) (lf 10470203538)) (node (lf 106115691405495) (lf 972874283515314224) (lf 106115691405495) (lf 106115691405495)) (lf 134155788124324) (lf 3187075)) (node (node (lf 4228112407) (lf 7453376395475658784780) (lf 4228112407) (lf 4228112407)) (lf 126457663250626) (lf 15973613744) (lf 139650460008506)) (node (node (lf 12550758563) (lf 999900282413105174) (lf 12550758563) (lf 12550758563)) (lf 16040730831) (lf 14093884496544902398014) (lf 125356808634426))) (node (node (node (lf 94567664820356) (lf 134704671424600) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015642841239) (lf 936849888703545382) (lf 105015642841239) (lf 105015642841239)) (lf 69825498701855) (lf 3260743)) (node (node (lf 5972959255) (lf 7674737322161552801800) (lf 5972959255) (lf 5972959255)) (node (lf 175926223028256) (lf 936859785516154954) (lf 175926223028256) (lf 175926223028256)) (lf 1108016365720846502) (lf 109961632350236)) (node (node (lf 105563922071696) (lf 7231844334202947633172) (lf 105563922071696) (lf 105563922071696)) (lf 48933166948361) (lf 2023603) (lf 1867876)) (node (node (lf 846773498580123788) (lf 936831192845123606) (lf 846773498580123788) (lf 846773498580123788)) (lf 14027399313) (lf 3547567) (lf 123159932829786))) (node (node (node (lf 5435957257) (lf 134703462809670) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 855785095679164458) (lf 136352328261814) (lf 136352328261814)) (lf 12986944728738600517712) (lf 3440987)) (node (node (lf 102265051635858) (lf 7010429357724455305228) (lf 102265051635858) (lf 102265051635858)) (node (lf 5033730115) (lf 7453376426261984362564) (lf 5033730115) (lf 5033730115)) (lf 15973761226) (lf 9371810766343270563868)) (node (node (lf 12013887651) (lf 7674728321559367811092) (lf 12013887651) (lf 12013887651)) (lf 972891882211819716) (lf 974903) (lf 100067101294636)) (node (node (lf 12819243183) (lf 7969732118148251156512) (lf 12819243183) (lf 12819243183)) (lf 794713) (lf 3408153) (lf 134702523547656))))) (node (node (node (node (node (lf 548869) (lf 134699302060040) (lf 548869) (lf 548869)) (node (lf 12819226791) (lf 7305703374689027883040) (lf 12819226791) (lf 12819226791)) (lf 8120901705) (lf 3326235)) (node (node (lf 10805715085) (lf 134704133898320) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 7969849217236121141290) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 123710025179297) (lf 3440993)) (node (node (lf 18143888236565) (lf 7969660049559096819724) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 972885278631592004) (lf 15235326147) (lf 15235326147)) (lf 893029) (lf 8412697168098940895260)) (node (node (lf 6778298373) (lf 972858890352525332) (lf 6778298373) (lf 6778298373)) (lf 972891882211803272) (lf 17114783927) (lf 105564659515436))) (node (node (node (lf 2483134469) (lf 134702523695130) (lf 2483134469) (lf 2483134469)) (node (lf 483379) (lf 8781623044573571514400) (lf 483379) (lf 483379)) (lf 121510733373595) (lf 3211569)) (node (node (lf 10403111059) (lf 6493929528659879837704) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 7305793455477668479024) (lf 35738356244535) (lf 35738356244535)) (lf 15504007363) (lf 3342703)) (node (node (lf 8117414157133615939732) (lf 882806691430170636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357748953220) (lf 8191291228506517274698) (lf 125357748953220) (lf 125357748953220)) (lf 17114718415) (lf 109963377180726)) (node (node (lf 126455515504802) (lf 7305676347593705472022) (lf 126455515504802) (lf 126455515504802)) (lf 6376005711) (lf 1007725) (lf 125356540198966))) (node (node (node (lf 109960827576452) (lf 1103496269324222506) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512780695877238806) (lf 7969903257133114802212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101305051) (lf 3309887)) (node (node (lf 3691241495) (lf 8781397851398063046664) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117039) (lf 999903583229689918) (lf 140200686117039) (lf 140200686117039)) (lf 57731273252903) (lf 3441021)) (node (node (lf 53330676293663) (lf 7969903243938975268876) (lf 53330676293663) (lf 53330676293663)) (lf 40136939708425) (lf 974899) (lf 126456722931776)) (node (node (lf 24741897609229) (lf 7969876227838769135638) (lf 24741897609229) (lf 24741897609229)) (lf 16040714439) (lf 140204243271870) (lf 119859653066816))) (node (node (node (lf 647215) (lf 1103500668712976446) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 7305766428382346068006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140202833862875) (lf 3342667)) (node (node (lf 5972959241) (lf 936823496263729160) (lf 5972959241) (lf 5972959241)) (node (lf 106115691421857) (lf 999913478834339920) (lf 106115691421857) (lf 106115691421857)) (lf 57731273498697) (lf 139648446742556)) (node (node (lf 1335331) (lf 7969741118750436147220) (lf 1335331) (lf 1335331)) (lf 57730333745161) (lf 2040053) (lf 126458870415456)) (node (node (lf 3288719399) (lf 828750302701420570) (lf 3288719399) (lf 3288719399)) (lf 14698569923) (lf 3293449) (lf 136354475212896)))) (node (node (node (node (lf 1204357) (lf 1103490769752735756) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681342992) (lf 909828290536620064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16644833497) (lf 3211559)) (node (node (lf 11879456905) (lf 1103512765085892696) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221098) (lf 7969885246033140170794) (lf 855787295844221098) (lf 855787295844221098)) (lf 123709622460577) (lf 3391845)) (node (node (lf 10478164982626875817996) (lf 7305586270103599759372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 8191264204709729747014) (lf 14161633475) (lf 14161633475)) (lf 1648386740300070958) (lf 9371972895929856196636)) (node (node (lf 125355869642914) (lf 8191048005539336503318) (lf 125355869642914) (lf 125355869642914)) (lf 14698537163) (lf 1693419988264484952) (lf 119858310889516))) (node (node (node (lf 13221568645) (lf 1103492970118201376) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 891813892295540772) (lf 12282388643) (lf 12282388643)) (lf 120410684874907) (lf 3391797)) (node (node (lf 14161240211) (lf 7969669054559328321544) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 7453376415266868084784) (lf 69823350956087) (lf 69823350956087)) (lf 57731139018789) (lf 3252619)) (node (node (lf 2214846491) (lf 972878683977744396) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 972891875701358672) (lf 127007083520195) (lf 127007083520195)) (lf 16040911023) (lf 126456051843126)) (node (node (lf 1400875) (lf 7305703369191469744150) (lf 1400875) (lf 1400875)) (lf 7449731147) (lf 2007229) (lf 8412724203990356328502))) (node (node (node (lf 1155085) (lf 1103500667773452336) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 828759099599880230) (lf 105015777091751) (lf 105015777091751)) (lf 1826911) (lf 3440961)) (node (node (lf 12215050386) (lf 891813890416492552) (lf 12215050386) (lf 12215050386)) (node (lf 1144019871287689398) (lf 936856486981271620) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 131407143526567) (lf 3359103)) (node (node (lf 53328528777233) (lf 828744804740546580) (lf 53328528777233) (lf 53328528777233)) (lf 57730333745223) (lf 13651140118577370775602) (lf 123158724870216)) (node (node (lf 97318390292621) (lf 8781541974282720559126) (lf 97318390292621) (lf 97318390292621)) (lf 6510223377) (lf 3252619) (lf 9371954901322555981888))) (node (node (node (lf 1695919) (lf 1103496271069052996) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 8191246172719034187814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1144037465621479630) (lf 3293521)) (node (node (lf 10404368998033204142098) (lf 5682263784414951669772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557171377) (lf 1071975470918910040) (lf 106115557171377) (lf 106115557171377)) (lf 1621353597059760200) (lf 8264961085922410414108)) (node (node (lf 11208532131) (lf 882806691967041556) (lf 11208532131) (lf 11208532131)) (lf 119311039013063) (lf 991351) (lf 136354743648356)) (node (node (lf 4228243499) (lf 7305703371390492999706) (lf 4228243499) (lf 4228243499)) (lf 5973270551) (lf 3326221) (lf 8412724223781565628506)))) (node (node (node (node (lf 1597587) (lf 134702523645972) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 7305793446681575456800) (lf 11879702701) (lf 11879702701)) (lf 1794139) (lf 3326247)) (node (node (lf 14027202705) (lf 5534689829625983565832) (lf 14027202705) (lf 14027202705)) (node (lf 855786745484361882) (lf 972870984980430890) (lf 855786745484361882) (lf 855786745484361882)) (lf 1013431976446263456) (lf 3228009)) (node (node (lf 103914386186389) (lf 828750301761896460) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778593349) (lf 936857581124190278) (lf 6778593349) (lf 6778593349)) (lf 13503584176538181550126) (lf 1409068)) (node (node (lf 125355869642884) (lf 720658410730946582) (lf 125355869642884) (lf 125355869642884)) (lf 5436432397) (lf 136905775325369) (lf 8412724198492798189612))) (node (node (node (lf 11074183301) (lf 134702523777060) (lf 11074183301) (lf 11074183301)) (node (lf 837769598262853778) (lf 7969849213937586257956) (lf 837769598262853778) (lf 837769598262853778)) (lf 990912328639266970) (lf 3359031)) (node (node (lf 237589) (lf 7305631303900850290696) (lf 237589) (lf 237589)) (node (lf 96111964126363120197550110) (lf 8781541988576371720240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 134155788370116) (lf 3449251)) (node (node (lf 2080595991) (lf 7305793435686459179020) (lf 2080595991) (lf 2080595991)) (lf 1035941177416278210) (lf 16040730801) (lf 123157785346106)) (node (node (lf 11745468587) (lf 855785094336987158) (lf 11745468587) (lf 11745468587)) (lf 14027448523) (lf 69826438225983) (lf 8412580091001303466042))) (node (node (node (lf 95118293049477) (lf 134703463465030) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 882806693175001126) (lf 135802102669479) (lf 135802102669479)) (lf 8523620447) (lf 3195205)) (node (node (lf 1543675913) (lf 7305793433487435923464) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 936857586492899398) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 3506559)) (node (node (lf 123705863938193) (lf 675621314945531924) (lf 123705863938193) (lf 123705863938193)) (lf 57729796874309) (lf 2007219) (lf 139651399532616)) (node (node (lf 97318390243469) (lf 909809595080851478) (lf 97318390243469) (lf 97318390243469)) (lf 15101206735) (lf 3350935) (lf 136352864600136))) (node (node (node (lf 3288473613) (lf 1103492972668338246) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 8781650069469870669862) (lf 136352328261814) (lf 136352328261814)) (lf 53332690018385) (lf 3424599)) (node (node (lf 120407060603027) (lf 6272559594774731063308) (lf 120407060603027) (lf 120407060603027)) (node (lf 869299194305052832) (lf 8781541996272953114686) (lf 869299194305052832) (lf 869299194305052832)) (lf 16040878251) (lf 8412553052910864777244)) (node (node (lf 11476983971) (lf 999900282278887444) (lf 11476983971) (lf 11476983971)) (lf 114912455598217) (lf 8523800631) (lf 139654620758136)) (node (node (lf 7449600047) (lf 7453376403172240179226) (lf 7449600047) (lf 7449600047)) (lf 12618104422855913029654) (lf 3260687) (lf 9371981942711529554020)))) (node (node (node (node (lf 872488965) (lf 1103478675795738646) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 891800694129475616) (lf 11879686289) (lf 11879686289)) (lf 104576584825608357357961242) (lf 3309867)) (node (node (lf 10134659219) (lf 7674512142180183867400) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 936849889374634032) (lf 12953559213) (lf 12953559213)) (lf 1876195) (lf 3244399)) (node (node (lf 103914654638221) (lf 828753600296828940) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357748953282) (lf 999907975907491910) (lf 125357748953282) (lf 125357748953282)) (lf 1958063) (lf 136350985551916)) (node (node (lf 1324114369164197927) (lf 7969732112650693017622) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 12249124504285399777292) (lf 136905573990584) (lf 8486340043499488362550))) (node (node (node (lf 4899020805) (lf 1103496269055787046) (lf 4899020805) (lf 4899020805)) (node (lf 1499191) (lf 7674737337554715590692) (lf 1499191) (lf 1499191)) (lf 761947) (lf 3359035)) (node (node (lf 10000416900) (lf 828753600028393480) (lf 10000416900) (lf 10000416900)) (node (lf 106115691405487) (lf 8781623053369664536624) (lf 106115691405487) (lf 106115691405487)) (lf 1892455) (lf 3219847)) (node (node (lf 6375596055) (lf 7674737324360576057356) (lf 6375596055) (lf 6375596055)) (lf 1646665) (lf 15973613744) (lf 109964048269376)) (node (node (lf 837765199746654370) (lf 7969849206241004863510) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893198023) (lf 140204310388959) (lf 126456320278586))) (node (node (node (lf 94568470151309) (lf 134705074077790) (lf 94568470151309) (lf 94568470151309)) (node (lf 100617327796375) (lf 972878685722574886) (lf 100617327796375) (lf 100617327796375)) (lf 8523604059) (lf 3293511)) (node (node (lf 5972877321) (lf 7969885227341442498568) (lf 5972877321) (lf 5972877321)) (node (lf 1441187619047604256) (lf 972888582535184458) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1071983720075411622) (lf 1277980)) (node (node (lf 123156108116112) (lf 7969714097152671875092) (lf 123156108116112) (lf 123156108116112)) (lf 57729259970569) (lf 1859795) (lf 1884262)) (node (node (lf 846771849111306380) (lf 8781587010278994346006) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101206673) (lf 3383707) (lf 126458467762266))) (node (node (node (lf 3288604689) (lf 1103512763877933126) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 891813892698193962) (lf 16644571321) (lf 16644571321)) (lf 12986944728738600517664) (lf 3277151)) (node (node (lf 119857237680274) (lf 7231790286609372577804) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033746499) (lf 7674737355146901635140) (lf 5033746499) (lf 5033746499)) (lf 15973761194) (lf 123155772080156)) (node (node (lf 15235113123) (lf 7674737328758622568468) (lf 15235113123) (lf 15235113123)) (lf 7969930299079227113608) (lf 17114800375) (lf 8264961094718503436332)) (node (node (lf 16040468655) (lf 828753601639006240) (lf 16040468655) (lf 16040468655)) (lf 729161) (lf 3162395) (lf 1103489669972656136))))) (node (node (node (node (node (lf 286739) (lf 1103463281961631756) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 7969786161343779700768) (lf 16040452263) (lf 16040452263)) (lf 136904298930377) (lf 3391773)) (node (node (lf 11879456909) (lf 1103512764549021776) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559979) (lf 7969876238833885413418) (lf 105016045559979) (lf 105016045559979)) (lf 123710025113761) (lf 3490145)) (node (node (lf 18143888236557) (lf 8191020978444014092300) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8781623064364780814404) (lf 13624729795) (lf 13624729795)) (lf 7315693613) (lf 8412724189696705167388)) (node (node (lf 125905692565667) (lf 8781623037976501747732) (lf 125905692565667) (lf 125905692565667)) (lf 1663051) (lf 16577781943) (lf 8265006130714777223212))) (node (node (node (lf 9463472261) (lf 134702523744288) (lf 9463472261) (lf 9463472261)) (node (lf 417811) (lf 828753601907441700) (lf 417811) (lf 417811)) (lf 122610245066955) (lf 3244337)) (node (node (lf 12013723795) (lf 828744803935240200) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 7674728336952530599984) (lf 69823350956091) (lf 69823350956091)) (lf 1859779) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 891813890684928012) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 8781587038866296668234) (lf 1630279) (lf 1630279)) (lf 17114718383) (lf 1490998)) (node (node (lf 126456052375714) (lf 7453250300183650320406) (lf 126456052375714) (lf 126456052375714)) (lf 7449747535) (lf 893021) (lf 126456051843126))) (node (node (node (lf 13422895236) (lf 1103486374122078256) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091763) (lf 936838889426518052) (lf 105015777091763) (lf 105015777091763)) (lf 14832853149) (lf 3350935)) (node (node (lf 253975) (lf 7969786148149640167432) (lf 253975) (lf 253975)) (node (lf 140200551866551) (lf 104465953521726) (lf 140200551866551) (lf 140200551866551)) (lf 56631493189671) (lf 3473789)) (node (node (lf 4362346525) (lf 936825695286984716) (lf 4362346525) (lf 4362346525)) (lf 48933703852103) (lf 1007715) (lf 136352327729216)) (node (node (lf 26941055082509) (lf 7453376400973216923670) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 140204243140798) (lf 123158187999296))) (node (node (node (lf 1216014783430770704) (lf 1103503967247908926) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653869361651925158) (lf 7969849215037097885734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202833862863) (lf 3490125)) (node (node (lf 1261056276323024916) (lf 972852293282758664) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691389105) (lf 114361558171728) (lf 106115691389105) (lf 106115691389105)) (lf 66527500755017) (lf 94568469331996)) (node (node (lf 2617548835) (lf 7969759133148945661972) (lf 2617548835) (lf 2617548835)) (lf 114912455614661) (lf 2007269) (lf 136354475212896)) (node (node (lf 4228259887) (lf 7305631313796454940698) (lf 4228259887) (lf 4228259887)) (lf 14698569875) (lf 3326217) (lf 136354743648356)))) (node (node (node (node (lf 1335429) (lf 1103464382010146836) (lf 1335429) (lf 1335429)) (node (lf 1369121227842879504) (lf 936849888300892192) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 16644776136) (lf 3227943)) (node (node (lf 14026940553) (lf 134705073422430) (lf 14026940553) (lf 14026940553)) (node (lf 855787295844221082) (lf 8781541985277836836906) (lf 855787295844221082) (lf 855787295844221082)) (lf 1013431976714764496) (lf 3424613)) (node (node (lf 88521223397525) (lf 7453160222693544607756) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 909835983359918150) (lf 15235375299) (lf 15235375299)) (lf 1648378493358686254) (lf 100067101294636)) (node (node (lf 1026915284114751620) (lf 828750302432985110) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698504387) (lf 206716307161192) (lf 125355869110316))) (node (node (node (lf 10000375941) (lf 1103496268653133856) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 936849888569327652) (lf 12282388627) (lf 12282388627)) (lf 999920078253867210) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 675614717875765256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 7674737344151785357360) (lf 69823350956063) (lf 69823350956063)) (lf 13134568226422340206660) (lf 3375481)) (node (node (lf 2214846487) (lf 101164465848332) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 8781623070961850581072) (lf 127007486189767) (lf 127007486189767)) (lf 17114718415) (lf 139650191573046)) (node (node (lf 1342097980676988962) (lf 7453277321781414592534) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6375989319) (lf 1810621) (lf 9371972910223507357750))) (node (node (node (lf 3020136461) (lf 1103503966308384816) (lf 3020136461) (lf 3020136461)) (node (lf 105015777091735) (lf 7305703377987562766374) (lf 105015777091735) (lf 105015777091735)) (lf 6510338139) (lf 3506497)) (node (node (lf 1237138) (lf 936849886690279432) (lf 1237138) (lf 1237138)) (node (lf 1144019871287689390) (lf 972885284000301124) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 127008828350631) (lf 3383707)) (node (node (lf 53330676293661) (lf 7231799298206673846292) (lf 53330676293661) (lf 53330676293661)) (lf 48933166964745) (lf 2023669) (lf 125357748158536)) (node (node (lf 103915460059301) (lf 7674755344256643710998) (lf 103915460059301) (lf 103915460059301)) (lf 12396644407632502259728) (lf 3260675) (lf 9371972915721065496640))) (node (node (node (lf 13825851536) (lf 1103500669115629636) (lf 13825851536) (lf 13825851536)) (node (lf 9076653868811560468630) (lf 8781541983078813581350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 139653010940110) (lf 3342673)) (node (node (lf 10404369013426501156891) (lf 5903624713299868942348) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557105825) (lf 7453376422963449479230) (lf 106115557105825) (lf 106115557105825)) (lf 1621361843598311496) (lf 8412535038512355262492)) (node (node (lf 11476967587) (lf 891813891221798932) (lf 11476967587) (lf 11476967587)) (lf 114912455614601) (lf 8121147447) (lf 139653278580836)) (node (node (lf 7449468971) (lf 7969786158045244817434) (lf 7449468971) (lf 7449468971)) (lf 6375923735) (lf 3162383) (lf 9371972930014716657754)))) (node (node (node (node (lf 1597603) (lf 1103496267847827476) (lf 1597603) (lf 1597603)) (node (lf 12953460911) (lf 882793494874718240) (lf 12953460911) (lf 12953460911)) (lf 52232909840411) (lf 3162411)) (node (node (lf 7674638256168252833928) (lf 5903624711100845686792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953559227) (lf 8781623050071129653290) (lf 12953559227) (lf 12953559227)) (lf 1013430876934635680) (lf 3309929)) (node (node (lf 88521223348365) (lf 7305631306099873546252) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 8781587036667273412678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958119) (lf 123156845821996)) (node (node (lf 1324087980348203042) (lf 828752501456273430) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5033730061) (lf 136905708437720) (lf 9371954890327439704108))) (node (node (node (lf 13221666949) (lf 1103492970386636836) (lf 13221666949) (lf 13221666949)) (node (lf 20669939748) (lf 7305793448880598712356) (lf 20669939748) (lf 20669939748)) (lf 999919527894007962) (lf 3408183)) (node (node (lf 85771907383428) (lf 7969714090555602108424) (lf 85771907383428) (lf 85771907383428)) (node (lf 96114251527134608588390430) (lf 7969903263730184568880) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 134155788370084) (lf 3506553)) (node (node (lf 4228112411) (lf 7674728317161321299980) (lf 4228112411) (lf 4228112411)) (lf 126457260597442) (lf 1949904) (lf 125356808634426)) (node (node (lf 11611234467) (lf 936849887629803542) (lf 11611234467) (lf 11611234467)) (lf 14027448519) (lf 14093884496544902529118) (lf 8486367067296275890234))) (node (node (node (lf 774704907479523460) (lf 134703731900490) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802102669463) (lf 891813892429758502) (lf 135802102669463) (lf 135802102669463)) (lf 6510338079) (lf 3162439)) (node (node (lf 5972877333) (lf 7674728314962298044424) (lf 5972877333) (lf 5972877333)) (node (lf 35738356162593) (lf 972886383511928902) (lf 35738356162593) (lf 35738356162593)) (lf 135805189808295) (lf 3539327)) (node (node (lf 123708011454621) (lf 828747003763834900) (lf 123708011454621) (lf 123708011454621)) (lf 44535120437257) (lf 2023651) (lf 1785946)) (node (node (lf 846773498580123812) (lf 8781559988681230073878) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101206729) (lf 3449251) (lf 8412724213885960978504))) (node (node (node (lf 2214731785) (lf 1103496271203270726) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 7305703380186586021930) (lf 136352328261814) (lf 136352328261814)) (lf 53332689952801) (lf 3490135)) (node (node (lf 120409073885339) (lf 6493920523659648335884) (lf 120409073885339) (lf 120409073885339)) (node (lf 869298094524989600) (lf 7969903271426765963326) (lf 869298094524989600) (lf 869298094524989600)) (lf 16040681643) (lf 105563585773596)) (node (node (lf 12013854883) (lf 101165002719252) (lf 12013854883) (lf 12013854883)) (lf 119310502109321) (lf 974951) (lf 6863008545114027376684)) (node (node (lf 11879702699) (lf 7674737332057157451802) (lf 11879702699) (lf 11879702699)) (lf 1777753) (lf 3293455) (lf 9372063008604333998182)))) (node (node (node (node (lf 1409359877) (lf 134702523662358) (lf 1409359877) (lf 1409359877)) (node (lf 12953460881) (lf 8781541979780278698016) (lf 12953460881) (lf 12953460881)) (lf 122610379350219) (lf 3440941)) (node (node (lf 10403094675) (lf 7969660047360073564168) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 972878686393663536) (lf 12953559197) (lf 12953559197)) (lf 15369789635) (lf 3260783)) (node (node (lf 121506840682637) (lf 7969759128750899150860) (lf 121506840682637) (lf 121506840682637)) (node (lf 109964384813188) (lf 8781650087062056714310) (lf 109964384813188) (lf 109964384813188)) (lf 17114718439) (lf 139649520484396)) (node (node (lf 10847144912193109418018) (lf 828753600967917590) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1695823) (lf 1040507) (lf 8412580088802280210486))) (node (node (node (lf 1188989885118226436) (lf 1103500667102363686) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 34638307581975) (lf 7969885242734605287460) (lf 34638307581975) (lf 34638307581975)) (lf 794717) (lf 3391803)) (node (node (lf 85771907383428) (lf 7305658325498614562824) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117051) (lf 909831590682116158) (lf 140200686117051) (lf 140200686117051)) (lf 57731273482279) (lf 3375485)) (node (node (lf 6375858207) (lf 7969885229540465754124) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 1704112) (lf 1572928)) (node (node (lf 1417261) (lf 8191210135125922136086) (lf 1417261) (lf 1417261)) (lf 14966972619) (lf 140204310388927) (lf 139650460008506))) (node (node (node (lf 253969) (lf 16443179112) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 999900283486847014) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451407) (lf 3342663)) (node (node (lf 2214764553) (lf 891787499989942280) (lf 2214764553) (lf 2214764553)) (node (lf 175926222913568) (lf 111063023288394) (lf 175926222913568) (lf 175926222913568)) (lf 1108012517094375590) (lf 123155772080156)) (node (node (lf 123158188531868) (lf 720657311219318804) (lf 123158188531868) (lf 123158188531868)) (lf 57730333810761) (lf 1859763) (lf 2031736)) (node (node (lf 846773498580074636) (lf 8191327228716233981974) (lf 846773498580074636) (lf 846773498580074636)) (lf 1008921229322158224) (lf 3178761) (lf 139652607492186))) (node (node (node (lf 5436088337) (lf 1103496271471706186) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 936849888971980842) (lf 1531963) (lf 1531963)) (lf 12986944727638820388896) (lf 3318163)) (node (node (lf 119859250954395) (lf 7305577262904345001996) (lf 119859250954395) (lf 119859250954395)) (node (lf 13356277955) (lf 891820485338775620) (lf 13356277955) (lf 13356277955)) (lf 15973564586) (lf 125354795368476)) (node (node (lf 1351717) (lf 8781541973183208931348) (lf 1351717) (lf 1351717)) (lf 936859236700815496) (lf 16712130791) (lf 9371765739143089799212)) (node (node (lf 11745452199) (lf 7305658338692754096160) (lf 11745452199) (lf 11745452199)) (lf 991321) (lf 3195163) (lf 1103490769484300296))))) (node (node (node (node (node (lf 548899) (lf 666609718919331852) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 855785095008075808) (lf 16040583343) (lf 16040583343)) (lf 136354476007624) (lf 3522845)) (node (node (lf 14026940557) (lf 1103503968992739416) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 7453376411968333201450) (lf 105015911276699) (lf 105015911276699)) (lf 123709890961617) (lf 3514795)) (node (node (lf 15944730714125) (lf 666609717644263436) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 7674755370644922777670) (lf 14161600707) (lf 14161600707)) (lf 892973) (lf 9371954881531346681884)) (node (node (lf 125905692565637) (lf 7010456384819777716246) (lf 125905692565637) (lf 125905692565637)) (lf 1486237360290619458) (lf 1144050661371723958) (lf 8412580083304722071596))) (node (node (node (lf 10000343173) (lf 101165808181280) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 7969759141945038684196) (lf 3959873587) (lf 3959873587)) (lf 122610245066907) (lf 3309873)) (node (node (lf 14161207443) (lf 7231799291609604079624) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 7969876242132420296752) (lf 35738356211759) (lf 35738356211759)) (lf 1859747) (lf 3359091)) (node (node (lf 8117414155484147122316) (lf 909828289194442764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106405347394) (lf 8191327257303536304202) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 17114718439) (lf 123157516910646)) (node (node (lf 126456052433063) (lf 7674611229068567592982) (lf 126456052433063) (lf 126456052433063)) (lf 5302214727) (lf 208915397443676) (lf 139650191573046))) (node (node (node (lf 13422952585) (lf 1103490772168654896) (lf 13422952585) (lf 13422952585)) (node (lf 101717107957927) (lf 8781623046772594769956) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 3375425)) (node (node (lf 450583) (lf 855785093397463048) (lf 450583) (lf 450583)) (node (lf 140200551833775) (lf 891820490707484740) (lf 140200551833775) (lf 140200551833775)) (lf 61029808136231) (lf 3506557)) (node (node (lf 6509830173) (lf 8781623033578455236620) (lf 6509830173) (lf 6509830173)) (lf 57729796874311) (lf 1007667) (lf 139650862661696)) (node (node (lf 11068532857727317475340) (lf 7674737329858134196246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1712209) (lf 140203706269886) (lf 125357211287616))) (node (node (node (lf 1433745) (lf 134702925938750) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 855775195645329446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140202699612367) (lf 3178833)) (node (node (lf 1269787) (lf 1071931485487693832) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 1071971072872398928) (lf 106115691389089) (lf 106115691389089)) (lf 66527500738633) (lf 8412490002516081475612)) (node (node (lf 2885984291) (lf 7969786154746709934100) (lf 2885984291) (lf 2885984291)) (lf 119310502125765) (lf 8523817079) (lf 139653010145376)) (node (node (lf 7449485359) (lf 828753601236353050) (lf 7449485359) (lf 7449485359)) (lf 6376071239) (lf 3195149) (lf 139653278580836)))) (node (node (node (node (lf 1597573) (lf 675621316220600340) (lf 1597573) (lf 1597573)) (node (lf 1369129474381430800) (lf 972878685319921696) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 136354476007624) (lf 3260711)) (node (node (lf 11879587985) (lf 5460866824533992112136) (lf 11879587985) (lf 11879587985)) (node (lf 855787295844155546) (lf 7969903260431649685546) (lf 855787295844155546) (lf 855787295844155546)) (lf 1013431976714764448) (lf 3457381)) (node (node (lf 88521223397517) (lf 7969669056758351577100) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 8781560015069509140550) (lf 1613893) (lf 1613893)) (lf 1648386740299874350) (lf 102266124582956)) (node (node (lf 125355399856260) (lf 7231844335302459260950) (lf 125355399856260) (lf 125355399856260)) (lf 119860593516738) (lf 206716307161176) (lf 126455380754476))) (node (node (node (lf 11074117765) (lf 1103500666699710496) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 972878685588357156) (lf 12550824099) (lf 12550824099)) (lf 999920078253867162) (lf 3473717)) (node (node (lf 1220629) (lf 828750301493461000) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 7969885249331675054128) (lf 69823216705591) (lf 69823216705591)) (lf 13134568226422340206628) (lf 3408249)) (node (node (lf 4228128799) (lf 7305766414088694906892) (lf 4228128799) (lf 4228128799)) (node (lf 127007486173379) (lf 1071975465952804952) (lf 127007486173379) (lf 127007486173379)) (lf 17114718383) (lf 105565599039546)) (node (node (lf 1342104577880973346) (lf 7674638250666331865110) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 7449731143) (lf 16376365244) (lf 9371981917422762115126))) (node (node (node (lf 9887652997286160605188) (lf 134702926594110) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802505339063) (lf 7969786164642314584102) (lf 135802505339063) (lf 135802505339063)) (lf 69825498701915) (lf 3522881)) (node (node (lf 1491095) (lf 972878683709308936) (lf 1491095) (lf 1491095)) (node (lf 1144019871287656622) (lf 107764488405060) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 135805726941383) (lf 3408255)) (node (node (lf 6510092321) (lf 7674521155976508391444) (lf 6510092321) (lf 6510092321)) (lf 57729259986953) (lf 2007267) (lf 126457259802696)) (node (node (lf 95119232770189) (lf 7969903249436533407766) (lf 95119232770189) (lf 95119232770189)) (lf 123709085573321) (lf 3293443) (lf 9371981922920320254016))) (node (node (node (lf 1187857) (lf 1103503967650562116) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 7969930279830390702118) (lf 136902151184567) (lf 136902151184567)) (lf 139652943790286) (lf 3359063)) (node (node (lf 10404369013426501148690) (lf 6051198665889813790732) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115288670369) (lf 7674737351848366751806) (lf 106115288670369) (lf 106115288670369)) (lf 1621361843598295112) (lf 8043618171436002656284)) (node (node (lf 12013838499) (lf 936849887495585812) (lf 12013838499) (lf 12013838499)) (lf 119310502125705) (lf 8523800679) (lf 136354877866086)) (node (node (lf 4228243495) (lf 936849887898239002) (lf 4228243495) (lf 4228243495)) (lf 12618104422856315781142) (lf 3211535) (lf 8486529217773582450784)))) (node (node (node (node (lf 106663500726404) (lf 1103500665894404116) (lf 106663500726404) (lf 106663500726404)) (node (lf 106114751766673) (lf 7453376406470775062560) (lf 106114751766673) (lf 106114751766673)) (lf 50033349713947) (lf 3195179)) (node (node (lf 1204243) (lf 828743704423596040) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 891813893100847152) (lf 12685107373) (lf 12685107373)) (lf 6913040483) (lf 3342697)) (node (node (lf 103914654638229) (lf 7969714092754625363980) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 972886378143219782) (lf 125907571876035) (lf 125907571876035)) (lf 2089199) (lf 125355869110316)) (node (node (lf 1324114368627269666) (lf 7305649325995941199894) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5436383245) (lf 136905708437688) (lf 9371972904725949218860))) (node (node (node (lf 13221798021) (lf 1103500666968145956) (lf 13221798021) (lf 13221798021)) (node (lf 20669939732) (lf 7674728330355460833316) (lf 20669939732) (lf 20669939732)) (lf 1810525) (lf 3424567)) (node (node (lf 85771907383428) (lf 720650714149552136) (lf 85771907383428) (lf 85771907383428)) (node (lf 96114251522628260181950494) (lf 936845486496284720) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1099004218327990436) (lf 3539321)) (node (node (lf 6375596059) (lf 882782499758440460) (lf 6375596059) (lf 6375596059)) (lf 126457663258823) (lf 1949872) (lf 126456320278586)) (node (node (lf 12550774955) (lf 972878684648833046) (lf 12550774955) (lf 12550774955)) (lf 14966989007) (lf 14093884496544902529086) (lf 123157785346106))) (node (node (node (lf 85771571798148) (lf 134704134553680) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015642841255) (lf 909828290939273254) (lf 105015642841255) (lf 105015642841255)) (lf 69825498701903) (lf 3227975)) (node (node (lf 2214780937) (lf 882780300735184904) (lf 2214780937) (lf 2214780937)) (node (lf 175926223028272) (lf 1071965575314260038) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720846534) (lf 105563585773596)) (node (node (lf 123708011454609) (lf 828750302298767380) (lf 123708011454609) (lf 123708011454609)) (lf 57730333745221) (lf 2023635) (lf 1835104)) (node (node (lf 792728653582860428) (lf 7969930271034297679894) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085524113) (lf 3514795) (lf 9150620998433449492552))) (node (node (node (lf 3288473609) (lf 1103500669249847366) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 7969786166841337839658) (lf 16644513974) (lf 16644513974)) (lf 53332287299617) (lf 3391835)) (node (node (lf 120409073868947) (lf 828743704692031500) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 7969930293024530235454) (lf 4765294659) (lf 4765294659)) (lf 15235375275) (lf 8412580074508629049372)) (node (node (lf 15235080355) (lf 7453367392674450538516) (lf 15235080355) (lf 15235080355)) (lf 119311039013001) (lf 7986798647) (lf 7084369473998944649260)) (node (node (lf 11879702695) (lf 7969930273233320935450) (lf 11879702695) (lf 11879702695)) (lf 8120967257) (lf 3326223) (lf 16443179131)))) (node (node (node (node (lf 2483101701) (lf 1103496267982045206) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 7674755349754201849888) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610379350171) (lf 3457325)) (node (node (lf 12013707411) (lf 666607518621007880) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 7305766433879904206896) (lf 12684992669) (lf 12684992669)) (lf 15369789603) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 7969786150348663422988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 1071965570348154950) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911055) (lf 102266795671606)) (node (node (lf 127005875298467) (lf 7674593214670058078230) (lf 127005875298467) (lf 127005875298467)) (lf 5436465227) (lf 1007707) (lf 8486367065097252634678))) (node (node (node (lf 9664798852) (lf 134702523826218) (lf 9664798852) (lf 9664798852)) (node (lf 11437512784544503578662) (lf 891802893152731172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510321693) (lf 3244351)) (node (node (lf 10470203524) (lf 7969741112153366380552) (lf 10470203524) (lf 10470203524)) (node (lf 106115691372719) (lf 936853188446388286) (lf 106115691372719) (lf 106115691372719)) (lf 61029942616135) (lf 3391869)) (node (node (lf 1318945) (lf 891789699013197836) (lf 1318945) (lf 1318945)) (lf 48933166964805) (lf 1007735) (lf 123158187999296)) (node (node (lf 26941055131685) (lf 7453367393773962166294) (lf 26941055131685) (lf 26941055131685)) (lf 16040714443) (lf 140203773386943) (lf 8412724206189379584058))) (node (node (node (lf 647185) (lf 1103489673596534846) (lf 647185) (lf 647185)) (node (lf 135802505322647) (lf 101166210678822) (lf 135802505322647) (lf 135802505322647)) (lf 105785658228184424664121374) (lf 3162443)) (node (node (lf 5972959253) (lf 8781541966586139164680) (lf 5972959253) (lf 5972959253)) (node (lf 106115691421881) (lf 1071967774337515594) (lf 106115691421881) (lf 106115691421881)) (lf 1108016365720617126) (lf 125354795368476)) (node (node (lf 1008911880453062800) (lf 7969732111551181389844) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 48933703852041) (lf 1728691) (lf 2080894)) (node (node (lf 1433647) (lf 972859989864153110) (lf 1433647) (lf 1433647)) (lf 1728595) (lf 3211529) (lf 125359358771296))) (node (node (node (lf 5436219409) (lf 1103512764146368586) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 972878685991010346) (lf 34638576050203) (lf 34638576050203)) (lf 123710025212121) (lf 3375457)) (node (node (lf 119859250946194) (lf 7453151215494289850380) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624713411) (lf 8781541999571487998020) (lf 13624713411) (lf 13624713411)) (lf 15168258218) (lf 136349911810076)) (node (node (lf 6778298403) (lf 7674755343157132083220) (lf 6778298403) (lf 6778298403)) (lf 972888033719779464) (lf 16712130743) (lf 7084387488397454164012)) (node (node (lf 12819226795) (lf 7969741125347505913888) (lf 12819226795) (lf 12819226795)) (lf 66526963769417) (lf 3244315) (lf 1103496267042521096))))))
set_option maxRecDepth 524288 in
private def p20837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e2ce8b8c86bb0d7c1ae459b8ac6166a2dac59d0b690a062d082808837167c20d42838b420a0a2dbc59d0b6d19ce35986728d331b0435f46058d821812349c6ab0d251a1e35c8c2a8cbf1ae434c46518d72197a327c6510c9d18c632886308c0f194430346858d0e1a1233ac6870ce9199634386648d1f1a9434745cf8d9a173a322c6450d451a5e32286968cdb1914336467d8cfa1a8234ac67d0d2919ee34f867a8ca71aec32945a78d92169a361c6c70b4d1afe35f85a68d531b142d346a78d86169a2a5c6a90a95173e353854a8013173c00445cd8b9a0022635c27f026a07ac1594c0b8b3e302a2dcc59d0b7112d62b284b48973159425c44b78aca12da2cbc5630b2d16662b1859898d315f42ca4b65860a2d92020c02b0081319e1038bc498cb129400b461f8d4a187a090c29b03a9047e09085ad023d02d601680b498c7120c0ae4c23890611b25dac5170b8d190e33e86428c1b07bc09a8c230c1a2ed2630c1ef026a09fc5da82b70c1b1834355863e8cc7191433145fb8d7217ea62fc0130641317612880ca98b701a423746178c2e06ba2f9c029008501962f98064978300945e04c5980522d7262bc02916dd31560498c53876a01b2628c093189f0edc0364c4d801a00fa625c0cb00162d72024c02b0091312616981608cab19542ee4c478b9230d2622c2fb070d174e2e98064988707a45da4c41812630fa330c6bb0cc130fe0fa806c8bdb01942f686b90bba00f40008192987b086c0364c3b83ee01b261cc4a9031917d603285f50cfa1a842884c378bc21862616c077074e30b261ac39f05f60d241934b6d96da2ed2619c077075a130c61645f180ca17c4618c5e1007917de2fb8064985f16cc15b4b5988ea2d62616c34f0b9530ae2f680648327064c0cb4b6d96da083a614c2a50e3d309e01980b4984b08641794c2384fe0aca610c5e10c49307e16a820e983b11d41e645d38ba6066a60dc5b30569190634f86408c3719f430d4c198136033260bc16d03b1305604d8bb88cbb191432e48e1822a23825cccb9917cd304e01781cf182305b40c445ef8bde01925e3c27f00ca2f1c0744c0f85de09ea5acc065079a2d642f64c0d83f614d2605c43907c2113420d4c09889a1fc2603c2a505ad18f6360863c980b0fd42474c03804e2d72600cbf104462e6a5ffc3b517fb0bf41984bfb8d62192a5fcc1f703412fde2c68bf58b4e1abc36086be97e707dc5d446838d0611ea5f8c5670b1919de360867697df142429b46b18d661ac25f6c5f500c92fae1ea849497d3088c11b45b98ae2114c2dc4be7844608d25f2c4e116892eb60418bac8d971b343658b80978b0ee4036461780ca2f1430b46158d7218525f1c169098e06725f0c6ab0c192f7e12680ce8bc31aac2f04bdd8122122c0b04bdb846a188e5cc858c8bcf188c2f34bd98c2e188e311820c97af1aec2f34baf975e08325e6c5db0b7118462ed8b808c131aec30b45d3979a18322e8c073038a08322e4c65d00ca174c2fb40038c1218442e485d10bba196c00146578be201922e5c0650bda17c42e485cb0bba195c001c00300792f56355865697a7184433e865a97a305a40cb420b809e082c2f386238d76188a5e7c3b300d92f3635585f08c4f1744313400380060c9a5d6c1151759180634f8600977b2ef43044bcb8d7218222fec6bb0bf92f261de846e8cab1ae432a4bc78bfa2f1635d85ee97870ba41664bc1810200fa5dfc09b01952ef635c85dc977717443084bb9849a032a0c9c61100ca17442fa418b831600340c94bb786ea01125dac16903292ece05180fe9763082c5d7c0650c421ae42f64bad805a01525d5c203175305ac0d04ba785fa0cd25d2c00f174700540c4437380560dca5d0c5b70bb71b2c2ed86bd8d7a169a5cfc3c108dd2d062b38b408c7314742e145d98bb218e25cec17502ee15825c0c567171118ee5c0863a973708dc5ccc6af0c571b0431545d58d62175432582d6972f082416b4b958afe158c137859697270f1c29c4b9180d611b25c7c57f0ac609bc2cc45d78d0a175c32682d8971b15cc2dc46338d9a18ca5c5c14d05b12e262ce85b88c5b18b416c85d50c952e1e36586cd0c512e160638240970715ec2e14b818d9a1ab25bfc08f043d16562b1859496fb055424a46378baa18dc120466f8d9a19ba5bdc6b30c592de610e821500d92dde14e85ae96eb07fc0dd4b7388f21a0e35886b30d0512ce2b284b296e3002c009831c839b05b40e681ba96df022c01f4b57860a2d5a470c09b0169236e5b788e1068e236a5b7c35d11c60d2c46c4b6d8c121ae43104b6b852e0a425b4c29b0b5d2d9e034815a86bb0d741a288dc8d1b169c34686b30d8505c60b781710ac12d961dd833096c716542be833896c314d429e81fb16bf0f140364b5d811200fa020c08906ea01022cdc4050b352d6e2b1859a96b31ae43334b5787760e3a5aac2ff16992d4e1da836505fa0cca5a8c485076e11aa5a7c3b506da0cca1b9c08d06e601025a6c3b3071d2d2e1da836d06612d262d382d70d7e1b043244b47853e16ba5a2c58d095e1abc345c6c10d152d0e2d3861f0d4a1b121ebc4d316650f3e1e783d700d92d062c685b7167f1ab459ec6cd0d952cee05580fa967315b42c74b378a8608d259ac5a1044e0a8c1404b3382e607f40d444198872167c22683e10831) (ReplayFast.packedGroup 6 0x22e64cd88b901ae27e24abc0d1114922a645480d701ba252a454c95701a6263244dc8a901a2226a4b9c161053a056a468c8d11372034c4b94a6b963629c453584bf14e52c6e5988b1b09822c72598c4c3098e2cc26e8c2d71b9f193c36a4dcd888a03d40914dcb81ae03744a74dc9888a16ba6e3c49909b936062d58d8089ef13d427b84d699e304bc67840038006065a6e2c4450251370e0b28dc183e2065a6d4c0251b512ede0158bb69b7f01a40b04dbd8a52128426b4dbb85fe0e3a6dcc099020e03aa6dbc5830b85109e21380fe9b6b10540774c2f827a07cc6174db382762fb26d8c42916ad36be0f4819c9b5b00d41904dab814e032a6d4c0810085360e30986450a1934566c1850c8227053c68a8590817f044c05f4da7853e0494673809d01fd369605986fc9b4715ec2ca4da1852a16ba6cfc51d0b02170263dc37f18f60e0a6cec0270089366e22384908583160c16085c49b33159c2c54cb39966048a69ac49b192634d427c4d97893212ca698c4b5096600dc6984d95893606cc27d4d93862e0c6400b4c5f8016317a6c8c2ab05b1363e5bd82348c73160431c4d8d8af6165a6c5c57d0b2d35466a8847a92ab14242db410592ae255408288f69b1308dc31886b70b1d361e347862e9b0b088411b4d838cfa2fb25c2c5791709360667781da9aff1aa434784ac99eb0e9c67a4d7d8b421a626bdc56d1af518de31b86d08bb317641204d7b8482163c2ecc5d90d6d35e628b85389aef07f40b981a29aeb0d6c255874c9ae707dc6b64d718eb20c4c3a4417982f205ec2b046818cee1a0423d4d6f83c22fb26b6c16b034535ae0f7813d0cad35a614480f89acf15bc2db4d65811e01b26b1c3c3066d35860fa8d60987306f461c4d61839205b40dd46cb8d961ab26afc3931abb0e4447d4d5b97ea2ce26acc90301b623a26abc091010624026aac4d30351354e0fc821e9aa31a143614d4f83fe01b26a6c037002d352e2c285609a9307840b381bf0359351e1d784bf064d35160358069034600340214d33877634ca6a1c28903fe0b226a0c28916e934fe04280589a7b2dec3254d3b967e2e2269cc497095d1b4e34286d29a6f15fc2cb40bf813a03e205cc0bf001602e269ac201039934ce18283328647158c5a3431b8636003c1914d3185fe0c72697c2210c6208d2696c5650b5d34ae11082ab04810c062ad84b5096600dc180831c9703112c5c04d29836e2daa693c49b09f134962a985ae9a47111407a842e9a43159c2c74d1f83fe0b3268ec49f093a005a61ec2131879346e14b85ae9a331494291806d02a60f6c2484d178a4a01b268acbfb05b1054e0a9806c9a2706dc27d4d118b4e14fc2c74d0f893612d2686cbf50b15342e0db828a9a13145c29a4d07843214e2682c5170b85340e5fa858e821705340854c0b981619e4680c6b10b1d33fe1db8cfd87b601b267dc3ab0d0d33e6041806c99ef002c0c449f185fa0d9c19849bd84fe0ada4c5c033031d261e4c381331379261e4c58987027627c24c5c139026a04f44c54cab812232aa4dec137026a26f267ac2fb069e1956193865500792cee1e08b3b084e054c2344cf38122313a678c1e505aa0aca677c565031d33b6010807706b600f2675c4a109f133a60f282d517da190c1594ce7888e04a2672c44301f6002c02b4ce38146032a670c0a301f12cee2138b3a99bf12fc28640fd81f203f4055842c99bb177401e4cdb805a02ea66cc1d10b5d335e018805899ab0ba40b04cd386ee011a668c36b019633046464ccf803e00f2632c4a718c93336209846899971204591c3b708d92c1e59183a3075a2c1a591cb2307422c2a664c4c9099e15822a5c54b07e1331e0b481e904fe06bc30c8be1198d32f60478cbc998f08f46214cc59782047a661c40504f53306124825506130c241838560997f004405d4bc783d62f1a30bc1eb04fe185a65ec02d18ed0bb617685ae997708ec0654cb98016033265bc2eb0b5d32d611d80ce996700b402c4cb18a5a1702657c49b096513f628b84fc994f0b341678299194d32b603583dc995712140af400584fe07ac2fd861501d200140d74ca9805a015a651c085005e328a074c27f026a03a2653c229052132960fc8c509947074c02c4ca18a3201b264fc0370639327606680130661326e12f82590ac132661e08338992f078c260850c96bf081c5af4c9587820cda649c49b09fd324617e8c8f87820cc2593cb2907622c9a08bc117023216ba646c3b50661322e1da83dc8ca7158c2d74315832e182c329831499130bf419c4c8789760ce2642c02f00ad320e01e8bbd188532062b1827498ff00a401f4c7d85ee0c9a63dc3b5067131e6173827098ef045402b4c75804a015a639c3d50a7931c61038c6f878601b2636c5bf08d9311e2df8207059d30ce0418058832300440c84b63840e01b233ac16903c22d8a2a5c6750a9530ae0438058983f0bf418f4c1d8b4e2f6632782d897a70c0c1808560979b04dc3434b8d823604742d74b6d83c206fc0b38b6397b206b25a0c027007d1b3604d86c9806602ea011c0730046071410546c781220f722f3c5e7009d1b1604d8c2684d72f840ca426384c6156413546c197a60c9a35fc59d17991aee0f18c328d730e9c62346b383c62db2355c3a318391a960f28c1e8c23167430846a38b3a2d02350c56316c5)) (q (ReplayFast.packedGroup 6 0x27c050856095cb08b4132492d95ba24b41c98ae49d8703fc08f4ec1853e126c2b284ff077e12cc17f8dc9071d2e1e5c38e4c8c2f05a430b4da780a204920a9c15300da01446d34ebf87ca10ba710c27b1d3d0a3e14f849b036e13ec75f8e4701ea1114710828f040e16fc6534e47893606dc27d84ff077e391c1c74e3b9c76374a75fc1b7093613fc27d83bf036e3aec28d806c85770aec0364ebd888e2da275dc29f00a2085c0ec47d387f61f4a75cc3811cae00fa745c1811d153ade07a84329d6b019c1674eb3891a125423281529d6307e41674eaf85560b5a2cbc2710b2d3ab60c087129ce70f4c24a4d5b8afe39ca2bec57d1ce534662238d190b8134066ad8e310f5929c653884ae8da316e468086d098170fdc6054e918302150a28ec51d1b3e14dc65285348ce73a44036441b87c219cc20d467184e236321f7c67107dd064601981908d0310e41fc868108312e1e5c38e689a7b34f411b45f98c5617e2339c67307dd3a6e07a8e9a967f12cc01b81888b6f163c59f85b6981715ac6054955967a2552755c40916b532fe0068cbe9d53048c01881269d4f364c2594ba397460c72752c06908d930ce5b9858e8247048c61981269d47003400a831c8fb310f421d87d89a97159424c8d4a8a87340c318854304693a863ad84e50e9115a62b3856d0ad21eba74fc0cd04c53a761de846c9d370a646884e99851a3a5e1178231002d3446091812701060582681c6b71a21150e2a385431a053a5627985609d270af42e24e9182a20bca6e8cdd10b6d3a3e1e183309d1b05c40c44679893212da339c6730cf13a2e5f88c21968a1abc2a48c2094e3150c5384e89855616e2743c1810e29181e05981450c0d3a160fb85368e37060438d4e43829a390a741c55d05153a065b284da9cff10f422087049cfb05346c84e7b96f639a22eac5d50b191c460c08710966f18c459b4e79810601525f2c54d0a9e135a2e7c6950cb516d622985b4892f125c2b48be48aef08842bb85ce972f0a845cb4c0d981a14f235fc4530d7d39de2bf84090b29395672a8b389b0f361c2c74e758af61702739c4050b29397e2b48e5e9ce30f1c28485389cdf1424736c2090a7539ae0c08e69844208d26f3cde70b4d399e6ee84db0a76236c5f9430d802a003c1864df38126087a697c3d50a692e4e1048b92968734bc2d346c3852a08a415c828c8ccb2d0c0e3439b809a1b0c332839a861b0c3417f8df29ccb110421e86fa9cc70aac60e462d84120752303c2ab0c590b6e303864f029a0a5c5b5828b01ce0a8408582db009608240ec4e3f876638fa730c3e501ee10ba72fc4e10b1939761628e5b8b06171272cc4531aa1395e1bc802b0701386e70d85c48d1b1a342574e558442361a3b4c4e50ed1394e0a386f68fab100420187d49a03159c6804e2f8ad638ba326c64d05b93946009800f0175393e13d88329c9b15cc15585b69c9730f429c4e49861a391e17f84b29c7738ec3684e45970e16da316c62d1b0938de2ce8e36962f1a6435386af16f62c5c2c6435f8afa135a1aec35f06b9390e16e8bfb0b1939062a685ae9c7f0efc29c4e3d842e077271dc6b117e138e63538b7b1b0938de34c86af17e138d62ce86990d5e3662719c57b0b8920be417847308ee20c2718c59d0ace340a5facbf50b2120be4178475110d38be1fb8d029b4f111c6d341138802044a5e3c135178d185e09a8616841701cc1054e2d8112011a715c07f041d26f60f589bc99bf0ebc66f46b980f21ae2359c0770d6523961e388e499ab023c66a48d5869e23526dac1371b6938a60fc8d6499cb111c67246ab80fa1aaa352c07b0d49383e1d58386988b0e9c6224be383da2f8a0bac1751c1d389e05180cc9aab08146aa4e2585561a7a0e6c1ff0399388e26380029c4310bc2af82909c3f08040364e1d878227c270dc559051538660c081c69c2f1ac42c64e1582aa366a709c1f7034d3846008800b031d383e12381a48cab05ac0d241998caa0662706c2ef1c0d016e043805a800719540014de3878a16fc2354daf82d236ba3fac5750ad615c43fa48e586922bea46dc5850932135a1afc35f11b50d761af88e306ba23921afcde306bd109e055842698eb020463a4e0b82da0632704c3bd085211aa703c08f02b2058410f8e05888e2d1a130c4db09ae09840654e03836e0752700c1f703451f8e1fc83fd0fc537fe5b481589bfb011c0228069001e0cc26e0c4c71b8137ee2da8b3f0b1d37e62ea8590999b12046664df78a2a136a6fac42901f5121e24385ae839b0a140e64df3831212da6f8c563080d2bf628882e515f91936342864c9bdf155c2af826c95f72bec1aa835b162537b61ad88689bd7111c2d74afd8b620b3a46ac34711a92bee57d836115f937a608780569bcf18c411c4b9b8ad6163a581cb9b0b190d361a6887706b221a21a6c343069e0d345814de582d2064a6f1c34d069e0d245954bd183d22f42365c6cb17e1378607a822905192c5e2a1823686bf37841af8361162d37865888363162523561a088d49bbf16c42364ddd893212d26edc6610c15137e24b84ac89b7137c2aa84da9bb304b44744dd783a206226eaca7b03822a5a6e9c5670b69373614c82cc9b0f1abc610c62b0469195600380010ca92cc614c8dcc96370a6c10c82f494e70a746e44a719b0e08d24c6cc210419) (q (ReplayFast.packedGroup 6 0x1f827bccefd0a693dde1ec853c9eeb148429b4f738ae63dc62ce82af17413b0e28b85351d8614da7b7c4a10a4e13ea316c2a3166a0b5c0d5862c9edb01440ee4f6b813e005a7b4c2691a7e03327b3c18114e13bf61e28efc8b03160429384d89ecb09445df4f6382d6262a745c5670a0a3a2a761ce75194a2e0a6e9c44f1ba5247e221844701f500960128ec2922300bc61541098942247a083c109020e24427b0c02d18553d7e28a8cea8f9f08047824109821224423dac1ef03351e7e3e787b5055e1e7a711c3af1c453d76038803c9eb70ed419b4dcf9b9e36424f1c00f0085244e0098c8c8d8323ec47888fd075e059417b833f0d81244648981031221041e08389e29147228c07180d71361228e45180d911892e760d381a304a62e727acc49b1dde31420ddc29d024905e60bc81ba9eaf0ef46dd4f5585f610541c3489381b2224a7a9c17916e90b8617085ae92a7035c4a94f518986000a5ffc36517fd3d3e31386a4998f23e447488eb11e2331c4794233802a004c1194f4d81a223da7a5c1e1041d334e0468cd29e9300a4259818e81430a7c0504f4782e607f40d04f45975200a4033803e9e87009c05d4f41811205823e5c3bb060a0ce2383c4c11b86184c34b84ea8b931724193800703251be638387cb028e1be2383c14f028a1c1a79fc3b10a253cf62218463085d308610281a694e330842a08a70984330842c64f3b80ee263401e46d187ee1b42726cdcf1c993ce61de838e9e6f161479ac4a109b13cce71f851909f1341e2848d06984b0a6c6124f31806e0bfa797ce990146005a592c3a907460ec459246378ae618dc34f4f2d83fa01b2648c365192105ee0dd817b09f137d60518df485c70b8c2d74f2b893613ea794c5170a6d3c9e28b84fa9e4b01dc01e4f238942344a790c5710c6e16e278fc55f05190a0e15182829e3b10f434c4e9b888a3a6a78dc0f505320a32141c22305053c662008d889e2f140c71b4f1586862c02789c0d301a222da11fc227054608fa788c5171e1f086429b4d0b852e342a75fc4d31da938ae0f38e2a937b04d44de4b0788962c1a75bc4451d6d380e14b8e0299d3111475f46d3825e33a2360c4c70d82370223cc4790da62e22786c217042201b2785c43b0d4d3bde2218ef69e1315ec2e082071c653c1e01a831c9e0b02445e24f0382ae3bea6c4c0b31b11345e2918d169e0314942e34eff88ca32c277ec1fb1ac93bee161806c9def118c2484d3d9a7a3b7a766c14d087e11ea467c971119e034c4db4e3d80a238f2127c24f0ac13b2e2ab855901593b0e04080589d8315742aa82669c8b13442b04d27853a055467344dd8b0a13724adc43d1c5d24b624f818509690e2677a829f0aca0e242d7449d80ce05821c4cecd1dea12747228445088e3b0c24d8ec112b6349c49683891ac2004c76585389d8712e45b88ec51d8636ec6934ec39b7e3b0a722c28f1de937ae24f84b481e3005c0788e9892b711147608d271ac2256a693c92d1a4d255e1528e4517cd22be12a8560915322a44578957112d29fe1118ef6944f0a646f5491f8a2a13ea48eca7f153a07044954919923229dc48f81c31451246648c81bf038a247248cc9190382289a77cc2ab054a1dd277bc2a505053bd624d8d311b313bce01480449de313943b84ebf81e63afa773c06b1dcd3bbe0fa81fb09f53bb624d8ddd0a2a358427d4eeb805601126ccc49b096a3b8c6cc430d9a1e0c34774cc1109363b8a773c069043d3b362b2829d1bd60a742b28ecd0b5d2cfe7758d0e82df15740b78b3e9d9b3ba40a88ecd1dcd3ba614e85651dd2086458d82f3093609dc127824506021582775c49b1a623b6a774cd0f19ee1b246878cf71dd2111424e8ec299ef004467b4ee9853a3b9c10c8b1b05e60ae413b4ee789361114687830d1dcb3044771c03709650bfe17f801692b738fc1c7489d9322256c44e80d712a10c3624d84fb09fe1464186838e9dc308640ee4991916a22ac06e8990916b034406988b4960f0ea45834ecd84323b32185c30b071d3b7624d8ec09507080c0d1449d9506127476e802f0312127c2594d2b8ae634aa76fc2a505b13b6e24d8d2709fe05b476d4a838aca0a7c6f58051093a2a0c25c4edd893a12e2614cac115d216cc5754a8383a63b322ecc5670bb2348239cc5851dae1582397c72d0e720a8c3a347218e5e30a43904a33954228cc0df8a829a7f09a40538560945f2a7451781bf14fd1276018849d1a7e127476c853c9db713fc28d81ba9b33126c27f8c11096934ee2b38d99054234ea76bc22b1dad3b660188c2a9d833b0427d4ed7845a005a24ec49d03a6014414f85651bd63b36766853c8e5f0aac157872e9dab08140d14ecd87ba0ee429b45b78ace16da6fdc5671bf5127601884b5093a0c72496c29f0a32145476084f5036a06cc147849b1d9a12cc25a8d61039e24b429e8ed386e23b3e2ca8ec996b615fc138492d8aca37ac3f184b304f63b242598565034624b4767827b1bd6102c4958a9d15b6296c56a88cf00e6130c00d8cf49d930dcc1ba8ec8925b09ec4968ed187b201b2767c31706713b362b2829f1bd61464760828f0936343c6b081cf096614f45b88ecb87ba024407f86c9023d3b264958adb07262b82763cbe70f790a061528280846708cc5e94ec5806a02ea572c57f15c902862238652813f) (ReplayFast.packedGroup 6 0x16c4296850b121111560468455067617ca22ac1f1075e131c22a84c7075e2f545f08327000e3702213c07f03e20d24711441f80f604c4403405180a223cc0bccd8317a101461e0880503fe353c1448089084e23b409688e917663384671841f04be01440bc480789821f060f18d14863f130418f47b5920212ec0f18039041220142f683a1074a0e8c47e8909120a0b8c476809516be23e406b88e90f822d92171c4bb0782134c478890703c61484679806d120202244478361083a23fc1718b64883b0e7c2f642e3920e2404044888f06c2134c47884bb100a107447c87c111d20b8c11e88fb0f6a2ef467647c18656132425d87c104761ed45e585dd007a006406680a70e71107604483c1100a16fc6118c5b070610941718cc904b3096406742e389a613242678805083a36c427a8cc7040e16fc17182cf059a08a42b08425173d1f060658dab014a33223d7c8e904ba032a349c90702871ebc71581e7097e0e840a184558d3614320a1c1e700fe1ebc10684bf068e0e84403869309d613b42828cdf0c8a197c2fb8667079a10f40a1845507ee35423d7c1e70c42197c66f4051853e0144094410788021f7a082c10702091e7e3af82a50e611e663cf87c105461eba3bfc2ab054a1e623bec79f05560a943cd47778efa1ddc3bf82af0f111df677c877d05461e02427cb390f59210e06d80e101c6252241dc0b30dc920ce6af8978902720244bf8395120120261cb81cb872223fa05ac07b16d9013e10c804f1f2a158c10c827b016a086441281cb10b201046698bc11012210c1cb88568397072c066881d07d60fa4429885b078230f22efc2f71a8d02d605a82190bbe013c10d82131d4600340d185e98a2a14d22efc5df009e086c10c85e91d460dac7c845e98a6602d4027854f0a9a086c109821909ae068c0068ea28bbf04fc10d82190bd2177a3ffc3c31d7e134c00a8338816b02d40e580cc8bd316a42b1827b008e21645f58f988bbf013c10c8f948aa70e8423b8345079902d62b1821904f602d20e9c00f066502d602781cb0a9a154c10c82691e6a20740688f431025013e2b1821904f6013c0e5821903a602d47cf80cd01a6207205ac1150169074e02781cb0432336c41280dd1f3d013e2ef80790ffe074c00f821b043206f44048833009e30c42f448338ac604046eb45df8ffe074c00f8563043206f413d880910ae01c47ae85df17ae013c08080b91f3e3e84070885883a7074c10c88091076074c41981c91b02086442783971087158c421483b8ffe074c10c883b1013158c13d8808907720ec419484384f6214241dc01b0392153c0de810909f635cc299883b108605a40f481ad186e3d72427c565107f00dc19040bd806a02f2419c2191065074e10c81d31067158c727482396ca13e218fc1f10bd9072e2b1821904f6072c7cd800b04360c7c03a8071104a31dc404431f987a072c04d881d1f3615947088833003e086c10c81bd063e17ae06b8824863f004c005839d0aca02e465e81610202202423883d3009e215c2f5866d079a0cec1aa831f10a1072e7cd82190ac609ec7cf8f9d10b23e8442b8079012e16a42a685ab0436084c06980dd103a2094051806d10460e746df81590906040468c8127039620fc6538bc7109d3e8610c856304f603745ee88249f3f158c13d88129f3b3e6c10c856304f603844094f9b8016086c10c8ea29f331d5c2b183f70eb93e4e1e183389e6b158c13987f89d4700fc7ca47ff84360cec79a8f931f323a8c441886b10ea0d3c02487fe9d473e4c7cc8ea310e221a41a5834f10da334c3fd4ea386763a8a7cccf991f263cd419d8565063621aa7ccc21318a93e5e18d88709f27158c10c827b1f260d6c42e4f9384323e4c7cac56304f61fe26c0c015001e36027c9c33b06b93e460078c8c9e6b0cec79a835306aa3d5e1ae88029e6b0cec2b2831b067621c41b0835d0ff53a8e2b2831a9baf02e40ac827b104a03744094ccb83da143a5d1c5151e692c060b7818a8daf2c040a781470dad2c0639f81450db902de05b8b010b2a3b0c6654b61815203e2580c0b71d8615545918cff15f73bbc28d8536816f02dc3a4464d829e193423d40b796c214f405b821b174502de29a8515192a02dc59a88d511ae2c041a188e291af0d2419e88d6816f02dc29a85190a7a2cd446e8afb187a2e8e5d180371a1e0c6a5d1c31b1746343a59ac35d0a7902de29e835d016d25ee045804886bb022c02340b786ba02dc46c835311a614d428c853d187a25ec6cc831a92f713c423fcd31063502de29a8519181a14f46b28ec30ac62bec1b08a19166a16bc23f846b088a2dc418d8d0f006e037405b897a883b10747ab4b3595f60c6c68780371d4614f46eb8d0e8c772ce431d8b349f1f159c5d04dcf9b9e389234bc5590aba135a277c01b09de3d7434b85e49f1b281c06b89b29f17034c4b44f898036082a69ec2231a793e1e1a78afa91bf130c46f4dd58c5639a2492cdd512493e1647784ab11f53e0e236844308653e065ea83268ce707e40364237853e19ca07bc49b002606dc1188d1319262dac1df80f7071d08960db82971c06076c04280568163089405882369eff158c2064f7d885211a2786c50314e1188e2b686231cd13a1e74387608a93152411a46739e1a19ca7b3c5051ecd3dee0aa848e983f00ac60f47e18802)))) (q (q (ReplayFast.packedGroup 6 0x19f464c89051c4613044834e238b6607bc79f4c999786004c64c88fd019e135447884c7014623ac0f781350476174a5e1c3af07563cd24a4c9490b0a033a4a4c0a7014a2014250856089ab25245e1425f899a13542b041ef83be00440f7825f0341357e4808d571a3f0234620cf9111d9097e68f8909188223f40f78805045a357c293852904be029c1f288e908de36d61f689049abf07bc0ef8d3f8022068a68fc1ef03be00440d081f31a3e23e2620c1ef18823e6c0f7801303e6216c4844d1f90ae07ba620c1ef03be2f0e00881a096eb0d2463b888e8b7b0fb447442c98346097e2658e4483df23c40f488f303de23e4164828904be07c448485bd120a180e2df8e2307ca11ba2dec8f103d223cc0f8890909ea23fc0f788f905920a24475827d03c623d40ef825f19ce223c71488ed188224040318097082a36d43018663070e0bec6af88fd13e2393a164c8f103c623d40ef825f19ce223c0f788f91c5223b403681e911e607c44848011100a2dd410b82c91a3e08b42de80a71f39097e47881e911e6078c47a81ef11f207c448481df100a3a547e382d117860b3411688ed05ca13cc69f825f1e9a23a27e3c1f112120efc47f83c311fa0bec1e2890503d223cc0f788f900c6025c13e828911d610546da86030cc60e1a74ac1f10a5a2422620c1f112120ee462045bd8b7a3a527e2c5c10aaa13e265ec13b026e32f27dfc0cd11d12d660988b5888b313040f881970c2619b43228458833b004438b83a500f212ec7df819d11e205cc47981ed1a2906767df819c9f87339c0368fc1911e2bf60478fb2833b07c41d2807902c6195c5f68be10cfa067411e88f711f207e457e4fbf827604b409c890511da23e41e08e289f7b0d844834ca791f204e44748135194d1aae47e86ab097e241a355c8fd05ee0e8419d85cf864e2f5433486aa86f723ec47e82f707420cec03c83bd1f7a24241bd88ed0b9e022c6738c3b187e07e447888f311f2131c0978f8103d5173e1e3837c86f70f1c020808f06f6120c2e781609f7b0ef41e381fb19ce0df2457c22d014e22ba7ddc3c31f7307ec6734bc583f62f127dbcc5d11ed3ed604680469f5b077c0f38ce711e901e603c807d1f593ece06b88ec9f6301ec03b8fad91da01044474fa983ce083a7cdc85711f1325e1d783a5075623f448088ff18e30dac5b24c4d86ca0cc2607c23b03412d760368d4f03be080c0fc88f311e223d40b48c71032e184c3228c9688b307c41ce83c1076a0eec2888905120223fc1b08079083a11641e64b4f80f217c24f1c3d118751c1e0b988f3002a07b4484870716be24141f688fd10b7134c7c9470783c23e6c47a44f789ee23e4383885b11e513de0f281f309ed1c1e0f081ed09ef23d44848093077230ea0ccc34f0986066218ac08b03ee068c01f858511d201044768fa5005623dc12588f9062a23ec483890106a60104476807d0116011c7d5836f11fa0e8417b8c4d17aa07ac47984f710250c5602088ed19a63ea2020c70711fa0c54020890311ee2d740058c5d07d623a2383c707062a25246254707862a02243838905078201b41028c3b008e0db429d497986da278c5a7470791d201041f48902862b23c4483808912f2242418a88f518ae011c01f88ef067600ac3834315862a23f44838089008e316419d836917af23bc383cf850e0d25e64788907011225e447a831511fa3eb40238c5906d23e1425c84b6862b241c020890317ae24041b988fb05ee0d2c26181e3011200fc62c801911de3e140b283148083241c0448cd3008e3164480836f11de010447e4979920e07ec2998901181e23f41e18ce6808301045eb89789f5f0cec1ad833305fa23ea7d6c3c30112387a638c4c3098223f463889089f5723b47d4c0d912053e9e0fb88f5040a24240ef807f074a34527d2c12d025e3e8e474825d11f13e860df820c9f3b035c4744bbd977a00f27cdc08f11da022c7c8c0d7111d3cd647f87cb11f93bf606b87169df30fb438b4ebf97be23da5acc3a316b13a8e4808d57011a0dac476888f1c9f038c4814e2b874a2402711c5bf09ea3e0c2374e0d811a022c29e4df596962402673c08b00d92ece6fa842919ce0a645d94dd7825e079434341eb83d6195a6d8c05f00c20e841cf83a3074a23f447f890512121f2c77e82e311e931060f181e911ea31044794d83877216fc6c0c48108d9354602f80611aae023c1d0839f07460e9447a88fd11fe241448482e30f9535361828b4a99bf2f4c6a64cdb91ee09444744c4d864e351c25d84c3121223c46268ed4997b23a4653ce2711d531de19e88fb00560cec0224c378986241a38bc0cb11d112de47988ef11ea075c0df871682ef05dc0b988f302fa01a404588f503ae06fc61b8369120e12dc7c28716986f00541984b9f866201a402145cf85de23da020c2f7173e0e8402084ab0b9e130c4788205186e0efc0e54c37811201b2618c0790079173e2e78326981f23dc02081fb100a3832274c4f511e501065eb8903008223ec17b8b9f1212050c25f8d4711ea196c62b86951f0a13a42c48c0f11ed2f5e0448325078e0fd45eb8379008d2f5e0158b5c978f01fc1e64b9f86920d1419e888f12f3240c02088fa9293094447b45cf8b9e13aa42dcf4710af092c47b42f985f60be447e88fb06d201222f9c5f70326198c00383868a17) (ReplayFast.packedGroup 6 0x3ec459d83c319320cc259dcfb10c7e06a425d87c1121125260fc81ff11ea23cc7d88de480cb18fc02e823b029623a40088bf91e8e068447a88f304063ec447c813900ca35bc15186271e951a760d484bb00ba08ec0a588e900220104476812d129223e411e88f10d3a06841b68fa71201252634e814b11d20104476812d0c7e06a4196836d1c1a2404483806d00f2081c0fc8203121223d440388f08d3b004c0058b9e8cf701a4198463f8c7e19ec47c463f8c7e223c03081a90976017411d814b11d2004c008823d11e206847d38df48cf718fc447839d00263834036820712122d2c715463f873a017411d814b11d200446ac80d7192e23b44848d5511e208f447c82071aa201b230bc8f91a9e23ca2f9c14b0be623a20d4c01303520ce22f9cca5012623e461d823d11e106a602e823b029623a4009801100d60e741e083b5078606a44828901121223c409d8079066a23a419d85f3063e223a02ec14b11d2004c02e83c107760ed448288ff12020fa44818617066a0d9c6ae461780ba0f04482814b11d20e7409d83b5120201e40f785f70cda2fb433e83c3121201a400584bb065a010c447890706c20f34229851080bb004c02e83308b77010406c88ec8a1b2f0c47d419b9e4a00040ca405d8676052c4748013100a16ec47c863f00ba018409d812d0266241447688eb015202ac28688f10672066c6648d570c2d066e0f78013100a0ce425d8cc903362424309866d0c8a0f3428884711bbd1436101850c8c7f16ec47c814b11d207bc00985f30672223c25d8d5901ae0dac47689011c5201e46d8863e8b77052c47481ef002604e419c84bb0be6223c6ac80d706d623b44808db100f216ec31fc5d311e21866269853a8be701041b78faa8b77052c47481ef002616ec0fb81f903ea23c447c88f3027217cc32b807912020cc41b5836d0d3916ee0a58fc311d11436036814b11d20044402813b025a04cc48288ed11d62cec054825f034501960a588e90a1a23d42dd88f103ee019461d8ce71f81144e0088c0e80cb143447a85bb11e207dc0a588e9027207bc008839d07820f0c0328bed120a2424320867d185e16cc11d8513097606a22ddc14b11d204e40f7823d0c320e741e083c300ca24144848641185d14360a588e9027207bc009850d11d616ec47f867b11e208f44a485f30c7e195c15982b719e20e7c1d482d30b6223b44808905195603cc5a84949873a0f041e18d6f120a2524484467b8a1a23ac05580a9029623a409c8011100a097c33d806b073a0f041e181a91ade2414484823b1293190c617467b900a143447580a90156097c33d45bb8a1a23ac05580a9002620141dd89490b7623c24a4c3bb0c33052c47481ef002605a411e85f30c3206ba2f9cbe1190e36ba286c14b11d204e415081ab012e039c2f980ef082625242868cc692930f041dd8905082a23fa286c1ef029623a409c89491ade19f40098bd7121219ec25d850c834b08ec0d2494980260e744a48bd789a60ce24a4c90907562d5c47f45f3829623a409c81ef0c02019427588f1129217ca5e1cced120d25261028909074a240464b814b00262d2c34ecd59111d17ce1ce801300da0ce42698909074a3a8c19844eb8bfe2f840b4823d0329052e0a584eb1212081447885f3040223cc65a8c428be7052c2758909040a23c405188eb040e23e410088f304fe05a40f7869c89d7052c27588f503ea07dc47988f10be6182c4a484bb17a125262f9860b029613ac47a81f711e207d447981691292370447e4949829601ac33dc013067117ce05188eb029613ac47a81f911f207d4479827f03ee23c40b481ef0cf516ee12f833889d713ac47888f704a2033a275cfb11292052c0f784eb120a0ec42dd431f863e241a275cfb103de004c00580110be60e941d783ab1786240447e88ff097632346488d4d067623ec447890719da2f5c2f186270d2a083461c84ea8be73ec44a4814b03de16ee5f686270be623e42dd888f00821a9447645bb929207bc0a5806b0026388c47e84c70b75388e19c83310976326619d85ec8be701ac03385f29293052c0358067014623ac0308137026a241447c8b5f0c2f24242f9cb5d120d16ee65a85d28297052c75f88f889ab0e741e183c5077e23f44828f5511fd052e05188eb03de04d40a5845f09aa0e741e183c5077e17dc47e890511fe198c7aa44d58296117c05188eb026a135447880a7014a07bc40286170976332447e894911e616ec27a890511fe0eb420a85f2929307bc0b4827f17a21a76305867b8c1206ba2ddc4f309ea149c2b08f830b75185e036814b08be028c47584d511e2004c33d8617129223fa30bc01302961a747c988fd08be028c47581ef026a135447880a5014e01b433d85f70cc60bec4028387082616ec2b084f30c2d16ee2dd846e8d3b052c22f80a311d607bc09a84d511e2004c036867b0bee198c4828c9911fe10541c382fb0d393266475894989ea185e30b88f28cf719ec48283ad0d3b3e4c47e467b9f2623f41d0890107b6145c236445f80de01e403683b91201052e05188eb026a135447881ef012e24244a4806f00f201b448083b5076e23f448284c70b66052c34e8f3e829701e448083b7120a0ecc47f841500be180433d80eb08be0404238814b16ce23b24a4c9091292028c47581ef026a13544788bc317da)) (q (ReplayFast.packedGroup 6 0x23f4483814311ea0d74095890300a223f4483814311ea0104476837511f61aac482837b039504ae02888fd120e0d1c03c83af008223b42a986690cda2f5419382fb07ce0fac47f890511d217cc1de8fad0bed01462848051076a14d2028c05111e204ac47a808b187504ae737808d06da011a028cfad008223b40288905026204ac47c827d11ea3ec415986a484fb0144482812b11f216cc7d6808b187e23cc5e886130c8a3cfa095c3b1120e0104476841f11ea07e467340519f5a0104476827d00c204bc09588f900a223aa13ec9071f5a09f447a8fb1056618fc4748807192e16ec48142b380ba18943108be119f6065c6e188ff02c623bc1828029002d09f67d6808b187e339c47981f911f209f411e850a84fb2f4430786410c161984045805d05660be4630827d056d0be65e8860b0c1205a415281ae8567017430682b304fb23ac13e80ff082610a447f83ab05f20e1a31fc04111da017435288f9177223da301c3bf1f7117ce47681310256241447583bd17663df22f6c3a1067a31f2297c04111da0e841e2890518ee11d45e3451391fa23c40f18079073a1a4c48483c5120a2dd465e8c370b91142e0af88e882e723d47d881a302d605cc4778b6d11e5135609d813d1f450c5626a8905074601e46b988ef003e0c541dd88ff120e0d8401e83910bca23ec33682fd079a11cc481836706690c5618a806c89ab0f0419c845f85fa0c140e588fa884f30ec18ace1305bf023c47688f704a23e72164c05d07d61eba15ac1e300ba17845f0819b197635620f7c3c703c63ec425d841d0f6a23fa0d4c8f905a6306a0d2c37107b9064e447814b02bf0174066414b80ea23b47d888f500f2240447b82ef17ba3562079c34f1a8d02b679688f30bc6189c2ee865f00da30ec102820311ea242447c8fb1075633ec7d482ad199502ae0498bc480bb004c02e88fd015a23ac055839d075a0e9c48284d511fd02ae05588f10352241402e88fd029623a41f5890301e601e47d882df120223d403584810be607ec0fa8469121223cc2638daf1bb60b22079c05d11fa052c47483eb120602ac47881a9120a02b44758193025a04e447688f90082120c275888f121203cc6798901084e23d46b282e91b7d03ce241806700d6308c23482c301e6057a0c9c0ab11e2069411d82b511f2017447e8c37015623c405688eb03de00446f2819311e605941448d411a8623bc6b081bd05a62ec447a41a580ba23f405581a511e10ad602e88fd029623a405588f1047a069661b81ef0156174c47840ab8352241405581ef03ee23d47d8814b11d2080c47c81390bee198c1648bed0c8601ac0d288ed05aa04e423785b1018e0ad2164c0ad11d6017447e84130852311447f41a5815607bc0fb88f51f62052c474820311f204e42fb866300d606a448280ad11d6017447e83eb1206120c274846911fe104c62240ab88be06a448280ad11d6017447e814b11d207bc00883eb120603140558909062a223c06b88ed090613a447f81a50d7102ae05688eb015602a4008880505910c5602e88fd029600440d08907062a050c47a44eb878a16fc61144e9877a3df226ac429071d117e0d48905029623a44808cf3076e13a216fc06f00f201b41db8900834b12ec0d140ad815a0694484814b11d207ec7e181a51212052c474805d05be23f2056c1a51212052c474805d11fa02b416fc3c51b6906a602e88fd029616f2056c05d11fa052c47480e7034a242447a84eb035208ec05688f1047a23e447b8db50026002c2df8c4705a20b7c74b8603052106a647a81a911f20694484814b11d2017447e83ed07d624144818d830a7906a62758fb1034a24240a588e90266017447e81ef08be17bc5f681a90cc2190c1f683eb11e6241448184d500da13d447f82fb070e104c62d84690b62120c15a82d511d9117e02e88fd0296117c47444eb9f62069448480ad11e2052c474813300ba23f40f7809700d6081c10088f911e608f413f84eb035203bc1d68413120a14bc23741a5815a23c40a588e90266017447e81ef098e0ebc0d2851311ea3ec4285823d129223e2289c1a500d6017447e80ad11e2052c4748133012e07d40fc88f311f209fc11e83ed07d62f8c28589051206182c03c85fd1202333407741a5834a052c47480c70a17017447e83af029623a409981ef015a23c426385d2834b017447e814b11d201bc03c806d12020edc6da40ad802202b40d28fb11c0223d20d2c0ad0a16004428981fd040607dc47988f911ea06940d44513815a34fa285c05d11fa052c474839d075e0e844848901040a3c14274cd1f00d902b600880ad0406215c0d040ad815a241a0d4c05d11fa052c4748133012e07bc1f5890307da24145f686430bde17f4074827f18d6040436982d318c623b2056c8f901ce017447e814b11d202b410281a908bf0e741d08d5f00d906a60a5805d01ce02b4102845f099612ec474813311fa07bc009800b002220145f685f70c86197428983ed120a0f140368d5f068e0c9c17d88ff035216c423783e50e7206820d4c9bd09d102b6765869709ae156c0564065876a240202ec05d029623a4061806511e2004c0a588e900ba08f447c81ef035212ec31f869d111e252411d88f7167623d41728c55120201e416785ed17da0cec33e850b06612cee34e888f0c7e06a425d81ef0026) (q (ReplayFast.packedGroup 6 0x2404028800511e2078c020888f120e0ee42618c2d0d7623fc4828c41090a13d44798bd1179617746768d59034a23ea001c051000a23c40f18041111e3ec41a483a1186e000a055c6570be22f840008079818e0652003c23d1f7d001603c820500a239b403c80510156077c102890903fa23cc10188f900d63ec4020888f00ba001400386210d4a083c47b88ed05a62f7462e8d58800f3ec430a86510cbe1a1c6eb850f027a04d447685b105622414475848508d606bc7048413000e383c47f400583be081448481fd11e6080c47c8041111e3ec41d783ab076223f447f890506ca241c47d8ced0bba178c31386a5041e23b416984851956040400284e911d502ae03c81fd11e601447d880ab16da23ba055c079040a24244838041111e07f402e816b01563cc447d835b021234cc3a784bf11f902ae0b580510082223c03c81fd040a077c035805d11fe02b467688fb006e005c181850080f301e44808bcf11fe03cc05588fc81e701e46298900815701e448080ab189e2412055c0791202241c0288041111e01b41dc8909097e079c65e8c2c80f30144104806d02e6241c02883c7041201e430c88fc80f301440a185291211014647a8051120d01d61a48c3080cb3bf447640518082223c02e8051097601d4478842700ca23f425f8909078a05da032c1f70082223c18a806480eb014426084c3121223f40fd8c6e80a301444848041111e01d447881f1015601b40c981f911f2057c4748d59027208f464b85d280eb05a402889090082223c02e8c3b073a066447e869700f224041d983b709ee23fc482807517e623bc0cb80cb029501d6020888f05f603cc32c8641069e07dc402823b09aa172c03a814b11da09740d48e0680f30104447834f00ba201403c819711de2fcc0b5858519be23ec2f680210cba17946184199873a07dc02e8c5507820cbc1968901120a066400c8017033e06720ccc041111e07dc62a890106c201e461885e30bca1a5433684ed079a16242388473081e240a0b4c041111e05a4478842703ee35cc4778199032e23f462a831512010666020888f00ba3edc0a541978082223c00f805d19ea23fc1de8177920a0fb466d8ef882d301444848041111e07c40558c3f11e6064c5e88bcb0bba05a447e83af025505a6020888f1f5e0104447803d0042057c47d8d5905fa0d9c19940ab83e20104447806b073a02ac09588fd18aa0f041dd8901120a23fc1b0841d08b204dc09e816911d623e447982891ac20594477412b869e000a055c04103250146020888f015607ec480806d00f20e741e183bf078a23f447f8905186a196c5ea8bbb025633d400f88ef1ae623c42968050825702ac4808041111e0efc47f83c311fa30d432e85e50cb62eec5ea83c5120a0e741b0807903f614c402888f109a230c4020888f00ba2014010801f11f623bc5f9816b19be096c2de40518082223c02e8d6b033223e411d8efd059e0ba4476404180a224240cb8041025623d40fd851f00d904ae09588fd00ba05dc4808cd312060fac7df41778082065c25d812b11fa0144484890707420d1c0bb820500da0efc29788ff0cd20bec7c040418a16075c4788907011623d40468901025623f41a383a100de065c25d804111da017409681eb178e19a4335866717aa189c19385ed0d4a0bec47d88f90d0e23fc015870705fd07ae0288909011a240404588f500de01a409588fd008223b42388475120a07ac0f28c6d11f107ae09683a10d0e18840a7820e83af04ac47e8907011a24041a383a1011623d403781970976010447681e303d5065e09588fd120e0104476819711e2130c0eb806f0116023447a890103c60e841a381eb82be37642e441d7825623f4483819711e2130c0288909008223b40bb88f5015607ec301890100da23fc1d08347078a0bec2e7890482ef23c40958051121205dc03683b90a2624020bbc907025623f42618051121201044768201040e23cc47c817717a1072e015803e832f0144484804111da08146108d771daa35b47d288f3001a23bc01f812b11fa01bc045808d11ea24040f081bf07422eba095ce0d00a224247dd88f507860104476806d03be0814100820711e223cc47c8169025612ec0cb817797c21894352412b808223b40288909040e23e40978fbb11ea077c7d8812b12021a943108687073e23fc1828f9280a3241c02e80510976130425f88f111fa04ac480817711de00a40b5845f002d05de4838051097e23f426088f10976072c03381770345072e4838051097612fc47e812b12020e9403c84c111e235dc47981ed008223b40e5833b06d20dbc47d890308ee0f34404866b0776189c61d8fa111e9072e0218d4503a504ae046897880a30144095890106e6334c48181cb03ae1b0447741d78256240402888fd0396115447841cb83d6072c02888fd075e241c095890106e623ec1a082f7064e1974046804111da35dc47981ed03ae3e942fb8fb113c623d20ebcd7711e6384c32a88f503ae23bc0df871883d7014447e83af120e04ac480837311f60d0417b832717aa142402088ed00ba136c13e802902d6005c25184d704c216144748bf31e8e2eac09688f511e623e47d881ea84fb142402884db039604ac4808373011a19e413e83d11e5909f6483812b12020dcc7c281cb011a278c25b41cb82563ed4480412b80a2) (ReplayFast.packedGroup 6 0x26ea22ac0b30dfd109e59e8d66883f25747898992883b051469e43eb92d2281c06889b287af040c76f43c38122319a1d7c5710b690e861a388d6873f0a7471e439b8a3a18e2085c43f021508ae1b5822a82ef153c0bb438789421602090c21902410dee00d8f5c86df16243fa435d8b3a398a078c29901e10cbe2828e18864f035445a431f85363b8218ac3fd0fa50c0e273876884570ed411542fb89f213fc1e18e1e85f30d9464542f7810637a2171c0730bcd0b7e1a085de859f04f42d985f485930f4428f832d1ccd05de2aa855d02ed080e10181a6855b114c15642b7834635cc6f542b5843a3dda159c68317350ac61c18c8907010ab60a68dce854b089c5c24289888e2df213ec4471ef5044614d811084cb3e34463426180da119c65841238532111407a812284a7102c1ea840c845b3de429e422b89161b1a102ccf7184d039606380e483fb27ec4ce80d7117507c62b68bf683df1aa42d3868f0c6207aa0f6c50503021a2c31581eb8a9212ba0edcb991a41075e1fb8b9a83730a942dc41a596f200120d0c18b182e063a04ac3c5040e16fc0d081a503720a74094809d16be2de40eb8cff1e8602520ebc3c5040e16fc0d081a503720a740948b5f03ae2de42b28563013a3b147a1809507b210443f18d7110d9075e0d08b770371073623780f505a106e610385bf034206941e282cd01ea11ba0d4c0d701b222420d2c125037637320d0c445088e378a0cec35b095613ba0cdc55d045a08ac753419981661bd20cbc3090661065624d81939dca12d2093c033005e049a0bcc6a70a8a12b2072c0b301ca17e46c2417786120cd20b9c6f902ba283a0b4c3bf1b7505960db829703b5057e10c853c8297146c65041438a8a2d1209cc44d0d0104b64da896f01a62332095c8cf0256252c07088a48257036c06a88968223086417840f384423622062c5070735030e283804d08821992056c1b91b2632ba055c24107d21a7a03cc0c707fa1762032cd231d3a3ada02ec37318ae14f202ac1b709fd01060438054807715742aa8264800f02e44544005853a0bca001c15f11d201044478fb3000a000c04788f503ca23e40f3890903c623c40af88e9000e23f416483ed120613ac4824007800a079447c81e111e6079c48481e311e2215c1eb400582be23a40018041111e2bf400280ad078e000c0208db10129001600388f1000a057c4748041111e035c47b88ed049631e2003c03b11de059400385dd17960654001806f01861a1a003c03b11de0104447801f02be23a400180691ab2035c4768d5701e601d400388fa807700ec5f0800300de031432b403b8006057c4748041111e035c4768d570076177407988fb006e01e4020888f01e623ec02e81630002005c03a82fd11f900ee0028041111e057c47480d711da000c037805d100a2f2c34380c30266310c47588f31ad2073408885ae800f27c447e400582be23a40018041111e02ac001806f0082223c0af88e911f204e432b8be10d0e17740028069000e23ec03288f1047a174c0cd80ad097600ec03a8c8911f901960028041111e019400f88ef02d6000c03381a080cb00140af88e911f204e4020888f000601bc34385dd00ba3bf4476812b1aad001e0018041111e01740798d5700c9001647c8005000e23c2095c041111e000c0378fbd007902ae57e88f4800f057c4748139000601bc020888f0d0e177405680070156143447a40ad82be23a46af80028157057c47481390082223c001806f00ba201447b824704a60144477801f1f7a17c2028c16b19bd001e001804105be223a002c15f11d223e409c800300de01a4020888f1ab2035c4768d57028623ec4f888fd069202aa001c00311fa001c00283c1197a2412002c007000a23c40288041111e057c4748139027604b447c890511da353c47980c31ab21acc2418c48800f001c48080ad00a2001447881e30082223c7d8812b11f6050e01083550be104ae056800311fa014400288f103c63ec417e812b0cad04be19d8b648257000c47e812b066204ac056800311fa014400288f11f620f0c484833509761f02095c041111e014400288f1000e24042f080f311f6000c47e833b06ce0ad2079c02106aa30c2003c0ad000623f4028800511e2078c020888f1f620ed4003890700da080447980f30cae37942f084bb19da2d4c47d40f3800e000c47e83b500da081c653400781e6000c47e812f1212000c47e83b501e6001c0958d4f11e6001447880ad00a2078c0bc4007800623f41da80ad00a2001447881e31f62050c6f280070c2d050e00188fd01e604be25d8f5a800f02b4028800511e2078c7d8805d000e174a095c8f9076a04f4097890511da3254242863908d903ce484800311fa0ed40568051000a23c40f18041111e3ec419d836b056a0c7c48386250d3613045ae8fa90a220ab447c40ad8082223c0af8d59000623f464b8909015a24141d183a9120223fc1b58bcf0a4234ca056cc971212057c4748061000623f40288fb10082387447d80ad12020dac62082e31ac502b6020888f00c2000c47e8051000a23c41cf835511fe07bc3e5400380ba02b40308002818708ec02e80c30e2d031602e80c51f7d02b600288f1186e0104447805103c63ec40958906800703344748051000a23c40f18fb10006242426383af018e174a001c8e90006))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0b586651e1e057c10c829b18ce135a0b5c589081609a40d1816f056a32140b58f0f04320a6c70f81d882d701742c4840b04d2068c0cf816f174a05ac2aa84b30632304427d85090eae19443af426983e6162413441a39a1e067a0b9c1a31daa3a120b5c19b02d605cc15f840f85ca14f201dc49f034600ea1e4c1a31daa36521c1c5a10f7901760cf816f1b2e16146ee805d0932066c2b28589070609ec6a58f690816014404f80a702550e0e16482b5070501761b4805d1b8d0c861fb87c484af3e4c29a42478966327c25a416f82de16240cf8389048e0c8412b85670b1e0f2435a873b0d0a1b64207874a84af1d241ff82568793159c272825707921b8422985b488df32140ec43218642067c33585890712159418087e30cc602e433e889d04aa0924237467d85de2d9c363853c8cc719f45b8819f0b120e2419080cd0cc519f60cf858907120c8433184b904ce1992331c66b017204aa1e4c3c904ad05ae33184b3006e3b5c0b5826c8cc71574331467b85420b945f785b68cd73bcc77584b88ccb33dc066416b82d63b5478781888cc7127c1368ed51ae614da134c27b02ba1b5c507426796363c3c0af83c3022105ce134817304cd103e2298ecc84b707dc5ce425789ca1d8a123cef10ea505ce0b58a8282df16240cf83891b2e37741fe840f02de00dc2c2831d06020bf46e388db1a961424123825b02e62b544db83ed1bf505be6cb8ddd006e161418e830105fa371c6a58257048e04440b74661876e14d232cc5031e390bee3e582fa833f1d640cf85008bef052c29a451f841231ca280c4e10eb5063600a800f031913ae1dc8ed089af056c17944cd801601621f8c3f10ed9132e28087ea87e313843b843df8fc2138408343bb860617dc181874c876b32cc0dd438396f23dd4036419f833e16141dd851516f214da196c55b08590cae14e8dc4864b145478743218b12103a15fc2bf04b90b3e61e853c84bb0f4476841f387ee1d5a0cfc6590b0a1624330819f07a2147c19683b509ae102c265419f8cc2067c1cd846c833f198432c85850b12102c0cf83d10a3e0cb41da84cb09ad067e3318d9f0ad619842c4840b0fc619642c284bb04f6163c35686b70cde193c28a8ba315d6067c12b8ac103e62b045748ae1074614ec5758c2904120b3c3a3807d05b9067e42c8585033e1ffc1bc8e5717a60c820cfc58510b2132c2b083df033e135c29d832506560fc412e8e29136e283c0688971013e13ac76283828997133426583811cae2dbc29d46638cb20f642c281091e5a2e8a1f8c56b0b0a099c06083f08cc31454330437d86fa3b1445446619a5e196232fc45b0ddd196e4da80d7119910060ea840103b119662c48315081a0c6c2c4827b1ae22b3224ac2d7041214f2227c5670872113c61943b58a3e0cb426d4197876a065a1e7c443079e125232bc461071610b2162c2c50aa519562ce8ba08ca3114c1fb8dfa8c8b0534321c453056519060aa8b308c7f08247574639818e3c8231bc0c708b618da310cf471d0114ae0aa80048a5314a4295806c877714a46de83bb19d5172e2bd85171cea145c68285cb03fe0c2a30cc463176905ee2c1851c82270a8408941479a0a17040bd85ca81cb051c1fc80e48c2f185c30c83930722248a30ccac9072e249a30bc92915b20e5456542c381fe06ea0a9c4650586054a309c8a31409183e6718d1089fb09f462884fc8b93118c2e444fd888e3aca274c5171a2606dc2ae855509fa2dac27485c08c07118c72e45fd98ca344a2fcc29d088a16bc231854d1a3110c628b84630b9e17645da85570b063c9c6a18f3c81fb03f4218430b9dfe33fc725417b83fe05ec1858f528b9713f42e58f268be7145c79485f30a6917de270874e8beb145c29a8f291f8a13e465285551a0917ce2c18db70bdb32942e0430b8aae0c2c2128cb08a5f0a5c29745e7836e3a0c02a45df853237222ecc44308c6156c2aa842d09e2173a142c44308c6145c2e38f270b9e0a1472045d797163b34150844b1769174e24d8f268a4f149c79145cf88c617022e5c4a51e7117267498557057a171c14a8e1b088613d421645bf88c6123a2dec5d708f90ba61748e068b77140c29c45b5887e30ca2c0c4430b5d154e14c8de08a930a8478d454588260e3a075c41301d514e62cf8f0a88ef088423b453182a2369a297cd251a5114b63a8876b09c61dba1d0c3a111c63c5458943a191ca0e8446e45218a122e1a0b5c49f02d612d228ec2c51a09146e2e082d08a270bf41b4867a884b10941de830a874f0e9c4e283a913910e9e1d683a713a103b62fe80ec8a2315840c7c3e507c6005a02ec029007e019c6b6805d02d6063c2658f48831f14447a28029007e019c0c78d6c8a2300a401f80671ada01740b584cd1e91063e0b588db031d0e961d283cc894f01541df8d12880300bc0c742b388020aca0dac4a7036a13ea287cf8b118d14360db81d8850f0a1c5b0450b80ee2634676450188b61fc227bc295051513b62ce8b4289d7009c7b5402b80560c8226ac00312ca07044b344d1878a14e2127ced7049d12de0f08656895f0af4002445988b224b46c944ad836e3caa251c06902b111de2b68b0288e7140c3ce446f89361582235c2d917f62fc222cc4590965119e059870088bf06ac08444599a3a061c25c4135925a3a9a099c1350266) (ReplayFast.packedGroup 6 0xba2136c0850ce5096e12d826c805700ac10ac5f51e52145c10a821d179e14d20d1c517073634bc1d24179809a06ac19741118442088c38f402b9a1e00ac08882b9064a068c08881791a1e00ac19282b91cca343c24f84e100023c3c284851505d9068e000858904ce086478781a30a2a0f7c33d42b9822200ac6878589057e3c3c0ffc51507490446088875e8367111c32b806c82432fbc3514111805604440ff817902421f6478b4121824206cc1cf821914e6153c799806c83630154253838e82230bdc0158d0f0b12048418f811104ee06c426f83d2836306c415c4111963604445b380831a9d0ae615c8c2516ce33e217bc2f709bf140c01d8e3685ef00ac090831f05ee343c1e9cda518021ee217bc2190b1206c41e9827705721b0c61282f702ae33e40058ce51c7e03ec68d84610aa210b21e9cb1b022233e415083d31a0e1a8a192c32507e1127e10c8e0285db0bb439585031ee5113e6e98e71089d07fe0908219053614ac15081ff0d96127c22583d31c290afe10c8c72805700ac0bc82bf00023d9c38e445f8286184c5fb42bf8056000468782be859f05545f541799a1e1d62015cd0f005616d4167872d02f2091c31887670d6e075a167c2cf08be140c13481f31c610b3e22f85e7020e0b3c21e8e3088bf091c2da42cf9d0e39543d542bf857e1d620e3c45f038d00ae687802b059e0fc41ef859d1a421abc13485e70d310b3e0158d0f0bce0b3c3af82bf9d161c4a0d1c29d057d05e638e8e6b0ed904ae18987de80571624687802b04ee068c1d28d71159d00ae1878d0f0d2e00ac28081f309bd00ae687830f0d2e05e414e85890b0e317c22280cb04ee1f8c762840b10b23aa407a8233005604aa0bcc5690d2639942f381791c620fc234bcd0f03460c6a167c2cf0d29140628087588d2b38dc3f344df8fb215a42c586af0d1618ac2f3869509be1e94735878e8d2b1894680417982f2162a349c3df1cca179c71b875e82f338dc0bc87e68a5b0a7c296405785fe015a346c2a1041237e2268c49b09fe05a479544cd8d1a12e20ddc4cd03750ed60aa8447053a0ed2161c46d164613420ddc155088e06ec161468f81160772346c22500620592341c5070e251a0629f8e168c43082431045c78a2a128429b8afb1be617a20eccbc118ae07621dbc3b9076e171a33ece130009084e033821303fe075232fc09307b90b362aa865f059919ae3d987bf029a1bca332cdcb1135198e20887e3113901d606888a6803f007c03a45bf8a0616fa32fc20703fe13ea309c5410d19051e28b8146844f089c1518d7a8b7b053c2de45bf8a0e1e5a0d4c1a91172071430943c3878616fc44f46519eb614d2181c3030be513066d58cc88867063c2174307860e33221f1c0f5088a0f8c1c68432897f130425f8a628c4b16742cf87dc8c432fbc5d045e78a06179a2f9c3130fc9179e283878c8bb71c8439745d998121fb21bccb4d16ae0de2287c5690b1d107e28789b28787107c06e895285eb204c41989768353243c0d4891685e314dc17a83c305e116fe78988ac8b6b14547af86210211159e2b388ba8b47296c06d899c80e32d3c2f88071125116162c284c109862b5a2c2ca55097e29821d0c3a1117a12fc461456794aa0d2452c43a18982237a11ecac3137208f452e41db83b60e82298c0c70e4914b62228d2c8a4b110437244d78ad60fdc68643d794fe0f5c5f444cb8b1a05e635786b10d1605e2251c4430b7d127e61e8f6d00d911be20187d081930aa40648240885310a45e443c5878a051472987c8850b176414243bb853614c21d2c3bb0a5901fe03f83a4828714fc0a1421b8ab2086a21fc2970bcd02ae2b880aa85b710fc16d40c5888203121e4c34f1ea1050e2d1814281e715b407943c58dee053c38243af87ee1bea10dc55f04363cf2152c2af054906ee0aa84471a4e02740dd437d88821c2a1b7c2990251067e220819e8653114c26542fd8816095a17dc77d0f310bb639a84e10e6d0b3e21e87de8593110437e42c78e8213843a142bf84ee0bc215bc06700d2054416881a4850f110421e86ea83ab11bc0ea426b8106076210dc463050e1712106c08703b1076e7c388d511a60d4c46c419f88761c0a000c5f3000105ae5ec8d02820b0b1c2928db680bb10f42ed83ae80af063c216403b88821b6a000c00102d601741ea82cf0002067c0b5805d0aca11640058c73043616241ea815f04f6381405c80571a5e004c106825707ea303415b892d0a120f1425184910b5a110c3af8dfb0b6e0a8401d8263096a028c797817d020a076c32f420d833e00040b5805d07aa0b24167405d833e00040b583d5181a31cc106821f16fe022c123849b1a1e366467b87cb00ba330c066837c848f0f542f4420d800205ac0d1cd2f07aa0ad428c8c0d00d905be176849082d73a840cf8d970932091c17e851511b50176158838100d20bea000c1a302d6040402e8589033e05bc11d81f3195e0c64205832904f60afc0de892d051e3b741e48d611826296c54e892b03c601cc171820d000209ac31242bf995e126c67b8d9918220afc36484fb1d3605a2194ccaf062e126c15a8afb04ba095e12b8eb8857f0dbc0f9858f0d5e18ac0be8c1109f6142476386510ead09a621e875682d701742c4816f02d601a41e8840b1d720ca412b416b8b1205bc2058269056a)) (q (ReplayFast.packedGroup 6 0x33dc10281710b0e095c62b80cb0b26087c11ec46700061c040268790843f087c001823d025a0e6402e86eb009a1dea02ec59d00b908f611e82af08a61eda10fc59d1076087c15780b304da1bc210fc59d0a0e01743d040bd87060efc61e835d070639242f48d730aca16bc2108dc903f612cc10f8b7f011633dc01b8565002e05c406680bd070e15fc710438784e222a21c1c35d0a690a4e74b829287030ef40b7832908d905be1ae853509e20ca41df84b31b7614f425a85e91a621f2c2b2858118ae0e042028d7303a200dc606816f084a2de40c480118aca00440b88e210b0d05be2b2858103a2110c248816f16fd0df66b0853686bb0cbc24d8afb04b90cbe657849b08fd0cb62c988a885b70eb416d4329976a145c29a8f590a6d0756612829b03a90c9e65c803e825304a4092809d1e850c961e885f686173ba40c54287850e0d041ad88b285ef145c2fa8f291a12024c1d98c3f1e4e15542f68d0485db34a42ae805480e701cc25b42db80ee078c1e442c98652176215bc89d10860adc19380df11410ade421889311290aa61fc8756850f284c1a788b0850b031c393428397821a3c023426d8a0e0172135c0f9164610d2120c067195908fe0fc8b82844b15fc2cc41d584d6075210dc25d0bed08562cf844d0d320fba108c1b71a160b6c15086d50b7106ee2ce85a10f0106e62ce8e5883632b9474f41a38b3a0e0a0cfc2291a1505fe2da83a482f714543e5410580f2040c10a8f0f020a052a0a9c153042213f20a9c15504fa14ac25184af02a505261da81bb01fd042e78880f2820b0adc0db8eba820712a4079c18b005503be57884c714cd02c67b78f47070d01e62548078815734e4213868880f300240be80790156110414383af1ca902ae004850302fa0ff42a14079801205f403c850314e2139c24b810a80f301e4273850302fe0854055807909ce13842208503001205f40c580b109da0c92055c07909ce140c004817d092e03ba03cc00902fa3c32004cd0f0056002403c8e7f0156000408180f31c6e0c442b5858d0d6a1a145fb85a1020a086c2c1851d0de50416687800900f2040c73f80ab00021a52079c0010f920fdc26b8e350b421f340bd87b28157343c015800900f2040c2c480ab04ea05741e288268157256c3ef40798012343c1648d0f001201e408180ab000202cc17440ab800238dc385856b17ee167c2d087030c061bca03cc0790056343c00480ab0882040c079856b0b121eb421887a90b3e068c5fb40ab80f2110408183fd1c6101e6687802b0012052437680ab033e01e4218837c80f3088415580788157002468786ed044215ac08180ab0e1606c437981b9020a1c2a0dcc0091a1e07c42cf82850e0506c611085a105461a6471c8c1d0c6a034412040ab8b3a38c415580ab0d7905260158d0f00121f1a082c5890345040e0818507001200ac6878105029206c40dc82290002002468782a91c06342c083868c83731e1c27487cc8363343c0158009000208a40d88bf10d6e193c0c185a50012343c17686450f2506c63c387c91a160fdc2298d3a8293343c0048103020a00ac2d28001036205240dc856b0b1a1ad435b86850c9e086e3f381070bae1f7a0dcc0010e0a1c2c2c185171a0a1704150844b061505265f886ad167a06e40a4866b0c861efa0dcc70503721bca0d8c6f70f921ecc2b582231e3106ae1c281ab09fd04160818001020902ae59e86330155052635786b70c5618f432783d68207343c00482250ad6040c083858f0d5a1ad435b8b3d0d0a193c37e87a30fbe3a242eb87e68207343c0048507044a0cb417b8103009e16240a481a30fcd05263d1856b0efe052423783d51a5e12542848e4c8293163c2db86b70a1214dc327863e82070cb4687800902921f9c08181b1043609b2081c56b0b1a1adc32786af0c7a1e8c3dc82a305060b64081847682930cb40a4804f852e013a0a4cd0f001215ac2c686b70c9e1ab431986af0c7a0cb43bf82d90d960b5c09f814908961e8c3dc862d047e16b460286750c750bde68780090df908960158d0f00121bdc0798472809f380c0d8804f0b0106c613682250aba003c0d841059a1e002419682f707a604143f3432d9a1e179a188c6490c961a0434c430b8b4a15ac1fb85d5172630ca17bc22904db05941128d291a16380c136800b01f6247c253846107160cb2154c17b0b7d04162c185170209060e6858b971c05002601d850300120004174814181661b6a082c10506161702004c00909c205041cd875a828300ac281800909c2139c07781831a1e05fc01d80b10ada08840a08f190ecd03be370839b01dd060e687802b0a060024273817f09c2042e01d85890346042c058417f858e1cec123839b0e7e256c2ce8746821705fc2ce810a82ff0fc41238752821715b434c86490556188475740ef8dc21b6437182470b3a256c36e40b18e5a1c8c39582470b3a256c39340098076140c0588a7102fe060c7b3802b0b1209cc17b83110db61c940f8859f0b421fdc00487310eae1d5438984431a3502c6015873c801315b42c686b70c9e1abc31586050162390c5c580090b9a0aa415386270c0203bc2e8810a828316741ae82ab169205040a48f8f0c22079c1d88d1485ef132c2a0853f1afd0bb628386e681e70ff407942e9962e14fc2a38b0280fb01f45ac42b983f2) (q (ReplayFast.packedGroup 6 0x151c0f74031888e0022016c4630b9e081c2e2401f806222ec037807314b200c445d8a5f003e0d6c1a78a5317fe295200fc01f00fa27ec0398a59091600b41158a5f09b616143a7402d80e6296403e89fb07721b1a00fc02d123600c445d801b00e6296400f833b06d60dc41e8807f0a662d8c5258a5103ca3cec0de81c1038a29241858a2480ff294c52a8a5f067600b448d80311176298416f865d0bca0dea018c07314b2334c0398a5900fa27ec03f848514ba296c018836d07ce295203fc07314b20dcc529807d13f6007c7a0897300fe295c1d98b7905e101fe0168395123500b603e89fb010201cc52c807d13f6007c5e088bb02b6122c52d85a301c200b44b0407380e601fc5e088ba80ff01fc041807300fa27ec00f815b0912296c654834480ff020c039807d13f631d445d8117175a39e44b0800b01a601fa08bc839003e01f44fd8dff010701cc03e89fb0103046c08e88390b5d00b601688e080e701f44fd808100e6267445d80d312c220e408b80b88103020c529801f039501ce09b807302c602041e385671236033c00f8a5f00020e4c52b813b0b0a136c69b87d682c7020403e89fb123604dc067801f14be00041c98a570276161426d876f0b3633540d840819832258448d808314a602041b3836902c6296a040cb650101058e07088ba827707ec1df806c826f007c1e3814b0a75020e1cb891a80ff03344ce407d803e01fc45d807d133a03445a0896080fb01fc45d8073803e0c9a018c047003f00c445d801f00df296c2d180e104e5007e00f803181160ac429e401f803e0ac40348067006227ec6b28d79184500c609f835c803f007c03380690562296452e847513f633e448d808f0062295c037853a80630ac452c847513f6019c0348cf90652246a00fca5d003e246c03e89fb00620ca452b4031806201be0478a4b011222ec1588a5907460bf4037839709ea294c52481e100e6182430d85ef1b6604dc1364073838207840d68d4902c62894798808300e604dc09d89e701462672041c5e106f501f61588a5905fa01f401882b114b201fc45d808b1496078452484f501030e4c52b407f807204fc13a403194c200c4525808b1176023c1494031856229641d182fd00de079c03f86670d0e2f3409d826c803f07f452a8a5d0576295c1588a5914ba0e44529808313f6021452582b114b20bf400f823d1491007e01880810562296417f801f039e3664705401f9176007c51242ff8bca19b417f42bb856229641d182fd00de0aec1e642ff85fa0ac452c83a300de0f3215dc08301020ac452c83a300de199c1a88085057507f652e82ff065a295c0fe88bb01160aee15d8a4a83fb0cb452b82bb1496023c4fd81fd01ba258215dc1e703c20aec53041fd807207f2196c2b114b20e8c19686690bc20e020fecc1903f90e0617e82b114b20e0448d839114a60dec28988ba87030204041835d852622ea196c2fd056229641c9891b010a2f1c52542ff8562296452e83a305fe246c04080850106292c19682b114b20e8c037866706a32f341a881fc865b0bf41588bc714b10bfe1588a5914ba01a417f899d072e294c1f489f114b50bfe1588a5914ba0e8c03782ff13f6022445d832d179a0d4671389e6868b03844b0432d80360bf40378cdc86530ac41c98a5885ff0ac452c8069072e0e4c5298a5713e22d9452d836901c622ea17ec2b114b201a419d82fd14b60d441a28a5317fa295217ec2b114b201a417e8a5f06a627c452942fd8562296452a834714bd0aee27a8a488563023445d8091052727ec13ac1fd01ba09ce60c896084db279c713899c84c720642d7425d81ea14ba0cac1950ba5096e10c829b02be3c3c1dc82bb010e143212bc25d02bd08f60f0807c843f141c35342059ac2324a0f4c5890002041413a41a5995e382a0b8c1a502a201b20b7c71b0ed502fe2d38b3717ed02f614784cc815b0abc31c405182fa343a01bc565053a3724186401186ba3924008838f00d217da008c35d0a7a39240b783290aca0144704842b084602f40088d97093200dc39c8bf30a2a3bb40848e811cc202b2008c0bd19460144211816f065238241ae85651ae600440af8a731b4232dc102853519c214241318c57047a087c1c14011817a35cc0288423085605bc1948e091c920d742b2817119d203d40f48b011dce126c6578eef167e158401b82ff16fe339c2d780bf019a00442c3832d056100462b285610afe00420f4c187030a005a0b8c0bd00a2108c2b28cd9017a01440b88cf701f105c605e8051084610ac0b783291c1215947308c2716020e2c24d8eef19ce15845bf80cd115209c42bf827a817b0d7425a84f10a6901c62aa855d04b63b02028c49b096a126c2598e4906ba0ca42b280bd006e16b429a8381077e13d421782931a62155c2af83e500a201c40668dee80e301c45bc85da80e3157c2ab80511946303419d8ce716f2032c2cb898704e601c205ece4902de0d742b284b30b5e10842f48d31017a09b40b8835d1c9200dc0b7825680e3231c5618a7914a2248455f81e900360e8c038425798ae057c65182b50676159425482570816162417e88c7124213bc5624383840a107a17ec5931d1909b615a85e9172a0bf20b8c383017a34c415a85650b5e0d7472485e9084237240b783810a1212cc01b832902be35cc74c8ca30312) (ReplayFast.packedGroup 6 0x149c3ed408585ee1e42029c26900f20194281845f062205f43ab80a10b3e14fc2a3858d0d5a1ad43198685010a0ba405780530ef20fdc3c580c9166204fc0b582b308fa0b74153845107962eba029c07d00a61892050c26903e21c92042c5a10e61014e7018165030602140298231039d0266073838505d9019e74b829080cb09a428283fd1d2101660a68760806708640ea4025800609da011cdab02961582002c0b91782300c094400380061b6c0028b8f0e4a00660728756800b2e3c0018005028202e429880cf12a10016001814101722e3c1fd87490db614c4392857d1b0a15e4110875b0c5e18a430f863304862e1415080050ebe0abc39880070b2a0a543ac8559057e0a2c0bc8712800b1c94298802d1c661d541f0866f0af2112c06783f3101e13142bb400380060fec3a482a9088e0b3a001cb8f0ac600643988005000629cc01140058e4a2fa43148da30c660a943af4003971e0a740018c69047a02bc03380050a5a111406780251321001600c87310b422e3c392822118d21d6c29880050eaa0f8401980cf13bd00666348b5b171e158c0ba8019015e177c011806500b2019e0fe89fe80cb158c2ef8755171e1c94110853100ca0a8415e86370ebd019614e8b5b171e277c671814b0519008e5ad8755171e14c463480050ac60b4c09f82e705de033c0aa80230eae1a0c09c4059803202bc5c78725044231a43ad8531000a16546d185570ebe167401983e10eaa19040324019971e2d6c63481750e4a08843ad8531000a158c6d1875f0b3a006402c803307c229cc3aa405993422efc4b14033898612f42a5401993be2efc4c140058aea15e43954003803201645c780cf000a000c0198d710636270a019c00f171e033c63485950aaa0ad403380331e8608d2033c2b71782072c487832b13860e541bc89ce803301645c780cf00060064762831b056e0ad40e5401980b200145c780cf0006270c05d8d7100320ada02ccb8f019e31a4002800b0026317c4e18d7118f6006615a803e800b2e3c0638729000a062c02c806700d208dc00c8727088e09f40a981cd077501660028e110182000c63f86c9056d00160018b8f000a026405080588133111c739828904fa031c060829d171e019c0498087011a0bcc0d481250e1a054c0e64005971e031c39480c100060a1400c80050132022c10b813b1171026600180c7171e1ca41428019184a016606380c1027622e44fc8b4101a2090200cc43d0a062e3c1508c690e5615d42ca857b0d7e1cb2001cb5b053a2e3c2b182d305ce0bbc067815102aa016401180c700060c7c08e8322800706f4080856318b22e3404c80191122034c00181190645026662c820d12ce2a840868f63131627b4527816d0c1a29da00cc01903be078c0f28ba914c9006610580190341008e0de8101137626c40f28023133631644558b8d1f12243a011c1e50202008c5c6890e80b3033c09f8101031606e44cd89bb13623a1c0f28023121e2f0408a810f19ae016445582411312270c00c8077013204cc6b8833b0be200f41ce84510bba27742fd80eb08d106e62f380c7050a10f40dc872d1a2e2e0a120c18b12a2257c063813a84072fa46c2877482eb2ccc0ba820309ed08fe05986e8847b080c33e42359ca231ec25a8dac845f20fc63d422b978231fc0ee42158056001c0c5413987f210e422681390836105c10a420d9362034c462420783f608fa0fec13f12c6034406e89a1117e338c66240758cca0d841a98075113107be4c788b101a625620f0cbe70e6506ae000858c80a32dec02840c5800e2e5406240ad815a06aa0d6c28703dd02b622980ad07ea06b41348e77195e0dc429e873d041219320d6c0ad04d206b439282ab0e7906b61fa857108a611e41e385350a7a14241048dd10e7902b605681ab9d861d7a056cb950e4a039411086db0c7202b41508731002210fc01b40ff805a03fa0abc02d0b95052e05281ac819315e4064414984320a5c0db8149045e10020a4c25b1a1504de0a48d0e81fb3c3c10c80c51eee052a062cf0f02be0ee412086c7184a145c12d82d081871164005892d0b2a158c687849b195e14441b884d1039214f205ec0c30356031200bc017017903e60be800880a30144734402d805a10c2035c45500f23692016c463005a01ac78181571e0201b2035cef707b600b477d8618805b00b423182c10b92110c035806901f23bdc1d983b7077204dc07e40f988c617242218155071603f2016c4630b92110c0f085f901f210b41c5844308c617240f085f901f210b414d85af0a9a171401685cf04c23c0c27a8217041a3bda0f7ca1b142a0d0c45b40f987ca03e20f0c4431e7a15445b441cf9a2e17f20d9c6590d5d06c60d883a907622c3a0d8cb0b07562c720d6c2490195061e50e82d515e505a6240853c82c737cc29a40958882087a003c0070a6e14f41ed814a800f126c2b28eef02c6061c6978d0f09660f5418b8319002214640b48ca31c52110c1e7849105c20dd42128c47012a093c64d8006830f0cbc0b141859dc6343a0b1cd0f093613fc0e48d9882930df4795413b8e1a060439441378a3605242ab81b2804b009409440559b5204a200bc49b00aa06140c380f7071a005a08bcee7187d020e779828281030dc4657407f8022366203ec44504b901ce1558dd080df34e43488631046a)))) (q (q (ReplayFast.packedGroup 6 0x2663e5802300be12ec269809b003a027c4d0812f007a17745e58bd10131027e6388022813706f463889511ec2243c29989b10382026627a89a8812306443644023801a0ea41d683a30762017c01189d7139a276c4e383050122253c3e58099004227041b38f068133276440f84bb099e1324269809f133e04cc5e585dd007a0d6c76289c081230e8c1d889db075a271c1d489cd00be00743e584bb09a6267c5b2813306762ef2011c091075a0e8c58883a916420c1444083b1165a2b843e5814d10b6133c2648af714de2204713802313ee08ec30684f5152102461d483a3073a024404c8b65066e0cc45928ad910fa133c2648cc1004502661d683a307622b4c58a8b07013213c443a80230b2609da04cc251049a2bbc534823b09ea2a24713860d13e902461d683a3012202645698b0717be389c57789f5019e08ec12884f514d21834544409981220cec1d483a300be0d9c04c8ad915960c143e5802110b612ec00f803d0bba2f2c5e884f514f902661ce83a307521454092409187520eb41d183b1073a22145738b15024a052c04c825f1e6e033a006c3a9075a0e8c1d8839d05a60034048888513b62b9c5968b15024a052c04c825f09423cdc0a840998aae156c6d5825109b1024600683a9075a0ec405d80ed16522c645b283b101da0b4c0de809101363d844a386c9148e07140e18abb01322a52048c0ed07620b4c4c280dd144602441ea816081db0b4c1d683b100be06f45ee80ed06760dac1b88ad7143a2bfc010803d0bba2f2c08c8bb9030e2acc049810f1eca29b45df823b1886045c5464119875a0ec404d810f81ba25f2076c3a9075a0ec422580ed15be06c443f810d92263342076c3ad076206f45b2810d12823b6448880ec821b0ec41d68b6505a62f7450e80dd12fa026c36481bd148207140e18ab301322a32076caff14822c7c25c8d74817700341d889e1075a0ec44e583a918e22752006c3a9075a06f4225810d0232003405d89b1139e13d44d481c1037e243c488899a817702ec4d58c71135902ee1ce81bd01760e9c072c0e5121a3b644df836b13a603ae1ad874881cb0dac0de81c5038226644d28bff034a14540e940bb81da018603084f5134501860de81c1037e242c4888996801b046408683a9075a003403080bb01ca03ac54b40e589ea039205dc2d317ba02ec568885506d6018c7ad8259060d0396072892501db0c1403140e585a62f740de80871856319c007806302762822031c36b1d1d01860de8adb09ea24744888a2e801b046408683a9073a03b40068ab500c22a3c100806d0122288416a80dd15ea30544c04061837a012e0e081bf12862444521400d875a0ea4017805f00c606f40258ab9021e021c76c8c2b1222319c553800d09ea28a4519835b14ee333c0b385dd00c20394527410f80960eb41d4802f09ea2464366896701ba281404885290f95018630a8bcb035e0a8c621404b875a0ea4017844b00960c14169839d16ae0184087893105aa245c048815919d20332087c24d021d01860de8cb91855012e1d683a9005e0c1427a8061073a07045498b57189a012c48c81c1150a33b42ee85fb02721b3426a4139882636e471389e8805f2c24557802f127a070427a8a8a805f06f4615802f09ea28f40df8a8a81db046408682d307520eb45ee80ed02722f7c2788aab15da0b5450b413986d613240bb40ed85a62f741d4813901da0dac7ad8b650296133c415819681db0b4c5ee83ad14062f745ef83ad14220ea450b81bd1c4e05444f2823b04a213d44fe8a01038203b448a810100b504e616983a9028a04e40a8825109b904ee16a813b15d904e61698bdf06d603ac2678e8f05aa04e45b28861198105160a2836b1ac505165ef83a9075a051455582d515d905161698bdf075a04ec713814502a304e42c98278828b0eb44f58a9f0476094452684f514ea0514076c06104fe3184621845d01da182a09dc2d5037a04ec4978c2b005e13d451881bf150104ee0e084f51501046608683a9075a0e8c1ce81190a2a0544569813b160d05463e5812515b105361268259098104ee43a84f1019e22bc06641399902008a08cc9af13ae27344e389d90f9612ec269899f02662f2c2ee8ced13e22702086c2d307520eb41d1805f073a14cc08c810d139a271c18289f110b62d943e589c1133e0cec25d8021007a17745e5813397a213d44d3410d8a660ea41d683a3021a2b4c0bd8ad8821b06f408641258f960ce443e80131982032a086c1fb0a660ea41d683a316fe049406e882d1432043450f412587520e8c60c80cf019a25fc40a84f1115d046629983a313ae2cac169853307462b841d68b1108960ea459081fb073a35942498305023209340008e5b0d421dcc22b8764823314cc1d183a916420e741d68b11060a2b84087c6a104f104360a580cd0f96029c66440eb86d62d947478a991092004c66840e79b1e087a072c2511aa901ae22a800100d5034e46088dd098e239a064c49b15f6095a033c29901ea0f8c24d81850326019a05dcabd14160b5454c409983ea37ca029c10500a60c84134806517361abc3ab87830cee01e408285031afa1ec403e87c31816026420c40a187fa031c113405380a61384134850301421d5c0eb86af0d3216840d1839b0f750286281826900f201943ab8e2f0b3a167c042807d0c4a) (q (ReplayFast.packedGroup 6 0xee41ee4021801a16a42488cd3091d00760068043003a0084019803d86ee14f2019c5630fc62162010c85d003a158c3a4802110a60d2c0194021803a158c3a4802110a20d5c019c40710b100860068565183d00762b2856301160f543a4885d0636214428a8302801b010c29e800d003a010c2a683d907aa0104161401d80da0074400800d008605a46f8401d81160bdc0068021003a0f046c040218e92003422585650ac60c6c04c834d00420d541a185f310ea12041348033025500863a4856506360d34006856301221204203400d814a003404f801d8aca0c6c3a480a301350036045856304a6022c05f8021001a0cec053809f00861594443884b10c621dc03b81e5027a0eb434385dd06fe222462f82db007a20f400e83ed1d8a31744064097808614da010c021011501b604b808a801b022c0068021808614dc1e883d916c5003604583d50ac600343f18862801b022c1b283d50ac602b404f800d0042222406d88208043022c00680a90086008440d83e91095008604f8021011602a409e854d0b8a1544021853707aa0cec2d4856500ee079428585f1037a0ea428a806d0f9620d421684ab059102a61ea85630fc6221a006c043011614dc1b283d507b2027c633800d109a21bc446886500ee079467685e30c4e083c35282d302c220c2006c08b013e0f641ea80430a6e02a41b283d1001a217c422882910ce01dc676815b0bc605840b8862705a6077c107400d8116027c1ea804301820cec09e80bb0042030c425807703ca3cec00685f08187022c05fc3d51f3102ee1b28563015b1f8c43640a986ca02a4071886c8153010c071884b111233b463385e31e9e218a053c08b012e022c2b1825310b10296045856304a5027e0458563012e094c40040978ac61f8c1ea8314812321a443583490ff5022e021853c810707a43ac40438116010c04185650ac607fa045c083013e3d5a021c09f01061d242b28563012e0e94401808b12f6010c438800f066a21e4048833f19a6222204fc0830aca0c6c04f40a386c60d64438409f81061d242b18315081a026e436835b1111026604c8ded0ff902661a0834f0ff5025e041854f10462f92048c7490aca220c19e8f96811f2f04094408381220874047808b0ac609ec4128f9501ba020c60c8f9e8123153c777821a810f01a41924083903a17ac3fc408182de204203fc5a70c621a6431a8d85055634ac0688c1c8027145c0ca84ad002501b60c6822e80af042c0128195021500ce5b98590800700cc0018b790066015c001821d0649012e1d080d2806700cc2bf804b0b2900ce0018033032a3ac403f400380da000c76740118596004476d406d8a7a020402bcef50067126c49680250aca12d4259818500c600cc2d681d100da021c0418057031e02a421685110af60b3400840838a7a020c25a408780da12d401981d1096614f42d68063030a24b4219808396aa34d2036c0b7096a00cc0e8853d096600947694033830a24b4003806d006615fc2ca84090aca066c288403380c6009425a86710596004404180250966018c019806d010e165c1b88ec8810f061425a80070aca0c046988b71063a08cc2bd826b0107081429e406d8066001c224865280670a3c25a8007004a12cc019827116b63aac1b8853d1ac23b72019c00700d900960648025172a00cc14d80070aca0e2422485ae804b00940628086804b057c1338caf06e20092019c29b0a5a00cc109825704ce14b414d8033000e0b9c048826f049a020c05c8662806714b4019809702be3c3c10084ea812f14b4612800716ce1b1c0af4091818a09da043c27704cd01b673b819b0afe030a031c49b01ee06dc64981351a61008e000802280c312fc077405f89423d7c28a8c6906be31c42f44041808201b468b853703f2170a02dc1630a6d012e00380ad0ead01062918661196100be14c80f502461114093402b8ad606aa011c0bf0a7e151c5ed40138a2e04da006c02300c2003429983ad075200ac0098c71005e13d42788041019a06f400580a5014e30ac2b0880b10820704423402f89ea2a5c0de8a7b124a06fc4888a2a8027004c5688bff06d62b240758adc8027004c55580cd0016025c05280a7014627cc017804184aa033a017c873037a15842798a87038224e40438ed90082319c57c810115da03a458685ff0bc233b2009c36b00c6004c7bf8cd080570ea40158ab5073a00bc0258943038a290c3e78a2101ba1b344c0404b8402021c036402f837a012c547402b875a0ea40bd802e801b14dc1d883ad0046018422583a901360264006805f073a06f4049805b15ae2c6458f802b17ba287408c80dd12fa3d847b2894114da37dc00d81170e86032c546823b19063cac271874080572c7c56b82ef05d60b9450e84870022197c1b88aff021e3d840488941148200ac0ce405b87620eb4011806108960ea404d800d037a31c45758c71060a0ec41d68099073a1a8404f8b2f1a1e024c02d8cb70b8e0b1c3a2405b96ae291c221844505f2016c0048b05033a251a04fcc7101262d5c04f8443088a056c3628a2301ba261204fc093196e045c795818a81372c9c56f81b110fe0dac0864099911631c443d406180460ea41d683b100c227544f08c711395018601183a900c2273c0de839d08960e9c1d4853301ca26b2030c023075a026403085331355) (ReplayFast.packedGroup 6 0x4e003801180221c540048761001a00ac357862b1a1e05f428381e10472008c057802f0fb100460048761001a00ac357862b1a1e05f414781e0801b004400680fd000e002415f804c802300340088215001a015c00487610e2a1c9c36e87670b3a014404a4011801a00dc079400d801a0044003873e802300440068013000e343c03187670e4e05f429081368023003424d80110026001c68784b30ece1c5436e817d061e01d2008c00d00260042006c0090e821d84394800d007a028439a400980620024029806d00f10026004817d00023c32004c00900561ac42dd8754801300c4004829f00ed00c6081808105ee01ec032808f00fe06ec01886590e6500c603d8065010600c40158071011d01ee018802b0002023c03f802d03da1cf438780718c56088c5f380330f2100b6016858300f500c6047862b00fe12a42c4803100a60f54123844704f20bdc16580890eee080c05780710d5a1adc59e864f010a2b040458491027e0b6439e408b819e120c1f5408587ea02145c0848c80e30f5404583f500e1023e03f84a90d5e1b3c015803100a60f54123844705ee15a404583f5091a397c22587e905f62e22045c02b0a1d022631581ed030239ac00084e117ce1e6a041c07f00a601943c2802b037606ca040c07900561abc315868b000200240be850303d501fe03f82690a0601fc029802b0d5e00040328e370d32117c2cf817d0eaa002416285530f2a044c3c4407f807a01e401586af000207b403c8001001205f40a184a907fa14942f38bf48023343c008806780ce0c3203ac59d017901c65f5822d091901662ad8070803b0a7400e40159b4610143a4808b011201fc0ed807f0112368c02c848308ca022c2028157192a323c64e8015001e39440c486790e920f0c6b8807503dd01fe02c846500fe081c673407f9b4610146d4808900b2120c232808b0e92055c0168ef3010601fc0228d9d0016003c040838f023e20ec17a40839b4610146fe407f811e01fc1a9833d127e28fc0e28ab080ff01fc0418347126e071451c408f811e02441a08aa5146e071449a4091956e29140e28944811f24ec55681c51475016602c857b0b8a022c6c6840f0b2d016673a857b0b8a022c6d184050e9201640448b3503b502266d18405011101662bd8e8f1b1a091402c408b9b46120473a83b91e1233f2044c0030635020e51a81c512650206016891f01fe0dbc07d407f95520d1c5514005800a2d1a038c00500e101f60028ebc80f700140a34077800a3722039c005057101b60028e0480d700147034059800a0c2202acead0eb100c60028749009a139c02980790062381402c40318e920134273806b17e21ab431986af0c5600c4155805480d7013417b80310e92139c03c83fd0b221abc35b86b10c7a193c3d38f671e1a140c29c879102fa1d5414f807d0c5a1ef202cc2f70f4e3a2c3bc40559a563614068846a806301343a484e700620164201856b00a90166002804d00f2381402940558b16140c357868b06261c44258404d80621d24201805505ee013435b864f0d5a18cc357862b0e7a1e8c6958d9101a2361202ac2f70fcd0136690884e806303cc082874900620154004817d00b20ffc3d5804d0c450166004817d00ae041402c8e550f590166004817d020a3484357862b1cd21e8a02ac10500aa015c3b64055806204142c482770faa34843568b3d0b121d2418d8411159a01540954031800a0a6c2d7803102fa04142c487a302fe188a02ac005053a08642278dc90ea901362c48749000213942da8763000e0e92021c5db04c901062ce807e807b001451340338d6e193c357863d1dbe301c05a8280805300ac357862b016603e411c4021800a346a00ec0050b5d003617b801d001a00240be84bb07e2188a00ec00d003a002401081090a2a072429b4021801205f411d8079001a0084385801d0f2e16fc0148e7b0c3900a602681c6804308ec00680b1003b08ec03c82f70fe5003600e80210066082429b823b00f20aac00e80210052003473e80330412162428a83a518e61fba006c2ab0ada191c4aa800c806715b475780730a12003611d82ab005201e42c48033074a34bc0064033847616d432586b1167208ec03c8d2f020d00a603c87090b6a091c368870480430074155856d0b1a1a8c36586b70c9e0b5c0f383b11b2204c403d8d14803b0aac11d801d005208240108120805308ec00e82ab0ada1754010c4bb0b120e94697850909ca1d24155856d0a3e374200ec0790dbe00240be80591b223754324400d855a1fba002c097001a15942d580050052062c677816d03b10016020800d008600f40028033015e008400e856308aa1f8c00685631782349c13d40338042003402185650b56158c41b816f17820772002c00d0b5216ac00280430b5600cc0ee80210aca158c04040418082008400680430b5215942d585631de636a402a81dd08aa02e404040419c5a0032010c01d001a008404480430aca16ac2b1822b01e609ea010c2f70a120084225806b00da38ec020846680db00742b1800104ed01ae00e85650106010405c85a90b56098a010c021008300342d485ab011d00ce5e0800c8043008400680330172022c1bb836d008201ac446888907ce21e2035c5650ac601aa020c1f3102d00ce0108749080600cc6f88881105e1d5a019c00d011a))) (q (ReplayFast.packedGroup 5 0x740ac404d803a176a024c01d0331011600e8d52807f02dc000403b803a3ad201cc405000100be2bf80008057007439e4029803a0b2a013cd5b0001006e02f8000802b005436d400d8b2a0002005c299005200aa001c0010016233469b800280170004005801b1b1a00e4031896f004e3d0c72880b9007e02740348ea5005e003201cc01d00162f0400d8a0d1832389c4b7811f0eae053c0cc400b8002006c01d84051b3a01144b7800b019a018a00dc01b003f34dc000401b800200746018c4b1c5a25bc4da80d515c210147a04003803a000401c804d141a01240ae849d0202013c494801b0006362c0d3801f00a20074035405192522a6c0f182e3037a062c032404f803a057408e81150236183c096404d8072037432d8bbf12dd0126000803b080a000c026403b80022b84112803b12de2efc4da80d901b623346018a0c8077037c07080d5141a233462589b480432d6c0004019803a09c200ac021002a00643ab801d0e7a0ab4392401985ee00843d38019002b000400a875f00760074303873c80771c94010c001003a1cf417b875f0b3a000c01d8141083a1cc41148049004208443ab40498eb2179c7568de6804300041148003004234a40278e11123d011e00080030eb1008e00e82a10e7a1e7c0cf8724803b008c21b801d0075008e000804900061d64137850305ee1d7c2ce87250442008c02a80e70e25008e000804904de1c9417b875f0ae63c3c01185091ee21cc2007ceeb19a6011c022896b12de01a40078053066625b2026c31b1ae22b2a024c001172a033c000826700061c940c580c700aa2652017c545005d00de6c58000804b000c0004005804a0012018c03111920134563403180a600dc465402b9e3e00aa017c05715b100b64ba802d12d62e9c4b6803100a2225c4b7808d009100b6017802d12de3d6c4b6406592522a6c0e28a2c80c726d40688a0c80af2b8c20a89ee80a70cf43a44051868e1d22026c3490e9100de1aa874880670d843a44031869e1d22017c3530e9100b61a08748805710bc3aa402981ea1d52012c4450ea9008e0128148802f15fc6698594802706b43a4400180021d72008c4e30e9100366748754801315243aa4001800e0024000800d002e00240068e4700010036004800100ce1b6c0048d0f02fa1674657849b061e02f4389400180020022003c2f70ebd0006003847103e6343c0be80010b221abc3158be70e610006687817d05ee000408881370a2a15a46c340078012004400386dd00520032004c0090eb1004600680090022004c0118741001200ac357862b00da00f439a8be7044600cc016876c8047004c008807d01e5) (q (ReplayFast.packedGroup 4 0xc75680050876195402080228007140c00a802b000215bc5c389570e4a1cc4017822900060044006805d0015000e281800100de02ac21d80088003003c25d85090a6e000400c8d770006016427d4001803a00fc28484bb0ca214dc29a8093001e0004017800d14d616cc030801700e6011420484bb0ca2012c012806d1ae20c6c0a080b9129a035c009401d8a1214dc29a8093078e003c017800d07ea00ac25d8021004e09a400e81b502e6007c2de875680431f2c04384f9094a0ce200fc5090a6a16c42d98b2314d5007628485370b62014402281f7172201842d98a6a8007094400140198496000a00bc24d0005003e00c8002801700e43ab4003803e033c015800300161d5c134872500420fd40a7847b0cfe2cf471280068017000c3ab8453000d000e01b80030282008400180b90072003c00180b9001625a417b803b009e22a2005c021000602e401c82f7005a119c11f82ab0091000e010803905ee000c6698e2d1b522edc6ce8d9b023e10a430b4003802e002c0014017802e008417b848b007a0072005c017004200e417b800b009a231c0198ac48017005c0108039001632fc72880f1006a00c401b83348017005c01082f70ebe111c454848311a2116c005401785ee00f40144001802e000200ec01d0085014600e805a809f) (ReplayFast.packedGroup 0 0x1b0eb6011c0158007000215bc2d880150a06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20837 : (runProg 6 (evenMask 217) (s20837,get4 s20837 0) p20837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h42 h64 h76 h79 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4149 u20 20) u42 42) u84 84) u106 106)
  have u67 := (R (R (R (R Z4150 u20 20) u42 42) u84 84) u106 106)
  have u5 := (R (R (R (R Z4151 u20 20) u42 42) u84 84) u106 106)
  have u69 := (R (R (R (R Z4152 u20 20) u42 42) u84 84) u106 106)
  have u38 := (R (R (R (R (R Z5138 u20 20) u42 42) u84 84) u102 102) u106 106)
  have u43 := (R (R (R (R (R Z5148 u20 20) u42 42) u84 84) u106 106) u107 107)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20837 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6014,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1171 71),Z7427,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u12 Z2261 12),Z3446⟩,⟨⟨(R u71 Z361 71),Z6674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),Z7653,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2485,Z3759⟩,⟨⟨Z652,Z6896,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z7810 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z5020 u42 42) u106 106)⟩,⟨⟨(R u26 Z882 26),Z7159,(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z1869 u116 116),(R u121 Z3055 121),Z5234⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6226 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z7475,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2326,Z3545⟩,⟨⟨(R u65 Z422 65),Z6749,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z7701,Z1553,Z1553⟩,(R u121 (R u117 Z2544 117) 121),Z3824⟩,⟨⟨Z700,(R Z6992 u28 28),Z700,Z700⟩,⟨(R (R Z1763 u102 102) u106 106),Z7833,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u120 Z2858 120),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7223,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u7 Z1984 7),(R u62 (R u57 Z3131 57) 62),(R (R Z5466 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6466,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1364 u28 28),Z7551,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 (R u38 Z2368 38) 62),Z3610⟩,⟨⟨Z493,(R Z6816 u116 116),Z493,Z493⟩,⟨Z1586,(R Z7737 u28 28),Z1586,Z1586⟩,Z2620,Z3875⟩,⟨⟨Z761,Z7021,Z761,Z761⟩,Z1821,(R u57 Z2939 57),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z1079,Z7267,Z1079,Z1079⟩,(R u71 Z2021 71),(R (R Z3258 u125 125) u128 128),Z5580⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6578,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1387,(R Z7596 u28 28),Z1387,Z1387⟩,Z2429,Z3663⟩,⟨⟨(R u12 Z561 12),Z6874,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1634,(R Z7759 u28 28),Z1634,Z1634⟩,Z2668,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z7097 u28 28),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,Z1837,(R (R u121 Z2964 121) u125 125),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z7289,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 (R u43 Z2095 43) 57),Z3353,(R (R Z5769 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6062 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1182,(R Z7446 u28 28),Z1182,Z1182⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),Z3498⟩,⟨⟨(R u71 Z365 71),(R Z6694 u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,Z7668,Z1487,Z1487⟩,Z2493,Z3775⟩,⟨⟨Z663,Z6900,Z663,Z663⟩,⟨(R u65 Z1701 65),Z7819,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,Z5042⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7184,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u117 Z1909 117),Z3071,Z5246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6314,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1274 121),Z7518,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2336,Z3563⟩,⟨⟨(R u65 Z430 65),Z6759,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,(R Z7710 u116 116),Z1559,Z1559⟩,Z2560,Z3840⟩,⟨⟨Z704,(R Z6996 u28 28),Z704,Z704⟩,⟨Z1792,Z7839,Z1792,Z1792⟩,(R u117 Z2863 117),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),Z7234,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1992 7),(R u126 Z3205 126),Z5482⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6510,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1370,(R Z7568 u28 28),Z1370,Z1370⟩,(R (R Z2396 u102 102) u106 106),Z3615⟩,⟨⟨(R u43 Z512 43),(R Z6840 u28 28),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1600 u79 79),(R Z7742 u28 28),(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2651,Z3879⟩,⟨⟨Z772,Z7038,Z772,Z772⟩,Z1825,(R u57 Z2946 57),(R (R (R (R Z5128 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1103,Z7275,Z1103,Z1103⟩,(R u38 Z2041 38),Z3318,Z5632⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,Z7613,Z1391,Z1391⟩,(R (R Z2449 u79 79) u107 107),Z3691⟩,⟨⟨(R Z620 u5 5),Z6884,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1640,(R Z7763 u28 28),Z1640,Z1640⟩,(R Z2687 u56 56),(R (R Z4956 u42 42) u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z7128 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1848,(R u57 Z3020 57),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z7339,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2196 43),Z3375,(R (R Z5782 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,Z7454,Z1210,Z1210⟩,(R (R Z2294 u76 76) u106 106),Z3505⟩,⟨⟨(R u71 Z369 71),Z6727,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1498 u125 125),Z7678,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2504 u128 128),Z3783⟩,⟨⟨Z682,(R Z6922 u28 28),Z682,Z682⟩,⟨(R u38 Z1718 38),Z7823,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R Z2850 u56 56),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z915 u90 90),Z7198,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u38 Z1925 38),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6338,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1280 121),Z7532,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2345 u125 125),Z3570⟩,⟨⟨(R u26 Z446 26),Z6785,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1569,(R Z7716 u116 116),Z1569,Z1569⟩,(R Z2586 u58 58),Z3860⟩,⟨⟨(R u7 Z714 7),Z7005,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7852 u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2868,(R (R (R (R Z5105 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1051,Z7244,Z1051,Z1051⟩,(R u7 Z1997 7),Z3211,(R (R Z5511 u42 42) u106 106)⟩⟩,⟨⟨⟨Z287,(R Z6538 u28 28),Z287,Z287⟩,⟨Z1375,(R Z7588 u28 28),Z1375,Z1375⟩,(R u43 Z2406 43),Z3620⟩,⟨⟨(R u12 Z547 12),(R Z6845 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1605 u79 79),(R Z7748 u28 28),(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2657,Z3883⟩,⟨⟨Z798,Z7049,Z798,Z798⟩,Z1829,(R u121 Z2952 121),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z1113,Z7280,Z1113,Z1113⟩,(R u120 Z2062 120),Z3326,(R (R Z5666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6622 u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7630 u116 116),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2454,Z3718⟩,⟨⟨Z631,Z6888,Z631,Z631⟩,⟨(R Z1654 u128 128),(R Z7780 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u117 Z2757 117),Z4972⟩,⟨⟨(R u65 Z847 65),(R Z7133 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1855,(R u57 (R u43 Z3030 43) 57),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z7367,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2213 43),Z3385,Z5842⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6162 u116 116),Z35,Z35⟩,⟨(R u120 Z1223 120),Z7469,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2316,Z3521⟩,⟨⟨(R u1 Z392 1),Z6740,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1536 126),(R Z7691 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2535 121),Z3818⟩,⟨⟨Z691,Z6955,Z691,Z691⟩,⟨Z1754,Z7829,Z1754,Z1754⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z7209,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u38 Z1940 38),(R Z3120 u128 128),Z5425⟩⟩,⟨⟨⟨Z141,(R Z6410 u28 28),Z141,Z141⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7544 u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u62 Z2351 62),Z3579⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z6802,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1580,(R Z7728 u116 116),Z1580,Z1580⟩,(R (R Z2612 u116 116) u118 118),Z3866⟩,⟨⟨(R u7 Z722 7),Z7016,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1817 u67 67) u107 107),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u117 Z1067 117),(R Z7254 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2013 71),(R Z3234 u64 64),(R (R Z5545 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6554 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1379,(R Z7592 u28 28),Z1379,Z1379⟩,Z2411,Z3647⟩,⟨⟨(R u12 Z553 12),Z6864,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7754 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2661 u116 116),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z7074,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z1833,(R u121 Z2957 121),(R (R (R (R Z5151 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1126 u118 118),(R Z7285 u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u120 Z2075 120),Z3339,(R (R Z5761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6646 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7643 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2475 u64 64),Z3737⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6892,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),Z7797,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4990⟩,⟨⟨(R u65 Z854 65),Z7147,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1865 u116 116),(R u57 (R u43 Z3034 43) 57),(R (R Z5212 u42 42) u106 106)⟩,⟨⟨(R u71 Z1163 71),Z7407,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u43 (R u12 Z2249 12) 43),Z3433,(R Z5990 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6022 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1172 71),Z7437,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u12 Z2262 12),Z3449⟩,⟨⟨(R u71 Z362 71),(R Z6682 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1470 u30 30),Z7656,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2487,Z3760⟩,⟨⟨Z653,Z6897,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z7813 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u38 Z2789 38) 62),Z5030⟩,⟨⟨(R u26 Z884 26),(R Z7168 u116 116),(R u26 Z884 26),(R u26 Z884 26)⟩,(R Z1870 u116 116),(R u121 Z3057 121),(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6254 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7485,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2330,Z3546⟩,⟨⟨(R u65 Z424 65),Z6753,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,Z7705,Z1554,Z1554⟩,(R u121 Z2547 121),Z3825⟩,⟨⟨Z701,(R Z6993 u28 28),Z701,Z701⟩,⟨(R (R Z1764 u102 102) u106 106),Z7834,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u120 Z2859 120),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7231,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1986 7),(R u62 Z3181 62),(R (R Z5467 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6474,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1365 u28 28),Z7553,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2377 126),Z3611⟩,⟨⟨(R u12 Z499 12),Z6817,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1588,(R Z7738 u28 28),Z1588,Z1588⟩,Z2623,Z3876⟩,⟨⟨Z768,Z7023,Z768,Z768⟩,Z1822,(R u57 Z2941 57),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z1082,Z7268,Z1082,Z1082⟩,(R u71 Z2022 71),(R (R Z3259 u125 125) u128 128),(R (R Z5609 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6586,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,Z7598,Z1388,Z1388⟩,Z2430,Z3670⟩,⟨⟨(R u12 Z564 12),(R Z6876 u116 116),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1635,(R Z7760 u28 28),Z1635,Z1635⟩,Z2669,(R (R Z4920 u20 20) u84 84)⟩,⟨⟨Z811,Z7103,Z811,Z811⟩,Z1838,(R u126 (R u121 Z2992 121) 126),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z7297 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2126 121),Z3357,(R (R Z5772 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6074,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1203 u20 20),(R Z7447 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3500⟩,⟨⟨(R u71 Z366 71),Z6698,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u125 125),Z7669,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2498,Z3776⟩,⟨⟨(R Z676 u30 30),Z6910,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),Z7820,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2847 u53 53) u56 56),Z5046⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7185,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u117 Z1911 117),(R (R Z3092 u58 58) u64 64),(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),(R Z7524 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2339,Z3564⟩,⟨⟨(R u65 Z431 65),Z6760,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z7712,Z1560,Z1560⟩,Z2576,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z6997 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R Z7844 u116 116),Z1794,Z1794⟩,(R u117 Z2864 117),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1023,Z7241,Z1023,Z1023⟩,(R u7 Z1993 7),(R u126 Z3206 126),Z5488⟩⟩,⟨⟨⟨Z247,Z6518,Z247,Z247⟩,⟨Z1372,(R Z7578 u28 28),Z1372,Z1372⟩,Z2401,Z3616⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z6841 u28 28),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1602 u79 79),(R Z7743 u28 28),(R Z1602 u79 79),(R Z1602 u79 79)⟩,Z2652,Z3880⟩,⟨⟨Z773,(R Z7043 u28 28),Z773,Z773⟩,Z1826,(R (R u57 Z2948 57) u58 58),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨Z1105,Z7277,Z1105,Z1105⟩,(R u38 Z2045 38),Z3322,Z5637⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6610,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,Z7615,Z1392,Z1392⟩,(R Z2451 u79 79),Z3694⟩,⟨⟨(R Z621 u5 5),Z6885,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1643,(R Z7765 u28 28),Z1643,Z1643⟩,(R (R Z2689 u20 20) u56 56),Z4959⟩,⟨⟨(R u65 Z840 65),(R Z7129 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1849,(R u57 (R u43 Z3021 43) 57),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),Z7346,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2198 43),Z3380,Z5817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6130 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1212 120),Z7461,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2295,Z3506⟩,⟨⟨(R u71 Z370 71),Z6731,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1499 u125 125),(R Z7683 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2505 u128 128),Z3795⟩,⟨⟨Z684,(R Z6936 u28 28),Z684,Z684⟩,⟨(R u38 Z1724 38),(R Z7825 u116 116),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R Z2851 u53 53),(R (R (R (R Z5063 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7200 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u38 Z1928 38),Z3107,Z5292⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6362 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1282 u90 90),Z7535,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2346 u125 125),Z3572⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6786,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1574,Z7717,Z1574,Z1574⟩,(R (R Z2607 u116 116) u118 118),Z3861⟩,⟨⟨(R u7 Z716 7),Z7009,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1814 u67 67),(R u120 Z2914 120),(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R u117 Z1053 117),(R Z7248 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u71 Z2007 71),Z3231,Z5515⟩⟩,⟨⟨⟨Z290,(R Z6542 u28 28),Z290,Z290⟩,⟨Z1376,(R Z7589 u28 28),Z1376,Z1376⟩,(R u43 Z2407 43),Z3633⟩,⟨⟨(R u12 Z548 12),Z6856,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1606,(R Z7749 u28 28),Z1606,Z1606⟩,Z2658,Z3885⟩,⟨⟨Z799,(R Z7051 u116 116),Z799,Z799⟩,Z1830,(R u121 Z2953 121),(R (R Z5137 u20 20) u84 84)⟩,⟨⟨Z1114,(R Z7281 u116 116),Z1114,Z1114⟩,(R u120 Z2064 120),Z3328,(R (R Z5670 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6630,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7631,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2459,Z3719⟩,⟨⟨Z632,Z6889,Z632,Z632⟩,⟨(R Z1656 u128 128),Z7781,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u117 Z2758 117),Z4973⟩,⟨⟨(R u65 Z849 65),(R Z7134 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1857,(R u57 Z3031 57),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z7377,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2215 43),Z3386,Z5856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6190,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1224 120),(R Z7472 u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2318,Z3524⟩,⟨⟨(R u65 Z415 65),Z6743,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R Z7692 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 (R u117 Z2538 117) 121),Z3821⟩,⟨⟨Z692,(R Z6961 u28 28),Z692,Z692⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7830 u116 116),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z7211,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u38 Z1949 38),(R (R Z3123 u116 116) u128 128),Z5426⟩⟩,⟨⟨⟨(R u12 Z156 12),Z6430,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1341,Z7547,Z1341,Z1341⟩,(R u62 (R u38 Z2356 38) 62),Z3589⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z6808 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1581,Z7729,Z1581,Z1581⟩,Z2613,Z3868⟩,⟨⟨(R u7 Z723 7),Z7017,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1818,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R Z1070 u69 69),Z7261,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2016 71),Z3254,(R (R Z5546 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6558 u28 28),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1381,(R Z7593 u28 28),Z1381,Z1381⟩,(R u43 Z2413 43),Z3649⟩,⟨⟨(R u12 Z555 12),Z6865,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7755 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2662 u116 116),(R (R (R (R Z4911 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z7078,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1834,(R u121 Z2961 121),(R (R (R (R Z5152 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1127 u118 118),Z7286,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u120 Z2076 120),Z3341,(R (R Z5763 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7645 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2477 u64 64),Z3754⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6893,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z7798,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R u65 Z856 65),Z7153,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1866,(R u121 Z3045 121),Z5215⟩,⟨⟨(R u71 Z1165 71),(R Z7413 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 (R u12 Z2251 12) 43),Z3441,Z5998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6030,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1174 71),Z7440,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2285,Z3452⟩,⟨⟨(R u71 Z363 71),Z6686,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1475,Z7663,Z1475,Z1475⟩,Z2489,Z3762⟩,⟨⟨Z654,Z6898,Z654,Z654⟩,⟨(R u65 Z1698 65),Z7814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2790 62),Z5036⟩,⟨⟨Z897,Z7169,Z897,Z897⟩,Z1871,(R u121 Z3059 121),Z5240⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6310 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7491 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2332,Z3547⟩,⟨⟨(R u65 Z427 65),(R Z6754 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z7707,Z1557,Z1557⟩,(R u121 (R u117 Z2550 117) 121),Z3830⟩,⟨⟨Z702,(R Z6994 u28 28),Z702,Z702⟩,⟨Z1765,Z7836,Z1765,Z1765⟩,(R u120 Z2860 120),(R (R (R (R Z5092 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7232,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u7 Z1987 7),(R u62 Z3191 62),(R (R Z5468 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6498,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1368,(R Z7559 u116 116),Z1368,Z1368⟩,(R u126 Z2384 126),Z3613⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z6835,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1592,(R (R Z7739 u28 28) u116 116),Z1592,Z1592⟩,Z2629,Z3877⟩,⟨⟨(R u12 Z770 12),(R Z7029 u116 116),(R u12 Z770 12),(R u12 Z770 12)⟩,Z1823,(R u57 Z2942 57),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1088,Z7272,Z1088,Z1088⟩,(R u71 Z2023 71),(R (R Z3260 u125 125) u128 128),(R (R Z5610 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6590,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1389,Z7601,Z1389,Z1389⟩,Z2435,Z3677⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z6879 u116 116),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1637,(R (R Z7761 u28 28) u116 116),Z1637,Z1637⟩,Z2674,(R (R Z4927 u42 42) u106 106)⟩,⟨⟨(R u1 Z814 1),Z7114,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1845,(R u126 (R u121 Z2996 121) 126),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),Z7300,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2128 121),Z3359,(R (R Z5777 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7448 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3501⟩,⟨⟨(R u71 Z367 71),(R Z6702 u116 116),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1496 u125 125),Z7672,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2501 u128 128),Z3778⟩,⟨⟨Z679,Z6911,Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z7821 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2848 u53 53) u56 56),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z7192 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u117 Z1914 117),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z7526 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2342 u125 125),Z3566⟩,⟨⟨Z436,(R Z6762 u116 116),Z436,Z436⟩,⟨Z1563,Z7713,Z1563,Z1563⟩,(R Z2581 u58 58),Z3858⟩,⟨⟨(R u7 Z710 7),(R (R Z6999 u28 28) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,Z7845,Z1797,Z1797⟩,(R u117 Z2865 117),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z7242,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u7 Z1995 7),(R u126 Z3209 126),Z5498⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6522,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1373,Z7581,Z1373,Z1373⟩,(R u43 Z2402 43),Z3618⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z6843 u28 28),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R Z1603 u79 79),(R Z7744 u28 28),(R Z1603 u79 79),(R Z1603 u79 79)⟩,Z2655,Z3881⟩,⟨⟨Z774,Z7045,Z774,Z774⟩,Z1827,(R u121 Z2949 121),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z1107,Z7278,Z1107,Z1107⟩,(R Z2055 u56 56),Z3323,Z5642⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z6614,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1393,Z7617,Z1393,Z1393⟩,(R (R Z2452 u79 79) u107 107),Z3696⟩,⟨⟨(R Z623 u5 5),Z6886,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1646,Z7776,Z1646,Z1646⟩,(R (R Z2691 u20 20) u56 56),Z4960⟩,⟨⟨(R u65 Z843 65),(R Z7130 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1851,(R u57 Z3022 57),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),Z7349,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2207 43),Z3382,Z5827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6150,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 Z1217 120),(R Z7466 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2310,Z3517⟩,⟨⟨Z386,Z6733,Z386,Z386⟩,⟨(R u126 Z1530 126),Z7684,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2506 u128 128),Z3799⟩,⟨⟨Z689,Z6939,Z689,Z689⟩,⟨(R Z1736 u42 42),Z7826,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u120 (R u117 Z2852 117) 120),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z7205 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u38 Z1931 38),(R (R Z3118 u116 116) u128 128),Z5297⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7539,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2347 u125 125),Z3574⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6789,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1578,Z7719,Z1578,Z1578⟩,(R (R Z2608 u116 116) u118 118),Z3863⟩,⟨⟨(R u7 Z719 7),Z7011,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1815 u67 67) u107 107),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u117 Z1056 117),(R Z7252 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2010 71),(R Z3232 u64 64),Z5516⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6546 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1377,(R Z7590 u28 28),Z1377,Z1377⟩,(R u43 Z2408 43),Z3642⟩,⟨⟨(R u12 Z550 12),Z6858,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1614,(R Z7750 u28 28),Z1614,Z1614⟩,Z2659,Z3886⟩,⟨⟨Z800,(R Z7058 u28 28),Z800,Z800⟩,Z1831,(R u121 Z2955 121),(R (R (R (R Z5149 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1124 u118 118),Z7282,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u120 Z2073 120),Z3333,Z5687⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6634,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7636,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2463,Z3722⟩,⟨⟨Z635,Z6890,Z635,Z635⟩,⟨(R Z1658 u128 128),Z7783,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u117 Z2761 117),(R (R Z4981 u42 42) u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z7135 u28 28) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1859,(R u57 (R u43 Z3032 43) 57),Z5208⟩,⟨⟨(R u71 Z1158 71),Z7378,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2242,Z3388,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6194 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1228 120),Z7473,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2323,Z3530⟩,⟨⟨(R u65 Z418 65),Z6744,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z7693 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2541 121),Z3822⟩,⟨⟨Z693,Z6978,Z693,Z693⟩,⟨(R (R Z1760 u102 102) u106 106),Z7831,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u120 Z2856 120),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),(R Z7217 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,Z1977,(R u62 (R u57 Z3125 57) 62),Z5437⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6434,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1358,Z7548,Z1358,Z1358⟩,(R u62 (R u38 Z2362 38) 62),Z3591⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6811,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1583,(R Z7735 u28 28),Z1583,Z1583⟩,Z2617,Z3873⟩,⟨⟨(R u7 Z725 7),Z7018,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1819,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R (R (R Z5117 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1076,Z7262,Z1076,Z1076⟩,(R u71 Z2018 71),Z3255,(R (R Z5550 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6562 u28 28) u116 116),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,(R Z7594 u28 28),Z1384,Z1384⟩,Z2415,Z3651⟩,⟨⟨(R u12 Z557 12),(R Z6867 u116 116),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7757 u28 28) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2663 u116 116),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z7080 u116 116),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,Z1835,(R u121 Z2962 121),(R (R (R (R Z5155 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1128 u118 118),Z7287,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2078 u102 102),Z3351,(R (R Z5767 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6654,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R Z7647 u28 28),Z1447,Z1447⟩,(R Z2480 u64 64),Z3756⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6894,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),(R Z7801 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5015 u42 42) u106 106)⟩,⟨⟨Z864,Z7157,Z864,Z864⟩,(R Z1867 u116 116),(R u121 Z3046 121),Z5221⟩,⟨⟨(R u71 Z1167 71),Z7416,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 (R u12 Z2252 12) 43),Z3443,Z6002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6031,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),(R Z7444 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2289 u106 106) u107 107),Z3458⟩,⟨⟨(R u71 Z364 71),Z6690,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1485,Z7667,Z1485,Z1485⟩,Z2491,Z3763⟩,⟨⟨Z657,(R Z6899 u116 116),Z657,Z657⟩,⟨(R u65 Z1700 65),Z7818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u38 Z2792 38) 62),Z5041⟩,⟨⟨Z909,Z7179,Z909,Z909⟩,(R (R Z1897 u5 5) u53 53),(R Z3069 u107 107),Z5241⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6311 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),Z7508,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2334,Z3550⟩,⟨⟨(R u65 Z428 65),Z6756,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z7708,Z1558,Z1558⟩,(R u121 (R u117 Z2551 117) 121),Z3833⟩,⟨⟨Z703,(R Z6995 u28 28),Z703,Z703⟩,⟨(R Z1788 u3 3),Z7837,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u117 Z2862 117),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7233,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u7 Z1990 7),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5472 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6506,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1369,Z7563,Z1369,Z1369⟩,(R u126 Z2390 126),Z3614⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z6839 u28 28),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1597,(R Z7741 u28 28),Z1597,Z1597⟩,Z2632,Z3878⟩,⟨⟨(R u12 Z771 12),Z7033,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1824,(R u57 Z2944 57),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),Z7273,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2030,(R (R Z3261 u125 125) u128 128),(R (R Z5611 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6594 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,(R Z7603 u116 116),Z1390,Z1390⟩,Z2441,Z3689⟩,⟨⟨Z599,(R Z6883 u116 116),Z599,Z599⟩,⟨Z1638,(R Z7762 u28 28),Z1638,Z1638⟩,Z2680,Z4931⟩,⟨⟨(R u1 Z817 1),Z7124,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1846,(R u57 Z3019 57),(R (R Z5177 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z7322 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2194 43),Z3373,(R (R Z5778 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6103,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7449 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R Z2293 u76 76) u107 107),Z3503⟩,⟨⟨(R u71 Z368 71),Z6713,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1497 u125 125),Z7674,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2503 u128 128),Z3780⟩,⟨⟨Z680,Z6913,Z680,Z680⟩,⟨Z1712,Z7822,Z1712,Z1712⟩,(R (R Z2849 u53 53) u56 56),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7194,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z1919 u69 69) u102 102),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5272 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),(R Z7527 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2344 u125 125),Z3568⟩,⟨⟨Z440,(R Z6783 u28 28),Z440,Z440⟩,⟨Z1566,Z7714,Z1566,Z1566⟩,(R Z2582 u58 58),Z3859⟩,⟨⟨(R u7 Z713 7),Z7002,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1803,(R Z7851 u116 116),Z1803,Z1803⟩,(R u117 Z2866 117),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7243,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u7 Z1996 7),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z5502⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6534 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1374,Z7584,Z1374,Z1374⟩,Z2404,Z3619⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z6844 u28 28),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R Z1604 u79 79),(R (R Z7746 u28 28) u116 116),(R Z1604 u79 79),(R Z1604 u79 79)⟩,Z2656,Z3882⟩,⟨⟨(R u12 Z777 12),Z7048,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1828,(R u121 Z2951 121),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z1108,Z7279,Z1108,Z1108⟩,Z2061,Z3325,Z5646⟩⟩,⟨⟨⟨Z334,Z6618,Z334,Z334⟩,⟨Z1427,Z7623,Z1427,Z1427⟩,(R (R Z2453 u79 79) u107 107),Z3716⟩,⟨⟨(R Z625 u5 5),Z6887,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1649,Z7777,Z1649,Z1649⟩,(R (R Z2692 u20 20) u56 56),Z4971⟩,⟨⟨(R u65 Z845 65),(R Z7132 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1853,(R u57 Z3029 57),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z7357 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2212 43),Z3384,Z5838⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6154,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1222,Z7468,Z1222,Z1222⟩,Z2313,Z3519⟩,⟨⟨Z387,(R Z6738 u28 28),Z387,Z387⟩,⟨(R u126 Z1535 126),(R Z7690 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2509 57),Z3800⟩,⟨⟨Z690,Z6942,Z690,Z690⟩,⟨Z1741,(R Z7828 u116 116),Z1741,Z1741⟩,(R u120 (R u117 Z2853 117) 120),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z7208,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u38 Z1937 38),(R (R Z3119 u116 116) u128 128),Z5302⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7541,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2348,Z3575⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z6791 u116 116),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1579,(R Z7725 u116 116),Z1579,Z1579⟩,(R Z2611 u118 118),Z3864⟩,⟨⟨(R u7 Z720 7),(R Z7014 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1816 u67 67) u107 107),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u117 Z1058 117),(R Z7253 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2012 71),(R Z3233 u64 64),(R (R Z5544 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6550 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1378,(R Z7591 u28 28),Z1378,Z1378⟩,Z2409,Z3645⟩,⟨⟨(R u12 Z551 12),(R Z6861 u116 116),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7753 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2660 u116 116),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z804,(R Z7072 u28 28),Z804,Z804⟩,Z1832,(R u121 Z2956 121),(R (R (R (R Z5150 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1125 u118 118),Z7283,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2074,Z3337,Z5700⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6638,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7639,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2472,Z3735⟩,⟨⟨Z644,(R Z6891 u28 28),Z644,Z644⟩,⟨(R u1 Z1663 1),Z7787,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2764 117),Z4985⟩,⟨⟨(R u65 Z853 65),Z7146,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1862,(R u57 Z3033 57),Z5209⟩,⟨⟨(R u71 Z1161 71),Z7388,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2248 43),Z3390,(R Z5915 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),Z7474,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2325,Z3531⟩,⟨⟨(R u65 Z421 65),(R Z6746 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),Z7698,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨Z699,Z6988,Z699,Z699⟩,⟨(R Z1762 u106 106),(R Z7832 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 Z2857 120),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z958,Z7222,Z958,Z958⟩,(R u7 Z1981 7),(R u62 (R u57 Z3130 57) 62),Z5438⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6454 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1363 u28 28),(R Z7550 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2364 62),Z3609⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z6814,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1584,(R Z7736 u28 28),Z1584,Z1584⟩,Z2619,Z3874⟩,⟨⟨Z758,(R Z7020 u116 116),Z758,Z758⟩,Z1820,(R u57 Z2938 57),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z1077,Z7266,Z1077,Z1077⟩,(R u71 Z2019 71),Z3257,Z5566⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6570,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1386,(R (R Z7595 u28 28) u116 116),Z1386,Z1386⟩,Z2425,Z3661⟩,⟨⟨(R u12 Z559 12),Z6868,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1633,(R Z7758 u28 28),Z1633,Z1633⟩,(R Z2664 u116 116),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R Z808 u79 79),Z7091,(R Z808 u79 79),(R Z808 u79 79)⟩,Z1836,(R u121 Z2963 121),(R (R (R (R Z5156 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨Z1129,(R Z7288 u116 116),Z1129,Z1129⟩,Z2083,Z3352,(R (R Z5768 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6670,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R Z7648 u28 28),Z1461,Z1461⟩,Z2481,Z3758⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6895,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),Z7802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨(R u26 Z873 26),Z7158,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1868 u116 116),(R u121 Z3048 121),Z5222⟩,⟨⟨(R u71 Z1169 71),Z7419,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2259,Z3445,Z6010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20837 ok20837)
