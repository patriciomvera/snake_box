import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s17999 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963645616186) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 792723705108398112) (lf 6644080675) (lf 6644080675)) (lf 16040845519) (lf 3359035)) (node (node (lf 1400971) (lf 1103490769484300296) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 999907981276201030) (lf 11745452199) (lf 11745452199)) (lf 140202699612319) (lf 3449251)) (node (node (lf 1220629) (lf 828744803935240200) (lf 1220629) (lf 1220629)) (lf 12953559227) (lf 974931) (lf 102263641784378)) (node (node (lf 88521223397525) (lf 7010528436916257636364) (lf 88521223397525) (lf 88521223397525)) (lf 112163609419908) (lf 17249067201) (lf 15033491552))) (node (node (node (lf 1204363) (lf 119859653066816) (lf 1204363) (lf 1204363)) (node (lf 29139809902597) (lf 118759068303396) (lf 29139809902597) (lf 29139809902597)) (lf 1531270608053633044) (lf 3293509)) (node (node (lf 7527046280383705464964) (lf 1103486372243030036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 3959840803) (lf 1153045214564941984) (lf 837755296490422283)) (node (node (lf 14563860629) (lf 891813890416492552) (lf 14563860629) (lf 14563860629)) (lf 12953575583) (lf 2040053) (lf 12885426187)) (node (node (lf 8117414157133615939724) (lf 1044943974596919308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4899528713) (lf 3211529) (lf 102265050841116))) (node (node (node (lf 9463472261) (lf 14631403610) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 127555698212902) (lf 1400875) (lf 1400875)) (lf 1558295504352788506) (lf 3375445)) (node (node (lf 1433735) (lf 134701986955306) (lf 1433735) (lf 1433735)) (lf 12416508055) (lf 135805726957799) (lf 126453166161960)) (node (node (lf 972878684649324680) (lf 5682263784414951669772) (lf 972878684649324680) (lf 972878684649324680)) (lf 106115691389105) (lf 25233924214) (lf 123158993305611)) (node (node (lf 12819112095) (lf 7305793440084505690132) (lf 12819112095) (lf 12819112095)) (lf 1486237360290619402) (lf 3211543) (lf 123158993305640))) (node (node (node (lf 1122439) (lf 17046683734) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 15973417136) (lf 97318390243469) (lf 97318390243469)) (lf 14832853149) (lf 3440993)) (node (node (lf 10805715081) (lf 134705745281094) (lf 10805715081) (lf 10805715081)) (lf 2039993) (lf 16040878283) (lf 5637570571)) (node (node (lf 120409073901723) (lf 7010438364923710062604) (lf 120409073901723) (lf 120409073901723)) (lf 13624713411) (lf 1810621) (lf 119852807929867)) (node (node (lf 123705863954589) (lf 972865490777276442) (lf 123705863954589) (lf 123705863954589)) (lf 112713499443340) (lf 3277089) (lf 16644407416)))) (node (node (node (node (lf 286731) (lf 119859250413626) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 891813892027105312) (lf 11208532131) (lf 11208532131)) (lf 598033) (lf 3522875)) (node (node (lf 9887580933094851559428) (lf 1103463281961631756) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 15571026104) (lf 16040452263) (lf 16040452263)) (lf 9371954918371161129118) (lf 3187075)) (node (node (lf 46732801122309) (lf 828747002958528520) (lf 46732801122309) (lf 46732801122309)) (lf 12953559197) (lf 1666396739890462770) (lf 12483354682)) (node (node (lf 86322065875085) (lf 1071950179198124044) (lf 86322065875085) (lf 86322065875085)) (lf 98530627489893313900199942) (lf 1157564758855778496) (lf 1144037459110920203))) (node (node (node (lf 1597587) (lf 13691846728) (lf 1597587) (lf 1597587)) (node (lf 11074289796) (lf 127555698196516) (lf 11074289796) (lf 11074289796)) (lf 12618104422856248672326) (lf 3260743)) (node (node (lf 385035) (lf 1103486373048336416) (lf 385035) (lf 385035)) (lf 1466515) (lf 6913024035) (lf 85767544340491)) (node (node (lf 14563860617) (lf 127555697967112) (lf 14563860617) (lf 14563860617)) (lf 12819325103) (lf 8121147479) (lf 109960223162440)) (node (node (lf 2214846491) (lf 130856380366860) (lf 2214846491) (lf 2214846491)) (lf 110514274869385) (lf 3326217) (lf 13691486236))) (node (node (node (lf 10000375941) (lf 16644669560) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 1044943976341749798) (lf 102816082665643) (lf 102816082665643)) (lf 121510733373595) (lf 3539285)) (node (node (lf 1695919) (lf 16443441328) (lf 1695919) (lf 1695919)) (lf 12819259543) (lf 135805324288167) (lf 11543412747)) (node (node (lf 50031738724379) (lf 6272559594774731063308) (lf 50031738724379) (lf 50031738724379)) (lf 141300197695665) (lf 141303956185305) (lf 139651667968011)) (node (node (lf 14966579355) (lf 8191102048734865047574) (lf 14966579355) (lf 14966579355)) (lf 120410282221763) (lf 3326231) (lf 17046683688))) (node (node (node (lf 1122313) (lf 136354072559706) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 118760544796742) (lf 792728653582860428) (lf 792728653582860428)) (lf 1826911) (lf 3309923)) (node (node (lf 1543675923) (lf 134705745477726) (lf 1543675923) (lf 1543675923)) (lf 1414164371814629418) (lf 15973761226) (lf 425991)) (node (node (lf 8043618172539944263818) (lf 7010456379322219577356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14161600707) (lf 210015244697662) (lf 704523)) (node (node (lf 12953329821) (lf 972870988335497242) (lf 12953329821) (lf 12953329821)) (lf 1695823) (lf 3227943) (lf 12885426228)))) (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 972886381901168672) (lf 11476983971) (lf 11476983971)) (lf 5839167571) (lf 3408193)) (node (node (lf 112710479126669) (lf 134701986709516) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 1044943978355015748) (lf 105564995961004) (lf 105564995961004)) (lf 6510338081) (lf 3383707)) (node (node (lf 85771907383428) (lf 972865489569316872) (lf 85771907383428) (lf 85771907383428)) (lf 35738356244511) (lf 2007219) (lf 1144016568389681163)) (node (node (lf 88521223348365) (lf 909828289194442764) (lf 88521223348365) (lf 88521223348365)) (lf 927851487757353094) (lf 3293443) (lf 17046757502))) (node (node (node (lf 1409359877) (lf 1144024264971305032) (lf 1409359877) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 101166882275366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 16711950553) (lf 3195211)) (node (node (lf 1187975) (lf 134704671260708) (lf 1187975) (lf 1187975)) (lf 169328347856932) (lf 1859779) (lf 1008892084880637963)) (node (node (lf 14563844233) (lf 1044942874816839688) (lf 14563844233) (lf 14563844233)) (lf 17114325167) (lf 17114800375) (lf 13422878792)) (node (node (lf 2080595991) (lf 7305631310497920057364) (lf 2080595991) (lf 2080595991)) (lf 128107668906181) (lf 3162383) (lf 8265123215508996046876))) (node (node (node (lf 13221666949) (lf 15033172052) (lf 13221666949) (lf 13221666949)) (node (lf 12550774955) (lf 909828291207708714) (lf 12550774955) (lf 12550774955)) (lf 120410684874907) (lf 3359067)) (node (node (lf 2214731789) (lf 134703463465030) (lf 2214731789) (lf 2214731789)) (lf 855785096216887446) (lf 9076870068535266394278) (lf 1409031)) (node (node (lf 87421711769747) (lf 7231790286609372577804) (lf 87421711769747) (lf 87421711769747)) (lf 9445602264933595480224) (lf 9445854497302812360888) (lf 123154362794068)) (node (node (lf 1318945) (lf 118759605059606) (lf 1318945) (lf 1318945)) (lf 14698537163) (lf 3375389) (lf 13423181896))) (node (node (node (lf 900799099506311300) (lf 136354877866086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 891820490707484740) (lf 1433647) (lf 1433647)) (lf 69825498701855) (lf 3482023)) (node (node (lf 10403094675) (lf 828739306377019400) (lf 10403094675) (lf 10403094675)) (lf 103916399648923) (lf 130857051963562) (lf 136347495333899)) (node (node (lf 18143888236565) (lf 1071941383104970764) (lf 18143888236565) (lf 18143888236565)) (lf 1613893) (lf 140203773386943) (lf 139646433148939)) (node (node (lf 123708011454621) (lf 891813891624452122) (lf 123708011454621) (lf 123708011454621)) (lf 5302214727) (lf 3162411) (lf 704564)))) (node (node (node (node (lf 1597573) (lf 12885590080) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 828753601907441700) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3547567)) (node (node (lf 112711552835717) (lf 134705744805900) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 130857454780510) (lf 105564995944592) (lf 105564995944592)) (lf 123710025179297) (lf 3539327)) (node (node (lf 10256777031044682629126) (lf 101166882029576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11732417495893935505438) (lf 1859795) (lf 105558888153099)) (node (node (lf 121506572181645) (lf 7453340366678639755276) (lf 121506572181645) (lf 121506572181645)) (lf 1035941177349128326) (lf 3449251) (lf 85767544438812))) (node (node (node (lf 2483134469) (lf 136352864600136) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 891813892429758502) (lf 15503515811) (lf 15503515811)) (lf 52232909840411) (lf 3211601)) (node (node (lf 1302667) (lf 134702523793446) (lf 1302667) (lf 1302667)) (lf 12416606375) (lf 1612353544697692230) (lf 1144000075715018763)) (node (node (lf 14564139145) (lf 1044943974328483848) (lf 14564139145) (lf 14564139145)) (lf 21475369022) (lf 2089207) (lf 1144024265575612488)) (node (node (lf 6375596055) (lf 101166882127892) (lf 6375596055) (lf 6375596055)) (lf 1044953874296258756) (lf 3293455) (lf 139648446742556))) (node (node (node (lf 73735) (lf 1008926169741606998) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 111063023878218) (lf 97318390292645) (lf 97318390292645)) (lf 990912328639266970) (lf 3539291)) (node (node (lf 270353) (lf 134704671473726) (lf 270353) (lf 270353)) (lf 1107989974287171734) (lf 16644907238) (lf 109960223064116)) (node (node (lf 120407060603027) (lf 8191020978444014092300) (lf 120407060603027) (lf 120407060603027)) (lf 5033730115) (lf 2105565) (lf 136347495596043)) (node (node (lf 10625756950164884652048) (lf 999917874599149590) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 112713566560397) (lf 3522845) (lf 1409110))) (node (node (node (lf 352267) (lf 1103475376321282056) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 127556503666756) (lf 11879702699) (lf 11879702699)) (lf 123710025195679) (lf 3252619)) (node (node (lf 12013723795) (lf 828743704423596040) (lf 12013723795) (lf 12013723795)) (lf 855787295844221098) (lf 17114718415) (lf 900822189115768890)) (node (node (lf 1279039888305635348) (lf 1071944681639903244) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 918844288368394372) (lf 1153061708313116862) (lf 1117012563415990362)) (node (node (lf 8265006124671624773776) (lf 7305793443383040573466) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14966972619) (lf 3391797) (lf 16643981364))))) (node (node (node (node (node (lf 286725) (lf 13691732026) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 828753601639006240) (lf 2886000675) (lf 2886000675)) (lf 647241) (lf 3391803)) (node (node (lf 1663115) (lf 134704671031304) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 127556637884486) (lf 12819226795) (lf 12819226795)) (lf 1144037465621479630) (lf 3473785)) (node (node (lf 46731190509587) (lf 7305586267904576503816) (lf 46731190509587) (lf 46731190509587)) (lf 12685107373) (lf 974899) (lf 102260353220619)) (node (node (lf 88521223397517) (lf 7305676342096147333132) (lf 88521223397517) (lf 88521223397517)) (lf 56630687899719) (lf 17249018081) (lf 1117015861950873696))) (node (node (node (lf 1335435) (lf 9150566950839874437184) (lf 1335435) (lf 1335435)) (node (lf 1315079680977813508) (lf 127555161325604) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 186922681532436) (lf 3162439)) (node (node (lf 139275) (lf 1103486372377247766) (lf 139275) (lf 139275)) (lf 3959840787) (lf 1153045214564909216) (lf 864776894657298443)) (node (node (lf 12416458903) (lf 909828288926007304) (lf 12416458903) (lf 12416458903)) (lf 17114341567) (lf 2023543) (lf 1116998269764829248)) (node (node (lf 8117414155484147122316) (lf 8191264172823892541452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4899512329) (lf 3227913) (lf 8043645193033766928412))) (node (node (node (lf 10000343173) (lf 15034056800) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 130854233096230) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12765570287405265141786) (lf 3391829)) (node (node (lf 1695879) (lf 1103503965905731626) (lf 1695879) (lf 1695879)) (lf 16577405095) (lf 131407277777095) (lf 102266124582923)) (node (node (lf 972878685320429704) (lf 5903624713299868942348) (lf 972878685320429704) (lf 972878685320429704)) (lf 106115691323553) (lf 25233924214) (lf 123158993657952)) (node (node (lf 14966595743) (lf 972886381095862292) (lf 14966595743) (lf 14966595743)) (lf 12175256455500754599946) (lf 3227927) (lf 123151745466408))) (node (node (node (lf 1237127) (lf 1144040757645852758) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 891817191635730494) (lf 103915728511117) (lf 103915728511117)) (lf 15101305037) (lf 3490145)) (node (node (lf 11879456905) (lf 134705745313866) (lf 11879456905) (lf 11879456905)) (lf 16711688377) (lf 16040878251) (lf 9060401204)) (node (node (lf 120409073868947) (lf 7453160222693544607756) (lf 120409073868947) (lf 120409073868947)) (lf 14161584323) (lf 140753864720572) (lf 123154362794070)) (node (node (lf 12953329823) (lf 828753601236353050) (lf 12953329823) (lf 12953329823)) (lf 120960038027404) (lf 3326241) (lf 17047060606)))) (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 127555698163744) (lf 11476967587) (lf 11476967587)) (lf 794641) (lf 3244351)) (node (node (lf 1206973497100812292) (lf 1103469879031496716) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583343) (lf 15973679288) (lf 16040583343) (lf 16040583343)) (lf 1144037465621381278) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 7305604282303086018568) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12684992669) (lf 2023669) (lf 12482723851)) (node (node (lf 121506572230805) (lf 909823891147931660) (lf 121506572230805) (lf 121506572230805)) (lf 98531217785703672605851654) (lf 3162371) (lf 16644104312))) (node (node (node (lf 1597603) (lf 1117004871196672072) (lf 1597603) (lf 1597603)) (node (lf 11544076420) (lf 972886382169604132) (lf 11544076420) (lf 11544076420)) (lf 12618104422856248672278) (lf 3293511)) (node (node (lf 647215) (lf 134704671227936) (lf 647215) (lf 647215)) (lf 12550824099) (lf 1594330349826490402) (lf 85770967367708)) (node (node (lf 14564139159) (lf 130854232850440) (lf 14564139159) (lf 14564139159)) (lf 12819325087) (lf 8523800679) (lf 109956800512011)) (node (node (lf 2214846487) (lf 1071978766500872204) (lf 2214846487) (lf 2214846487)) (lf 128107668906183) (lf 3178765) (lf 1117004868243882012))) (node (node (node (lf 11074117765) (lf 17047322750) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 999917875672891430) (lf 11745468587) (lf 11745468587)) (lf 122610245066955) (lf 3359063)) (node (node (lf 7600842271574581133446) (lf 16443572400) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12013854871) (lf 128108608413863) (lf 11543429131)) (node (node (lf 85231410240267290920763402) (lf 792714907673067532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7121298999747529801888) (lf 141303956185273) (lf 9060401236)) (node (node (lf 12819095703) (lf 118759068188694) (lf 12819095703) (lf 12819095703)) (lf 13758980291) (lf 3162395) (lf 1409076))) (node (node (node (lf 9740061023700435124228) (lf 139652607492186) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 846773498580123788) (lf 122060287639646) (lf 846773498580123788) (lf 846773498580123788)) (lf 53332690034775) (lf 3342691)) (node (node (lf 1812111379) (lf 5460866824533992112136) (lf 1812111379) (lf 1812111379)) (lf 1414164371814629402) (lf 15973761194) (lf 425995)) (node (node (lf 8043618171440365453450) (lf 7305604284502109274124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15235342531) (lf 1720444884563509310) (lf 136348502523990)) (node (node (lf 15100813469) (lf 8191120065332397817882) (lf 15100813469) (lf 15100813469)) (lf 647243) (lf 3260711) (lf 13422362676)))) (node (node (node (node (lf 1138821) (lf 13691781184) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 999917875270238240) (lf 12013854883) (lf 12013854883)) (lf 6107603027) (lf 3440961)) (node (node (lf 112711552868493) (lf 134702523580428) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 127557845942340) (lf 97318457409680) (lf 97318457409680)) (lf 193520556818464) (lf 3408255)) (node (node (lf 1237015) (lf 1044923083607244808) (lf 1237015) (lf 1237015)) (lf 69823350956091) (lf 2023651) (lf 112163071459339)) (node (node (lf 103914654638221) (lf 118759604977676) (lf 103914654638221) (lf 103914654638221)) (lf 8486430125394151096454) (lf 3318163) (lf 1117019160485757030))) (node (node (node (lf 2483101701) (lf 119860189937736) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794660253702) (lf 127555161341990) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 16711885001) (lf 3244363)) (node (node (lf 1302673) (lf 134705745002532) (lf 1302673) (lf 1302673)) (lf 169328347856916) (lf 1859747) (lf 10469212167)) (node (node (lf 14564139157) (lf 7453376393276635529224) (lf 14564139157) (lf 14564139157)) (lf 17114325151) (lf 16712130791) (lf 13422362635)) (node (node (lf 4228112411) (lf 972865490374623252) (lf 4228112411) (lf 4228112411)) (lf 119310502109321) (lf 3211535) (lf 119857237147676))) (node (node (node (lf 13221798021) (lf 15435874388) (lf 13221798021) (lf 13221798021)) (node (lf 12550791339) (lf 999900283755282474) (lf 12550791339) (lf 12550791339)) (lf 999920078253867210) (lf 3391835)) (node (node (lf 139277) (lf 16443441336) (lf 139277) (lf 139277)) (lf 1107989974287270054) (lf 9076843046387410583718) (lf 1409035)) (node (node (lf 102815008792731) (lf 7305577262904345001996) (lf 102815008792731) (lf 102815008792731)) (lf 9445602264933327044768) (lf 9445854497302812229816) (lf 688139)) (node (node (lf 53330676293661) (lf 127555698081814) (lf 53330676293661) (lf 53330676293661)) (lf 14698504387) (lf 3391773) (lf 123158993928288))) (node (node (node (lf 1138699) (lf 139654620758136) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 909834889216999492) (lf 3154468903) (lf 3154468903)) (lf 69825364451415) (lf 3359091)) (node (node (lf 12013707411) (lf 7305541231908302716936) (lf 12013707411) (lf 12013707411)) (lf 105015911276699) (lf 17114718439) (lf 139647037456436)) (node (node (lf 18143888236557) (lf 828750301761896460) (lf 18143888236557) (lf 18143888236557)) (lf 1459205866317692932) (lf 1153061708850118878) (lf 1008926169741606923)) (node (node (lf 12953329809) (lf 909828290133966874) (lf 12953329809) (lf 12953329809)) (lf 6375989323) (lf 3195179) (lf 14630469684)))) (node (node (node (node (lf 1204359) (lf 981890277923536960) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 101166882258980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119860928987282) (lf 3178821)) (node (node (lf 112711552966797) (lf 134706147459084) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 1153045214564942040) (lf 136348502523915)) (node (node (lf 1237139) (lf 891809492369981448) (lf 1237139) (lf 1237139)) (lf 11732696719620923932718) (lf 1859763) (lf 981890277923356683)) (node (node (lf 6936696433977169445004) (lf 8191210129628363997196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1646665) (lf 3514795) (lf 10469310492))) (node (node (node (lf 4630618117) (lf 139651399532616) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 909828290939273254) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1558297154224275530) (lf 3244369)) (node (node (lf 1433739) (lf 134704671277094) (lf 1433739) (lf 1433739)) (lf 12819308711) (lf 131407277777123) (lf 109960223064104)) (node (node (lf 828750302433935496) (lf 999917873659625480) (lf 828750302433935496) (lf 828750302433935496)) (lf 175926223028256) (lf 2023655) (lf 13690896395)) (node (node (lf 6375858207) (lf 127555161194516) (lf 6375858207) (lf 6375858207)) (lf 972888033719779464) (lf 3326223) (lf 1409064))) (node (node (node (lf 188423) (lf 14630469718) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 14497022128) (lf 103915728511147) (lf 103915728511147)) (lf 999919527894007962) (lf 3318163)) (node (node (lf 9731940489) (lf 134705745215550) (lf 9731940489) (lf 9731940489)) (lf 1107989973884518550) (lf 15638249672) (lf 109955995041803)) (node (node (lf 120409073885339) (lf 1044916486805815308) (lf 120409073885339) (lf 120409073885339)) (lf 6644342851) (lf 2105533) (lf 139647037456468)) (node (node (lf 10625756967207516225552) (lf 6272613645666841002010) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 121509793849485) (lf 3178785) (lf 1008926174841929818))) (node (node (node (lf 614411) (lf 134701986676744) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 130855038550084) (lf 11879702695) (lf 11879702695)) (lf 140202833862863) (lf 3375481)) (node (node (lf 14161207443) (lf 7231790284410349322248) (lf 14161207443) (lf 14161207443)) (lf 855787295844221082) (lf 17114718383) (lf 112162668757003)) (node (node (lf 1279039888305635340) (lf 828753600296828940) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 918844288368394372) (lf 1148553160883421374) (lf 1117012562409111563)) (node (node (lf 1335331) (lf 972888580521803802) (lf 1335331) (lf 1335331)) (lf 16040714443) (lf 3424565) (lf 17046683700))))) (node (node (node (node (node (lf 548869) (lf 12482936890) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 8191102054232423186464) (lf 3422871587) (lf 3422871587)) (lf 794703) (lf 3440955)) (node (node (lf 1155085) (lf 1103503963624030216) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 127556906319946) (lf 16040452267) (lf 16040452267)) (lf 1008928926708908190) (lf 3506553)) (node (node (lf 46732801122323) (lf 972859992011096072) (lf 46732801122323) (lf 46732801122323)) (lf 12685107357) (lf 811059) (lf 981886979388424203)) (node (node (lf 103914654638235) (lf 7453250294686092181516) (lf 103914654638235) (lf 103914654638235)) (lf 56630687883331) (lf 17249018049) (lf 1117015860944044043))) (node (node (node (lf 1597579) (lf 126456722931776) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 882806693040783396) (lf 94569074278532) (lf 94569074278532)) (lf 47834326425623) (lf 3211591)) (node (node (lf 385041) (lf 1103490770692259866) (lf 385041) (lf 385041)) (lf 1532083) (lf 1153045214430691488) (lf 900805696441352220)) (node (node (lf 14563942551) (lf 118759604944904) (lf 14563942551) (lf 14563942551)) (lf 140200686117039) (lf 8523817079) (lf 1144019867529101376)) (node (node (lf 8117414157133615890572) (lf 1071967771384430604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 119310502125765) (lf 3260681) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 1117015866581385312) (lf 11074084997) (lf 11074084997)) (node (lf 1342097980609806346) (lf 8191210143922015158310) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 122610379350171) (lf 3424597)) (node (node (lf 1433759) (lf 134703329181764) (lf 1433759) (lf 1433759)) (lf 16577405079) (lf 131407277777063) (lf 105564659515403)) (node (node (lf 972878685320413320) (lf 6051198665889813790732) (lf 972878685320413320) (lf 972878685320413320)) (lf 106115557171377) (lf 3080313) (lf 1671179)) (node (node (lf 10671579287) (lf 999917874464931860) (lf 10671579287) (lf 10671579287)) (lf 120410416455883) (lf 3277079) (lf 704552))) (node (node (node (lf 1368199) (lf 123159932829786) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 891820490170613828) (lf 103915460010125) (lf 103915460010125)) (lf 15101304989) (lf 3514795)) (node (node (lf 11879587985) (lf 134705074339934) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 16040681643) (lf 5771788299)) (node (node (lf 6862900449933387776138) (lf 6272586616372495335436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 15235326147) (lf 2089087) (lf 123151745466379)) (node (node (lf 15100813471) (lf 792727003240677402) (lf 15100813471) (lf 15100813471)) (lf 990904631520952460) (lf 3178789) (lf 12482723892)))) (node (node (node (node (lf 548883) (lf 136351925076026) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1071961175656742944) (lf 12013838499) (lf 12013838499)) (lf 1513262256589701136) (lf 3350935)) (node (node (lf 112709673787525) (lf 1103473177566429196) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783085) (lf 127558248497246) (lf 106114751783085) (lf 106114751783085)) (lf 1144036915530023070) (lf 3416479)) (node (node (lf 10537312403) (lf 828750301493461000) (lf 10537312403) (lf 10537312403)) (lf 1564735) (lf 2007267) (lf 1116994971229945914)) (node (node (lf 103914386186381) (lf 130853696012300) (lf 103914386186381) (lf 103914386186381)) (lf 113812943986883) (lf 3195139) (lf 16643981323))) (node (node (node (lf 7158066364012550996100) (lf 13422461000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 999917875538673700) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12618104419007622332438) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 134705744969760) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550824083) (lf 1892579) (lf 85767678558219)) (node (node (lf 12416458901) (lf 7305793433487435923464) (lf 12416458901) (lf 12416458901)) (lf 17114325179) (lf 8523800663) (lf 109960223178824)) (node (node (lf 4228128799) (lf 7305604288900155785236) (lf 4228128799) (lf 4228128799)) (lf 119310502125705) (lf 3195149) (lf 10469670940))) (node (node (node (lf 13221601413) (lf 704596) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 891809494651682858) (lf 102815948431523) (lf 102815948431523)) (lf 122610245066907) (lf 3424599)) (node (node (lf 1187857) (lf 16443621552) (lf 1187857) (lf 1187857)) (lf 12819161239) (lf 131407143297191) (lf 119858310889483)) (node (node (lf 85232590831888008332066826) (lf 828743704692031500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 9445602264933595545776) (lf 141303956054201) (lf 5772050443)) (node (node (lf 14966579351) (lf 127555161210902) (lf 14966579351) (lf 14966579351)) (lf 14698520779) (lf 3195163) (lf 12483657786))) (node (node (node (lf 9740205138888510980100) (lf 136354475212896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 15571026096) (lf 846771849111306380) (lf 846771849111306380)) (lf 69825498701915) (lf 3457383)) (node (node (lf 1812127763) (lf 5682227753418909384712) (lf 1812127763) (lf 1812127763)) (lf 1414164371814563866) (lf 15973564586) (lf 1138740)) (node (node (lf 8043618172539877081226) (lf 7453178237092054122508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14161633475) (lf 140204310388959) (lf 136347495612427)) (node (node (lf 106113677893777) (lf 891809493577941018) (lf 106113677893777) (lf 106113677893777)) (lf 647239) (lf 3309863) (lf 1671220)))) (node (node (node (node (lf 1204357) (lf 1035940077366984768) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 130856380530720) (lf 15235080355) (lf 15235080355)) (lf 6107619411) (lf 3506497)) (node (node (lf 95118293049477) (lf 134704671064076) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 999917877820375110) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025212121) (lf 3441023)) (node (node (lf 1252017190627065862) (lf 792723703497785352) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 69823350956079) (lf 2023635) (lf 105558753935371)) (node (node (lf 121506840682637) (lf 127555697999884) (lf 121506840682637) (lf 121506840682637)) (lf 1035937878814244998) (lf 3326211) (lf 1144050653854679160))) (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 855785095410728998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 136354476007624) (lf 3342667)) (node (node (lf 1433745) (lf 134706147655716) (lf 1433745) (lf 1433745)) (lf 1387137825643986964) (lf 1892455) (lf 10469212171)) (node (node (lf 14563942537) (lf 972886380290555912) (lf 14563942537) (lf 14563942537)) (lf 9371810785588751483038) (lf 2040055) (lf 13422911560)) (node (node (lf 6375596059) (lf 828753600833699860) (lf 6375596059) (lf 6375596059)) (lf 128106595131529) (lf 3244303) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 16643981396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758563) (lf 107764488994884) (lf 12550758563) (lf 12550758563)) (lf 999920078253867162) (lf 3440987)) (node (node (lf 2214731785) (lf 134705074077790) (lf 2214731785) (lf 2214731785)) (lf 1107989974287270038) (lf 9076870067985174806694) (lf 139649520484363)) (node (node (lf 120407194837147) (lf 7453151215494289850380) (lf 120407194837147) (lf 120407194837147)) (lf 9445602263833815416992) (lf 9187586568371679461560) (lf 1138772)) (node (node (lf 53330676293649) (lf 972886381230080022) (lf 53330676293649) (lf 53330676293649)) (lf 8043708269824413548682) (lf 3440925) (lf 1671340))) (node (node (node (lf 106507) (lf 1103469878763061256) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 118760410644548) (lf 4228243499) (lf 4228243499)) (lf 69825364418591) (lf 3391859)) (node (node (lf 14161191059) (lf 5682263782215928414216) (lf 14161191059) (lf 14161191059)) (lf 105015911211163) (lf 16040911055) (lf 139646432870411)) (node (node (lf 15944730714125) (lf 7305631306099873546252) (lf 15944730714125) (lf 15944730714125)) (lf 112713432342661) (lf 1153061708850118846) (lf 14630469643)) (node (node (lf 15100813457) (lf 999900282681540634) (lf 15100813457) (lf 15100813457)) (lf 6375989319) (lf 3309867) (lf 15033172020)))) (node (node (node (node (lf 1335431) (lf 12885606464) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 882802294994272292) (lf 1351717) (lf 1351717)) (lf 186922681647172) (lf 3195205)) (node (node (lf 6346382602072256233604) (lf 1103473178103300116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 3959857203) (lf 1013431976714764448) (lf 94568469200907)) (node (node (lf 1302679) (lf 127555161096200) (lf 1302679) (lf 1302679)) (lf 12953575611) (lf 1728691) (lf 1008911876090232843)) (node (node (lf 8117288054694580748428) (lf 7453376395475658784780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4899528773) (lf 3383707) (lf 11544002588))) (node (node (node (lf 2483200005) (lf 1671252) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 118759605190694) (lf 22542605918217) (lf 22542605918217)) (lf 1558297154224275482) (lf 3260753)) (node (node (lf 1695883) (lf 1103503965637296166) (lf 1695883) (lf 1695883)) (lf 12819308695) (lf 128108608643271) (lf 123154362794024)) (node (node (lf 972865490509791368) (lf 127557845450760) (lf 972865490509791368) (lf 972865490509791368)) (lf 175926223028256) (lf 2039929) (lf 13690912779)) (node (node (lf 10805829787) (lf 891813891221798932) (lf 10805829787) (lf 10805829787)) (lf 1663051) (lf 3195157) (lf 426024))) (node (node (node (lf 319495) (lf 15033172054) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 122058140155998) (lf 97318390292621) (lf 97318390292621)) (lf 15101305051) (lf 3375457)) (node (node (lf 10805715085) (lf 1103490773510832196) (lf 10805715085) (lf 10805715085)) (lf 1581241) (lf 136355080093896) (lf 13690634251)) (node (node (lf 102815008776339) (lf 1071938084570038284) (lf 102815008776339) (lf 102815008776339)) (lf 5033746499) (lf 2007261) (lf 139646433132555)) (node (node (lf 10805829789) (lf 828750302701420570) (lf 10805829789) (lf 10805829789)) (lf 121509793800333) (lf 3211553) (lf 14631141466))) (node (node (node (lf 1155211) (lf 134702523547656) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 909835988728627270) (lf 12819243183) (lf 12819243183)) (lf 140202833862815) (lf 3408249)) (node (node (lf 12013756563) (lf 7305577260705321746440) (lf 12013756563) (lf 12013756563)) (lf 855787295844155546) (lf 140203773452463) (lf 102263641767994)) (node (node (lf 1279038238836817932) (lf 7453232280287582666764) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 109964384813188) (lf 17249067257) (lf 1144034161180262490)) (node (node (lf 2617548835) (lf 1044946174559731738) (lf 2617548835) (lf 2617548835)) (lf 14966972615) (lf 3506485) (lf 8043645209526441345082))))) (node (node (node (node (node (lf 155659) (lf 12482953274) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 828755800662294560) (lf 6644097059) (lf 6644097059)) (lf 794697) (lf 3506491)) (node (node (lf 9887580933094851559428) (lf 134705744773128) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226791) (lf 122060287705182) (lf 12819226791) (lf 12819226791)) (lf 1144037465621479582) (lf 3539321)) (node (node (lf 46732801187861) (lf 5903651732698609958920) (lf 46732801187861) (lf 46732801187861)) (lf 12953559213) (lf 679987) (lf 1008908580172857402)) (node (node (lf 121506840682651) (lf 8191120057635816423436) (lf 121506840682651) (lf 121506840682651)) (lf 56630687948871) (lf 17248821441) (lf 1144037459715145824))) (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (node (lf 11544076450) (lf 891813892295540772) (lf 11544076450) (lf 11544076450)) (lf 52232641372183) (lf 3227975)) (node (node (lf 253963) (lf 134702523744288) (lf 253963) (lf 253963)) (lf 1466531) (lf 6913024067) (lf 112160655245323)) (node (node (lf 12416376969) (lf 999900281473581064) (lf 12416376969) (lf 12416376969)) (lf 140200686117023) (lf 8121147495) (lf 1144019866924613643)) (node (node (lf 1302559) (lf 999917873928060940) (lf 1302559) (lf 1302559)) (lf 128106595147973) (lf 3293449) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 15436709990) (lf 13221568645) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 972886382303821862) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 121510733439131) (lf 3490133)) (node (node (lf 1695903) (lf 134703463399494) (lf 1695903) (lf 1695903)) (lf 12819259559) (lf 135805324288199) (lf 13691617291)) (node (node (lf 1269787) (lf 6124985642184786214924) (lf 1269787) (lf 1269787)) (lf 106115288670369) (lf 141303956299993) (lf 1671307)) (node (node (lf 12819095707) (lf 828753600967917590) (lf 12819095707) (lf 12819095707)) (lf 13893214411) (lf 3293463) (lf 15033172008))) (node (node (node (lf 1630343) (lf 126458467762266) (lf 1630343) (lf 1630343)) (node (lf 846773498580123812) (lf 909835988191756358) (lf 846773498580123812) (lf 846773498580123812)) (lf 14832738461) (lf 3539297)) (node (node (lf 1204243) (lf 16443572440) (lf 1204243) (lf 1204243)) (lf 34638576050203) (lf 15235375275) (lf 119852807651339)) (node (node (lf 8043492070650799079562) (lf 828747003226963980) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13624729795) (lf 210015244697694) (lf 1106006)) (node (node (lf 10805813393) (lf 828755800259641370) (lf 10805813393) (lf 10805813393)) (lf 120960037978252) (lf 3162407) (lf 981890277923356724)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825484228100160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 7305793446681575456800) (lf 15235063971) (lf 15235063971)) (lf 1728595) (lf 3375425)) (node (node (lf 95118293082253) (lf 1103475376589717516) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 972886384317087812) (lf 106114751766673) (lf 106114751766673)) (lf 1843297) (lf 3359103)) (node (node (lf 10537312389) (lf 7305631303900850290696) (lf 10537312389) (lf 10537312389)) (lf 35738356244527) (lf 2007251) (lf 1116994970222805003)) (node (node (lf 121506572230797) (lf 891813890684928012) (lf 121506572230797) (lf 121506572230797)) (lf 127007083520195) (lf 3260675) (lf 16644137080))) (node (node (node (lf 872488965) (lf 13422477384) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 828755801064947750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15101272265) (lf 3162443)) (node (node (lf 1187979) (lf 134701986906148) (lf 1187979) (lf 1187979)) (lf 29140480991253) (lf 15504007363) (lf 981870486713761803)) (node (node (lf 14563942549) (lf 972885280778911752) (lf 14563942549) (lf 14563942549)) (lf 140200551866543) (lf 7986798679) (lf 13422362631)) (node (node (lf 6375612447) (lf 972862191839690772) (lf 6375612447) (lf 6375612447)) (lf 128106595147913) (lf 3244301) (lf 10469687324))) (node (node (node (lf 11074183301) (lf 14630469716) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 127555161374762) (lf 11611234467) (lf 11611234467)) (lf 122610245001371) (lf 3490135)) (node (node (lf 1140957193) (lf 134703329247300) (lf 1140957193) (lf 1140957193)) (lf 16577454231) (lf 9076870068535266394310) (lf 123156845821963)) (node (node (lf 85232590957989897410068490) (lf 7010429357724455305228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 9445602264933595545760) (lf 136904835801273) (lf 119852807913483)) (node (node (lf 14966841503) (lf 891813891356016662) (lf 14966841503) (lf 14966841503)) (lf 13893198019) (lf 3326235) (lf 12886310976))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846773498580074636) (lf 909831590682116158) (lf 846773498580074636) (lf 846773498580074636)) (lf 69825498701911) (lf 3285391)) (node (node (lf 5570224147) (lf 5903588682303826657288) (lf 5570224147) (lf 5570224147)) (lf 1414162721943142426) (lf 15168258218) (lf 136348502523956)) (node (node (lf 1286173) (lf 972862191302819852) (lf 1286173) (lf 1286173)) (lf 15235375299) (lf 140204310388927) (lf 139647037456470)) (node (node (lf 123705863938193) (lf 882806692369694746) (lf 123705863938193) (lf 123705863938193)) (lf 778319) (lf 3457321) (lf 688180)))) (node (node (node (node (lf 1335429) (lf 1117004870659801152) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 130857454272544) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3522881)) (node (node (lf 112710479093893) (lf 1103503963892465676) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 127557845958726) (lf 105564995960976) (lf 105564995960976)) (lf 141302345490649) (lf 3506559)) (node (node (lf 10256777031044682629126) (lf 828753600028393480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 69823350956063) (lf 2023603) (lf 105562176667712)) (node (node (lf 103914386137229) (lf 7305766414088694906892) (lf 103914386137229) (lf 103914386137229)) (lf 1035941177416278150) (lf 3350935) (lf 1144050653250650123))) (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 882806693175001126) (lf 11745419427) (lf 11745419427)) (lf 1794139) (lf 3178833)) (node (node (lf 1695889) (lf 134701986922534) (lf 1695889) (lf 1695889)) (lf 12819308723) (lf 56631493189671) (lf 1144000076319801372)) (node (node (lf 14564139169) (lf 8191246156226359771144) (lf 14564139169) (lf 14564139169)) (lf 1581121) (lf 17114783975) (lf 1117002667811340360)) (node (node (lf 4228112407) (lf 8191102047635353419796) (lf 4228112407) (lf 4228112407)) (lf 128107668906121) (lf 3260687) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 17046683732) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 108864000622662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 999920078253801626) (lf 3490139)) (node (node (lf 139273) (lf 16443572408) (lf 139273) (lf 139273)) (lf 1107986675349635222) (lf 136904835915977) (lf 105557411659787)) (node (node (lf 102814874558611) (lf 972858892767887372) (lf 102814874558611) (lf 102814874558611)) (lf 4765294659) (lf 2105589) (lf 136348502523988)) (node (node (lf 10625612834976808796176) (lf 1044943975268007958) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 121509793849541) (lf 3490077) (lf 1409108))) (node (node (node (lf 221195) (lf 1103473177297993736) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 999906881764573252) (lf 4228243495) (lf 4228243495)) (lf 140202833862875) (lf 3424627)) (node (node (lf 10403111059) (lf 5903624711100845686792) (lf 10403111059) (lf 10403111059)) (lf 102816351084699) (lf 16040911023) (lf 864793387331960843)) (node (node (lf 18143888187405) (lf 972865489837752332) (lf 18143888187405) (lf 18143888187405)) (lf 112163609419970) (lf 1153061708849987774) (lf 14630871130)) (node (node (lf 15101075617) (lf 130854232997914) (lf 15101075617) (lf 15101075617)) (lf 13893198023) (lf 3375413) (lf 15435874356)))) (node (node (node (node (lf 1597575) (lf 8265123235300205346880) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 891809494249029668) (lf 29139809902627) (lf 29139809902627)) (lf 186922681647124) (lf 3227973)) (node (node (lf 7526974222789667537028) (lf 1103475377126588436) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 3557187619) (lf 9445746397716005191840) (lf 85765396856843)) (node (node (lf 10805764245) (lf 882806691161735176) (lf 10805764245) (lf 10805764245)) (lf 140200686117051) (lf 1108019663920054450) (lf 12886007872)) (node (node (lf 8117414157133615939732) (lf 972886380558991372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 40136939708425) (lf 3178761) (lf 10469408796))) (node (node (node (lf 4630683653) (lf 1671254) (lf 4630683653) (lf 4630683653)) (node (lf 162730472685604) (lf 999900283486847014) (lf 162730472685604) (lf 162730472685604)) (lf 1558297154224209946) (lf 3342673)) (node (node (lf 1302663) (lf 134705745018918) (lf 1302663) (lf 1302663)) (lf 16577454265) (lf 128108608643239) (lf 1105960)) (node (node (lf 972878685320429716) (lf 5534689831825006821388) (lf 972878685320429716) (lf 972878685320429716)) (lf 21475368992) (lf 25233924214) (lf 119860458373131)) (node (node (lf 10805829783) (lf 127555698065428) (lf 10805829783) (lf 10805829783)) (lf 1486230763019452426) (lf 3162391) (lf 12885426216))) (node (node (node (lf 581639) (lf 16643981398) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 15570763952) (lf 95119232770189) (lf 95119232770189)) (lf 14832853197) (lf 3408225)) (node (node (lf 11879456909) (lf 134705745264708) (lf 11879456909) (lf 11879456909)) (lf 16711688377) (lf 16644907208) (lf 9060384820)) (node (node (lf 120407194820755) (lf 6272568601973985820684) (lf 120407194820755) (lf 120407194820755)) (lf 13356277955) (lf 2007229) (lf 119855827861590)) (node (node (lf 106113677910173) (lf 7305631313796454940698) (lf 106113677910173) (lf 106113677910173)) (lf 120960038027460) (lf 3244321) (lf 15033794656))) (node (node (node (lf 1269899) (lf 1103486371437723656) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 118760544862278) (lf 16040468655) (lf 16040468655)) (lf 140202699612367) (lf 3424633)) (node (node (lf 14161240211) (lf 972858892499451912) (lf 14161240211) (lf 14161240211)) (lf 846779546229620890) (lf 1144045712428351662) (lf 102260219002891)) (node (node (lf 1279039888305586188) (lf 828755799320117260) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 112163408068740) (lf 17249067233) (lf 1144034160575987723)) (node (node (lf 2885984291) (lf 1071978767440396314) (lf 2885984291) (lf 2885984291)) (lf 16040714439) (lf 3522869) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p17999 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163a5a5c54f09bd2d1e2e18b1696870d7c1c84117884e045a586c5b116192cd614584fe962b167c58a822c96370d5c1c54b198612067a588c35f074e0df2561c63708192afe19b8b34957b16fc58b469186be0df2346c61706751a2e1b283630a3d1a26035868196122c5a16cc57d157d0b46168851705b119ce00c8ac28ce301d458d459787e2165a337c0d7169519b603d8b528cd709dc588410b81d6042a043c075010d19a60728abc822b06ac08a466583562c62331c3ed1685193603a8b4680df0164037406b80b201aa036c05900d9052e03b814a845b0174116408b80ea022a122c0790489053603b814c829f01dc0a7438b80be0e2a1dfc07b077d0e2602f838884630174118423580ba08d2119c05d0465045e02d8116878301ec1e0408980ea02221e1c07b078518be340864c8ba71a342e945b18d1216c22c5c6890b151866344862e8c2f186430b46098c3218222ffc6190bfd176630c85d88cb7199433146578cca195a327c6650c9d191e33286468baf19942eb460d8ce219b2284c6910a1112ae30684aa8c7f183431f45958cb616522f0c66f0bc11636345858c8c3b1a2c30e45098ce61422255c66b0955165633484aa801f165400745918b22003a2c7c58f001d16362c6800e8b17162c0074b1781da016c58b4b6583522d92570c08115c12b6e2908ada958b148456243d581060f52050c07d014108ee032823a84af020412b4aab81022aaa1c9c0670725027e03e809e813b01f404e407180c201c22a8c5210aa1155629085548aa714842a94aa180fe2a820b3c07f02cd059603f816482d701fc0b5439580ce0e521cbc067072d2b3e1b38ace96cf011455c4b6580ee03ac0b8814a833b12c4016419b833a15840cd439980ce0e625b1c4990386122a1a9c5590ac20d321a5c3530ab60d2a31ac60d0c692d862d585cb8d12172a08ac0e902292d7e1368b5d81be0a5a2f9c2dd052d091e2f9824696b710bc2524b1b9636022a5acc27f052d2d5e311859e8b2f016403d85970b752d5609182da96672ccc0ed4b5386ba0f0a318c68b0c612d46040827901952d3e06f8b4d80ca09ec0654b4b87461032588c1b300ee2c425a4c0b701920a4a5a3c02f01152d1605b82968b770fac02c835d0b752d0e02c85bb87420e2a056c5bb01592c6602c8116961702cc06282928cf3168c31d45b18b6202b233ac68d0cea14222f6c35f06f1171e02c823d006601aa2d3c337052d000e02c85a70cb617b4116800b00062c2a2d3c0590b4e171c58c45f58cb617d230fc6790c3d2d06105826a8c5b18343164b1b963602b212fc04b04be2c4e10582248b6716cc05645bd85ce02b4589814a821700c402c80d502e201b42de810a810f0164067808700da2cfe2d185ae967b1054235843c967711ac4374b3184fa0cd22f7c0c51661090e03c8242847f08fc2f7868296730c4c19c4b378d26180e3468602966b016406a81ab03ae0454599c5c30bbd2cc60598296965f039414b4b2d84f60a5a58fc07d01be098458f4b2b8cfe184a2f7c6710bdd166e2cd864695bb2b7424945418a4a1502594c6930ca71a34329467f8d0219fa2dcc5b901592c9e32786650d2d190e34686428c030a74159459d8b3a1802592c52d08de15aa57fc29d05611a3e348868f15fd16f62de868b0b412c4607681188be702b458885f28be31a242f845e98cf217a2591c5df0b4719e42d14b0780b6045208cc05b015a2c1c08c4b218d2218022d6c68b0b592c7e025809c963b1a2c2f9422f80ba08ba58dc5b10d1216aa2cbc62d015a165c2dd45b58b6a02b2313c6790c4d08be101822e963301ac00081148b6f16dc05645c38cf2170a583c5c30cf216d22dbc5b70b8a04522dfc6890b7d088611087ca8bcf2c1c2f34b178362045258ac6890bcd173634585cc8c471a243114b138b9a2c4634585b2961f0d0c19a4b0d8bb607620b4c07f02d12c2e08a806b161316fc583c6890b3d164e2c985ec845717b405685930b71089e1138017045505b603f80f702d92c162928569154f2a9c29f4b0380fe05b210ac0c70669084e10982150a3d2b8e184846715c5166e2cd8684960305240bc4aff8a4a15aa573cae70c012bf633e85f98d1a17e22ccc67f0b32184c19c4afb8822107a57cc52f070610a257bc1cf066a03242454af58a6a2bce290858505be154a578c20d005916762ce860e8cc3124c208866115df107c322c6810c89194632886910ba12bb6298857495d7195c33286068c831904574c6910ca12b9e348867a8cef142432a86810ced192e348864a95cb17542fdc6810bf52b8e0f6809103412b86141825695bf117c1e683de95bb19fc340866095b715f42a84ad988221072243c367090d2b5e18182fe95ab02cc05b848495a71604568c3070ac50e4603383908b8b19bc2e2420f897a131c28f40bd817a030c016420d841a083c28f4acf80ce0fdc1c84acd8802032a565c0f508352b2623183e2958f070c2424ac58a661552561c02902212b0623183e6957f14842988552957b0a5c55dc0c503f12ae603080e300e12ade03083b500e12ad60728294956709fc27f448781060fdc1ea4483890e031c2414ab188ce2abe1858562955b119c2b14aab8422095a554c0f501fe067a553c67b154b1a443474aa38a52150a550c0ff02cd2a7e2358a9d882a10ea54dc4071089) (ReplayFast.packedGroup 6 0x109c3b148fb80ce018449a4421948e0e84210422d83fa08b2210c8fb0842283c5238c7100ce0e6c53f83a3151e31b4637422f84e608ba2e3c23d0b8d31ce00d8011022131c62c383a100ce31645344c6f825a1292636c01f0022118c1bc4c5380c22492523ca0f00c2291c4924c1d92160c0c0b24a47941e291a338c0390ce1291e1cd8061127a0b8426f4a0f91f6283c5238133073a018435e891e948f283c47d806700c204cc4904a2b8a72314a507c8fb0736019c00f8011026631b247acc1d0c011e0e1d08a0e884323d42104751873610d2210ca2b00c2291c210839d125d108620387310f061d440308a4700c6241451583710a8a19f43218421084a1d8a523c3a11457019c03086bd11ea24d44efc3a3151d081e5d38207145525d60338065148d1af61cd8c64840f08f435e4205840e081428448fb8736007c00888fa92d725ac4ef817512e925ae0bb817112d5098e1ee8262985714942b34907879a13a247bc09b07cd23d61cd8731086923be615854491db23b447b88eb02e623d2476c8ed11de05d448348ed82ee05c44764c6b8736019c030801f002231ac4908c6d86fa319a635c39b00c2007c00883a1073a0df448f4c6998ce248256dc53115b5318e0e8813a98bb0c1462e48fd806a01b41b9861d0b411cc663187810866101c39848fb86fa23ea352c6a50e5123ee03388fb07420e8c4e048fb80ce018447e839d11f5319e1d083a314e1319600f801106f930ce29a82df1865318e63282e118c531961708a8692370a5c48d439f86ae0e7a49dc0611275318e06180bf18c615f42454c63818602fc2a9853109151a9635281070db1318619c8c5f8c2e1a625f8c30b17e13176230815b033d316e074811898b30304058829698af11842b14c55983e1802629c06500c60cb4628c2a505b5313e11e8a1a98970194031832305a118a62d2862907420e24002806c8437146428e821a96c3034c0da8175087202245b08c4a989b11840d2461f8c3e18ca1c9c3ff0725312e07581750299312629c8574889b11345814aad860a2ab20a7c439029d311e02d81b90b7131161b7851e988702c4057836100a200b2620c44f090d30fe1398234987b036c03841ef83de15125d0c30b03422e84610c0f116052fce1808bf28047019411d8023019505ee328817a95a314dc2b945038b0e2b42280c5010a06308261dc3cd07c930e6236843a986f0c2c04d826a96ff020c0408b7e986b14cc619c5850aa130c613985b0985f2d4c08a4c2d88ce0f8a612c45d184930ae33e85f90c0130a61598c1d8bfe1a1c2a1426980fa020460e8268984f19f42fc8afe984b020c03f847708ad308e209841e9843107c1598c1f8bfe192225dc4bb0a3d28360e98a0c802701f40098081004608a41364c1d8026008c1144c1b8b2a164259fc46d08791936017806d167e193260cc1e9069d305e03e807f08ca07ac0d04c1580fa01fc0908125033525de0ba897684230a04108823a982709ec60842198aae085e10b82190a3d3046104823a97230d7c5c84c0f80f60fcc2d84c0d81be09740504c0b838e0bd40b24c098a5615a2603c0e5180b07040654c0381ca30060e180ca872f0ffc1cb4bff84f20a4a347c68f0cf52d5e5ab838896532ca421e4bfd805e02225fdc0810506032a076c0e901da25025fcc0fd16052fde2bf8572895f12bc29d851e97eb0a3c183809304d50e061fb83808533037c0504291853202d414846138bf6184a5f9c31d054a0be25f8c467013606925d8c30d17612fa62088be897df11bc5f6cb2517d7124c32d869697d32c9420f86450d292f9e2c2856297cb174c32f4be385c6154a1c0c36707250dde1bb801907012f8602683d906c20de25efc46d0925110e239844297bb1044321841c97b70c4c1764bd98c0a17ec3004bd784a22b5a5eacbcf083d2f4e0f8834e977f117c5df4bd188c2056c22a443f88da10fa5e7c6470d0a150a5e6c07700f62ebc577c41315de19525e5c50705dd2f261418334978f10741b883e6978b0c0c2b14bc38a52150c0f7cb2b067507860f781e101952f06083817c977f0f342294bbd861a0cea5ddcb210ba12ee612884ea976f094417c4bb5853a0bba5d9c07700ea074c0bd4bb183a20d3a5d7c4130881037603e80dd01952eb622f845897570d7c1d283909753013404f4ba7809e08a25d2c03700b603445d281150b7e16aa5d2c17701112e8e25684e8974311940d2439f806a0e7c1c58b5796ae01b25cfc041013d2e760e280f702c9128e2268aa0893b128c2ac849c973709f41494ab781c6011c55b4b99836e2c1a5cbc0d30076022a5cac16502d203fc22945bd806601ba0cec4b303390dae21b848484c7098c2b1436986d60da428f42e780f209d42de424780f209d417382469727104c21d45c783fa2c542e34b91874e0e4a1a2c3450ac52e3e01783a3171b01b459f808897170cd41828b84971309fc1494b87876e04fa2f8c343052d052e17382750b9617c40a5800b0485052e17381b302952e1615282fe97070d0413e8296959b073c5664b8189fe2dfe25684ee96fb0d5c1c44b7b83b202242d685dc96f31a2c1be4b6f88022dba5bbc2cf0592147a5bac3fd07312b361458acc96e70ff41cb4b7187fa0e425b7c57116690ba614e82e896db07642ef85c302292dae015822896d3130c1cc4b538b8a)) (q (ReplayFast.packedGroup 6 0x337e170855099bb0b842a946138c260aca66dc57d149a10045764c9f993e10aa66cc3f90909335e235849299ab2ba421e4cd38caa191447f4c6588de3192668c0b70915333e2c5861b8c360dca666c4690aed2cfe2098b3e99970aac17c4cc987f20fec6494cc785f60bf404082aa855b01fc04082fc85570aac156802c998b01fc03e81a299870c7c1a74cc189c6147a65fc581063e15da653c31d194d134e26984d1197b0ffc1c84cbb828e110265cc2a5065a0bea65bc2a5065a0be265ac4331589327e3178654992715f46494b0986022c242c08c9e9967012404e4c8988da3222431c5270a52218a658c1d3165532be28d82f886f701441bd4cad854a0ca417c4cab8a420a94654c5350a3d329e16e89e08b33166429f4ca58ac20f9a651c18f04d93286239885c899f142c28684ce993f0c7c4f64c9d88de159a60fc411183d326e1868338987b193c323852d082211bc61e4c99854a14ec16b4c9788a2147a64ac1d1067d324e2988572988b0db46224c9186020a9418e82fa991f041c2804aab8096027a280c5011555323619685390aed19862378660895f0a94257468d8d1a1a625c2c167170927b64f68576991702641354bcd820e2f32644c46f10b5321e1838be6990b15f45764c83803e1cda141c2831903071c19a4c7f828e2ed263ecbc70a8931ee29085830ac531e60ee80ca98ef04040a381a2978f119c33e8643178d2b9e189854115ce0ba257ec60115fa150263ac53709a931c616a8c6f838a03dc0b34aab8a8619f42fc86431555307e60f841e98db2a7c3208afa96130c7c584467f8cfe1512635c54f12193196295856698a70cac16a4c3f8a66133a1dcc433077130e62098c38987b10741ce84289877184c19f4b2b867e2cac29f4b8f88222e3a60ec01904510d460de835096f710445bd4b098b022c225f3c52117cd1a3e3478542980f0c4c4064bed88de0c4c0e98bec9743041c57d4b9f8c8e1a142a04b8f820e2dee2948bd496db014c1f34b6185ba0b4236cc01f0db12c4e13c82968e53007c3944b0989ca15e2576c5310aed2afe0de81f89557107c28382b2954f11bc3b1497788ca2e82068c0d116f50b9e0d982e6848f06cc12346bd81a21af2314c0d70c51165e06b8596836b14a44bb414f836a053a54bc45f18752a460698088951f09f46034443882a110a538c0d3171d299e017808694931184524493780a624da49ac3eb126924c60e4893094cb07241a24881806e220247bc46711ed045602d8114889b0724226491b897e246a531c0411879128e0e484a2949b15f4576428185022aaa524c15b08ad291e03b80791769283e2008285019527e61fe8baa93db145c17c459b8b362a8a4f0c2a505a5277e01380150451275e28e82d693ab2c2403649cf8802073c2b884889387080c61f49c18afe15da4d0c04f022125de208842c91e723cc4bb89e0840f0e84103499f81c60a5a4b7c96f127925d63f5882d020e1e9a4b7c3a1152d113607f844c9273036c5cf493784b22c4a3b1c5250ec524d61ac83c28727130c1c9493381fe1144581493187f2113c244492f89620f2c274492d84a2099a490c1e9061216041a7491b8a26143428c821304f608ea487c04d0139242e23381a4920b16ac481c619077d23fe209841c8ec72a9c2b346bd806e1d8a24ec5990a89007e35e801e868b113c0b3401f868a007c635839b169612722f8c41b0a3d007e00f83a10be123ce0bb817112dd2376170876a914b041c3a545f18736018400f839d18ca24ba1a2c3a1003d045e0dc8116803f0d140338a57068a007c45280c1016217c2452c06300ca0b423c1c30d05a10d1635e83448ea306e458343458ea2019c00f813713bd081e1d18a908327064c2b1401f8ea2081c033839b003e00441d1837d0f05081e103875107360e8c0338c6514c9081e47f839b040e1d441a288dd00ce018c45248dd81d22afc62c434580ce0e6c0318345139e22964ea8b4b13ad0d16033839b00ca0d144ba8a39169629221a2c20702de1d441d188a502ee019c1cd834511e6263a201c45f07c50d1605f801b02ce1d440308207020202c40318011013e100c09d845f0736319403388dd0689100e20180b10022027c1d1806707b22992201c90500ce242c2018902921701ec533490580ce006c13b827314c6302c5264903835603a406a80570b6d22960b8816f00ce02c400888a512d627c44fc809f07ba0d144f648ff840e040447dc06300c204ea479c99f16962682440c17701a202223a8c06100ce24d403080670ea22484103839b018602fc058801f0036004409b88fb1102125422e846308ca24dc0b3837907aa027c485892d126623cc01f8b6091f71d442c3806100ce0304058891a9103081c03080670ea2123c48780d911f622042b148fb80c2019c03189030356015c5b6806700c205dc47980bf0162019c030801b002205bc0b88c1d01391d8e0bb8b7a8ea30184033892105c201840338751126912760338061084324e41ce8930840f081c5234349873a247a103c3a300ce1af41d08a71040e04cc4e0434598b20d241a24207884211a4033801d120a23fc24e812d0ec623ec4ba8a110922081a3b1c469093a04b43b1449d825a127247fc06711fe0e844e148ff80c223fa482c06718a60e8453f48dd874623723b1c3a100c6018448889050922) (ReplayFast.packedGroup 6 0x194031830d18a21c1a14fc06500c61a3c186831305b614745e842258ede1d7c3b1412d81de015c371876f0ec61d7c3a58501114a1aac096846103d22c62096c0bf00ca018c030801b05ba329c09d81e902c9015e02b82250ed5015e02b878100ca018c15f8101026604b4398879505a20c3414f412d80ae1e040968d42857f015c0778781057e007c18a87310866351218ac79505ba1c8c18a8c6116490c563918065061a0c4c68982a50e190afe3c0806300c204ec0e882251a861e5403280630926197455287831649089602b87810e6204b62198d4680af04b402b81d580c601840a040578f02075402b8aa700ae075409680c3017e122c37187630ebe1d2c00f872d0a821a1c30b867d0c86019c0318061027a074428088a507761aac1b881e9083a1c5c2078d0f17a1015e0ea812d018602fc24588dd0f02019c032806300c2015c237873112762a5452589d9138a1a6c01880e9027a07443ab84250a5a11bc249865f0cba190c552820515b22c941ab8b531731075607780c10162019c031876f03aa1e543988af3052e272c2138a6883ab007c39c876f00ce0184551867d0c8630f43ad412d825a1dbc080878100c601843ad8afb0c8e190c342865f03aa050c0e8877d092507563b78aa305c21e52096c101018602fc245878100ca006c008801d022205bc0ea846f12761cc45258a87025a007c50980d5057e09dc2e38a6b145a08941308a67134d0afe237868f053f2fa43ab41d58036004408887810202030c05f848b01de1b8c3a5829f03aa14046a182e108c201940318061028606044eb8454853f1d7c0eac7310a021daa084cc5f1a1d03be29c8bcf0de6274439885230f2a03bc3ab84110852193c34b856681df2f3c4e887310de61adc39280c3017e122c077853b0f260e1c032806313921cdc3ca86ef0d361e04030875702120c3418a831705a204dc0998a05136e075408285b682132fbc5f48a4503a2040415f813a81df2f3c4e887310de61e5437787810eae104434d852300ae14ec3c98385096e159c5f186930d2e190c33a865b15f603bc14f8493021230ba39bc7310f2a1e0439b8756979f1bcc4e887310ed5274629a86f30f0214e46a1477d80ce018c53f842713a11c963c087230e6214c4392846f0e2d1bce35b86f3179e1e0438b846f0a721c92379cbcf0de61df261ecd4b15b11df629c875e8de730f45e787810de611843be8c8f0e9611bc29c875a8efb1df435546f38f0230f45e784690a2a11540a38d3d03a61e0423485230a8619f430186f30efb11bc3be46f38a2a1bcc6a48bd08de71454379831317a31aac5e887009a7b148c5954c3d979e1e0429c8c3d0dc52f3e3b1877d8a721e42379c5390edd0bee0ad830505f51ade29c8d3d0de61df429182dd1a9a0c34347876f179e1ada6a8c01f0e59353e3018d489a9b01940318b60967b052459e40ef81de03a420f4d49853a0baa69ec2dd1a7a1df43c08aa30cfa190c29c846f0de61ade03180610eb62bec0808107027607a435b4d3d8efa14e43b782dd1a791bce29c87810dc61bcc23787630ef930f623786f28efb14e43be4b2381aa075c591806c8e6f104403380611a921a4c34b8643187a107439b8d4b86e20eea6a4c5230acd1df63c085350f2a350c3b587570a46159c03180610d261a5c321865b15f6124c08081d105ba04ea3afc7810efa11bc236875e9a8f007c6a2c72d08de1ce26a1c79508de1daa6a0c06500c634fe28d851305ad142614e85089a7b01940318d1d05a134ee2138628976f0c0c5db4d399772094465748fd86ae23f269bc4cd166d330e2c08cc299f3026c67c492d860624b2576c57d15d933b62308cec96af14d42c182e11a6d16de02d85b68ccb0e8c01a806c8c5318a41d085c50cca00340008b56987730ec300428d851e0a340654d338afe11746994aed8a6215cc1458aec89fb14dc27e85749a6f10c42a94ae595ca180269ac34d064f09fc6014325864e0c940654d3388ee1282661c3011985184e3098d0e9a63074c2494d2f809a01440cd4d2d9a420a4a695c11b05ad036e06d80a08b9b17342d04d29979207040e381a099a706f45814c3999a630e2693c0710279349603f808105fd348e2ad81a49a33020c68c4489891224c40e782fa99db05646764d2184f209fc2754d1f84f2095a68ec30d16092a4601d8a909a37071c5814d1986c200b268bc36d07a934561698d1382560b6a688c287047505160c181890289343e189833a9a1b055422a46bb803e246435d4d0b8a76340c28f4d09806201b2683c2d701f6147a682c0b501660cd2681c2a71a0533be03280c119dd340e154802c966f0a2411d4787862615ac59b82ec83bb05540ee819e8efb1e1c3be846b0edd3406234876299ff04c40cd4cfd813630b2627c51d05a524665188c4f123131e607980f50a3d079e0f38c7899f7070419a4cf988ce0f9267bc46108a533d617082d28e0f0c4c383846f0e0133ce6138540848f080c1234cf186263022677c063017e0cd4168497783c2032c047897699db106422a48638a7e15044314ceb84a22fca674c4650a052f8e296842b0acd2c9e2c1843117c510ae593842a8d1f14943474ce782b6324266accd50bed327e20a8c9f08792ca6296841508e62ca42b54ce58afa2bb466d848499c7025c4854ce1828e067a5f5cbeb0ad5))) (q (q (ReplayFast.packedGroup 6 0x9c0738127023202b603c807b129213944aa405b80b60ff44ac80a5127e0fa40dc812701ce009c1fb895500f616da02dc0290722016c4ad40ab81ce2c1a052c0a512ba09fc4a540a5814a313c4a740a5979e251c02e80f7128201dc01381b312ba049c05283e907fe10041fd80ad12a625644aa8635087219b2052c95d01f603e444480a50976256a052c95d024e03dc4a08bcf128e03ec07c8029014a02ac1238954815700a44ae80ab161e254c09380f7128201dc01381b3179e251c02e80f901f60294056863506ba01740768889078610dc167851f09c6053a167c56d091902ae4ae812701ee250403b802703662f3c4a3805d005203e407d80a5015a18d44ac82cf12aa10e41e1835d01550b3e4a0824780ba13940a7c24712910296052895907ea02ae5878952814b22245878953014a0fc44aa40a589fe13842b6851e804f25740528c51014a09c4013823a814b251c139894904ee253c05282f5059e257407680ab12b215c45098419091902ae4a3827312922574272895504ee253c05282f512820b9405580e70872053c2e786350781103e4a98bab12ad02964a3894b01da008413882cf189623ac13b894f00362a3c4a180cb04e625244ae80ab014a00a4013888915c20a3c5e482a90ae20e64279895901f62c3c49f8d3b12a50b3e4a382731292252c13b894f12ba029413880e701da222420089590ade172420783350552250c19b834109c6124468382cf0d3624fa2e4c95d07f625541ff895306ba10044ac8273129209dc4a780ab01ce0b9417a89410872053c2e78635078515be27c895c873315bc66042bd83760af44a7405b8756255a006c4d912b500160db805b024e00142e4859f0b46188c2df8b07001a25741cc895307da198c2d384b51731172609388890cca2544345806d07360e844a9895b09960e52002c1b7000a00040198b07128a1724609862d096a198c4a984cd12b9048e4a781b7127e06b40918942893f127c08b41cb8b26270a0dfc3ad159d069e31f840c824f035c06c8bee81db03b4335895681db255c07689530756256a076cb89128e01740d383ed01da24fc0e581c5039a06fc4a7894112b2250c13b8077092203642d88637024e23ac1d0840c969701b4002838a8cd725345a5895a824f03b409341c1873a2df2076c3ed1712251c0d381c112860364335842712b2073c0e4894f128203b413b8ccc8cd707044a183ed01b218a460841c187da2e244a38bd1037a070c0e088eb128225644a780d7084e19aa608cb9f11d52fbe5f789429713031466d8c111712257266dc95b098a25725c4c95b129602cc06284c517120a5c108830704d9333603b85b69987096414945f38be625321dfc3eb06b20efa64bc4e512913146262895a80df179c0374c4f857a2532509c1cf0ae21394509848c9897018407180ca987b2524617c2590521169e03c82750b69076e2d381da983f0dac49a4127824e24fa603c34112992fbe4758bd1826a255a5e7c2c112992e9e15d894c87530ea45344b9f92ae04e44a64b99842225225c0c94d0256255a093c127129913065ec8d488977130425d4393874e0e4a5b5c30b011e0692503c491140d2d4e6038826968f20641898804966b1184686439987fe34dc266802b07312cce0c88b2c8c9b033c3264b2d809204421bfc04d06fd2c66028811086ff0d841bf4b0f87fe0e6256bc211182609b2563c04d0d21127e006838883cb079424f4a958a6a337a543c2e105a129ae5a385ae94d3011c0384a4b8862120a479c01700560df239cc8f30e71292620d8caa948b0c046924613853a184a134c29704d128ce5c084ec945b0a94692496b810201fc1528ad68e6f25ac39b4a138916117422c4a05810201fc35b49dd810201fc18182fc8d6f0c0417e424d8052105c5d686b708a5058e1818163049a332a0b1c02d02c6331a4ecc3fb1669275609282d493a3113c563423183fa08f411849cb80a62dac1be49c98a42137a4e2c1af0d790dfe1ec837e936f035c33249b38fe2041c3d749b181be06924d7c55d0aae26b60fa84a4934f14ec16d4973895a13aa49dc31f19b6321452683010b0234d466148dd895a13cc27548a58a3e0b1c26a432788020c9a3cac4f319251e4e1e68a488efb14dc27984d08edf2474519823d144510ae296842b0ad5187e1ac83bf0c3e0dca06dc04101b51d7e64b82fe8e4b094417e82f90a3603f453284ee8e471d7c39187248ebf05dc392475b8a2a313a192c581064a15da39bc73712a51ce64ab89af02e626ca39bc9b102e626b2392c97302e2259a391c17513b91c5e019806c8e0f08345d34701838e0bd45ca4217842e2b82379c02f00d91ade0e481648d5701e403b89648d3706ac5998b068d1f0114114465d81c62cb2327c3f706ce0e622e6c27f168a2aca2b3c3cd1759154629a85508a4710445cf841e896f0fe41ea41e383c60c841a5442587a6114a20ec2dd03d20d2a0cac0531a31064e0ca8192881f070458743878312059a18bc03101d605c406a814d0b9a01b218ac2dd18950afe6a78610853f10cc16c412d983e1802061c30d1999015e02b80c30f022a9c3c840ef81aa045401889d48187015c07786e3025a0404061876f0a4a019447a8ca70e0108962568bb8825b03bc02b86e3025a030e3b78717018602fc245874b191e089414f8b050e2e) (ReplayFast.packedGroup 6 0x5bc4928a6713251cc63988142935f14043b5842f00ae04b4515870c8f07185c3c1833a8eaf1aec3ab4983930623ec08086bb19061b6428087289307018c03282d1061a074438f86bb1906007c5e1872c8e6307ac08846bb80ca018c2e78d41195633bc16c843300c601942e78d41195633bc0588b570e6211a46498b5900ca0184008801d04521aea033c06700ca25b625684f318e912ee1528bd6855b0c0418f82ad0975108618682f6840f081c210495d88ce0f9a4adc93908c60f7a4acc99502ee282a4abc4cd12ab2b3c5d1495380ea01ec4b6461d88960fe468b405b8922016a27ec5c10c3a0dca20cc57f09f9105e28f83278832105c01641d7864e075a24dc57f093525461ee8ba8929f049c1fd8bb884eb09d4122494d8966093c275494b8606094413549498102283a02dc3eb01b2016c5614947994221ba418c46d08d620c24a2cc270a7d25064a0819a9287066c0d284611a3501ae01880d500d52506626816c927f01e403a89828d1b1a34604490f87c6243c1ef49378a7211dc4e042bf828e0afa48dc1c902d1181630286451845240e575843e857f0afc19d48eb87f60f52444c28b06690446008801b00c20442379c149020e1bca3bec14919aa1802088c11102811c9662a8c228a37074c687422b8a3608aa379cae502f11b06273851e8d5709dc13a8a2e8d3703f40b5431783520c5a347c52d193909361e4824c8d130c0c392466d87e219b2167c2e1059d07061f681c08cd701f45a74665895a1df2331c0cf0de518d621789ae83c70b740f141c580ea1aaa0b6c1c502d912261fc84888c5b118c5ad41dd88c20772314cacf07c509e622782788be7013c5784023839203c40c580228b9f14544eb45c988222f1a2e3c4a9199d0c9e2ef85c302290bde2c0832685570bdc64582aa8b772b7455145b989ae30d21e3c309078d16de16f893a8b4f14b41898b3918be15aa252c58708ca129221ec413184610f42cbc10119c1164e26b8cb482f3041c0bc456f89e62e8a2b6c4ef09d20a1614284fe8aab01441be422b85aa0b5c143822a89e32c045f28cd6864f0c9c2bb44bb863e0c9c65f447986262c921d9c3b306ed11361f68628869b06ac0ec43278b020d3c1a683270ae9108e1b48390881f01345bc43c785ba30621e1c1a10092067a04fc049013d0f0623c8b3484af00ac12b8285125d0e4e25980ec870f0bd4226434184a20c0c136423f847e14fa167c4330a6a1552161c11d054a314a15ec30b033d0ae604183f918010a26180834e84f3072466c425b854a2fe2123c5150a3a0b52117cb3709d508262c3830917a506de1fe814e8367041c62a8422829f073c245412784a213ba076c3cd09dd029628d851305a500ce1458c04804f03c41c3400d8ab2348a005c4ff07f613ba002c0df04ba2ffa001c3c7174500064a58001000a251a000c94d170224fc5cf88eb014a0034066800b128a00cc0008277129e252c1a082731292000c01380ed0522096c344894105ea302c6268b028017000413b894f12960d041398c3c800700045cf88eb029e251c13b8273047a252c4a78949128a25341a08c2e800300041f68953001a02dc1f5895d12aa0d9c5b4895a800300044a38ba7001500064a58001170224fc00680cd173e23ac07289430356000a000cb81127e00340668b9f11d6016411e894b128a03944a181ab024e16c42cf81b3000216da093cb81127e003407289430356049a0d9c00d019a02dc5cf88eb0cca01b44a883a1081d002e005814f128d046624c8118829f00144a5400b970224fc4a781b7001a033405b8b9f11d601642e3894512b6252c09385b10b6a16dc2cf85e90002002c332806d046a25441d084b51722254a093c00d170224fc0668b9f11d601e40038949160e24dc2e289510b4a1992091c2e105b1008e2228166801b2e7c475894b048e252c011806701da082400683eb12ba255413f808301950036091814f129209cc03c8b9f11d6049c00680590365048e4a6894b1706048a104c2891295053e5cf88eb041208f40a742099296008c03380ed04122d441ff895c84132534093894b0046019c006895b173e23ac02c80ed129201e4139822f0b2609e410480cb07d20ff42dc8959057a311c49f420981060824360427984fe2572104c4bd098613c2011c28912a6003407682b912aa008c4a4808116a22d344a382c300c624fc5cf88eb0412165c13b8278841306ac0db82088047254c0068b9f11d60ae44aa85bb0c56164c01189c3128d008e12082b90512256c076891b004613c215cc2b916b22572161c0ed18b22d4215cc28901da020c5a6894712a600344ae8c9707da2e7c475812700b225341a0894f0246169c2f489c2851303242f94279980e253a118c9030b3d0826104894e801b08c425a800d0866255a118c4b509b6256a002cb9f000a23aa037c231006601ba123c005128d08ae109823a84130d0c4a1414f9296251413c8cc281f3082434740e787da0e7458d4005929a0b0415d82c3057224fc002894e80470a242628022815b0d7c1c940a592ae04dc4a6405b835e303a013c05b12a60fb409380a5127e255c07c8959004e06ac0db8943129e053c4ae4027814a24fc01380e7015906e603c81b38456270a056c95d015a16da0a7c4010ae22d8a08cc3f913a103e64ae80a5127e06e402d8953084e)) (q (ReplayFast.packedGroup 6 0x1f023c5ca93074624f23c1c46706ed1e0648b83a114711de600584ea879f0f3c274476b81ca34b23b3c7571566002c25880bc8eaf13ac276808302851d2e2668396898f131c2114001806200bc000473590be21a4239887286930d24634473396e60e5c649434998ce0d22398c91318d62442088c53902211cbe61188ff06e704041b9472d94c6245a394ca63156e09ba37ec141003a05e2316c5151381057647b85b719f90086010815c889b0354226431586060c522e3c3631595093622f824c8857015c41d42f18afe10aa155c07712a5078617882aa80df08f4037416393ba058a0cfc1e1033d015604b805486e70dc41b945278ab6099a14cc261053107de2c381f70c59092664486fc82bb0c0c01480150b8e149c124815d019511f623e826682bf0c9c0af8bac84b7096c16d423b842208ea38fc09307c503ee07d82d48937079c0d241e583ca11ec24d470d864e114a11dc23b04f6099a117c211045d1c260e3888888fb2aac135442b8a720ccc23e857682271044237842b17d22fac080811318c51c0622e85628dfb251c43241df83be0d3a37cc0b319a11bbe5ee86928dc7114c2ae851e86630cc406546df86520cac06546d986be32f2201c48b03921162046c45f0806114c0468326881f0f7c20783e28d7f005404a89428c930a9418e8c711921019616e8064806707d401941e5885e15fc0f2864885130c7414446bb855234aa0f8c42f03e1195619186548d4b046c016467f860634e2338c3d309d1129604d8467034107c60f884a486e7119c1b944f789ea13dc0654245848a2e8a0f2c47d03c905ee0bd84408cab14e416e82f68c9326b40654641816a2aea146c1530519007e00f81a28c4304040bf4605879a15ba151c59b05ad05fe64a8bf082f30c2c15140c196be099a02bc17f02f2030402b417f82fe20b2008c0111291105e0088416864f004419342ad80220ab22f9c0110be517fe008893a85ef004417b42ab80220aaa15cc0110571065600881948067004401941638022058a2fac0111a150c9600883248b8f0044665428d80220a320f3c01103cd16de0088d188b3700446814599802225da293c011198d14160088b5089e3004460144a780222fea210c011151d037600880dc83c300440f0440b80222b32065c011019500b6008802c82f320b4408840b0842015c41a87a70fd625d40e984a70baa05e43e88147060632e2253c64515f620ba22ac1d3067d10865ab817e86230c0c188440b88aa05fa19ec143177105fe253817e8623094465b430f88ee2efa15ac1070259091656784d482ff20e4417897516f5015e4168245084220a402b845f190e1f4202bc81100ae129c400872f106a1e9c3f58975105e074c14e8afb0816101432486170bb217fc19e817f056a0c3c1888670894f108422ac57d0a4220a455887d080af1084122882908be015a21dcb9508ad10864148839105a1fac64787a70fa2026c417841118f90dce185809b19f2068c1de8cba848b091441642eb8612119c5f3424586e609141758531164e0c8c67281e3818a02cc14981e285d70dcc122857d0a4220a41838ab11002004429888330e6a1fac4ba87a7053a052430282eb05c610821b9c245105220043e888330a4215f4558881112ea1e9c5ab8835105e074c27842458022091439a87d1060e14e419182dd05ed0916122882c8547026c1364245906620e44088245106e15bc1de8413054611a421d867f0ca90a8e27985390af60c3424e42459072200441987330e5e149c2098bd50a7e19f434186030c86183447f803f0546141425484a706e6171c31080eb0bea0bac177830f04890a8e33a84b905460a841ab8cce884b23fc320843a871313e4649431584a232bc093420984120bd42b34209879a03b427684ad16dd07e65df87930a3207be22f83cd01da1c0422b41d580220c9c212802c833b117423b85190a26114c2708110828700440ce413d89e60892088c47717ed0306008831f140a16da033c4f315a10196191892080c7026c54b405788ee10c424d401f99a6069200ec0e51625004600f801105be015c00e801e80c3161c0fb834e803f019c641806100ce00440fb801f0e5a2a8c33e85f900ca23ec63981010db20824300831d0df10186033801100c601840888435003e2a8c394867d0822190c20f8101018204f2088c0671aa103060f486a481632434248892680cf019c02bc011062a015a033c14300cb0b74008401d8862044200dc3ed0711004635f801d0022006c114806705c20304058806500c20a5c26c876e80cf006c03382e10e3e1e2c2cc85290ecd019e0328063061a269c152871f00ce1c24189879082830c2c04d826e817f166c56c401b80361c7c05f81d50e9614a40318061028204ec08086df00ae23d451586fc828307440a040bf8eae006e35d801b017e1bba0eac983028710bc08840bf8036018c03080bf03a204ec371810116f502fe031806505a20c3400d871f17861b8a00dc71f00c6018400d81010276074405f814180ca018c168830d03dd02fe38f86bb1306006c0a0878100c60184080813b03a2050c2348057017e02c40fc80650ed611ac3bc846105a2173c515830d08aa0afc386414380ca018c24987830ccd0506080842f03a9044603180610e61006e35d8983135e0e6c03180610036050c0a081111666) (q (ReplayFast.packedGroup 6 0xafe15f81010c0217e43088338857f119c04d830b17e2068c0e882be84130c4c04d8b390c2217e4301860118ee352203fc307176e094433f83150d12082428b82fd17ea0fec1928ab300fd02f618382510cfe0c543448b0907f602f4559847c845b11bc69841f381aa2c320ddcb7f09ed06862098aa30cfa190c3298afb06e62b620b0c7e915461a1c30b87cb06722ce4186893d0fc9029622784b6811b10dc2414061861e114a002c00519d60a2426c822700c20b745144061800a0c045f98255054a0be418e8b6106020d4c0468ceb044e07c4144800509b202942b1858117e609541528a4519220c7407b81610a2a144c162891109aa018435f81a082c300141808bf304aa0a9417c8ca6814b02340f8830117e60954152800505f2094c5228ceb19220c742ab850b11b622fc1a882db04ee029430585e9045a22cc44488ca814b0c7446d850d0a1e2fcc1298c9105ca0cdc18c831b037606b42b285f511d222b4637830f03da0ae2046cceb05121f82030c31d06022fcc12a82a5000a0be416e80a50eb6291432a835319d60c3c2b684531692107426a400586a62fcc12982a5148a33ac648831d06020a2429d84ad011a0b74161864900c20b541e38157083a07a42ab80051692312c28f800d083617c4090836d06d20f941dd81f110550236256853b17e6094c1528a451922058404683d108a2032c28f855703e502361528a4517e609542238c9102c2339c2518ceb174613dc04687d4888f32440b0853b054a12b4522851f0aae2e8c27b81f383e61ada1a9cc91054a1a3c222844708920d4c29d84ad0dc50d4e67583010ab20c745f98255054a0be416e86b7014a0d4a347c559063a0f1c18e82dd09a90d4658583508c5f2eec5e042898a6a161416f828915e90426084847885170c3449e4287850e0a2a295c0e90ea10006000806c832b147c10680fd032914162d7862701ce12d426c44fd8ab60a442f7850504d9124e491892708722422124c83704922182146c3030b020c7c146893a8877117c21d88f488531a6423c4385882214ac237868f0dde2f8c34986950d2e190c317865b15f610a4249803f022a0e1427e425984b2089a4e8c4c3072d270e1f5866e85e70bcc5fc449f80f230c21fac5bf0c46109c1fa849e906f092441b424589e609124e0c0c916891e4e00a879291db31141ea473791da0e8439b49b1968629fa250cbc9166209aa212c463012612845648ac108d20ef41b88424935f1ecc4348c8f0fe50076136801d04dd26b66888b3714990be61088d1105f1269e5c3813a9327117c64349838a42260a07dc0fb0a3d260e2be8ab08547112c242424d820e2bbc1264045808a04a415147b98f721fec083885692ef16dc1f14973814a34823b3cd210ecd25be1e9830f03a9254e14884df144525261b88a9689ab135429d8648928f23dc67e8371077a30e217bc30705ed0c8625f8d3e83bf0c2419081de85130a9418e89d505111afe18481e90d7d1bbe377868e927b0a945db40ed977e241c07685670df20724008447f88fe032a488cbbf079a0c3a3e0c4f709d50a5614a8ab513611bf612781d48d4b14ec2cd8d1505aa08e4352459782b2165a191c97309de13d468b428b81920a2c19143758bf2180c1ba43cb88ce025c5b6430f861e13a20d0c3cb0059050604d830b08ce1bf40bc814117e20684125824f01e20a5c6168c4307cd0e3e098813517e107562308ced03a90e361c7838c851b0a344a5471f9106299c44a46bf821e338a30fc02b1839165e4a6861e86eb18042cb8d48849b052459f40b9895a117c0f08375079a09345d180ed049e00b405c871f09ed0dd604c8375152d07861e68127062a14640f045f59a022efa2b9c107109911ee15285f4866315fc19841e58afe079405a833185e214e414c8573189211ec19845f599362eda24dc4ad0be902e600a80b8841312c43e041138a5a044a0cfc465033d057e662849a811b02bc04640b98172057a0fcc30b0d7d075648881d483c308240fc407f80fe07820f8c1f10faa0c1c3a386549277094434489ec83e3212c0f88843154e20fa0f8c7d50f5233a429e81f08f531fb43d48c8f10791ade16e8288851b094418a86b70cfe0fec14641f185ba07c4490c4df11ad244e5d88bde916722cc45f823d110d244603f808308ad243e1848c568ed70c1465b470d8b6e1c3211dcad500210306060823a8c3b187427442158192085212dc16d04b508ae28c822a89ab2fcc648821118de0b42191c39109a90bde191853905ed0d4e3b5835291f705c4177443b879a241c22f81270ada1004063843a91eb0f3448380bd121d08de1d884348183084411b80c08e03023c04a858989ee187a2c3c563034a07ac2c444fb8b0e1c02134c143015e09a2122c4ad04890a6627d84f90195012e025829891132d24625483b90da1edc0e988268eaf2d4c43941e5885e07922bccd1b160607242bc467189d613b425883d48be31a2c2f8462d87f610ea12bc14304ae00b230fc7570102050c338802c861f10042b641ef880e187a0cec477033a0c3c0f7862c817712cc0a180bb01021d5a12bc2570f8102f605a80b709fd02ee0a184e3017602f21c6c367071a15b2415ca9b105520de59d886a817b12c43ab80bd09fd1f061e584ee87c301f404183e08bdb25bc2f6878a8f2700a41be4791880e) (ReplayFast.packedGroup 6 0x28208fc077035205c40f9411980a2280c06c80ad146e28fc1f781af092203d40ec816f1272245c1d18035081903d60568a37147a177c2d189b7122e03d40df8a3881eb02b451b85df0b4626dc48b8627147e039606781c081a702b451b839b073a2b3c51c4051947a034c0288a3881a728f407283ed147a034c0568a3702e6245c4db859f0b7e168c06b8059015e045c51f849904f20ae44f1827100ee06c42da40d3804626d407480e4815b28f401189b506fe25ec07a8a39006e034c0bb81751406278c09a89170f0200042cf8125138e0fd408c8a3e81130ff41b38083004626d40578b75011202140e481c3039e176c4f18a03146a05c40a584a3145d022625680cb090a12343e084a70831021e1858940806f28f408f8023136a00dc0448917010e0e6c3c0835f13f2290451f80ad005e0e4421a8a3119262d244e0824913260dda044c023136a04d45018129138e04bc51c8167147602240d586bc8113034c2478491147e09e44f18023136a00dc044416787da034c01b81a6825f047c09a8a030252271c0d58023136a27e451f84910d79047e01189b5146e29c454889170b5e170c51e81350252280c07ec115138d03d61d28ace81e703a408b40cf884e0d1451e402f805e02ae1af8165197a290a042c023136a07340e181c9138e280c4f18171069900be51e8a37091e00bc0428135122d021625b8a3b00a32b3c1d58a40805f28f451b848f1406014448b84b7005e28ea028c3ad159e0d1451b8a3b01b2123c01189b503561af44bd895b02de0d3425285dc80930ff4567864f089e0eac332848c804728f401180850092014451b4049810a008c098891700920fac1a9402f885e2b3a011c0af004600bc0988917091e28e4042878107da035c055831d081a12d431d85a31482198c38b897b143232cc231826518f61372055c049146e035c0178023091e02bc5d4897b0892198a042c42f00450126011848f136e19e4337402f8046123c0b7802f12f606440c48a0313c606a40248a3701b207642ef85a3136e02aa024c02f12f60644501818913c606a40b78023091e03640ec85df0bc6168c31f804902ce245c3c08717010a28640258a30809302bc02483a9122d0126017897b0322280c0c489e30352008c247816f01b207642f1863f0bbe168c0cb846500921c5c50c8c7b010a012c52f83a709bd02161ec84c7081901261af802f12f6012403e839b148203cc479802c805f008c232816f010a03d451b8167122e033c501802f07361e041af862906f5033e0b3816f0302278c08f8abd122e033c2d58bfc81eb28f4098816f14e2245a044ca6b011102ae0b389168047008c51e402f81b200bc5c6403581b218ec2d186630e2e25ec50c8b1f1461008e01a812f026204845018917138e008c51c83a5146e26dc2cf861901fa28fc07a80ab13c503f64db85a90c7e12441f7866e81eb0ff413c81c9183e28ea055c681136d008e01a8023013f0ec452040238242271c0978a030262245c2268427147e02bc51b89b70b3e16842df85ad172e25ec58b89e30312008c13c83df013d00d651e8035025e280a01aca3d006a04844e381ab0262245c07a8a37136e167c2df80fd01562cb207eca37136e16842d68b9712f500d651e8131122e03d451b816f006a29c44bd4035864a05bc0c489e300ee06a409880d9015e245c02c8035136e2c8c2cf85a5066e17840ec84050b6209c414b8a3081eb28f41bb812f140604844e38131122e10d40288a390f0211342138a3f0aaa015c1b1836501da292a028c0510d2103ce07a80f306be22e407e4353959e28ea192c3a30262245a0d3c08906ba24120b9c135147905961d28a3c81fb083c1ca40e5824a271a057c0af01fa278c1dd897b02e6039207ec0af02de111c05980fd054a0592057c0af01c9059e0988a3c815f02bc51f81af092203340ec80af147e12441f7836d019a069c2f140af86e628dc1a98917136e16842d680af15221072057c32512f602bc501816713c605c44da844701e611f4596416786e628dc1a98917136e167c30c847d088e02cc07e816714ca13b2192c373146e02bc1a98917136e167c30c847d1406111c0598173064a278c51d80fd02ce10dc49a447d82de0dcc51b8353122e29c420e437388fa0dcc51e432582ee0c921b9c0af140601a44fc8a3907760dca057c0af016e02d426a44ed886e24d451d44c787d628ea192c3251369111e51e83530776131c51c8447016e02d40578373140613562788a3086e725ec48b802f07da0db406684d50b5e18cc31d840d091e2b5421b80cd01662204044866d06e5131e22380b7117229041d584c716e5111e51f84470922039650180e51461047e08f89c689ab0db42d18662896f270c31c84a58c620efa251c4e51485111e20e8a3f088e11f61a98916888f0fbc1b680cd088e11260d385a8888f0db4331441d92f60eee06f8a30875f0ebc5204373936a0c9451d436d94820db41cd89d114850db63c0835381c628c21a8c5b303560d1609489c6864b05bc0b989e301e20d1218ec3ed01ae103431d86270b462d2a18dc3cd19f9068e0d1824118fd0b0e2a288ef05861a1a18cc6010bee2c8414e830b02f209041778c3b028e074425243158a6a33d2187c30b04de099c04a86fc85f303f465442db82b612ea162c9cf091213b2161c6170c41))))) (q (q (q (ReplayFast.packedGroup 6 0x333c2ca85c107060272044c205047e1ef2032c1030c862b6401f8603082214a403285e50b7e14ac0da83570b160804150867480cb088c59581ff054223ea007c05b0a5214fc33e864315b200fc33d864b082202145c7810501121ad4359831100ca2514284820106b6003c2c78ccf095617141c18af9013b14ac21640898a5214fc04d85c8810b016c0428857160a0c3449e8b46810b016c042805f0f72150433e8643136605845d087a5160a0c34189893d00c9021602d80850202017e280805e810b026c18584670a7a2fc42c381eb0a1e143407684830492239409b88d480fb1fc43f9894915b101b608387b480d71ebc55387b480cb201408387a080bf2dec3f8405b8f961f5c29e802300b6323c3ce405b800a1f3416e81e300ca119c18481e90fc6150457e867d02020dd40d2830d01220d2c5a4866b12e60a4a028c4130e5d01266798541043a19f4301803788ce0c2c04d81a302f100d62318c7a80630c4c58240238fc2089c14885450d0e185c01887cf093a0cfc01184d914be29b4099812b027226ec4e6891d022a17042e28b1d0b4a01ac3b787cb0422087c13a8a4e804712d401887e10a8a19f43eb87bb04421f2c36886d30fb2008c280821f0a52104415781050cea0d6c60d4031844e0a4450d8953144628841cd813702720ec41d58a01122a287450f80d911f900be23184650f51008e3f080bf0fb10086170829e803728f4011802f122e006c0108a3b074a00d451b4023804228ec0118a37005e245c1d189b7096e167c2d0848f0c32012402b8935106228fa011c0ab0037006c5018173122e1e0401189b50062008451d8a3906ba0fc406b823100d900d64db859f0c320efa017c01b02e6280a00dc03512f6017c00d80590e59006e017849101b2008451d83f3035e01ec01189b5006e016c2da85b3161a170c58e816f02e2278c03e8a3900361e044e3805118b501f60428a3706be01f44e38089148501f6057803512f6021451b804d013a01f407b8c6f173a00b40b182e505ea07ec1218a2e806f021451b805f013e271c050801b0db2290a00dca39003600dc3c0401b804228ec1ae85a30c4e036401189b5003601446848916814300d44bd8085146e013403e802f092203640d784690042008c4da80af0bbe07640b78171013a25444f18a3104ba098407b8c6f0e1a086c229409f84e200bc24880d9035e02bc5188a430112170c2ef81da8113008c4da80e9010a28dc02f802f022e1b6451c408580be00d44bd802f0922008451d84b70e59017e0178491004228ec02f8a39010a28dc25b83af122d021602f81651471017e1cd805f146e027c51e405f804228ec1ae802f092203641f984b7081a245c31d80510c4e006a028c0cf005d00de0948a3c805f28f451f802f006e014401a878114c625ea028c023136a28fc028891700620354036859f0b7e03f451f803512f601f40178a39004626d4028891700620354036859f015e073402f81ad146a102c521405f80fa008451d83f100be01ec05785b104e2032c2008a4280a3014401b80af14d100d60118035136901460108a3b005e28e41f8835d006e28dc04480510b4202141c5805f00f626dc06c891706a212d41388a430802015c27f4089946e008451d802f14720fc401189b5091e036425b840d122e18e431e85ad0bc222044bd895b02de04a41a689c6810b00dc0108a3b005e28e41f886250c4e18ec028848f01b21032028c021147601263188935086e015c2414037813e28dc0108a3b005e28e41ae83f114820edc01b402f83a2008451d89f9146e0d641f5802f075a00de48b8231136d00be01783fd072200644fc80368083100c2414037946e008c0578071122e04ec1d181cd00ae122a010c023136a0144501802112f600d60bb8036804301445018041147e06bc020804902de01445018041147e12441f780211472036451e80d3159e10341d68035122d01060108a3900a2280c06c8a3d004626d4567804107360eb41d5864f13c6245c18b84370112123c33284828093014450180d9147e03d424881d8808307240244021804626d40288a030042278c0d48077014202140568a37010602bc02082710196073c51a84a30d5501061ce83ed06ae017c06c803f0b62186a010c0a100820f6c51e88b9004206342b1849704f1008604280af010602840e480cb089e299448d8015013a0084197848c814302b451b839d07da014450180d9147e03d40d7849103b210340b7863b006a189c0728916810b01040568a37073a0fb40288a0301b2008c4da83f9078a28fc07a81af09220764206816f02e218dc4f183f518de271a020c04107f6290a020c11900a2280c51e8023136a034c0208a39090e2b3c6208437075a278c18b89168083046451e88b9010a245c49c80db0616010424b84950ac50106042891701b624e40b7804107da017c08c80511406036401189b504f2278c15e80eb08c212140e78a3505ce28bc6068a30810b0fb40568a3706ae017c069811908d2014450180d9004626d401f83bd136e0e7c2cf86230b9607042978085091e09e44f1807701d606a40b8810b029a2d942c58a9d082a0a742548676810b02b451b89b70b4a17841f6805f0232014450180d9147a020c01189b5015e02140658271023e278c13c844f014a125c246802900320dbc14c85791772) (ReplayFast.packedGroup 6 0x3b42be809b00ee01ec03c80890e821c4c3a480fd8df61cfc4818bda818701dc03c8b2101861c6c3bf8bdb0e09030e5908ae900ee01ec03c843f08822f2c3884089802603b42be809502ae02140934013811203b42be8931012a1484009845103aa14d4106401381da15f404d80130e9201dc390870b0eea1da41898b288027023c04a807302a6055c009833d13b224f205ec09b0e810226076857d00e60224047809501360b6c0a9815704a224b400980c3010a1d9a044c07301da15f449881830312025404d80fd017a15f404483d306c205b41dc854b134d03f607681830312023c04a8be101fa00a425883d306ce2c0c0b6810509ca042c53184db040e01f2085cc3f0a92349a082c5ef0a4d03f603980ed0afa24c404a809b017b03f429380bd03aa27041ea40bd811e026c05e894d02aa0f440dd8ab281fb060c0c780950616148412784e7005a2aa417c40ed831e1484557406780ce1e34051c43115e9019e039806701da03f4082870f0602195403380ed01fa1e5c3b680ed00ce03f4085807b00ee1dec3ac8baf0ca6197c32c85d9066e028c05380750a5a31b466b8c9f0de22f040eb410580f601dc03380ed01fa1dec3ac8baf0cb21824082410b80ce03b407e877b08d61db2082ca470de1040e5ec8a4681fb1dd42c2852100ee01d407b86590bb218243758a470e1603f43a68bc10e7a2ab435640fd80e60b8c2c280f70cb21824523870b0bfe0c04329865f00ee03f43ae8913165103f62c280f70cb21824523870b0bb201dc03a8bc10a421ad4556874481ef01dc03d8baf153e1d32076c0670f0a1dcc3b2841500ee01ec22087f50cb2182452382891015019e033878d051203b436189930df503b62c2852101fa243c07b80ed0fe903de03b8075148e181c2eb8bc101ed03f639d89930da503b637a86e5121e010434f406781da1e340338af50866101c36d40fb898a2cda07bc6a713261a72033c5210b0201cc48780f700ce1a7207bc07700ea03ec0be80f70ba903ee57a81070866101c39540f78c8a17ec03982b30a0e107c03386c881eb2bec38140ed80e61e1403386ce81d714f401140e9861e092c047848108fd039622f8ad281a71eac40b81d31089033e5a0826e818700ac05ec4b3049e13ac47584ee81770a642bd40b98a720c0c65c832d196e32340e4823b0ae9010602080b9017e02ec5f68063104902ee05c80cf017d02e605d8041154e15942478871095a02e405e845f079a03b428785150a3a103a05ecaa708de14b42b2848f017902e605d8041154e21c4256816f08de14b42b2848f017202f624180bd0d2615ac186816f05ca21a43ab81490a760b744fa88d502d61a6c07d40bd954e194c59e886881732dfc05c87e0808302ec55384b518ca101c349807d0ca62cf41c2885505ca213c0b78565091e117c1e6843b0a32144c2198bbf0ace010457986f9157e100457b8b47141a206205dc0bd017e018c05f80bb017a030c23c8815019f135c16740c38d32185c28d8812817f101c03e40bd954e212205dc39b070a20f2057c30b194502b6145833a803b007400640ab86c60df2052c05d093d024e28980928143071c179400389ea000a04fc3b50e5102761cd85ec81271434115408989620e32042c4ad017501fe083841302921df406184c080fb01fc40887eb00fa20e41448801105a021439287d1011220a2042c07f102201f441c8af505be1614416842b12ea2d5c1e3882f106a0c3408987d1071e20a203ec08500fa2002042c42b0a4a14fc33e86030fd633cc57e821d020202144ba4089932620ca042c7d1006e20a203fc07f0fd610ac41a87d1105202144008313057e1e9c0e989750c25021621582a503c224f45eb8833061a051c594882e80ff1f44414807f100201f41818035107101fe2158313160a2d5c41c407d854a01f468e842a80fb2edc3e8406b80fe02f2033c2df05ed0196188880a80c710cc57a405f8ab6156414a40339a6624dc08884770afe32341788c2508ba07ac316803280b7118c5e240499a422d7201fc79d0fbe074c3e7401389ee0892007c53d00b6003c00982dd00be001401f806310de1fd442e880b0a46323c080804900d5004e18380130ca9018e29e805b001e0b7401f80050a8a19f4301806310c2201c3b1846904922efc22f83cd0a3213bc22b8241028e2ed43f840638a7a016c00782dd007e151433e864300be2dec56c837100ca11bc12480630f71019602d81010b762a9c0e88bf10f71017e02d800f060e14f43aa884d0caa0b7442b803f154e214201fc46303ee2484281400f801e1fbc02d884d0a5202141888805053a30a4080853f0cfa180c2fc8aff043a00dc3d688190eaa00fc6588850807f0404188846305e2067419881e502d2024c0fa89750c521ce439b81390e45003e02d808500be1514080800f0cfa1fa440e8603020e0c4429487a50ffe251410e8036801f016c042800f0fe226cc18882c3100d003e02d80850a5214fc33e8643001e00fc04d81a100f900fe18887e50dda14a429f86850cb6104429e879f007e34c43fa83310afe06740fa8425135d00fe3cf81030dd21bac294853f0cfa190c56c803f0cf6192c32984110a7a11a40328089013a027c3fb80670c0a15fc4d78b3d0fe9027e04f83570706333a04fc5290a7e1a0c30684b8813b00fc1ad858d0b22)) (q (ReplayFast.packedGroup 6 0x4c3c68521000e1ae4350857d01130c0c5e28cb9088a3232015c02b00e7001c35a402b805601dc03a808900661fd403988508113004c03b80750eba022430385d701432f0437a408980260412015c01300561e3403b8079176617445908a4705da0c3437a8061976617643338c8508d234c2015c00700ce01dc03a802b0d45004e003806700260184351808903c21bdc020871881130184033871280e718bc523406180ee01e40098061176617445908bdb0e8a07843854061800e01840f086a680c3001c039801280bf001c181805f00c201ce35080110d5a1824214406180ee01e45d985d10bb22c843338bdb045a1c0a02fc00700ce01dc03a805f0d45004e3c68521000e019c03b807500261a8c38e858308ba2f1402fc6f700571b5c52386070bae009e5e0871480271e34009830303c200243a040138f1a004c5ab880a802f2d5c3c6401380ee01e45ed86030c222ce2008c00700ce01dc03c86a117b61a8a004c45d18f5001e3c6806716ae004c00885210a6a0a9400b8061000e31140394007800e002400b80110056009c1298007060a148403d818f0ac6017c1708a58805701dc03d802b00c2148400882a50a6a3114009801700e7139c52440618022005c03b807b02ae0b844f984e513ed009e008801300c20b8403b807b00ea27cc4c88153004d01860088017054a14d40098521188a139c6558c790835005e008801305c20a9418282ff0ed601ec03a807914a225fc244818314a601e45038789017a1dca009c0110a4214d417082a5060a01cc03b807b00ea118417d815b06560ca44f9896705fe0f4406e825509ce0f0c20b4011802e004c008800700c20b8403b807b00f227cc528828314de0c4c36a4061800e1b0a015c2e113e5004e008801308d2001c0154017800e1b12009c0790026005c016c2e114a500ae03b80790d8a1b0c36a87870a5a1b2a00bc011000e1b54367846f0d95004e009800709ca005c0168a99031a14840c7856309ca139c2a4854b005500b6272801700ea26aa015c1830312051409f80db120e05b200bc013000e1b3c00b84e50a4201d424889a912f2061c0c281bd0ac624cc2a382191a3e263200bc0070d9e1394290818d031e060c2b18491142e152450a40138026139403b89ff0026139c00380110d9e1b1c36a890708da1b32009c07700f227ac00b801313d1005e00385210d9e071403b80790922064c4ed401380ee01e42a689e6802300446648013002e32146498aed09ca0ccc03980cb00ee01e40e280df13c9005e0098011000e01dc03c801705c2279a00bccc90a6214842728a4d039e0a8c10b4013802214c40038521002613946498a4d070e085a009c011002609e4298852100ea01e46428c93038e24cc4bf82b709c2147a008c57d000e1484004801100f601dc4f989fb00ee01ec2a789fc802715f42908011831a063c2b1400980ea01ec148898a800f148403d807500f200440098017011200b44c282ab000e32146498d1b014203fc1cc400780f600b403a8011134a004403a807b005a005c155870913320184009816d12c602244d1802b084e2674003807500f601e41428984800f01d403d8009000e029c05484b5099a25f411a85eb0b8a2c1a030c013002e00440168089071201d403d80c9055605b44b189a31902266403083ff02162672030c07b00ea2692016c0170026148401680c707f601840678bf91266139c654402d8112005c00980110a4200b40e2806101da14c44c18c85014223b2076c30b038a03b403a80790e1226040888c370bde03c2088c07900ea07140b6895f130e121c49f810b884e00aa078cb03005203c45978bf107a903b613f826a80c301d40088079131100b629a801700261394290802d019e2fe449986c0805b1394008807700ea01844b8830b125e25340088073037a0544485802d009e0502030c0891926005c0098011090e0f5401480cf02da346c08580ed00c21c72076c0ed0e91042e03a899b132e258421387650ee211b43b040cf802201dc03a89708113004c008807700ea01e404481c9039e0aac4b284e5149a120a044c01300223364242807500f610044d2401784a2004403a807905c225fa009c2db06360c2c29080130afa315a009c46100220c2c03b807500f21c4c00b89651a52004c4b440618f120c4c4054017802e1be405b80b502b20044039806119ee0f4c230830b0a42057c08781d5019e093c4a68ab3011209b2030c30b00221184039807b00ea01e42288985049e0c9c087815e80571c643b883130e05005e185801102aa1284039802b002e018428c851d08a213a40dd822f06290186039801108c200ac0aa830b021e018408584eb09d2092c1e8815e821701d403c898900f601d427389a480c301ec03a80790376042c4c284e300c1042e1e884e5156609aa015c15902aa0c2c042802b005a033c127894d1a4206ec3bc402b82b202140aa802b0b1225ba044c5330be500461858521011215f462b801100ee01ec38587750dd6291c3038657175e1d4a082ca470de903f637b8a470dad022604d80890e9200443a080ed80ee01ec03c80fd0e25004600884ba817b11cc3b24089817a026c16d871300ee01e43a486fb17b6182434c84790e79004e3a483130df50046076857d002602240aa8159011e025404284e909de093c00881d48113) (ReplayFast.packedGroup 6 0x229c16e839b000e0eac1db83b101b2234443e88fd119d001e16e88d2800302842ae855716b60274000852101420e6c28684d9098a001c45a825909d5001e29084d9004609ec5ae84c513820a5c4cf80070072017c02c889280bf0aec1608133114222a443f80ef11450166326887c8073236415d88d2800f0164066830d000e017c44d80390a42022c2d785a30cc6034c43a40598aba148402c405f8aba14843d4805987ce08dc44a864d1105001e13d855d0abe020c0af4001873602740548001000e14844cf84d9052e12d40668059015a22c202cc001013a148426c83ab12d9001e290825911ba1362000c09d015202841cd8521133e136414b8b5d096a033431a86f901220964000887510ee221443c81af00ba0fbc13981b88003277c00088bd1186225c101827300be198a000c0010922001a000c3ef0fea214400080078c9a222a000c059035e00040038a67111a09cc447400182de041c4d0889d113e0004052859e812302a4148829716ba267c050839b06820242056c88300de22ea048c50b0a22341468a8091110502a62868d2081430284597827d04f6142c2888b5505a5029e1db88d281430d0c1a3850b0a222754469409d87360284071809c814302842868d21052d027606f809c81430b7446b409d910e193444c4091915622ec46c88b101aa09dc0fe823d162a16f2047c0c7033d020e087810d04f619740b7855f16ba2b5c11c815d010604cc38f839b13920272041c50b0a220b5409088d28103092c690826a804304040104061811e025449e82a50dbe2f5c4a781570285015e01e885516ae00f442a857d0a72018402b843319b901e620387f4807b00f403d40738102020c277403d80d614f401e8311004500f600785450cfa17e401e821d00e500f641e80910a72200c2a2867d0ca6190c30185f90faa210c3f687470616140457f8101007a029c13380a10482092c42082e9176a23fc186814700f211a42bb857b0ab213e40f382bc80f301e45c940a780d6204c2a286870c2e19f43298643093a0cfc18681d1014e21042f7830b0152156462484f305320304047825b033502a6185843d16d611a405d40a7861611840ee8b6b034a0af414c80950b2d0286185826701d209ba048c07b01120c2c60b831105e200cc0158330811301ac075407b801e1ea203cc40503dd005e203801680ef1e4403e4075861207b457180911842242a039c7ed15fe200a035c00f03e1019e29b8244808b04e40224065891e048c219880f00c3101c428405f8bce08d2003c00703e5010e00385b4806f10042b8814e806b136403184da805b0bd44a04027909e323c3d9401790d61f740138016805702d405b8598804f009c3f98821062220244278c8f0f660b0c4204027860e1ddc32a4009863e002409e806a802f21ac00b8868804300dc2ce817e802f008402b4011951200440708a0b14c62654094813113a62e944df401194c626540388043137e005c54680111506009c2d78a89026a22045054011951201c402189bf14d20064531813512b200441c8401780e20064015801707222a0a015c3fd002e2a0a013c5c3151204a407989d2802f29a453c8013873a01f2008c3e914f226541fb8a8506b224145484009863e0c242c0828d04a227b433f808f05fa072414c4007800e002433e854480131b4c004800700260c442a085430a521dc2004c6030da6004439d80270dfe078436986870c2e0022008c6d30d0e185c00840138c06005a008c07b00ee194c5d78603000e00443d4873f05b61bec52386dc8023004c004c01108f60022009c3cd03c21bac67e80128023001c0088544804f291c37040138c06174c03b8075148e004a00bc6eb148e1c2a004c6530c0601dc03d8009004e291c00b40278ca6180c37f8a470011005e5d78704801301dc03d800880272f043504011802219f430186eb148e001438540118d8a00440038311127a34743934011802219f430180fc8023001c29f85290e31001e003801300ce001c03985d50c8a1b5c38a8ba10e31001e0398007002e1b3c5d985d70c2a1152004c6e7175e1b82003c0170012001c033807700f601d400886e70dae1a7c3fa86e10826074c0bd40118056005c3c680110012019c013802d020e2f340818704805b1d3c428871501ee19445d9402b8022005c3c68009000e01dc03d86af0d522ebc32c8609148e1a84013c57d0171004e003806700ee01d435180270dad0046004800700ee01ec03a80110efe1ae43ae8baf0cb2176405040118026005c008800910a21dcc03b807b00ea2ebc32c85d917821fd2008c00700261ac400480070d5e00ac32b8010805701dc03d84430d590046003878d0c0e004418180350d4d004e004878d000e01dc03d8079091e004c35c86af00be10fc23686590c1200441528251176e0b14016401380ce002403b807b00ea004c3bf872703a605ec20a8770802700240338013176617442eb86150186074c05640138012019c03b807b00ea1b5c38d843f0cb2176401340098026002437a80090f1a001c03380330d3e1b5c3fa8bb303a6175c30a8bbd00c10026009806500ce1c9c05380090f122ecc2ea875d0c8a041c57d8770801300ac0098711060600243c64065805600cc03280a70056019c04486f70dfe2ecc08385d50c8a03d2044c78d0afa148404440a78056))) (q (q (ReplayFast.packedGroup 6 0x272c3c9856108ce016c1eb83dd013e000c1a0856f1686011404680658926017c54089f1087229f2030c2e1125201940308a8280cb2a542ac82e1159e014453c8377158e0f8a030c05f1251015e051800080a7102403e4051874601f2027c4370835012621b8b02808b10dc0b5401588b2005201ec45b002900c62258014805f0f2400a402b88c20052014c3630aa9008e02b8856803f041c330401d8a321872004ca090a9e2842000c0090001002e07c8044801300f400e807b01120024035800b007a0024431867b154a0074401884b108e33c4409400b8616119c04d81410016277c1148053009e014400f400b8966253412780810015007601e807b060a00240028a2d003a0b6c128802900c232b44ef894b0ef217344e08085079619c200ec00501d5003e2b987ae801300f4007802300e600241528b7f001e0aa414d85450cfa180c2fc84ad003a200c3f682b10566087408081f10f5200bc1858049003e0904125809505de166c0a3808f16fe00ac256859909ee0f3a00ec07300120a945bf800f05520a9c14d851d0a8a1a1c30b867d0bf2117404180310f52031c1e08701003900c63fd87e916721f9200ec30b05620acc10e81010039008e29e81f100450026044800f095a14ec0048065129e049c0538d16801301cc256853b00ca026401883230482200c29e87ed15ce0024409403188ba020c4018031102501ce00780730166210a053c303024e094405340b3813211bc41f4099807a212a039c00f0a8a00f433d8aa51856212a02cc4ad00e602d4062824b0f810126133804904d900ae059802a80a3014454b80990451014612783928067030400a402795be005200bc453002900260f8800180660004004802680031fe43db8017101a000442a810700a2005420987350ef901460198009104e02f418387e080671f84019801510da215400b880d0ff20004439824d0f6e251c424403390be21b400b880d000221cc06b80410f6d005e0048005104d0026004833700450026004828b000221cc42f852d01a61cd4630856a801300040698873101a217c39a85a680032124004857f000202743f04001801200cc00a857f00021edc06c880d00b2008a004c00901ae1edc3fc8855020e1f840f0885f025a2032004c0cf002a00043fc880d00121edc41d86f310a90026406801500021fe441387e1002e087457f85f70bfa2ba4323805110a900063f080010f1e002206cc0db0ff1000606c8001109103663fc880d0b02005406c87b701b7215429c807e81b3160404e884881a7034c43940d78fc20c6c4244027904e009c3f040d598ba0052069c0d3066e008c0f0884881a70cdc5a980d3066e2d4c19c40d38c1e2a9442f852d0ad1033e18887e0819b118c04140cb897e132403240c994ee29cc21c89ee8003000407240c780022aba061c00104c50306000890e817b000427d40bb8002103a05cc001041d02de0008b76815b000455640a98002108a053c0010ebd029600088a481430004383409d80022ac2048c00116f1022e00084ae8107000428140798002084a03ac00106d101be000868a80d300042b140658002147a02dc45f0029009e0008ce880430d2403e4015802a009c0f480150042009c16f858503be0a24184834f06aa21042338c8700ea2e6a013c0270042016c5ab881e80b702fc013802100c62082013c0270fe500e603c807c805301841a04027804200543ee802713062102013c001002a1f741858777004214d419b886b1082119c04d8209101205044a58251127a277c4e085ef04fa0a5c5c58a3311ee0f2c210826916d6171c0ca4021802a008401388690a8a1a1c30b867d0bf220843f98339061a24f44048aff043a005c4204027804600860358868802f008418c4015802e21a45ab8014802f009c3f9401590ca005401c80170fce1e8c3fe802910d600f44118065020e04b440d402990ca005c01c80150ffa1e8c020881a802f005443287b3002e074c404810910b500563d980391042219402d87dd000225ac18181d310d60a9449e8bd704a20c341958b850d1a2a8400a80290936219a02dc05b06221f6a02dc565002d0166000805a80731fcc01c802710d100e65ab806300fa01e45ab8289109e00643d8880b056a216200cc063017d001e29c82ac8003006400381390002232200cc0190a42248200cc007014e235a003c0590002006401c8521118222dc46584df00d2001c4624069896a000403488c701ce072c3154069800201a202cc0010a420164105825f0452014c43d8891118a2e5c1d188cb0a0a01f446380698756232202cc059000222bc00c88b710f6035c2908039096a137c1cd806e80b3000446540398002148401c40198002148400c803989b2232a00cc00111961314466400787622322000c0010a42137c000806900321d2c02c800680330164000850d0a16020c01c84d3110e006455c408380d201640008521072e1374003c8e1110e298c003406980b20004290806909ba221c473813911ad01a601c80010a1a142c2688957099d01660008083159e157403480590c5101a601c800101062b3c034807d0a420ddc3c58435091e238c25b88de81070004290808309be2382041c00100bf0e8403e4059958e0f7a01cc0011391001e03e855d110e0e7446f83770f2623cc023897680030274050800105ba) (ReplayFast.packedGroup 6 0x26000800789e601ca002c00100fa0c8404940018002016c01c4001800e00043e480230f7a1f143cd804b003e1f1a000c0830072018c0068045000e000404d806d00c213145304001810600e4031800d008a0014486801509960002002c013010600e4031800d008a0014261892a800b00b400980050d7600e4031800d008a00d4003805700fe04ec47c89cb06ee047448c80a70076030c2458008800b020c01c8063001a011401a8007005a132c03f879306ee001458c803f027623e4165800f019602ec04680308027020c01c8063001a011400380150996004c33985550041004e01c8063001a01140418015099604ec0098074802b00e4031801b047a005402f8051002e0e445d5861f1449005e01c806300fe272c5134015814e24644e5805114a9004e01c80630106003402284cb0026029c02f8a568027020c01c8063001a011416584cb023a122c007c03900c600b40264007801a020c01c8063008a00d4003800f021a043c00a80130aaa23cc1bb8029004a022c04e8256802700e4090808300c60034022802d00422b3c26581b70b9e028400b81c7002600f200bc01b00ba020c64c800d096a011c04a827114ba246411983ef0f9217a403280530085005601c8007001e04840418063001a011404484cb004200e4003800f0242018c0068045010602242628555125e0dda003c0830072018c0068045006a049400a8089099600840038376802b00e4031801706ee005200bc03900c600340228035000f02740034015810600e4031800d008a00b40108077099612f4030827d050e187c48c400f8072018c0068045010600b409d811b001e0b2400a8021009e02a406a80b2802b003409d800f00720b240318045006a00b41bb809117e202b404b803b016601ec4dc8bab0011003e006813b0236047401c8063008a00d4007819b004e34bc3c1837707b22c440558015015a005a013c03900c60034022808300422b3c265875b0056004e01c8063001a0084567808d00d5003e006803900c6011401a800f031e0634034400f801a020c01c8063001e1e0c1bb8c2d0c5224c40048074801f04ec01c8063008a00b4009800f004200ec265830b13c22502009c0390276305408d811d00c6011401a846717e202b4113804900aa0f9401786a4801f04ec01c8063008a00b40108077099624644f08087044d00360418039001e01640948131026a298c0428027001a0ecc05a80710996004a038c083001e016401c8129026204d45318027005a1aec0448c9912860c2c038405980c600e2007c03900c600e40418131017e1fd400787df137201640474085810a023c13e8088801700b401c861f0015005e0468016809b0084048804d0011019623884750f85002601c8063008a0024032805f124e02c44e288f080cb2a044c784911389005e0328b9d0092119c00b40838072018c008c011008a00e403184da802300e403184db002101860168039024a018203fc03900c60082032c0650079004e52b801314a901c605f87d280af2c64010404189b601f200fc1d3003d00ae01580148073296c03f80710082015c01c80a70106038c5b38a63015d020e04c89b1016d01fe03f8a8b0106296a05bca7500a2249204cc05f1249018616b82d1054a0262004c0610003017c004800080c31cc4000404580c2000201fc04500010016002803e816b154400040b3800a0852057c00509f9029e00289c0814726b4000409f8e66000204dc0050c8102660028cfa812b0014598408f800a267a044ca8700010216002865c810700142e640818f2a000203fc2d9000101f656d800080f7001457b4073949a0002038cac5000101b6002866880c710cc000405b8862000202bc5330001012e00287be808f001419a404189ae000201dc005052100e62a98000806b1524000402380461e62019c2e1000100b629a8000804f2574023879311e616dc6164023800a0004426881916ae0b8442884550c1e2a9405f859300463194429401996ae0002002c00105be001401a8072801f01b44284007817e1f7a002c0010b7200140168007001e02fc05180010072202c3ef88430e4a016c643400f804620143d687d7107a033442880411099001e01c8005000e00b402b87b9001e006408388510082201200cc001005a015c2dc80bf0f69003e0078038800f000400c8001005a001c5ab87b4800f00045ab8007101600045ab88510a6200e42c2807f03660dc40138842805b07a4040807b06ee0004184858506aa0204016804b00f62d9c0b78af500e600cc0908289128100ce01089d10066187c5b840338066014453d4033921a247c4788901016200ec0d580d0805b0004031807b0102020c1848585069e00b404a80690066063c0cc813b00e2046c00082c918660084027807c80e30de41b28363016d00b6000806300f6020404183090b0a0d3c0168c8703160ddc000803300c601ec0108c3300fa27444aa402d834a066c09d802d015d018e00083090b0a0d54041828f00f60d3c57a813114c601c403181a503f20bd4057408381021f5203ec02100fa0e04035408185d6000203ecb73004100ce00085850065018e5318cfe80730004031803880f7018c00040398002028c01c407591f2017c4de407398660002027c0010a6601d402780b880d703240288492808b0ddc54a82e116ae)) (q (ReplayFast.packedGroup 2 0xdac05280311745000e00483770002000c0204009803200241f080bf0e8500260008009013e01f4265806700010026010800100120cb401c812914c60214008800b001a32944b688dd04de0a02006c00100fa25b404084f3058e007406540098072000403e802d00e6274400480210252022412380790145) (q (ReplayFast.packedGroup 1 0xe444b6400b800201f407d82cd00e5001600488f3000201f4002807301f60b42002c00100820204004800300722eac000801906660014020802d006e) (ReplayFast.packedGroup 0 0xcc01c806300020104003800100120104001802d11e6001400582c900de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17999 : (runProg 6 (evenMask 217) (s17999,get4 s17999 0) p17999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h56 h64 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u56 (R u54 (R u40 Z2881 40) 54) 56)
  have u52 := (R u56 (R u54 (R u40 Z2890 40) 54) 56)
  have u24 := (R u56 (R u54 (R u40 Z2894 40) 54) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17999 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5526 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R Z7400 u24 24),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u71 Z2023 71),Z3589⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6002,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z7751 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2443,Z3861⟩,⟨⟨Z440,(R Z6754 u28 28),Z440,Z440⟩,(R u126 Z1530 126),(R u57 Z2940 57),(R Z4386 u107 107)⟩,⟨⟨Z679,Z6973,Z679,Z679⟩,(R (R Z1764 u106 106) u114 114),(R u126 Z3294 126),(R (R Z4650 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5626 u50 50) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z878,(R (R Z7518 u24 24) u44 44),Z878,Z878⟩,(R (R Z2161 u46 46) u58 58),Z3639⟩,⟨⟨Z296,Z6134,Z296,Z296⟩,(R u57 Z1253 57),(R Z2504 u104 104),Z4067⟩,⟨⟨(R u76 Z576 76),(R Z6841 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u91 Z1585 91),(R u126 (R u121 Z2992 121) 126),(R (R Z4447 u50 50) u114 114)⟩,⟨⟨Z702,(R Z7020 u52 52),Z702,Z702⟩,(R u40 Z1825 40),Z3352,(R (R Z4973 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z7595 u28 28) u52 52),Z1023,Z1023⟩,(R (R Z2320 u46 46) u61 61),Z3707⟩,⟨⟨(R u71 Z328 71),(R Z6450 u24 24),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u91 Z1375 91),Z2644,(R Z4172 u84 84)⟩,⟨⟨(R u76 Z596 76),Z6885,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1637,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4527 u38 38)⟩,⟨⟨(R u71 Z739 71),Z7145,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1895 u38 38) u53 53),Z3424,(R (R Z5141 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R (R Z7696 u24 24) u28 28) u55 55),Z1114,Z1114⟩,(R u126 Z2384 126),Z3760⟩,⟨⟨(R u71 Z365 71),(R Z6646 u52 52),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 (R u76 Z1430 76) 91),(R u117 Z2757 117),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z641,Z6908,Z641,Z641⟩,(R u65 Z1692 65),(R u126 Z3209 126),(R Z4591 u107 107)⟩,⟨⟨Z788,(R Z7303 u44 44),Z788,Z788⟩,(R (R Z1973 u104 104) u118 118),Z3472,(R (R (R Z5301 u22 22) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5560 u50 50) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z7446 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u56 (R u40 Z2049 40) 56),Z3596⟩,⟨⟨(R Z269 u38 38),Z6030,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1174 71),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2451,Z3866⟩,⟨⟨Z460,(R Z6769 u28 28),Z460,Z460⟩,(R u126 Z1542 126),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4398 u50 50) u114 114)⟩,⟨⟨Z683,(R Z6981 u55 55),Z683,Z683⟩,Z1787,(R Z3315 u120 120),Z4671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z7529 u28 28) u52 52),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R Z2210 u44 44),Z3647⟩,⟨⟨(R u7 Z309 7),Z6314,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2522 57),(R Z4083 u106 106)⟩,⟨⟨(R u76 Z581 76),(R (R Z6846 u28 28) u52 52),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u91 Z1590 91),(R u57 Z3021 57),(R Z4474 u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z7033 u44 44) u55 55),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1848,Z3359,(R (R (R Z5006 u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R Z7616 u52 52),Z1051,Z1051⟩,Z2330,Z3715⟩,⟨⟨(R u71 Z332 71),(R (R Z6518 u24 24) u44 44),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1379 91),Z2648,(R (R Z4215 u22 22) u106 106)⟩,⟨⟨Z609,Z6889,Z609,Z609⟩,Z1650,Z3114,(R Z4551 u38 38)⟩,⟨⟨(R u71 Z746 71),Z7224,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1902,Z3430,(R (R (R Z5182 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z5826 u50 50) u114 114),Z141,Z141⟩,⟨(R Z1125 u118 118),(R (R Z7714 u24 24) u44 44),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2401,Z3773⟩,⟨⟨(R u1 Z389 1),(R Z6702 u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1469 u30 30) u61 61),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z4289 u50 50) u90 90) u114 114)⟩,⟨⟨Z649,Z6923,Z649,Z649⟩,(R u65 Z1700 65),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z4599 u50 50) u107 107) u114 114)⟩,⟨⟨(R u76 Z796 76),(R Z7339 u44 44),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1977,Z3501,(R (R (R Z5346 u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5592 u50 50) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z7470 u44 44),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2086 57),Z3615⟩,⟨⟨Z288,(R Z6058 u24 24),Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7801 u52 52),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u40 Z2463 40),Z3881⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z6789 u44 44),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1556,(R u121 Z2953 121),Z4419⟩,⟨⟨Z689,(R Z6995 u28 28),Z689,Z689⟩,(R Z1813 u107 107),Z3325,(R (R Z4690 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5679 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u27 27),(R (R Z7578 u24 24) u28 28),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u76 Z2287 76),Z3663⟩,⟨⟨(R u71 Z319 71),(R Z6386 u44 44),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 (R u117 Z2550 117) 121),Z4095⟩,⟨⟨(R u76 Z587 76),(R Z6861 u52 52),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u91 Z1597 91),(R u121 Z3045 121),(R (R Z4490 u50 50) u114 114)⟩,⟨⟨(R u7 Z716 7),Z7075,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1858,Z3382,Z5029⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5768 u50 50) u106 106) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1058 117),(R Z7646 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2339,Z3733⟩,⟨⟨(R u7 Z336 7),(R Z6542 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1388 91),Z2661,(R (R (R Z4229 u22 22) u50 50) u114 114)⟩,⟨⟨Z626,Z6893,Z626,Z626⟩,Z1656,Z3119,(R Z4562 u106 106)⟩,⟨⟨Z758,(R (R Z7253 u28 28) u44 44),Z758,Z758⟩,(R u117 Z1911 117),Z3451,(R (R (R Z5252 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5855 u50 50) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R Z7741 u28 28),Z1129,Z1129⟩,Z2411,Z3830⟩,⟨⟨(R u65 Z418 65),(R Z6721 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1479,(R (R u117 Z2771 117) u125 125),(R Z4307 u90 90)⟩,⟨⟨Z653,(R Z6931 u55 55),Z653,Z653⟩,Z1712,Z3257,(R Z4619 u107 107)⟩,⟨⟨Z800,(R Z7355 u28 28),Z800,Z800⟩,(R u7 Z1990 7),Z3517,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5611 u50 50) u106 106) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z7491 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3620⟩,⟨⟨Z292,(R Z6094 u52 52),Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7852 u52 52) u55 55),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2487,Z3886⟩,⟨⟨(R Z519 u27 27),(R (R Z6829 u24 24) u28 28),(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1574 u27 27),(R u121 Z2961 121),(R Z4435 u107 107)⟩,⟨⟨Z696,Z7003,Z696,Z696⟩,(R Z1817 u107 107),Z3333,(R (R Z4911 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5696 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z958 91),(R Z7590 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2310,Z3690⟩,⟨⟨(R u71 Z324 71),(R Z6410 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u91 Z1369 91),(R (R Z2634 u52 52) u55 55),Z4119⟩,⟨⟨(R u76 Z592 76),(R Z6867 u52 52),(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R u121 (R u91 Z3057 91) 121),Z4510⟩,⟨⟨(R u7 Z723 7),(R (R Z7118 u24 24) u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1865 u104 104),Z3388,(R (R Z5046 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5789 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z7691 u24 24) u28 28),Z1103,Z1103⟩,(R Z2346 u125 125),Z3741⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z6586 u44 44),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,(R u91 Z1392 91),(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4266 u90 90)⟩,⟨⟨Z632,Z6898,Z632,Z632⟩,(R u1 Z1666 1),(R u126 Z3202 126),(R Z4583 u106 106)⟩,⟨⟨(R Z780 u12 12),(R Z7287 u44 44),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1957,Z3458,(R (R (R (R Z5279 u22 22) u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5982,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z7746 u28 28) u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2431,Z3854⟩,⟨⟨(R u65 Z427 65),(R Z6738 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1495 u125 125),(R u117 Z2865 117),Z4374⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6945 u55 55),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1760 u106 106),(R Z3261 u125 125),Z4642⟩,⟨⟨Z808,Z7370,Z808,Z808⟩,(R u71 Z2018 71),Z3564,(R (R (R Z5406 u50 50) u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z7413 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u56 (R u40 Z2036 40) 56),Z3591⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6014 u44 44),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z7752 u28 28) u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2448 u107 107),Z3862⟩,⟨⟨Z447,Z6757,Z447,Z447⟩,(R u126 Z1535 126),(R u57 Z2941 57),(R Z4387 u107 107)⟩,⟨⟨Z680,Z6975,Z680,Z680⟩,Z1773,(R u126 Z3302 126),Z4666⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5630,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z889 u22 22) u50 50),(R (R Z7520 u24 24) u52 52),(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3642⟩,⟨⟨(R u7 Z302 7),Z6198,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u57 Z1254 57),(R Z2505 u104 104),Z4071⟩,⟨⟨(R u76 Z578 76),(R Z6842 u28 28),(R u76 Z578 76),(R u76 Z578 76)⟩,(R u91 Z1586 91),Z3018,Z4462⟩,⟨⟨Z703,Z7024,Z703,Z703⟩,(R u40 Z1831 40),Z3353,Z4983⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u22 22),(R (R Z7596 u28 28) u55 55),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R Z2321 u61 61),Z3708⟩,⟨⟨(R u71 Z329 71),Z6482,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u91 Z1376 91),Z2645,(R Z4199 u22 22)⟩,⟨⟨(R u76 Z597 76),Z6886,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1640,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4528 u38 38)⟩,⟨⟨(R u71 Z740 71),(R Z7154 u44 44),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1897 u53 53),Z3425,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5810 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R Z7698 u24 24),Z1116,Z1116⟩,(R u126 Z2388 126),Z3762⟩,⟨⟨(R u71 Z366 71),(R Z6666 u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u76 Z1439 76),(R u117 Z2758 117),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z644,Z6911,Z644,Z644⟩,(R u65 Z1694 65),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4594 u107 107)⟩,⟨⟨(R u76 Z790 76),(R Z7322 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z1974 u104 104) u118 118),Z3475,(R (R (R Z5302 u22 22) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5566 u50 50) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z7451 u28 28) u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u56 (R u40 Z2050 40) 56),Z3609⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6042,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1175 71),(R (R (R Z7765 u28 28) u44 44) u55 55),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2452 u107 107),Z3868⟩,⟨⟨(R Z461 u12 12),Z6772,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u126 Z1546 126),(R u121 Z2949 121),(R (R Z4399 u50 50) u114 114)⟩,⟨⟨Z685,(R Z6986 u24 24),Z685,Z685⟩,Z1788,Z3317,(R (R Z4686 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5661 u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z7548 u44 44),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R Z2212 u44 44),Z3649⟩,⟨⟨(R u7 Z316 7),(R Z6334 u44 44),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1279 121),(R (R Z2530 u50 50) u53 53),(R Z4086 u107 107)⟩,⟨⟨(R u76 Z582 76),(R (R Z6847 u28 28) u55 55),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u91 Z1591 91),(R u57 Z3029 57),(R Z4475 u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z7035 u55 55),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1852,Z3372,(R Z5010 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5742 u38 38) u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1053 117),(R Z7627 u44 44),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2332,Z3716⟩,⟨⟨(R u71 Z333 71),(R (R Z6526 u24 24) u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u91 Z1381 91),Z2649,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z620,(R Z6890 u24 24),Z620,Z620⟩,Z1653,Z3115,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z7244 u24 24) u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u117 Z1903 117),Z3441,(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5827 u50 50) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u118 118),(R (R Z7727 u24 24) u44 44),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2402,Z3774⟩,⟨⟨(R u1 Z392 1),Z6713,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1470 u30 30) u61 61),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z4291 u50 50) u90 90) u114 114)⟩,⟨⟨Z650,Z6925,Z650,Z650⟩,(R u65 Z1701 65),(R (R Z3234 u61 61) u64 64),(R Z4614 u107 107)⟩,⟨⟨(R u76 Z797 76),Z7340,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u40 (R u7 Z1981 7) 40),Z3503,(R (R (R Z5357 u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z7483 u44 44),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 Z2089 57),Z3616⟩,⟨⟨Z289,(R Z6062 u28 28),Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7813 u44 44) u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3882⟩,⟨⟨Z493,(R Z6791 u52 52),Z493,Z493⟩,Z1557,(R u121 Z2955 121),(R Z4427 u38 38)⟩,⟨⟨Z692,(R (R Z6997 u28 28) u44 44),Z692,Z692⟩,Z1814,Z3326,Z4702⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5681 u50 50) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u27 27),(R (R Z7586 u24 24) u52 52),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u76 Z2288 76),Z3665⟩,⟨⟨(R u71 Z320 71),(R Z6394 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 (R u117 Z2551 117) 121),(R (R Z4097 u50 50) u114 114)⟩,⟨⟨(R u76 Z588 76),Z6863,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u91 Z1598 91),(R u121 Z3046 121),(R (R Z4491 u50 50) u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z7078 u44 44),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1859,Z3384,(R (R Z5030 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5774 u50 50) u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),(R Z7649 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2342 u125 125),Z3735⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z6554 u28 28) u44 44),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,(R u91 Z1389 91),Z2663,(R (R (R Z4231 u22 22) u50 50) u114 114)⟩,⟨⟨Z628,Z6894,Z628,Z628⟩,Z1657,Z3120,(R (R (R Z4567 u50 50) u106 106) u114 114)⟩,⟨⟨Z774,(R (R Z7255 u28 28) u52 52),Z774,Z774⟩,(R u117 Z1914 117),Z3452,(R (R Z5261 u22 22) u38 38)⟩⟩,⟨⟨⟨Z194,(R (R Z5862 u50 50) u114 114),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z7742 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2413,Z3833⟩,⟨⟨(R u65 Z421 65),Z6724,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1485,(R u117 Z2862 117),(R Z4310 u90 90)⟩,⟨⟨Z654,(R Z6936 u28 28),Z654,Z654⟩,(R (R Z1735 u38 38) u50 50),(R Z3258 u125 125),Z4623⟩,⟨⟨(R u76 Z801 76),(R Z7356 u28 28),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u7 Z1992 7),Z3519,(R (R (R Z5391 u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5617 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R Z7512 u24 24) u28 28),Z859,Z859⟩,(R (R Z2131 u106 106) u107 107),Z3632⟩,⟨⟨Z293,(R Z6098 u55 55),Z293,Z293⟩,Z1235,(R Z2501 u104 104),Z3967⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z6832 u24 24),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,(R Z1575 u27 27),(R u121 Z2962 121),Z4439⟩,⟨⟨Z699,Z7006,Z699,Z699⟩,Z1818,Z3337,(R (R (R Z4915 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5697 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z7591 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2316 u46 46) u61 61),Z3691⟩,⟨⟨(R u71 Z325 71),(R Z6434 u44 44),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u91 Z1372 91),Z2640,(R Z4142 u84 84)⟩,⟨⟨(R u76 Z593 76),(R Z6878 u44 44),(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 (R u91 Z3059 91) 121),(R (R Z4515 u38 38) u106 106)⟩,⟨⟨(R u7 Z725 7),(R (R Z7126 u24 24) u52 52),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1866 u104 104),Z3390,(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R (R (R Z7693 u24 24) u28 28) u44 44),Z1104,Z1104⟩,(R Z2347 u125 125),Z3756⟩,⟨⟨(R u71 Z361 71),(R Z6594 u52 52),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z1393 91),(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4267 u90 90)⟩,⟨⟨Z635,(R Z6899 u52 52),Z635,Z635⟩,(R u1 Z1669 1),(R u126 Z3203 126),(R Z4586 u106 106)⟩,⟨⟨(R Z783 u12 12),Z7295,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1959,Z3469,(R Z5285 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5986 u24 24),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z7747 u28 28) u55 55),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2435,Z3858⟩,⟨⟨(R u65 Z428 65),Z6740,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1496 u125 125),(R u117 Z2866 117),(R Z4379 u38 38)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6961 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z1761 u114 114),(R Z3263 u125 125),Z4643⟩,⟨⟨Z811,(R Z7384 u44 44),Z811,Z811⟩,(R u71 Z2019 71),Z3566,(R (R (R Z5407 u50 50) u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5545 u50 50) u106 106) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z7420,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u56 (R u40 Z2038 40) 56),Z3593⟩,⟨⟨Z247,Z6018,Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z7757 u28 28) u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2449 u107 107),Z3863⟩,⟨⟨Z450,(R Z6760 u44 44),Z450,Z450⟩,(R u126 Z1536 126),(R u57 Z2946 57),Z4391⟩,⟨⟨Z681,Z6976,Z681,Z681⟩,Z1779,(R u126 Z3303 126),Z4667⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5638 u50 50) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z7523 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2204,Z3644⟩,⟨⟨(R u7 Z305 7),Z6266,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2506 u104 104),Z4074⟩,⟨⟨(R u76 Z579 76),(R (R Z6844 u28 28) u44 44),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1588,(R u57 Z3019 57),Z4466⟩,⟨⟨Z704,(R Z7026 u55 55),Z704,Z704⟩,Z1846,Z3355,(R (R Z4985 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5736 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z7602,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,Z2325,Z3710⟩,⟨⟨(R u71 Z330 71),(R Z6502 u24 24),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1377 91),Z2646,(R Z4203 u22 22)⟩,⟨⟨(R u76 Z598 76),Z6887,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1643,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z4531 u38 38) u50 50) u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z7167 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1899,Z3427,(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5817 u50 50) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z7705 u24 24),Z1119,Z1119⟩,(R u126 Z2390 126),Z3763⟩,⟨⟨(R u71 Z368 71),(R Z6690 u44 44),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1447,(R u117 Z2761 117),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z646,Z6920,Z646,Z646⟩,(R u65 Z1695 65),Z3211,(R Z4595 u107 107)⟩,⟨⟨(R u76 Z791 76),(R Z7332 u24 24),(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z1975 u118 118),Z3488,(R (R (R Z5334 u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5575 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z7460 u55 55),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u40 (R Z2052 u38 38) 40),Z3613⟩,⟨⟨Z286,Z6050,Z286,Z286⟩,⟨Z1210,(R (R Z7766 u28 28) u52 52),Z1210,Z1210⟩,(R Z2453 u107 107),Z3875⟩,⟨⟨(R u76 Z467 76),(R Z6783 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1553,(R u121 Z2951 121),Z4414⟩,⟨⟨Z686,(R (R Z6991 u24 24) u55 55),Z686,Z686⟩,Z1792,Z3319,(R (R Z4687 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5666 u50 50) u106 106) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),(R Z7561 u44 44),(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z2213 u44 44),Z3651⟩,⟨⟨(R u7 Z317 7),(R Z6342 u52 52),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1280 121),(R u121 (R u117 Z2544 117) 121),(R Z4087 u107 107)⟩,⟨⟨(R u76 Z584 76),Z6856,(R u76 Z584 76),(R u76 Z584 76)⟩,(R u91 Z1592 91),(R u57 Z3030 57),(R Z4478 u107 107)⟩,⟨⟨(R u7 Z713 7),Z7061,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1853,Z3373,(R (R (R Z5015 u50 50) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R Z7636 u24 24),Z1054,Z1054⟩,Z2334,Z3719⟩,⟨⟨Z334,(R (R Z6530 u24 24) u55 55),Z334,Z334⟩,(R u91 Z1384 91),Z2658,(R Z4223 u22 22)⟩,⟨⟨Z621,(R Z6891 u28 28),Z621,Z621⟩,Z1654,Z3116,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R Z7246 u24 24) u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u117 Z1905 117),Z3443,(R (R (R Z5229 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5841 u50 50) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1127 u118 118),(R (R (R Z7728 u24 24) u44 44) u52 52),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2404,Z3789⟩,⟨⟨(R u1 Z398 1),Z6715,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1471 u30 30) u61 61),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R Z4292 u50 50) u90 90) u114 114)⟩,⟨⟨Z651,Z6926,Z651,Z651⟩,(R u65 Z1703 65),Z3254,(R Z4615 u107 107)⟩,⟨⟨Z798,(R Z7346 u24 24),Z798,Z798⟩,(R u40 (R u7 Z1984 7) 40),Z3505,(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5603 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z7485 u44 44) u55 55),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u57 Z2095 57),Z3618⟩,⟨⟨Z290,(R Z6086 u44 44),Z290,Z290⟩,⟨(R Z1232 u120 120),(R Z7827 u44 44),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2481,Z3883⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z6795 u24 24),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z1562,(R u121 Z2956 121),(R Z4431 u106 106)⟩,⟨⟨Z693,(R (R Z6999 u28 28) u52 52),Z693,Z693⟩,(R Z1815 u107 107),Z3327,Z4730⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5687 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u27 27),(R Z7588 u28 28),(R Z943 u27 27),(R Z943 u27 27)⟩,(R (R Z2289 u106 106) u107 107),Z3670⟩,⟨⟨(R u71 Z321 71),(R Z6398 u55 55),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1312 u28 28) u58 58),Z2613,(R (R Z4099 u50 50) u114 114)⟩,⟨⟨(R u76 Z590 76),(R Z6865 u44 44),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1603,(R u121 (R u91 Z3048 91) 121),(R (R Z4492 u50 50) u114 114)⟩,⟨⟨(R u7 Z720 7),(R Z7097 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1860,Z3385,(R (R Z5036 u50 50) u114 114)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5777 u50 50) u106 106) u114 114),Z87,Z87⟩,⟨(R u117 Z1067 117),(R (R Z7689 u24 24) u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2344 u125 125),Z3737⟩,⟨⟨(R u7 Z339 7),(R Z6558 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u91 Z1390 91),Z2665,(R Z4251 u22 22)⟩,⟨⟨Z629,Z6895,Z629,Z629⟩,Z1658,Z3121,(R (R (R Z4568 u50 50) u106 106) u114 114)⟩,⟨⟨Z778,(R Z7274 u44 44),Z778,Z778⟩,Z1919,Z3454,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5970,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z7744 u28 28) u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2420,Z3835⟩,⟨⟨(R u65 Z422 65),Z6732,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1487,(R u117 Z2863 117),(R Z4311 u90 90)⟩,⟨⟨Z657,Z6939,Z657,Z657⟩,Z1751,(R Z3259 u125 125),(R (R Z4627 u50 50) u114 114)⟩,⟨⟨(R u76 Z802 76),(R Z7359 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u7 Z1995 7),Z3524,(R (R (R Z5397 u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z7514 u24 24),Z864,Z864⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3633⟩,⟨⟨Z294,Z6118,Z294,Z294⟩,(R u57 Z1242 57),(R Z2502 u104 104),(R Z4055 u22 22)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z6837 u24 24) u52 52),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,(R u91 Z1580 91),(R u121 Z2963 121),Z4443⟩,⟨⟨Z700,Z7016,Z700,Z700⟩,(R u40 Z1819 40),Z3341,(R (R (R Z4931 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5711 u38 38) u50 50) u106 106) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z7593 u28 28) u44 44),Z973,Z973⟩,(R (R Z2318 u46 46) u61 61),Z3692⟩,⟨⟨(R u71 Z326 71),Z6438,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u91 Z1373 91),Z2642,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z594 76),(R (R Z6879 u44 44) u52 52),(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),Z3071,(R (R Z4519 u38 38) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z7130 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1871,Z3413,(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z7694 u24 24) u28 28),Z1105,Z1105⟩,(R u126 Z2377 126),Z3758⟩,⟨⟨(R u71 Z362 71),Z6602,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 (R u76 Z1426 76) 91),(R (R Z2716 u84 84) u114 114),(R (R Z4271 u38 38) u90 90)⟩,⟨⟨Z637,(R Z6900 u55 55),Z637,Z637⟩,(R u1 Z1672 1),(R u126 Z3205 126),(R Z4587 u106 106)⟩,⟨⟨(R u76 Z785 76),(R Z7297 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1968,Z3470,(R (R (R Z5286 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5990 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z7748 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2437,Z3859⟩,⟨⟨(R u65 Z430 65),Z6741,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1497 u125 125),Z2869,(R Z4382 u106 106)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6965,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z1762 u106 106) u114 114),(R u126 Z3291 126),Z4646⟩,⟨⟨(R u1 Z814 1),(R Z7386 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2021 71),Z3569,Z5513⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5553 u50 50) u107 107) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z7424 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u56 (R u40 Z2047 40) 56),Z3595⟩,⟨⟨(R Z268 u22 22),(R Z6022 u52 52),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1172 71),(R (R Z7763 u28 28) u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2450 u107 107),Z3864⟩,⟨⟨Z459,Z6764,Z459,Z459⟩,(R u126 Z1541 126),(R u57 Z2947 57),Z4394⟩,⟨⟨Z682,Z6979,Z682,Z682⟩,Z1782,(R u126 Z3306 126),Z4670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5641 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z7524 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2207,Z3645⟩,⟨⟨(R u7 Z308 7),(R Z6310 u28 28),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u121 (R u91 Z1276 91) 121),(R u57 Z2521 57),(R Z4079 u38 38)⟩,⟨⟨(R u76 Z580 76),(R Z6845 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1589,(R u57 Z3020 57),Z4467⟩,⟨⟨Z705,(R Z7031 u44 44),Z705,Z705⟩,Z1847,Z3357,(R (R Z4996 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u53 53),(R Z7614 u44 44),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2328,Z3713⟩,⟨⟨(R u71 Z331 71),(R Z6506 u24 24),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 Z1378 91),Z2647,(R (R Z4211 u22 22) u38 38)⟩,⟨⟨Z599,Z6888,Z599,Z599⟩,Z1649,Z3103,(R (R (R Z4532 u38 38) u50 50) u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z7217 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u117 Z1900 117),Z3428,(R (R (R Z5172 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5823 u50 50) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u118 118),(R Z7712 u24 24),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u126 Z2394 126),Z3764⟩,⟨⟨Z387,(R (R Z6694 u44 44) u52 52),Z387,Z387⟩,Z1461,(R u117 Z2764 117),(R Z4283 u90 90)⟩,⟨⟨Z647,(R Z6922 u28 28),Z647,Z647⟩,(R u65 Z1698 65),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z4598 u50 50) u107 107) u114 114)⟩,⟨⟨(R u76 Z795 76),(R Z7333 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R Z1976 u104 104) u118 118),Z3498,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5588 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z7461,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2083,Z3614⟩,⟨⟨Z287,Z6054,Z287,Z287⟩,⟨Z1222,(R Z7799 u44 44),Z1222,Z1222⟩,Z2454,Z3880⟩,⟨⟨(R u76 Z477 76),Z6786,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1555,(R u121 Z2952 121),Z4415⟩,⟨⟨Z687,(R Z6994 u28 28),Z687,Z687⟩,Z1794,Z3323,(R (R Z4688 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5674 u50 50) u107 107) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z7568 u28 28),Z940,Z940⟩,(R u76 Z2286 76),Z3661⟩,⟨⟨(R u71 Z318 71),(R Z6358 u24 24),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1296,(R u121 Z2547 121),Z4091⟩,⟨⟨(R u76 Z585 76),(R Z6859 u44 44),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1594,(R u57 Z3032 57),(R (R Z4489 u50 50) u114 114)⟩,⟨⟨(R u7 Z714 7),(R Z7064 u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1854,Z3375,(R (R (R Z5023 u50 50) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5762 u50 50) u106 106) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1056 117),(R (R Z7641 u24 24) u52 52),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2336,Z3722⟩,⟨⟨(R u7 Z335 7),(R Z6538 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 Z1386 91),Z2660,(R Z4227 u22 22)⟩,⟨⟨Z625,Z6892,Z625,Z625⟩,Z1655,Z3117,(R Z4559 u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z7250 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u117 Z1909 117),Z3449,(R (R (R Z5241 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨Z164,(R (R Z5842 u50 50) u114 114),Z164,Z164⟩,⟨(R Z1128 u118 118),(R Z7735 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2407,Z3823⟩,⟨⟨(R u1 Z402 1),Z6716,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4306 u90 90)⟩,⟨⟨Z652,(R Z6928 u44 44),Z652,Z652⟩,(R u65 Z1704 65),Z3255,(R Z4618 u107 107)⟩,⟨⟨Z799,(R Z7354 u28 28),Z799,Z799⟩,(R u40 (R u7 Z1986 7) 40),Z3512,(R (R (R (R Z5376 u50 50) u90 90) u106 106) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5606 u38 38),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z7488 u52 52) u55 55),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3619⟩,⟨⟨Z291,Z6090,Z291,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z7828 u44 44) u52 52),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2486,Z3885⟩,⟨⟨(R Z515 u12 12),(R Z6808 u28 28),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1563,(R u121 Z2957 121),(R Z4434 u107 107)⟩,⟨⟨Z695,Z7002,Z695,Z695⟩,(R Z1816 u107 107),Z3328,Z4731⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5693 u50 50) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z954 91),(R Z7589 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2295,Z3689⟩,⟨⟨(R u71 Z322 71),(R Z6406 u24 24),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1368 91),Z2629,Z4118⟩,⟨⟨(R u76 Z591 76),Z6866,(R u76 Z591 76),(R u76 Z591 76)⟩,Z1606,(R u121 Z3055 121),Z4506⟩,⟨⟨(R u7 Z722 7),Z7104,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1864,Z3386,(R (R Z5045 u50 50) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5778 u50 50) u106 106) u114 114),Z88,Z88⟩,⟨Z1070,(R (R Z7690 u24 24) u28 28),Z1070,Z1070⟩,(R Z2345 u125 125),Z3739⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z6562 u28 28) u52 52),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,(R u91 Z1391 91),Z2700,(R Z4263 u90 90)⟩,⟨⟨Z631,(R Z6897 u44 44),Z631,Z631⟩,(R u1 Z1663 1),(R u126 Z3200 126),(R Z4582 u106 106)⟩,⟨⟨(R Z779 u12 12),(R Z7276 u52 52),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1955,Z3456,(R (R (R (R Z5271 u22 22) u50 50) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5978,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z7745 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2430,Z3837⟩,⟨⟨(R u65 Z424 65),Z6733,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1490,(R u117 Z2864 117),Z4371⟩,⟨⟨Z663,(R Z6942 u44 44),Z663,Z663⟩,(R (R Z1759 u106 106) u114 114),(R Z3260 u125 125),(R (R Z4628 u50 50) u114 114)⟩,⟨⟨(R u76 Z803 76),(R (R Z7361 u28 28) u55 55),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u71 Z2016 71),Z3563,(R (R (R Z5403 u50 50) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5625,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,(R Z7515 u24 24),Z866,Z866⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3635⟩,⟨⟨Z295,Z6122,Z295,Z295⟩,(R u57 Z1244 57),Z2503,(R Z4059 u90 90)⟩,⟨⟨(R u76 Z573 76),(R Z6840 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1583,(R (R u121 Z2964 121) u125 125),(R (R Z4446 u50 50) u114 114)⟩,⟨⟨Z701,(R Z7018 u44 44),Z701,Z701⟩,Z1822,Z3351,(R (R (R Z4946 u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5719 u38 38) u50 50) u107 107) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z7594 u28 28),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,(R (R Z2319 u46 46) u61 61),Z3696⟩,⟨⟨(R u71 Z327 71),(R Z6442 u52 52),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u91 Z1374 91),Z2643,(R (R (R Z4166 u50 50) u84 84) u114 114)⟩,⟨⟨(R u76 Z595 76),Z6884,(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4523 u38 38)⟩,⟨⟨(R u71 Z736 71),(R (R Z7135 u28 28) u52 52),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1894 u38 38) u53 53),Z3422,(R (R (R Z5121 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R (R Z7695 u24 24) u28 28) u52 52),Z1108,Z1108⟩,(R u126 Z2382 126),Z3759⟩,⟨⟨(R u71 Z363 71),(R Z6622 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1427 91),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z638,Z6905,Z638,Z638⟩,(R u65 Z1689 65),(R u126 Z3206 126),(R Z4590 u107 107)⟩,⟨⟨Z787,Z7300,Z787,Z787⟩,(R (R Z1971 u104 104) u118 118),Z3471,(R (R (R Z5292 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5994,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z7750 u28 28) u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2441,Z3860⟩,⟨⟨(R u65 Z431 65),(R Z6744 u44 44),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1498 u125 125),(R Z2876 u120 120),(R Z4383 u106 106)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6972 u28 28),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z1763 u106 106) u114 114),(R u126 Z3293 126),Z4647⟩,⟨⟨(R u1 Z817 1),(R Z7396 u55 55),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2022 71),Z3570,(R (R Z5515 u50 50) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17999 ok17999)
