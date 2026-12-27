import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401224) (lf 8781623047872106397734) (lf 90117)) (node (lf 30239321546787) (lf 102261024309300) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839151123) (lf 1130534357749841932) (lf 5839151123) (lf 5839151123)) (node (lf 3211535) (lf 7231979435594699227144) (lf 3211535) (lf 3211535))) (node (node (lf 614411) (lf 85766739230748) (lf 972881979425620030) (lf 614411)) (node (lf 35737416605737) (lf 9150539923744552026166) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810645) (lf 1130534358689366042) (lf 1810645) (lf 1810645)) (node (lf 3244351) (lf 7305703363693911605260) (lf 3244351) (lf 3244351))) (node (node (lf 10256632915856606773254) (lf 1053936877918584872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126003273486450842) (lf 126456722931776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925227) (lf 134704671424600) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 7969885233938512265236) (lf 3391851) (lf 3391851))) (node (node (lf 103914654638235) (lf 94564040212524) (lf 103914654638235) (lf 103914654638235)) (node (lf 8338874188302428700867) (lf 15301640288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023543) (lf 8781316786604770230280) (lf 2023543) (lf 2023543)) (node (lf 9060483112) (lf 891797393312661530) (lf 9060483112) (lf 9060483112)))) (node (node (node (lf 1597573) (lf 126452897726550) (lf 882806693846089776) (lf 1597573)) (node (lf 3288670247) (lf 116554004594740) (lf 3288670247) (lf 3288670247)) (node (lf 9003002018649834406036) (lf 1103489670777962516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162395) (lf 1044946173351772168) (lf 3162395) (lf 3162395))) (node (node (lf 253963) (lf 8412553052910864777244) (lf 127556637147206) (lf 253963)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (node (lf 7181492323) (lf 134705744969760) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 828744804740546580) (lf 3211591) (lf 3211591))) (node (node (lf 12416376969) (lf 100062001020968) (lf 12416376969) (lf 12416376969)) (node (lf 11732417495893667069982) (lf 136347495694408) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7315693613) (lf 1103490773510832196) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 7231844335302459260950) (lf 3424633) (lf 3424633))) (node (node (lf 2214846487) (lf 7822257251347178405932) (lf 2214846487) (lf 2214846487)) (node (lf 56629748359235) (lf 1103458883646619656) (lf 56629748359235) (lf 56629748359235)) (node (lf 136905775456441) (lf 7231817306008113594376) (lf 136905775456441) (lf 136905775456441)) (node (lf 1035922481624170540) (lf 891800691847544864) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 4630618117) (lf 1035953267681312868) (lf 8781623053369664536624) (lf 4630618117)) (node (lf 7315234859) (lf 125351037239348) (lf 7315234859) (lf 7315234859)) (node (lf 53332287348821) (lf 138001058545686) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173))) (node (node (lf 3288604689) (lf 1035913683047874588) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 1053944574500356154) (lf 65424633159703) (lf 65424633159703)) (node (lf 128108474425541) (lf 138004279902246) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391829) (lf 828753600833699860) (lf 3391829) (lf 3391829))) (node (node (lf 972878684649324680) (lf 12885426216) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1441187619047604256) (lf 14227865684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 974931) (lf 1130534361910591562) (lf 974931) (lf 974931)) (node (lf 9060024331) (lf 7969786155846221561878) (lf 9060024331) (lf 9060024331))) (node (node (lf 1318945) (lf 8486457131592242069548) (lf 1318945) (lf 1318945)) (node (lf 1477229061188665412) (lf 1130512367248523272) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2056413) (lf 747672307753074696) (lf 2056413) (lf 2056413)) (node (lf 125351036878859) (lf 972865486751203360) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 1237127) (lf 1026906483658653724) (lf 1071965575314260038) (lf 1237127)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 51133398278219) (lf 1130491477735243802) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244337) (lf 6493974566855176880140) (lf 3244337) (lf 3244337))) (node (node (lf 1220629) (lf 10469720092) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 954868679890862144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805324288199) (lf 1130511270421233712) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759242) (lf 128649974726696) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4765294659) (lf 15435874390) (lf 4765294659) (lf 4765294659)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635)) (node (lf 1026906486007955484) (lf 1044942875756363798) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 15235080355) (lf 11543511084) (lf 15235080355) (lf 15235080355)) (node (lf 13624713357) (lf 1130488178260787212) (lf 13624713357) (lf 13624713357)) (node (lf 3326211) (lf 828759097586614280) (lf 3326211) (lf 3326211)) (node (lf 102260353220619) (lf 127555698212902) (lf 102260353220619) (lf 102260353220619))))) (node (node (node (node (lf 548871) (lf 1105992) (lf 891809487940616234) (lf 548871)) (node (lf 56628540137507) (lf 954868679756480564) (lf 56628540137507) (lf 56628540137507)) (node (lf 1744981) (lf 1130488178797658132) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 855758702299824136) (lf 3326223) (lf 3326223))) (node (node (lf 1155085) (lf 85768349843484) (lf 7969885260326791331908) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1116992771199778870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12913153249393756454942) (lf 137999447048224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375425) (lf 891813890684928012) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546408279781031942) (lf 105557411659816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107357) (lf 116554675683400) (lf 12685107357) (lf 12685107357)) (node (lf 61030076801099) (lf 16443572408) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244399) (lf 7969903248337021779988) (lf 3244399) (lf 3244399))) (node (node (lf 103914654638229) (lf 1053936877918650412) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953868501719538221060) (lf 16643981408) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798679) (lf 675614713715015688) (lf 7986798679) (lf 7986798679)) (node (lf 128652189450280) (lf 909828290133966874) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 1597575) (lf 6443188235) (lf 1071957878195994672) (lf 1597575)) (node (lf 1333091880732508168) (lf 1117009263874179124) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 52232775721031) (lf 134705744871444) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 8781623031379431981064) (lf 3293467) (lf 3293467))) (node (node (lf 81605370723245044590002182) (lf 864776895194464284) (lf 1071975465952723032) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8633941019886220738618) (lf 12282388627) (lf 12282388627)) (node (lf 15369789603) (lf 1130500274633703462) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 1044917586854330388) (lf 3342663) (lf 3342663))) (node (node (lf 12416458901) (lf 12214255656) (lf 12416458901) (lf 12416458901)) (node (lf 105015911309471) (lf 15435874376) (lf 105015911309471) (lf 105015911309471)) (node (lf 1648378493627121710) (lf 138004280148036) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3539321) (lf 6494001593950499291158) (lf 3539321) (lf 3539321))) (node (node (lf 4228112411) (lf 9150422824656682041388) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1130485978969063432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1121531563521933496) (lf 6125039683181291503624) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 11543085067) (lf 891813892027105312) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 972881985465417790) (lf 9463472261)) (node (lf 7315234829) (lf 786484) (lf 7315234829) (lf 7315234829)) (node (lf 66526963769431) (lf 1130511268676403222) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 8781316788803793485836) (lf 3227943) (lf 3227943))) (node (node (lf 5570207763) (lf 8486457122796149047324) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 12483035194) (lf 101717107957927) (lf 101717107957927)) (node (lf 134155989721284) (lf 138001460477994) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359063) (lf 747678908312502292) (lf 3359063) (lf 3359063))) (node (node (lf 32437539397651) (lf 116554004594728) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421857) (lf 9150621005030519259220) (lf 106115691421857) (lf 106115691421857)) (node (lf 1007667) (lf 1130534362850115672) (lf 1007667) (lf 1007667)) (node (lf 774704900767711243) (lf 909828289865531414) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 10625612834976808796176) (lf 94564040491052) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979639883) (lf 1103500665089097736) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810621) (lf 7231871349203642138632) (lf 1810621) (lf 1810621)) (node (lf 1138740) (lf 1071947978161602598) (lf 1138740) (lf 1138740)))) (node (node (node (lf 40134925950981) (lf 6715389547731715719196) (lf 118759604600920) (lf 40134925950981)) (node (lf 7449468967) (lf 8412580088802280210486) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1130500273828397082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 1044923083875680268) (lf 3391797) (lf 3391797))) (node (node (lf 10182836931262867980292) (lf 10469769244) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 8634031095177303195712) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 1103500667773452336) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 882806691967041556) (lf 3490145) (lf 3490145))) (node (node (lf 18143888236565) (lf 786472) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 128649974775898) (lf 5570617411) (lf 5570617411)) (node (lf 2056371) (lf 630578720930889736) (lf 2056371) (lf 2056371)) (node (lf 1116978478555529244) (lf 1044943975268007958) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 3557138467) (lf 126455380754476) (lf 3557138467) (lf 3557138467)) (node (lf 120959836651660) (lf 1130500272888872972) (lf 120959836651660) (lf 120959836651660)) (node (lf 3383707) (lf 7453277314084833198088) (lf 3383707) (lf 3383707)) (node (lf 1053944574500093959) (lf 7453367402570055188518) (lf 1053944574500093959) (lf 1053944574500093959))))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 12348801066) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1026926274868150324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 102762974726248130400632900) (lf 1130494775867523092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3277077) (lf 7453367386077380771848) (lf 3277077) (lf 3277077))) (node (node (lf 10537246853) (lf 7822239228152575868956) (lf 1044953873959813188) (lf 10537246853)) (node (lf 12953460911) (lf 1026920777310273590) (lf 12953460911) (lf 12953460911)) (node (lf 53332555800609) (lf 1103486373048336416) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522881) (lf 1044942875085275148) (lf 3522881) (lf 3522881))) (node (node (lf 819742003734659206) (lf 6442876968) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864795044787617948) (lf 6443155528) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 109412288176133265261609034) (lf 1130512370872401982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 1044953870738587668) (lf 3482023) (lf 3482023))) (node (node (lf 6936696433977169445004) (lf 7822239236948668891180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15369543875) (lf 128658296356966) (lf 15369543875) (lf 15369543875)) (node (lf 16712130743) (lf 7305586267904576503816) (lf 16712130743) (lf 16712130743)) (node (lf 1138728) (lf 7969885237237047148570) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1597603) (lf 136348502523994) (lf 1044942877501194288) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 125351037157428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641470487) (lf 1103469879702585366) (lf 52232641470487) (lf 52232641470487)) (node (lf 3440925) (lf 5903624713299868942348) (lf 3440925) (lf 3440925))) (node (node (lf 1433735) (lf 864776896805077020) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703188) (lf 8634031091878768312378) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772442819) (lf 1130507971215212582) (lf 15772442819) (lf 15772442819)) (node (lf 3162443) (lf 6125039689778361270292) (lf 3162443) (lf 3162443))) (node (node (lf 14564139157) (lf 102261024309288) (lf 14564139157) (lf 14564139157)) (node (lf 864796144299262110) (lf 1026937269984608340) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407344877742) (lf 138001997611078) (lf 131407344877742) (lf 131407344877742)) (node (lf 3391869) (lf 7969741119849947774998) (lf 3391869) (lf 3391869))) (node (node (lf 6375858207) (lf 8412580083304722071596) (lf 6375858207) (lf 6375858207)) (node (lf 126457193447558) (lf 1130494775062216712) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007723) (lf 7010483398720960593928) (lf 1007723) (lf 1007723)) (node (lf 116553870114827) (lf 7305793446681575456800) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 972885284000301124) (lf 13221601413)) (node (lf 103365905588364) (lf 15435874356) (lf 103365905588364) (lf 103365905588364)) (node (lf 66526426865737) (lf 1103500666028621846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522857) (lf 7305586270103599759372) (lf 3522857) (lf 3522857))) (node (node (lf 10134659219) (lf 85768350122012) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 128655343566906) (lf 101717107859607) (lf 101717107859607)) (node (lf 13208400238163494748198) (lf 134704670638122) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277145) (lf 101165002211348) (lf 3277145) (lf 3277145))) (node (node (lf 50031738707987) (lf 1035944469373550632) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 128649974726742) (lf 106115557171377) (lf 106115557171377)) (node (lf 111830139851395718072385586) (lf 5460866824533992112136) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 837755301926486044) (lf 1071957876451164182) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 12953329823) (lf 94564443177004) (lf 12953329823) (lf 12953329823)) (node (lf 12175328519692063694858) (lf 134705744773128) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 3195139) (lf 747672311242735624) (lf 3195139) (lf 3195139)) (node (lf 100064618610742) (lf 7969786164642314584102) (lf 100064618610742) (lf 100064618610742)))) (node (node (node (lf 79791760605864921497911300) (lf 774704903854850076) (lf 130854232637534) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 100061330079798) (lf 16040468655) (lf 16040468655)) (node (lf 1810525) (lf 1130511268944838682) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 7305658327697637818380) (lf 3359031) (lf 3359031))) (node (node (lf 14295408787) (lf 126454307012636) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 12885606464) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076843046387410583718) (lf 1130534360165761072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 127555698065428) (lf 3391845) (lf 3391845))) (node (node (lf 18143888187405) (lf 15435874344) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1117018059967332442) (lf 13356277955) (lf 13356277955)) (node (lf 9224480056518695862450) (lf 6124985639985762959368) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9060122664) (lf 8781623039076013375510) (lf 9060122664) (lf 9060122664))) (node (node (lf 3557105669) (lf 954863182198259764) (lf 3557105669) (lf 3557105669)) (node (lf 6375989319) (lf 1130511268005314572) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 855785093397463048) (lf 3260681) (lf 3260681)) (node (lf 12483387450) (lf 7969885243834116915238) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 1106053) (lf 14227767307) (lf 972886377069330474) (lf 1106053)) (node (lf 1035923583015338118) (lf 6443040820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 134702523645972) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 7969885227341442498568) (lf 3227927) (lf 3227927))) (node (node (lf 139271) (lf 8412535038512355262492) (lf 1044946177512521798) (lf 139271)) (node (lf 3691421747) (lf 8634103147273783115830) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401323098144) (lf 1130512368859136032) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260741) (lf 1044953870201716748) (lf 3260741) (lf 3260741))) (node (node (lf 14563860629) (lf 426024) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244511) (lf 6443188296) (lf 35738356244511) (lf 35738356244511)) (node (lf 137454927306954) (lf 138001460740158) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506547) (lf 7231817313704694988822) (lf 3506547) (lf 3506547))) (node (node (lf 8117414155484147122316) (lf 8486322023603420708908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 137999850315814) (lf 125908377182341) (lf 125908377182341)) (node (lf 206716307161204) (lf 1044917586049024008) (lf 206716307161204) (lf 206716307161204)) (node (lf 94564040146951) (lf 7231871362397781671968) (lf 94564040146951) (lf 94564040146951)))) (node (node (node (lf 73733) (lf 126452897726560) (lf 891809489551409200) (lf 73733)) (node (lf 1417261) (lf 6443188276) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 137998775959574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1026922976333447226) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693667) (lf 1130512369261789222) (lf 7315693667) (lf 7315693667)) (node (lf 3293515) (lf 7453205263087864905748) (lf 3293515) (lf 3293515))) (node (node (lf 14564139145) (lf 12482723880) (lf 14564139145) (lf 14564139145)) (node (lf 35738356162593) (lf 1026937269984690260) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908913) (lf 1103500669518282826) (lf 1908913) (lf 1908913)) (node (lf 3506557) (lf 882787994900447254) (lf 3506557) (lf 3506557))) (node (node (lf 10671579287) (lf 1053936877918814252) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 134702523547656) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056379) (lf 7969714090555602108424) (lf 2056379) (lf 2056379)) (node (lf 9328869428) (lf 8781532972581023940640) (lf 9328869428) (lf 9328869428)))) (node (node (node (lf 188423) (lf 837755296490520604) (lf 909835988728627270) (lf 188423)) (node (lf 3288719403) (lf 837769592691966006) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 138004279771158) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 693631311247785996) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 1116978477548617756) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 105559559307328) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108608643239) (lf 138004682096682) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490139) (lf 127553281277972) (lf 3490139) (lf 3490139))) (node (node (lf 85232590957989897410068490) (lf 6040502312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118368) (lf 136347495694422) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007251) (lf 6124949611188743929864) (lf 2007251) (lf 2007251)) (node (lf 85767678558219) (lf 1044939577221431318) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 319523) (lf 11543461932) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 1103463281961631756) (lf 1663173) (lf 1663173)) (node (lf 3260675) (lf 101164196904968) (lf 3260675) (lf 3260675)) (node (lf 12214919222) (lf 891813892429758502) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1138699) (lf 8633850931400998748188) (lf 1044942878440718398) (lf 1138699)) (node (lf 1071961176731410598) (lf 12214403126) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510321749) (lf 1130522264061280282) (lf 6510321749) (lf 6510321749)) (node (lf 3359035) (lf 909804095509184524) (lf 3359035) (lf 3359035))) (node (node (lf 14295408773) (lf 837764092583575592) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559963) (lf 1053947873035288640) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904835916005) (lf 134703463465030) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 7969876226739257507860) (lf 3539301) (lf 3539301))) (node (node (lf 10478164980977407000588) (lf 837764092583641132) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161600707) (lf 15704342618) (lf 14161600707) (lf 14161600707)) (node (lf 958517) (lf 7453151213295266594824) (lf 958517) (lf 958517)) (node (lf 116557292929064) (lf 7305631313796454940698) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 10773348923201055637508) (lf 12214255668) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5839167571) (lf 1103500665357533196) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 972878683709308936) (lf 3244301) (lf 3244301)) (node (lf 1116998269764829248) (lf 1044946175365038118) (lf 1116998269764829248) (lf 1116998269764829248)))))) (node (node (node (node (node (lf 155653) (lf 9060483144) (lf 127554489663526) (lf 155653)) (node (lf 30239724216359) (lf 1026922976333217844) (lf 30239724216359) (lf 30239724216359)) (node (lf 102157552558725185994768402) (lf 1103464382010146836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3244303) (lf 7305766411889671651336) (lf 3244303) (lf 3244303))) (node (node (lf 1155211) (lf 954848888547082268) (lf 1044953873557159998) (lf 1155211)) (node (lf 26941055115281) (lf 116560447045686) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832803997) (lf 1103473178908606496) (lf 14832803997) (lf 14832803997)) (node (lf 3277119) (lf 7969786150348663422988) (lf 3277119) (lf 3277119))) (node (node (lf 10256777031044682629126) (lf 1116987273641295912) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998078618) (lf 128655746220096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61030211084363) (lf 138003206307928) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441003) (lf 891794096388620308) (lf 3441003) (lf 3441003))) (node (node (lf 86322065875085) (lf 94564442865708) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1117019159478976608) (lf 1613893) (lf 1613893)) (node (lf 8121147495) (lf 5682272789415183171592) (lf 8121147495) (lf 8121147495)) (node (lf 125353386082344) (lf 909811792090578970) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 1138823) (lf 136348502523990) (lf 891813893100847152) (lf 1138823)) (node (lf 2751782921) (lf 116554675683380) (lf 2751782921) (lf 2751782921)) (node (lf 9002984002601856041108) (lf 1130514567077117972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 8781559980984648679432) (lf 3195163) (lf 3195163))) (node (node (lf 385055) (lf 8633913981795782049820) (lf 1071984267951456326) (lf 385055)) (node (lf 3691405347) (lf 864793387868880954) (lf 3691405347) (lf 3691405347)) (node (lf 15504023779) (lf 138004279853088) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 7231799298206673846292) (lf 3227975) (lf 3227975))) (node (node (lf 14563860617) (lf 1026920777309929512) (lf 14563860617) (lf 14563860617)) (node (lf 11732412989545260630046) (lf 786504) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1957999) (lf 1103500669115629636) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7305631311597431685142) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 837764094731173932) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 1130480481410842632) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905775325369) (lf 7305604282303086018568) (lf 136905775325369) (lf 136905775325369)) (node (lf 1053936879865249836) (lf 7231916398394055458848) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 172037) (lf 15301927012) (lf 882809992917844030) (lf 172037)) (node (lf 3288702989) (lf 126450683084852) (lf 3288702989) (lf 3288702989)) (node (lf 48934106603593) (lf 1103486372377247766) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 7969660049559096819724) (lf 3227941) (lf 3227941))) (node (node (lf 1204243) (lf 1116978477548503068) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 12482986042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1099005867797004484) (lf 1130534359494672422) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424597) (lf 7231871355800711905300) (lf 3424597) (lf 3424597))) (node (node (lf 972878685320429704) (lf 6443040808) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926222913568) (lf 8634103163766457532500) (lf 175926222913568) (lf 175926222913568)) (node (lf 974899) (lf 134704670687320) (lf 974899) (lf 974899)) (node (lf 9060401163) (lf 792716004097916950) (lf 9060401163) (lf 9060401163))) (node (node (lf 53330676293663) (lf 8634031084182186917932) (lf 53330676293663) (lf 53330676293663)) (node (lf 1477229061188665352) (lf 1103492968507588616) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2056381) (lf 6494001586253917896712) (lf 2056381) (lf 2056381)) (node (lf 126452897726516) (lf 1071984265401319456) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1368199) (lf 1053928081825529884) (lf 972888582535184458) (lf 1368199)) (node (lf 4228243499) (lf 864791188845625398) (lf 4228243499) (lf 4228243499)) (node (lf 51133398278171) (lf 1103473178505953306) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260721) (lf 7010483400919983849484) (lf 3260721) (lf 3260721))) (node (node (lf 29139004465171) (lf 1035913683048071196) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 954868680561950784) (lf 12953526455) (lf 12953526455)) (node (lf 135805324288167) (lf 1103490772168654896) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375457) (lf 7969786154746709934100) (lf 3375457) (lf 3375457))) (node (node (lf 837755303000948874) (lf 737320) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033730115) (lf 15704342614) (lf 5033730115) (lf 5033730115)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603)) (node (lf 1026906483658555403) (lf 8781532967083465801750) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 124256760676515) (lf 8634103141776224976940) (lf 124256760676515) (lf 124256760676515)) (node (lf 1810629) (lf 1130491476795719692) (lf 1810629) (lf 1810629)) (node (lf 3449251) (lf 7010555456314998652936) (lf 3449251) (lf 3449251)) (node (lf 102260621656075) (lf 1071957877524906022) (lf 102260621656075) (lf 102260621656075))))) (node (node (node (node (lf 155659) (lf 589835) (lf 972874282441244714) (lf 155659)) (node (lf 88858040197222780681601030) (lf 105558888153140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132995625029) (lf 1103469879568367636) (lf 51132995625029) (lf 51132995625029)) (node (lf 3178773) (lf 1044939576281907208) (lf 3178773) (lf 3178773))) (node (node (lf 80999653353768227677749252) (lf 1026906483658752028) (lf 1044943978355015748) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 12214517814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913148743045081579550) (lf 1130500274231050272) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408193) (lf 127555697999884) (lf 3408193) (lf 3408193))) (node (node (lf 10671546515) (lf 116553870114856) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 1035944469373550664) (lf 12953559213) (lf 12953559213)) (node (lf 61030076801067) (lf 16846225592) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 1044946174157078548) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 1116987273641361452) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 126459138850916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798647) (lf 6493929528659879837704) (lf 7986798647) (lf 7986798647)) (node (lf 136348502523944) (lf 7305793443383040573466) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1204363) (lf 125351037190155) (lf 7305793455477668479024) (lf 1204363)) (node (lf 58827831877675) (lf 14227767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775720983) (lf 1130534358286712852) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326235) (lf 1071984263790706696) (lf 3326235) (lf 3326235))) (node (node (lf 1302667) (lf 7822284264148849655836) (lf 1071984269159415896) (lf 1302667)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 15772475619) (lf 134702523793446) (lf 15772475619) (lf 15772475619)) (node (lf 3408201) (lf 8781325800401094754324) (lf 3408201) (lf 3408201))) (node (node (lf 14563942549) (lf 864793387331960872) (lf 14563942549) (lf 14563942549)) (node (lf 7084410014100092207262) (lf 15704342600) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1648378493358686254) (lf 1130534361507938372) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 102266124582956) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1130488177992351752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1121531563521802424) (lf 720650709988802568) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 100064618266676) (lf 972878685319921696) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 10000343173) (lf 15704580202) (lf 127556101013566) (lf 10000343173)) (node (lf 103915728511117) (lf 1053967664244621364) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882121) (lf 1103490770423824406) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 5903633720499123699724) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 8634031075386093895708) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892455) (lf 138001863180330) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 1044926382947483668) (lf 3424599) (lf 3424599))) (node (node (lf 50029725442067) (lf 116554273030184) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 126458065109076) (lf 106115691389105) (lf 106115691389105)) (node (lf 811091) (lf 16846225502) (lf 811091) (lf 811091)) (node (lf 774704907143184412) (lf 972878684648833046) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10625756950164884652048) (lf 1026915279752052780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979607107) (lf 972852294557827080) (lf 58829979607107) (lf 58829979607107)) (node (lf 137455329837244) (lf 7305658325498614562824) (lf 137455329837244) (lf 137455329837244)) (node (lf 100064618414134) (lf 828759099599880230) (lf 100064618414134) (lf 100064618414134)))) (node (node (node (lf 40134926016521) (lf 6862963500321660567580) (lf 127557845844056) (lf 40134926016521)) (node (lf 7449600047) (lf 8486367065097252634678) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961290) (lf 134702523695130) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3424565) (lf 6494001588452941152268) (lf 3424565) (lf 3424565))) (node (node (lf 10182981046450943836164) (lf 8634103132980131954716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 116561118134336) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870068535266394310) (lf 1130522265537675312) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 891813891221798932) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 1053967664244621352) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 136347495694426) (lf 6644359235) (lf 6644359235)) (node (lf 1859795) (lf 1044912088490803208) (lf 1859795) (lf 1859795)) (node (lf 10469212171) (lf 7969903249436533407766) (lf 10469212171) (lf 10469212171))) (node (node (lf 6778429475) (lf 128654404042796) (lf 6778429475) (lf 6778429475)) (node (lf 5302214727) (lf 134702523580428) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7969786148149640167432) (lf 3178761) (lf 3178761)) (node (lf 1053944574500093963) (lf 7969876236634862157862) (lf 1053944574500093963) (lf 1053944574500093963))))) (node (node (node (node (lf 548883) (lf 1035944471588290644) (lf 15570763818) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1035933474257109044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400632852) (lf 134700106858516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293461) (lf 7969876220142187741192) (lf 3293461) (lf 3293461))) (node (node (lf 11610988677) (lf 819740899860201500) (lf 8781623064364780814404) (lf 11610988677)) (node (lf 12953460909) (lf 1035927976699232310) (lf 12953460909) (lf 12953460909)) (node (lf 1585320401457348696) (lf 1130507970812559392) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 7969885229540465754124) (lf 3547567) (lf 3547567))) (node (node (lf 10805764245) (lf 126450682724392) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 125351037157448) (lf 1564735) (lf 1564735)) (node (lf 109412288167125515646877738) (lf 1130514569895690302) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359091) (lf 8781623037976501747732) (lf 3359091) (lf 3359091))) (node (node (lf 8117288054694580748428) (lf 819749695953223724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369674949) (lf 136354877866086) (lf 15369674949) (lf 15369674949)) (node (lf 16577781943) (lf 7453160220494521352200) (lf 16577781943) (lf 16577781943)) (node (lf 94561490010123) (lf 972862188216320026) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 7158066364012550996100) (lf 737291) (lf 8781532981377116962864) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 128649974693940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65427317907527) (lf 1130491477466808342) (lf 65427317907527) (lf 65427317907527)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077))) (node (node (lf 1433759) (lf 8412580074508629049372) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 9150539925943575281722) (lf 1499191) (lf 1499191)) (node (lf 15772442787) (lf 1103489671985922086) (lf 15772442787) (lf 15772442787)) (node (lf 3195211) (lf 720657307058569236) (lf 3195211) (lf 3195211))) (node (node (lf 12416458889) (lf 1026922976333217832) (lf 12416458889) (lf 12416458889)) (node (lf 864796144030826654) (lf 1117009263874195540) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1958121) (lf 134705745281094) (lf 1958121) (lf 1958121)) (node (lf 3416479) (lf 747680007824130070) (lf 3416479) (lf 3416479))) (node (node (lf 10805829787) (lf 8486367059599694495788) (lf 10805829787) (lf 10805829787)) (node (lf 126457193447558) (lf 137997836435464) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007707) (lf 7231844327605877866504) (lf 1007707) (lf 1007707)) (node (lf 9060401204) (lf 7453367399271520305184) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 13221666949) (lf 774704900767809564) (lf 107764488323140) (lf 13221666949)) (node (lf 12617883788) (lf 15704342580) (lf 12617883788) (lf 12617883788)) (node (lf 66526963769417) (lf 134700241502230) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 7969669056758351577100) (lf 3162411) (lf 3162411))) (node (node (lf 10403094675) (lf 1026906483659030556) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 136351925076026) (lf 135802102669479) (lf 135802102669479)) (node (lf 13208400242012120989734) (lf 16845094954) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359067) (lf 882786895388819476) (lf 3359067) (lf 3359067))) (node (node (lf 85231410240267290920763402) (lf 1053958868151468072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171361) (lf 737366) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023669) (lf 5534653800828964536328) (lf 2023669) (lf 2023669)) (node (lf 954848891969896476) (lf 7305766419586253045782) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 12953329821) (lf 1026915279752085548) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 138004279656456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3219847) (lf 1044926382142177288) (lf 3219847) (lf 3219847)) (node (lf 1026920777309929483) (lf 1044931881713664038) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 9740205152082650513412) (lf 774704904257503260) (lf 130857454469230) (lf 9740205152082650513412)) (node (lf 12819226791) (lf 100062001168438) (lf 12819226791) (lf 12819226791)) (node (lf 6510321755) (lf 1130512368456482842) (lf 6510321755) (lf 6510321755)) (node (lf 3408183) (lf 7453232280287582666764) (lf 3408183) (lf 3408183))) (node (node (lf 117108525670547) (lf 128653330300956) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909034) (lf 1053947873035239488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266164902) (lf 134702926594110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 1071957876316946452) (lf 3424613) (lf 3424613))) (node (node (lf 51129505521685) (lf 15704342568) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624713411) (lf 15301640282) (lf 13624713411) (lf 13624713411)) (node (lf 991349) (lf 6493920521460625080328) (lf 991349) (lf 991349)) (node (lf 100064618266664) (lf 6125039693076896153626) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 6778429481) (lf 100061598367796) (lf 6778429481) (lf 6778429481)) (node (lf 7449731143) (lf 1103490769752735756) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 882806691161735176) (lf 3293449) (lf 3293449)) (node (lf 954868679756480523) (lf 891803991993270310) (lf 954868679756480523) (lf 954868679756480523))))) (node (node (node (node (lf 1138821) (lf 9060434006) (lf 118753564753962) (lf 1138821)) (node (lf 1035927981061849222) (lf 126450682888244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 138001058529300) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 891787499318853640) (lf 3277079) (lf 3277079))) (node (node (lf 253969) (lf 8486322014807327686684) (lf 972886377472131142) (lf 253969)) (node (lf 3959857203) (lf 125356540198966) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 1130514567882424352) (lf 1859683) (lf 1859683)) (node (lf 3293509) (lf 127552744833036) (lf 3293509) (lf 3293509))) (node (node (lf 10805764233) (lf 837769590141796392) (lf 10805764233) (lf 10805764233)) (node (lf 35738356211759) (lf 737352) (lf 35738356211759) (lf 35738356211759)) (node (lf 137454725906634) (lf 134705745215550) (lf 137454725906634) (lf 137454725906634)) (node (lf 3252619) (lf 7305604289999667413014) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615890572) (lf 8633895976193365557292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 16845283370) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1693419988264583256) (lf 8781325793804024987656) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 94564040146955) (lf 7305658338692754096160) (lf 94564040146955) (lf 94564040146955)))) (node (node (node (lf 4630585349) (lf 136348502524000) (lf 7969903263730184568880) (lf 4630585349)) (node (lf 3288703019) (lf 128649974726708) (lf 3288703019) (lf 3288703019)) (node (lf 103367511432038939215151126) (lf 1103478675795738646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244321) (lf 7010429357724455305228) (lf 3244321) (lf 3244321))) (node (node (lf 3288473613) (lf 954848888547246108) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1116994970223034426) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806341) (lf 1130514568285077542) (lf 6778806341) (lf 6778806341)) (node (lf 3342667) (lf 8781370836397368541204) (lf 3342667) (lf 3342667))) (node (node (lf 828750302433935496) (lf 105558888153128) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1441187619047604256) (lf 1035944469373648980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15973810352) (lf 138002266046538) (lf 15973810352) (lf 15973810352)) (node (lf 3539325) (lf 828759098526138390) (lf 3539325) (lf 3539325))) (node (node (lf 12819095707) (lf 1116987273641525292) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 138001058430984) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007725) (lf 720650713478463496) (lf 1007725) (lf 1007725)) (node (lf 9060483124) (lf 7969885240535582031904) (lf 9060483124) (lf 9060483124)))) (node (node (node (lf 319495) (lf 954848888546983964) (lf 972886383511928902) (lf 319495)) (node (lf 3288719399) (lf 8412553067204515938358) (lf 3288719399) (lf 3288719399)) (node (lf 16644776148) (lf 1103512760656707606) (lf 16644776148) (lf 16644776148)) (node (lf 3326251) (lf 7010456379322219577356) (lf 3326251) (lf 3326251))) (node (node (lf 12013723795) (lf 10469687324) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1035933474257174592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135805726957799) (lf 138001058758704) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539291) (lf 828759098391920660) (lf 3539291) (lf 3539291))) (node (node (lf 102814874558611) (lf 6443155496) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194305052832) (lf 786518) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2007219) (lf 630578717441228808) (lf 2007219) (lf 2007219)) (node (lf 85770967400476) (lf 7305793441184017317910) (lf 85770967400476) (lf 85770967400476))) (node (node (lf 352291) (lf 1026915279752134700) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 666609718919331852) (lf 1810635) (lf 1810635)) (node (lf 3285391) (lf 891787497708011528) (lf 3285391) (lf 3285391)) (node (lf 102259413696523) (lf 909828290939273254) (lf 102259413696523) (lf 102259413696523)))) (node (node (node (lf 106507) (lf 94568469331996) (lf 7969885257028256448574) (lf 106507)) (node (lf 1450033) (lf 954863182332723254) (lf 1450033) (lf 1450033)) (node (lf 6510321693) (lf 137999044821018) (lf 6510321693) (lf 6510321693)) (node (lf 3391803) (lf 972854491231895564) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670533) (lf 94562832187432) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004373065261234) (lf 12885688384) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16712016103) (lf 138001998348358) (lf 16712016103) (lf 16712016103)) (node (lf 3359079) (lf 1044942875622146068) (lf 3359079) (lf 3359079))) (node (node (lf 10478164982626875768844) (lf 94562832252972) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235342531) (lf 16643981402) (lf 15235342531) (lf 15235342531)) (node (lf 2040053) (lf 7969660047360073564168) (lf 2040053) (lf 2040053)) (node (lf 116553870016523) (lf 828753601236353050) (lf 116553870016523) (lf 116553870016523))) (node (node (lf 10773348927599102148612) (lf 954865381221548084) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 6107603027) (lf 137998105296908) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 101164197330952) (lf 3260685) (lf 3260685)) (node (lf 12885426187) (lf 8781559997477323096102) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 286725) (lf 125353386082376) (lf 1071984265803972646) (lf 286725)) (node (lf 56628540153895) (lf 12482723892) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 1130485979774369812) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 7453340364479616499720) (lf 3260687) (lf 3260687))) (node (node (lf 1269899) (lf 85767678754844) (lf 127556100276286) (lf 1269899)) (node (lf 35737416572945) (lf 100062001283126) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810589) (lf 1130494776672829472) (lf 1810589) (lf 1810589)) (node (lf 3309887) (lf 792710506539778060) (lf 3309887) (lf 3309887))) (node (node (lf 10256777044238822162438) (lf 11543085096) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559227) (lf 136352327729216) (lf 12953559227) (lf 12953559227)) (node (lf 61030211084331) (lf 16443179102) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457387) (lf 1044943975133790228) (lf 3457387) (lf 3457387))) (node (node (lf 103914386186389) (lf 1026915279751774252) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734143692867) (lf 15435874400) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121147479) (lf 5903633718300100444168) (lf 8121147479) (lf 8121147479)) (node (lf 126452897726504) (lf 882806692369694746) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1204359) (lf 1106006) (lf 972878686393663536) (lf 1204359)) (node (lf 26940786663433) (lf 1026937269984591924) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002017000365523092) (lf 1103500665894404116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 972852292611670024) (lf 3244315) (lf 3244315))) (node (node (lf 647199) (lf 9150422815860589019164) (lf 1044953874362466378) (lf 647199)) (node (lf 12550856883) (lf 864793389076840506) (lf 12550856883) (lf 12550856883)) (node (lf 15772459235) (lf 1130534359092019232) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 7453160227091591118868) (lf 3260743) (lf 3260743))) (node (node (lf 14564139159) (lf 1035927976698888232) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405495) (lf 1117018059967332424) (lf 106115691405495) (lf 106115691405495)) (node (lf 61030076833871) (lf 138001863393348) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473785) (lf 7969714098252183502870) (lf 3473785) (lf 3473785))) (node (node (lf 6375612447) (lf 8412553061706957799468) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 1130484879457419272) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835801273) (lf 7453178234893030866952) (lf 136904835801273) (lf 136904835801273)) (node (lf 1053936880133685292) (lf 7305703374689027883040) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 4630683653) (lf 15301640203) (lf 891817192172601406) (lf 4630683653)) (node (lf 7315267629) (lf 128649974775860) (lf 7315267629) (lf 7315267629)) (node (lf 66526426882133) (lf 1130507970141470742) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 666609716973174796) (lf 3162407) (lf 3162407))) (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1026922976333529146) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134155989721314) (lf 138000520839210) (lf 134155989721314) (lf 134155989721314)) (node (lf 3490133) (lf 7305658332095684329492) (lf 3490133) (lf 3490133))) (node (node (lf 972878685320413320) (lf 136347495497768) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691421881) (lf 9150611997831264501844) (lf 106115691421881) (lf 106115691421881)) (node (lf 1007715) (lf 138003205570648) (lf 1007715) (lf 1007715)) (node (lf 9060483083) (lf 882806692101259286) (lf 9060483083) (lf 9060483083))) (node (node (lf 53330676293661) (lf 9150539918246993887276) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061188648968) (lf 1130514566271811592) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007261) (lf 828753600028393480) (lf 2007261) (lf 2007261)) (node (lf 1105972) (lf 101166210170918) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1630343) (lf 10469310492) (lf 111063023206474) (lf 1630343)) (node (lf 7449468971) (lf 7822284278442500816950) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905995) (lf 1130494776270176282) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309873) (lf 7305631306099873546252) (lf 3309873) (lf 3309873))) (node (node (lf 46732801122323) (lf 1053928081825988636) (lf 46732801122323) (lf 46732801122323)) (node (lf 136902151184567) (lf 8412670166292385923136) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108608413863) (lf 1130512369932877872) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 1044931880505704468) (lf 3408225) (lf 3408225))) (node (node (lf 837756402512576650) (lf 125351037239336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5570601027) (lf 16643981398) (lf 5570601027) (lf 5570601027)) (node (lf 2056419) (lf 7453115184498247565320) (lf 2056419) (lf 2056419)) (node (lf 1035913685262712860) (lf 7969885235038023893014) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 3557105699) (lf 9150611975841031946284) (lf 3557105699) (lf 3557105699)) (node (lf 1613965) (lf 1130494775330652172) (lf 1613965) (lf 1613965)) (node (lf 3482023) (lf 7231916385199915925512) (lf 3482023) (lf 3482023)) (node (lf 102263910252602) (lf 1044939578295173158) (lf 102263910252602) (lf 102263910252602))))) (node (node (node (node (lf 286731) (lf 116557292945492) (lf 107764488110122) (lf 286731)) (node (lf 88859811084653856798556166) (lf 105559156588596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 1130491477332590612) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 8781505937789120135176) (lf 3195157) (lf 3195157))) (node (node (lf 9887580933094851559428) (lf 10469408796) (lf 1044946177378304068) (lf 9887580933094851559428)) (node (lf 11215908654132681310224) (lf 100062001315894) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332690051105) (lf 134702523744288) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440961) (lf 7305766414088694906892) (lf 3440961) (lf 3440961))) (node (node (lf 12282159251) (lf 5771788328) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 1117009263874179144) (lf 12953559197) (lf 12953559197)) (node (lf 61030076604459) (lf 138004682702958) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 8781559987581718446100) (lf 3309935) (lf 3309935))) (node (node (lf 103914386137229) (lf 11543150636) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 128658162139236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575)) (node (lf 1105960) (lf 7969876230037792391194) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1335443) (lf 126452897726554) (lf 7453367408067613327408) (lf 1335443)) (node (lf 32438747488291) (lf 6040502324) (lf 32438747488291) (lf 32438747488291)) (node (lf 48934106488855) (lf 1103466581167652886) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 5534689831825006821388) (lf 3375389) (lf 3375389))) (node (node (lf 1433739) (lf 864776896133988380) (lf 130857453863006) (lf 1433739)) (node (lf 12550824083) (lf 12482838586) (lf 12550824083) (lf 12550824083)) (node (lf 15504007363) (lf 101166210834470) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7010456383720266088468) (lf 3457353) (lf 3457353))) (node (node (lf 12416360585) (lf 102260353220648) (lf 12416360585) (lf 12416360585)) (node (lf 864796144299327662) (lf 16643981384) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16040943847) (lf 1130514570432561222) (lf 16040943847) (lf 16040943847)) (node (lf 3219847) (lf 7231871356900223533078) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 7822284272944942678060) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 1103469878763061256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1121530463204868280) (lf 6493974564656153624584) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 9060286516) (lf 127555698163744) (lf 9060286516) (lf 9060286516)))) (node (node (node (lf 13221568645) (lf 15704342539) (lf 891820490707484740) (lf 13221568645)) (node (lf 12617908397) (lf 1117018059967332404) (lf 12617908397) (lf 12617908397)) (node (lf 53332287332425) (lf 1130512368188047382) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 6124994649384040972300) (lf 3309863) (lf 3309863))) (node (node (lf 3422740499) (lf 9150539909450900865052) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 8634112156672061128762) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029808136231) (lf 138001997414442) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 8781397857995132813332) (lf 3490135) (lf 3490135))) (node (node (lf 50031738724379) (lf 116554675683368) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389089) (lf 128657088397396) (lf 106115691389089) (lf 106115691389089)) (node (lf 811059) (lf 138004682096734) (lf 811059) (lf 811059)) (node (lf 85770967089180) (lf 101165136855062) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 10625756967207516225552) (lf 1116987273641639980) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175256455500754599946) (lf 1130522262853320712) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371)) (node (lf 954863185621057590) (lf 7231916401692590342182) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 9740061023700435124228) (lf 7822194192156302082076) (lf 1071975470918910040) (lf 9740061023700435124228)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 138001058578458) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485))) (node (node (lf 10182981059645083369476) (lf 125354795368476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 105559559422016) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 138000521216048) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539297) (lf 909828289731313684) (lf 3539297) (lf 3539297))) (node (node (lf 51129505521691) (lf 1117018059967332392) (lf 51129505521691) (lf 51129505521691)) (node (lf 5570650179) (lf 786522) (lf 5570650179) (lf 5570650179)) (node (lf 1859763) (lf 5534689829625983565832) (lf 1859763) (lf 1859763)) (node (lf 94567060045864) (lf 972859989193064470) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 3557138473) (lf 136350985551916) (lf 3557138473) (lf 3557138473)) (node (lf 6375989323) (lf 138001058463756) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 1044931879700398088) (lf 3211529) (lf 3211529)) (node (lf 12483354682) (lf 1044942876830105638) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 548899) (lf 1117009264881107028) (lf 972885277557686314) (lf 548899)) (node (lf 127005875298467) (lf 12885426228) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726246480931749908) (lf 137998641741844) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162391) (lf 882780300064096264) (lf 3162391) (lf 3162391))) (node (node (lf 11611119757) (lf 819740900128636956) (lf 1071984267817238596) (lf 11611119757)) (node (lf 105564995961004) (lf 1116992771199860790) (lf 105564995961004) (lf 105564995961004)) (node (lf 12986944728738600517664) (lf 1103489671583268896) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178821) (lf 1044943974596919308) (lf 3178821) (lf 3178821))) (node (node (lf 10134659209) (lf 128649974415400) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 136347495612488) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126030764498763978) (lf 1103500668712976446) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391859) (lf 127553281703956) (lf 3391859) (lf 3391859))) (node (node (lf 8117414157133615939732) (lf 819749696624312364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295801989) (lf 136355146301546) (lf 14295801989) (lf 14295801989)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929)) (node (lf 837764092583575563) (lf 6494001599448057430048) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 872488965) (lf 1138778) (lf 7453376415266868084784) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 136347495612468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641372183) (lf 1103473178237517846) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 666609713483513868) (lf 3522845) (lf 3522845))) (node (node (lf 95668115947654) (lf 8486367050803601473564) (lf 95668115947654) (lf 95668115947654)) (node (lf 34638307680295) (lf 116560715481146) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 7010483405318030360596) (lf 3244363) (lf 3244363))) (node (node (lf 14563942537) (lf 1053944574500093992) (lf 14563942537) (lf 14563942537)) (node (lf 860289795624386718) (lf 14227783764) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040927409) (lf 138004280164422) (lf 16040927409) (lf 16040927409)) (node (lf 3441021) (lf 1044926383081701398) (lf 3441021) (lf 3441021))) (node (node (lf 10805829783) (lf 8633941012189639344172) (lf 10805829783) (lf 10805829783)) (node (lf 15436669062) (lf 1103478674856214536) (lf 15436669062) (lf 15436669062)) (node (lf 1007675) (lf 7305631303900850290696) (lf 1007675) (lf 1007675)) (node (lf 5771788299) (lf 7969876233336327274528) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 1105927) (lf 85765396955164) (lf 127556503666756) (lf 1105927)) (node (lf 103365905588364) (lf 16643981364) (lf 103365905588364) (lf 103365905588364)) (node (lf 12691792317210438565960) (lf 137998776385558) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195179) (lf 1044917586317459468) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 1035913683047989276) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 954868679756546112) (lf 135802102669463) (lf 135802102669463)) (node (lf 131407277777123) (lf 16443572266) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 909808493555695636) (lf 3391835) (lf 3391835))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 125351037239382) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056437) (lf 5682227753418909384712) (lf 2056437) (lf 2056437)) (node (lf 954848888546885643) (lf 7969849206241004863510) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 105563922088092) (lf 1035922479141044268) (lf 105563922088092) (lf 105563922088092)) (node (lf 15772246211) (lf 1130534357481406472) (lf 15772246211) (lf 15772246211)) (node (lf 3227907) (lf 8781397851398063046664) (lf 3227907) (lf 3227907)) (node (lf 1035927978913873974) (lf 855785095410728998) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 9740205152083120300038) (lf 8412490002516081475612) (lf 7305793463174249873470) (lf 9740205152083120300038)) (node (lf 16040452263) (lf 1035927976699035702) (lf 16040452263) (lf 16040452263)) (node (lf 6241869909) (lf 1130514567479771162) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 1044926382410612748) (lf 3424567) (lf 3424567))) (node (node (lf 10537312389) (lf 136349911810076) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909018) (lf 12885639232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870067985174806694) (lf 138001461477438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 7305793440084505690132) (lf 3457381) (lf 3457381))) (node (node (lf 10478164982626875818004) (lf 16643981352) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161584323) (lf 1053968763756265562) (lf 14161584323) (lf 14161584323)) (node (lf 958565) (lf 828743704423596040) (lf 958565) (lf 958565)) (node (lf 102258474024971) (lf 7010483408616565243930) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 3557138437) (lf 100062001020980) (lf 3557138437) (lf 3557138437)) (node (lf 7449862223) (lf 1130512367516958732) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 891813890416492552) (lf 3178765) (lf 3178765)) (node (lf 105562176667712) (lf 1044943976341749798) (lf 105562176667712) (lf 105562176667712))))) (node (node (node (node (lf 1204357) (lf 9060483158) (lf 127557845057578) (lf 1204357)) (node (lf 1035927981531652230) (lf 136347495497780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307415701) (lf 1103486372243030036) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 1044943974328483848) (lf 3293463) (lf 3293463))) (node (node (lf 385041) (lf 100066027552796) (lf 1044953874094030918) (lf 385041)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (node (lf 6913040483) (lf 1103500666699710496) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 6124994653782087483412) (lf 3342661) (lf 3342661))) (node (node (lf 12416458903) (lf 954863182198259752) (lf 12416458903) (lf 12416458903)) (node (lf 96111964126363120197550110) (lf 125351037239368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7315742821) (lf 138004280098878) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 6125039690877872898070) (lf 3375481) (lf 3375481))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 138001460928574) (lf 1630279) (lf 1630279)) (node (lf 206716307144792) (lf 5903651732698609958920) (lf 206716307144792) (lf 206716307144792)) (node (lf 94567328858156) (lf 7969741125347505913888) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1409392645) (lf 1106016) (lf 972874282844225584) (lf 1409392645)) (node (lf 26941055131661) (lf 136347495645236) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511405016791359471638) (lf 1130500273559961622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 85767947354140) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 12482953274) (lf 65425170161703) (lf 65425170161703)) (node (lf 7315693637) (lf 1103500667102363686) (lf 7315693637) (lf 7315693637)) (node (lf 3277139) (lf 747678904822841364) (lf 3277139) (lf 3277139))) (node (node (lf 972865490509791368) (lf 105559156588584) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223028272) (lf 1053958868151566420) (lf 175926223028272) (lf 175926223028272)) (node (lf 1007735) (lf 134705745313866) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 7231916392896497319958) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 11543314476) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 1130507969201946632) (lf 48933166964745) (lf 48933166964745)) (node (lf 893021) (lf 1044923083607244808) (lf 893021) (lf 893021)) (node (lf 9328918580) (lf 891800693458386976) (lf 9328918580) (lf 9328918580)))) (node (node (node (lf 581639) (lf 85767678656540) (lf 108863999950918) (lf 581639)) (node (lf 4228259887) (lf 8486340043499488362550) (lf 4228259887) (lf 4228259887)) (node (lf 52233044189259) (lf 1130534358420930582) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801))) (node (node (lf 14161207443) (lf 1053928081825939484) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1116998268757803072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407277777095) (lf 1130507971886301232) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178845) (lf 7231916391796985692180) (lf 3178845) (lf 3178845))) (node (node (lf 6862900449933387776138) (lf 125351037157416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 869298094524989600) (lf 1117018059967332438) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2056439) (lf 6493884492663606050824) (lf 2056439) (lf 2056439)) (node (lf 85767946993675) (lf 7453367393773962166294) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 2886000675) (lf 1053936877919010860) (lf 2886000675) (lf 2886000675)) (node (lf 1663117) (lf 1130484879725854732) (lf 1663117) (lf 1663117)) (node (lf 3293443) (lf 909801896485928968) (lf 3293443) (lf 3293443)) (node (lf 954865381221548043) (lf 972878685722574886) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 221195) (lf 819740897712701468) (lf 891817186132803646) (lf 221195)) (node (lf 35737416622125) (lf 954863183003811894) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820701) (lf 134705744920602) (lf 6241820701) (lf 6241820701)) (node (lf 3522875) (lf 828759097855049740) (lf 3522875) (lf 3522875))) (node (node (lf 954848892909928580) (lf 1026915279751708712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 8634103152771341254720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712016101) (lf 134703731900490) (lf 16712016101) (lf 16712016101)) (node (lf 3457383) (lf 8781532965983954173972) (lf 3457383) (lf 3457383))) (node (node (lf 88521223397525) (lf 954857684640104492) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1053967664244621408) (lf 14161633475) (lf 14161633475)) (node (lf 2007269) (lf 666607517949919240) (lf 2007269) (lf 2007269)) (node (lf 9060401192) (lf 7231871359099246788634) (lf 9060401192) (lf 9060401192))) (node (node (lf 10773348927599370584068) (lf 102260353220660) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 6107619411) (lf 134705744805900) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 127555697967112) (lf 3293453) (lf 3293453)) (node (lf 116557292929096) (lf 972868785286086694) (lf 116557292929096) (lf 116557292929096)))))) (node (node (node (node (node (lf 548869) (lf 126452897726536) (lf 101166881308714) (lf 548869)) (node (lf 30239724199971) (lf 105557948629044) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916691) (lf 1103466581033435156) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 7969849198544423469064) (lf 3293455) (lf 3293455))) (node (node (lf 1663115) (lf 85767947190300) (lf 1071984267414585406) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 1026920777310191670) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690034775) (lf 134700912164896) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 855785093665898508) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 100059182432296) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107373) (lf 116554004594760) (lf 12685107373) (lf 12685107373)) (node (lf 59930564976683) (lf 16845832286) (lf 59930564976683) (lf 59930564976683)) (node (lf 3162479) (lf 8781541973183208931348) (lf 3162479) (lf 3162479))) (node (node (lf 103914386186381) (lf 1035922479140732972) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 15704342624) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121147447) (lf 6124994647185017716744) (lf 8121147447) (lf 8121147447)) (node (lf 128651921014824) (lf 891813891624452122) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 1335431) (lf 704523) (lf 127555698294832) (lf 1335431)) (node (lf 3288670217) (lf 1035944469373550644) (lf 3288670217) (lf 3288670217)) (node (lf 9003002018649834291348) (lf 137998642167828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277083) (lf 1044953869933281288) (lf 3277083) (lf 3277083))) (node (node (lf 647215) (lf 102265050841116) (lf 127557845106776) (lf 647215)) (node (lf 12282388643) (lf 864793389479493690) (lf 12282388643) (lf 12282388643)) (node (lf 15369789635) (lf 137999849701414) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 675621314274443284) (lf 3293511) (lf 3293511))) (node (node (lf 10805747849) (lf 1053942375476805672) (lf 10805747849) (lf 10805747849)) (node (lf 105015911309487) (lf 15301640264) (lf 105015911309487) (lf 105015911309487)) (node (lf 13503516619794991923246) (lf 134705745264708) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 1044923084546768918) (lf 3506553) (lf 3506553))) (node (node (lf 2080595991) (lf 8633913990591875072044) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1103464381204840456) (lf 56630687899719) (lf 56630687899719)) (node (lf 1121531563521933528) (lf 7969687068957837836296) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 1116987274648551468) (lf 7969786161343779700768) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 565253) (lf 15436144742) (lf 909831590682116158) (lf 565253)) (node (lf 59926672416781) (lf 136347495694388) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287348809) (lf 1103489670912180246) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 1044916486805815308) (lf 3211559) (lf 3211559))) (node (node (lf 1812111379) (lf 954848888681562140) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1053944574500405306) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134155788370116) (lf 16845832234) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539285) (lf 7453232284685629177876) (lf 3539285) (lf 3539285))) (node (node (lf 1269787) (lf 589864) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 125358553464916) (lf 106115691421873) (lf 106115691421873)) (node (lf 1007699) (lf 134705745428568) (lf 1007699) (lf 1007699)) (node (lf 85770966990876) (lf 891813891356016662) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 53330676293649) (lf 116559775957036) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 972852294155173896) (lf 1663051) (lf 1663051)) (node (lf 2007229) (lf 7010510420318724866056) (lf 2007229) (lf 2007229)) (node (lf 425995) (lf 891803990382428198) (lf 425995) (lf 425995)))) (node (node (node (lf 1122313) (lf 774704901304713244) (lf 127556906319946) (lf 1122313)) (node (lf 4228243495) (lf 864791189785149494) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905947) (lf 137999044395034) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 7453205258689818394636) (lf 3375413) (lf 3375413))) (node (node (lf 46732801187861) (lf 1116978477548699676) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 8486457142587358347328) (lf 16711622839) (lf 16711622839)) (node (lf 135805726941383) (lf 1130514568956166192) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 8781442893991406600212) (lf 3440993) (lf 3440993))) (node (node (lf 1286173) (lf 136347495694376) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 125351037239386) (lf 5033746499) (lf 5033746499)) (node (lf 2056403) (lf 7969624018563054534664) (lf 2056403) (lf 2056403)) (node (lf 1053928084040663068) (lf 891795195900248086) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 6778331171) (lf 125355869110316) (lf 6778331171) (lf 6778331171)) (node (lf 1810573) (lf 137998104870924) (lf 1810573) (lf 1810573)) (node (lf 3547567) (lf 7305703361494888349704) (lf 3547567) (lf 3547567)) (node (lf 1026922976333217803) (lf 7305793449980110340134) (lf 1026922976333217803) (lf 1026922976333217803))))) (node (node (node (node (lf 548875) (lf 116554004594699) (lf 118759604551722) (lf 548875)) (node (lf 88859811120682653817520134) (lf 105559559241780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972254741) (lf 1103473178103300116) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7305793433487435923464) (lf 3227925) (lf 3227925))) (node (node (lf 9887652990688889487364) (lf 7084369465202851627036) (lf 972885277960503364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 12214550582) (lf 11879702701) (lf 11879702701)) (node (lf 53332690018337) (lf 138001058627616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 7305793435686459179020) (lf 3506497) (lf 3506497))) (node (node (lf 12282224791) (lf 6040223784) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 14227767368) (lf 12684992669) (lf 12684992669)) (node (lf 58830516477995) (lf 1130511271360757822) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342703) (lf 972858889681436692) (lf 3342703) (lf 3342703))) (node (node (lf 121506572181645) (lf 6863008545114027376684) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295802051) (lf 136354743648356) (lf 14295802051) (lf 14295802051)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791)) (node (lf 327691) (lf 7453376403172240179226) (lf 327691) (lf 327691)))) (node (node (node (lf 1597587) (lf 126453166162010) (lf 7969876242132420296752) (lf 1597587)) (node (lf 58827026554915) (lf 6443155508) (lf 58827026554915) (lf 58827026554915)) (node (lf 52232641470535) (lf 1130488178931875862) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391773) (lf 5682263784414951669772) (lf 3391773) (lf 3391773))) (node (node (lf 1302663) (lf 864776896402423836) (lf 1302663) (lf 1302663)) (node (lf 3557187605) (lf 8412670162993851039802) (lf 3557187605) (lf 3557187605)) (node (lf 15504007331) (lf 138001058676774) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 7305604288900155785236) (lf 3490121) (lf 3490121))) (node (node (lf 14563844233) (lf 102260621656104) (lf 14563844233) (lf 14563844233)) (node (lf 864796144299327646) (lf 116554675699796) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040943791) (lf 1103500669249847366) (lf 16040943791) (lf 16040943791)) (node (lf 3375485) (lf 7305658333195195957270) (lf 3375485) (lf 3375485))) (node (node (lf 6375596055) (lf 864785692898099244) (lf 6375596055) (lf 6375596055)) (node (lf 13356253318) (lf 1130491476527284232) (lf 13356253318) (lf 13356253318)) (node (lf 2056315) (lf 828750301493461000) (lf 2056315) (lf 2056315)) (node (lf 4832264203) (lf 1044939577892519968) (lf 4832264203) (lf 4832264203)))) (node (node (node (lf 10000375941) (lf 15704612970) (lf 909834889216999492) (lf 10000375941)) (node (lf 11812577420) (lf 15301640244) (lf 11812577420) (lf 11812577420)) (node (lf 66526963769429) (lf 1130514567211335702) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247))) (node (node (lf 5570256915) (lf 116558702215196) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 126456320278586) (lf 105015777091735) (lf 105015777091735)) (node (lf 13208400242012121219110) (lf 138002265882666) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 792714901499232276) (lf 3178841) (lf 3178841))) (node (node (lf 50031738740763) (lf 1026937269984591912) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 136353669906516) (lf 106115691323553) (lf 106115691323553)) (node (lf 679987) (lf 138004683096174) (lf 679987) (lf 679987)) (node (lf 819740903148535836) (lf 127555698081814) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 10805829789) (lf 11543429164) (lf 10805829789) (lf 10805829789)) (node (lf 12175328513094792527882) (lf 137997836861448) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075)) (node (lf 100064618528822) (lf 7305703377987562766374) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 9740205138888510980100) (lf 774704903586414620) (lf 15570763870) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 954863182198407222) (lf 12819243183) (lf 12819243183)) (node (lf 104576584816600607743361050) (lf 1130507970409906202) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522869) (lf 7231871351402665394188) (lf 3522869) (lf 3522869))) (node (node (lf 10537312403) (lf 8634112140179386712092) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115739) (lf 1053947873035206720) (lf 34638576115739) (lf 34638576115739)) (node (lf 8781695141208057757862) (lf 138004279984176) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 101165002637332) (lf 3375461) (lf 3375461))) (node (node (lf 15944730714125) (lf 15301640232) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 1053967664244621402) (lf 6644392003) (lf 6644392003)) (node (lf 1728691) (lf 5903624711100845686792) (lf 1728691) (lf 1728691)) (node (lf 94567328481320) (lf 1044953870872805398) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 6778363945) (lf 864791188308672564) (lf 6778363945) (lf 6778363945)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 8781442887394336833544) (lf 3227913) (lf 3227913)) (node (lf 12482723851) (lf 8781532975879558823974) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228185172) (lf 127556502716458) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 116553870278708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400518164) (lf 1130500273425743892) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211543) (lf 7453376393276635529224) (lf 3211543) (lf 3211543))) (node (node (lf 774704907278172292) (lf 819740900531290140) (lf 7969903275824812474438) (lf 774704907278172292)) (node (lf 1466419) (lf 12214599734) (lf 1466419) (lf 1466419)) (node (lf 1585320401457315872) (lf 1130511269347491872) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 972854491634925580) (lf 3195205) (lf 3195205))) (node (node (lf 12416376981) (lf 136347495333928) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244527) (lf 704584) (lf 35738356244527) (lf 35738356244527)) (node (lf 137454927306978) (lf 1130522266477199422) (lf 137454927306978) (lf 137454927306978)) (node (lf 3424627) (lf 1071984264596013076) (lf 3424627) (lf 3424627))) (node (node (lf 8117414157133615939724) (lf 8412535047308448284716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369543813) (lf 137999045009434) (lf 15369543813) (lf 15369543813)) (node (lf 1693419988264583256) (lf 675614717204676616) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 954857684640038923) (lf 828753601639006240) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1409359877) (lf 125351037239307) (lf 7969885249331675054128) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 704564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 65427317907479) (lf 1130494776001740822) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785))) (node (node (lf 1140957193) (lf 8633941003393546321948) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680279) (lf 102260621885498) (lf 34638307680279) (lf 34638307680279)) (node (lf 59930162520133) (lf 1103490771497566246) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260747) (lf 7305631310497920057364) (lf 3260747) (lf 3260747))) (node (node (lf 14564139169) (lf 1116994970222805032) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 14227816532) (lf 1581121) (lf 1581121)) (node (lf 1958065) (lf 1130534361642156102) (lf 1958065) (lf 1958065)) (node (lf 3473789) (lf 101165136429078) (lf 3473789) (lf 3473789))) (node (node (lf 12819112095) (lf 105564659515436) (lf 12819112095) (lf 12819112095)) (node (lf 126457193447558) (lf 1130500272620437512) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056427) (lf 7453205256490795139080) (lf 2056427) (lf 2056427)) (node (lf 6040223755) (lf 1044942876427452448) (lf 6040223755) (lf 6040223755)))) (node (node (node (lf 73735) (lf 819740897712603164) (lf 1071964475802632260) (lf 73735)) (node (lf 1433647) (lf 837769592289312822) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498056) (lf 134705744887830) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244331) (lf 8781325796003048243212) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 1053928081825906716) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 105558888218688) (lf 105015642841239) (lf 105015642841239)) (node (lf 128108608643271) (lf 16846225450) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 972858889278406676) (lf 3440987) (lf 3440987))) (node (node (lf 85232590957989897477251082) (lf 14227767336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 869299194305118384) (lf 128649974775894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007267) (lf 5903588682303826657288) (lf 2007267) (lf 2007267)) (node (lf 85770967367708) (lf 855766398881218582) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 1335331) (lf 1053936877918961708) (lf 1335331) (lf 1335331)) (node (lf 128656485138570) (lf 666609718516678668) (lf 128656485138570) (lf 128656485138570)) (node (lf 3252619) (lf 792708304429465608) (lf 3252619) (lf 3252619)) (node (lf 1116992772206690358) (lf 882806693175001126) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 9195012228) (lf 8486276978811053899804) (lf 7969876249829001691198) (lf 9195012228)) (node (lf 16040583343) (lf 1116992771199664182) (lf 16040583343) (lf 16040583343)) (node (lf 6241869853) (lf 1103500666297057306) (lf 6241869853) (lf 6241869853)) (node (lf 3522871) (lf 101164465340428) (lf 3522871) (lf 3522871))) (node (node (lf 14295474325) (lf 819749693805658152) (lf 14295474325) (lf 14295474325)) (node (lf 11585104749883086422042) (lf 1026926274868412480) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15638257893) (lf 134703329247300) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 7453367392674450538516) (lf 3506533) (lf 3506533))) (node (node (lf 10478164982626875817996) (lf 819749693805723692) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624729795) (lf 15435874394) (lf 13624729795) (lf 13624729795)) (node (lf 958549) (lf 7305577260705321746440) (lf 958549) (lf 958549)) (node (lf 9060286504) (lf 7231844337501482516506) (lf 9060286504) (lf 9060286504))) (node (node (lf 6778429485) (lf 1026920777309929524) (lf 6778429485) (lf 6778429485)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 909828288926007304) (lf 3195149) (lf 3195149)) (node (lf 1035933476472012864) (lf 7969903258232626429990) (lf 1035933476472012864) (lf 1035933476472012864))))) (node (node (node (node (lf 1335429) (lf 125351037157387) (lf 855785096081817648) (lf 1335429)) (node (lf 8486322024707295297670) (lf 589876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 1130507970007253012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326231) (lf 7969903241739952013320) (lf 3326231) (lf 3326231))) (node (node (lf 647185) (lf 837755298638151708) (lf 8781623065464292442182) (lf 647185)) (node (lf 3557187603) (lf 128655075131446) (lf 3557187603) (lf 3557187603)) (node (lf 7181475939) (lf 137999447474208) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 675621310784782356) (lf 3162439) (lf 3162439))) (node (node (lf 14563942551) (lf 100061329932328) (lf 14563942551) (lf 14563942551)) (node (lf 11732417495893935505438) (lf 126450683084872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7315742765) (lf 1130534361105285182) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 6493974572352735019030) (lf 3408249) (lf 3408249))) (node (node (lf 2214846491) (lf 7084387488397454164012) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 138002266234954) (lf 47833655337027) (lf 47833655337027)) (node (lf 136905775456473) (lf 828747002958528520) (lf 136905775456473) (lf 136905775456473)) (node (lf 94564442800139) (lf 1044926383752790048) (lf 94564442800139) (lf 94564442800139)))) (node (node (node (lf 106501) (lf 786443) (lf 1044953872617635888) (lf 106501)) (node (lf 3020251149) (lf 737332) (lf 3020251149) (lf 3020251149)) (node (lf 1777753) (lf 134702523662358) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 7305577262904345001996) (lf 3178789) (lf 3178789))) (node (node (lf 3288473609) (lf 85768350007324) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161687) (lf 1035930175722438714) (lf 65425170161687) (lf 65425170161687)) (node (lf 13134604257418382426180) (lf 137999850127398) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 6494001592850987663380) (lf 3375445) (lf 3375445))) (node (node (lf 972878685320429716) (lf 1053947873035026472) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223028256) (lf 1117009263874277460) (lf 175926223028256) (lf 175926223028256)) (node (lf 974947) (lf 138004280197194) (lf 974947) (lf 974947)) (node (lf 85770966892555) (lf 7305703369191469744150) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 855771900802187414) (lf 8412670155297269645356) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 48933166948361) (lf 1103490769484300296) (lf 48933166948361) (lf 48933166948361)) (node (lf 1711434936395595868) (lf 8781370829800298774536) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 125353386082356) (lf 1044943975939096608) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 1122439) (lf 85768349745180) (lf 127556637884486) (lf 1122439)) (node (lf 7449485359) (lf 8633913996089433210934) (lf 7449485359) (lf 7449485359)) (node (lf 52233044189211) (lf 1103469879971020826) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211569) (lf 6125039685380314759180) (lf 3211569) (lf 3211569))) (node (node (lf 7748434236364146507923) (lf 1116978477548650524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 12885491776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131407277777063) (lf 1103489672657010736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 7305703368091958116372) (lf 3277151) (lf 3277151))) (node (node (lf 711654513434574986) (lf 704552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 15301640278) (lf 1597507) (lf 1597507)) (node (lf 2023651) (lf 828739306377019400) (lf 2023651) (lf 2023651)) (node (lf 85771235835932) (lf 7969876227838769135638) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 12013854883) (lf 1116987273641721900) (lf 12013854883) (lf 12013854883)) (node (lf 14832722117) (lf 1130485979237498892) (lf 14832722117) (lf 14832722117)) (node (lf 3318163) (lf 972852292208640008) (lf 3318163) (lf 3318163)) (node (lf 102263641784378) (lf 101166210596902) (lf 102263641784378) (lf 102263641784378)))) (node (node (node (lf 352267) (lf 864776894657495068) (lf 1044943977952362558) (lf 352267)) (node (lf 35737416622121) (lf 8412670160794827784246) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 138004279803930) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162431) (lf 7231916387398939181068) (lf 3162431) (lf 3162431))) (node (node (lf 1237015) (lf 1035922479140667432) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 125357211287616) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 136355080093924) (lf 138002266783818) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539303) (lf 7453376399873705295892) (lf 3539303) (lf 3539303))) (node (node (lf 88521223397517) (lf 94563771777068) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1117018059967332448) (lf 15235375299) (lf 15235375299)) (node (lf 2007253) (lf 1044916486537379848) (lf 2007253) (lf 2007253)) (node (lf 9060433960) (lf 7305658335394219212826) (lf 9060433960) (lf 9060433960))) (node (node (lf 1368103) (lf 102260621656116) (lf 1368103) (lf 1368103)) (node (lf 5839151171) (lf 138004279689228) (lf 5839151171) (lf 5839151171)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383)) (node (lf 116553870278667) (lf 1044953871946547238) (lf 116553870278667) (lf 116553870278667)))))))
set_option maxRecDepth 524288 in
private def p30565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93403f912700b2275c6348ced19ce032c1fa84690a1a0f443b381548c4f1c2c31349d7844e08ec2e98cff025a2f122e9c26500fe16dc1f7850d13ae08cc32a85d30c0202a40608c6108d2327a8afc5c304e6020c12685b906620cd4166835d03a6025a8aeccdb044e2eea893c5c304e609342dc896b066a0b3416c8c4092d700b489a80310b6e06f41eb8c3d185e313c62a823b0a1a11a44eb4915a24e30e23ccc5c3049a0cbc3cc82cd120a24548ad8cc6922b24142db85650aaa24541f284c703ee25aa8adc5b9045624e23ccc02d226a00c400f85c304e6020c12685b90b6e0cb419a8337012e06740de81b702ce0f5c8ad8c3d187230cc62a8c2f189e097c03f80c107ea11a411d8799223d456e02c912722b6099403f8ce7193634ec11d80c107ea447a8adc5b70a1a25ca893cc89198a319c6698ccf0182097c03e80cb07ea11a4004432f8b860cbc126912722aa34328acc4cb075945562dc834b22930b341965127a292330c893822317aa44c602f912f809201da893c32f0b8644bc8938ca522820932897ccc322aa33c48988cd904c201fc02d85b91a9a352405486030bae192489182b3225d44c6661914922aa33c466c8261228232940ec80830b7202f45ea9159037a06ec62e8c81019644c4897d12f065944c602d82b32261176e2ed861b0201456602f915784de02d28aac32f0b8609ec1265153866e0acc196479d8f3a19128a8c1a70201453e0bf913ca29b35246a6514b8e5619128a4c32f228f170c12951458e5a188a8a1c5c304a11ade395869e8013055431186270ba6176c30086b7015200241e65141836e16e4137834f06610cbe1978d0c8ecf189c38586b68ea3170c2e085b90b6e020c04281970ece08ac3a8513f839202a488d8636a27b16e489dc08502c1445e88b816b01063002899c33504de0d722f2c5690aba018403182df0bc90cbe899832f19e20d2c14a51398b7206dc1a68330865f336411d832ea26f032c05485ff0c02180c2e785d30bae18dc3118619039605542438102a26b06ec8885133865e3364137823b19e144c6080820b225b186c385864aa233040403689c98c2a1e7639585ea8c1b1cb4306432f939234341a58cf1065e24142dc822119861e74166833493930cbc2dc879d06610cbe896832e8f3b2414139826f19860884678432f8f3a0cbc2db81bd037606dc6a68c5d1902032c88c8d4121be34dc21a89c8a25b16dc0de81bb1a9a317464084691a82437c8968d36a25f0d2c686512d886a273a895c08707ad44a62ef864c8e031ccc38051218c9a02a42ef8606985716e4890432fa24e32941978c81034e317468683c58b720b3c1a6832c865f449c652819d0142026c19789e70b7202140b0816502fa059c0bf80c31856300401e808b0bee17e42e985d70cbe183c1e281f301d10f168938ca5033a028c04d85b9078a0cc419b834f050e33c2893c19d0b72067c0d08c8118ba44960429120a247077410543c5833a02b48918d4c865f0cbc2f283c4a24716e40d781ab18ba3204890c0d902c9447e143911d8152197488dc72b0bfd44666408ca5222e352403e85c30b8211a44388155032e189c2ed86b7079a0d8c1f28d2aa22f059c0b4816b1856300488ac04f012d35262db83f107da17a669b90df1a8117962dc80af01620cd21e2c3c504e609bc6618cf1120a08945ea85e500ed0f1619785b9065a0cd40dd81b7078a2f544828d0d0696089c67843c59a1a32946408d4d0b86170409c812d1a9230ac0ca848f02d221ca197c3c50aba155419782e70b510cbe1e2832f0b4a34321e2cd4f13da0f142c289ce8bcb15942aa804d098d0f16197843f137a16dc4f585970e3a1c942f485e50df61ab427b890513d2128426791150aca15541e28383098d4456112853919e10cbe6a784fd065e27b2889c04d21851cbe39785bea22316e4887c08502c90cbe4de8d490896273a196c32f01660cb233bc2770a61179e2f38676a21b0bd433c85e90e3a1662885c1df03c215c2875d0eb0cf1442638f86698e6619a22f1c7210bc61a3419e510784f60cf2882c589074e10e2881c57b05ce16aa880c5910af60b942d550f5a1ea1252874c57b21d11a262f48688a1ff0cfc16290fd8d1219c639e8670a1f7120c2e550f7861243da87cc3090af643de2dc90baa1eb1b0439986e4a1e7071419f50d18892272a38bc2b10b7e434433546d38e2e1542361c7230d8518b6369873d0c5943c635f90ef8e7a1b4a876c6d321d71cf438e50e989f6169a873c4390d7e1b2639e86c885ff16e417f50e58e4619aa148c2910169438e39087230dcd130e2be84c2a1c315dc22183f90821437e043837707ad437614490db8c8a1cac32e43018b720c1c18050d98b720c0233fc72b0cfd435e35290d58e16186a270c3b109af135c2708570a1a716fc37990d18e461cd2867c065075d3a9e7878ea7085a3c0a866c0af03a916b62bd85aca19702cc0ea50c98b6e16e456850c7978a11a45e750c580ca0dc41d850c380be01da860c5670ab242fe24290bd861e172a85dc4850b9542e639e872ea16f1c7c378c7330de142d62b984530b39166e2b985870b3542ce2028407006542c62da82a1062a0bca857c4730b66121c1fe846a95af2b5c224844b15b12b5e56b845315d929c68578a7108a62a12857c449089629ca2cbc5730b2d) (ReplayFast.packedGroup 6 0x10ac5ab510d878a32a236ac7330da9336e15085af0b6e336c5ca85730b0e443266dc5b723d22c0c8fc85b905d233d463681bb066a09cc1378caf0442336a8f4d1f90aaa15942d785b70b720cdc1968b9d23d20a8417a86790e7a1c748ff920114a607cc5c684fd098948062db8b94a3ff161c2cc41618366074c0b047218e461c828fec607015147ee6378c2b188947e62db8972a3ef30ac63646c18e661b028fac57905360ac28f9c3d71a2547ae19b91eb219147c62db85b923d62aa28f7c5b713d547b61a58c6ca3d716dc8f48315160547a62db8a9e8d130cf43448678a3cf344c1f78d1ea3cb06ec19a51e38366453a615c1b91855477604285b923b9478604285b9006a00dc5f78c1f23bb034c0c18162850b0a1448251cb8ae60a6c886516d98ce143463a428584f60a1404c91cb044232ba142d1cb04f6170c2b4855d0b7209dc142833506620d748b682df120a32bc112811b1775431e8638baaa2db16e413b8285066a472c2db82d90a6213a46208d0722da273a142c277239609ec2e185b70b7206740dd81bd036e14c43cc835d22fe13a419682b3136e33ec683890507e209fc1428c4118da10d406591bea2cf096412d8ca6a2bf01646698ccd22ce06bc8af51c187e20fb48e051db8b7206f41678334a3af034c89a51cb84f6472c1e282772272170c2e085b723ae47440dd81bd0a62476c0ca8905025a09ec1e282770b6e14c41138bd309be2ec28edc87b0156476c88a91dd23c205ac64284df1945478663291df89be31fa8eecbe509be2ffa88ac0ab2229476e2e085550ace476404b919100a204f4212845aa3b347648ed8bdd02d22f828edc17102d630228eccc0d18c205bc5f151d18b7247428ebc5b905d20b9c19651d58a662f4a8e9c5b70a61474619a82e30661473e64d81a1189d47360ce8c89033e06846338c2b1871194e3958652a397088448251c5848608ec5f345d78b6e333c86f8ccc8b9f016c12f80a90c06175c32485ff0b9e19742dc91c5224547268d980350119471e38d8648a37b02fc05d8ba2a36b18ec8d4c71b0bdd44fe2db8bc521be2f02608c05b044a46a21e2c32f04be02642dc91c3237a471c8da81bd18560b3c1e28c65065a321419b819f0242045c5d88c1100ae05a489f51b58132471c8de8c37236a06bc65f51c780fe329a8dec0c1237a32128dac099186e46d402c832f2386097c2dc80a90bfe180c2e785d70c6e186465391c7190a0d3419682b30201471e8da80590b7216dc080810305660cb419b81cd197e10d42438cb916f2437c2868cbaa38b0acc19683370519470e2db83ef07e6470665d90df197146fe02c80a922c204228dec0bf02662ec28dac0c3019646d28ddc435197d46e639e8678a36f02fc05d83dd174546d689a8c64a36716dc86f83dd17e946c606080bf175d46be8848598a35b04cc5d9465f8cbe17da8d5c6550cbf197c14451a9806e01b28d3c5b90ad215740db913905be0cd28d2ccbb099a34b28d1c72d0bed447688e8288a3430f745f2519f8566448a8cec5b718ca31d426690df18e542e62a885bf21721c4a8cdc72d0ca945768ae8648a333016c8c050dd99762f148c080bf21b9465e0cf816b015202348cac5ff0e5617d28c9c0bb04860a228c8c0830092025a8c7c5c30b82046c8c6c115032925862e185c10092012c0cc464587de0fcc69645df8c8a19342e785df0bd61a9c4b0518b8bae462630180a892c3258403851878e361a8a8c2c64d0dc21a9a8c1cc9f078a341a8c0c1dd041945fe2e185b90ad2157416f835d065945f61b38435075945ee8a78c8aa2f316dc1f783f322ef339c86f8ce4a24f14341b3846907a530ae0428c2a8ba7437c698409981320cbc2e99127198d45d630c8100a2d70fd466951678186032c89a8c66a24f0cbc04c85d304e6170c2dc807f22ce45ac1ae832d06620acc16c819d0376449a8b9cc7321be31d28b8c0cb0bb545ae8b3832f0132174c8a18273036e45ac5f6516f80da000c080516b80c608f48b580b4a2db10d467d516b8b6e021c3d2850d19fd45a62fb865f8e5a197a8b3c32f0132174c66d496b810e02d22e9d14304e6018c2e185c10b7216dc1669139066a085c055819d037600c40eb819707ae25ac2e98c8b18d22fa46628ced19ce05ac234823f10e1174e02c879922ce45a411d85d2a2d3097c64d8bf718ea34ec060816b07ea446a8b3c5c30b82065c5f38c671912333c669824302d611a4438496b837a02ac4b58c38a2cb458405445db8bb602a28b1c71b0c31449e12f8c41191e31b402c80cb0182040489391618c32457638d86028bb7176c302428b8152181c14586658bbe199289bc1a7035631524b0c00707551e6603e807f18cd0266139808300c6026405a47678e56185204cc76704e6018c04c8217059a44bc8ae4099865e1d9c3cc81bb0b6e02646348ced07ba339c286846912c1446e02c913693af016401c80bd122b01b4054911b0bd5026619782730ece1e640ed81b7037606f40ce85c3049a018c11d891513ae026406085d307ba326a8afc4350211275e132807f13ae19742e785ff224f3104683805907ea02a24ebc2650511245616682168f3309cc0318217059a331a3b3c5c30106093419785c10b6e007c0168031226a1e648af819d036e025c1eb819502ce1d9c0de89148ecf00b489a81d70b86)) (q (ReplayFast.packedGroup 6 0x499e19c828ca4c349849325159816602bc05585b71a26437c1eb8d1100620d7c21a9159043d49961599241036606ec0ce80b3015e02ac02b85b70b72085c10e802d0062058c1eb81671936344c66780bd00fe098c05485ff0e5634fc31b84e5039234b418a9263886a2af2930c2b32482051c0f880b3015e015c930850d043a335c26584e522fa3332930c2b3248202cc0578057043a132c8be925b1a6e13946a7525b89d248e469a525187760eaa920cc2b18aa48ec0dd8c45229a30dc61c8263036630cc05e819d00ae01fc05486070dc21c340a381f1016602bc05585b7247a31742868c4f07ae00c4295923f8996086291ecc59247302cc2db84df0a6145360a381f1036606ec615819d0156015c2b4855d0b7207fc1709239229a30cc6228c55017a099c91d923d247e02a45ef85ff006a1cac2fa8c392482058c0b3808b045629828a6c1b300ce49448a69257817a46c4645514da4a248e461581bb0ad215740ff82e1028e07c40d9819d0166015c92d822519da322c66292572299496e91c819d24b6099c88c525fa246322288cc05722de1b84326820b0022001488c516f80ae17cc30e916ea4bb0fd46a4515da2ba084292dd239185606ec2b4855d03fe0b840d9805723c2324c68c80bd00da17c492bc70b24a62a3a928c1bb249202cc0d9924f247230ac0dd85690aba07fc170814703e2067402b9251229a1c2c54792570366490c9298d4d0a6a352a921d2431945495e02b81b3249e051c0f880b3033a48e4928914d0e16077403f850d24ae496629c8d4aa4af099c91c8c2b037615a42ae81ff05c206cc0ce80570b6e0fd40548a8f0c061c6c3248213099a494c92acc9b21be3262929c63d0c36067405580570b72040408380c3090e058c0b381caa4a314e466b524f817a14e465152438a6a329291ac19d0156015c2dc81010392030c91a52398376490c15d9239249b0894925ccdd249314e468e5243836606ec61580570b8630cc62280bd04ce490c1ad9231044a0ce43fd8c2b036630cc0dd8c450672315491d819d248f02a4922c5ff0e5619741465243985648fc5ef803518aa48ec0dd8c4504ce06cc61980bd033a015c059923d015217fc39586370bea02ac2dc924102c6059c0e4808b066e08e414a5241985606cc61980d3180a05c4046523f9856315491d81bb188a099c0d98c33017a067402b923d015217fc39585eb23ba301401b822300d948f603f8c38a47716dc1f683f1189e437c6265239836606ec02b82bb23c2324c05e806d0bd617b4395872d0bfe18542fb9233246f0984664523582ce058a919c1bb0366324c05e8d19033a015c2db9233183e031408184351a22437c689808107da02a2919c1bb0366324c05e8d19033a02ac02b85b923ba034c5f7816300f6059c05483ed07e24724689523199ba0aec61e514d84c2077403f85b70c0a192c054821309961494298914ca3cb16e413791e4a45f458c31246598dc21962916cc8105e23362915c3d719cd1aa634386a8a453329c1328535198546568ca80a8a44f180405451e3817a02dc64291e317c9489666282f119b945262dc9148a447482c1a1522182ce07228dad1b50391487e1498250a43b015c05b808b00de46a42fc521b8196040290cc2f1046147e623983fd090e11b28f7c48717012e462dc81bb160709bc1984689812a094a33cc07f046119ae140834289a709b405a43b184da0a520f8d20723f216dc0f881b3229e451c52981ed13d507c60b0920700ce486417382e3185647e42db85b915a22c0c5298b950af20a6c0f883b105620384113813d068610fc348859d0d261ca21d8c1f123f205849038067243216dc1718b0314a60b9c5ca85791856170c337866b0d261c8c394868d068609ec140859d23de10fc12891dd027907c62d791f902c2481c03392190b6e16e456882e31606294c1738b950d12068c05e8317185615a42ae921b05c207fc14d884b109a015c04285c30aaa15940f881e503da07cc8f78b8d098a487439e86790df60bdc119824d0cae1954136871b0e5a17bc30084f700de02a410c8b9100620e942c183b107ae1914269521d8af2199c38e82b10b3a038421f813c8d130a6c17a82270d11486e16681bb23a2089c111826f1951486661585690aba04ec8eb82dc8cf71ccc33d521780ae02f40d081c90202458c31d521580be012c03b51e98b6e47a2909c06506e20eba2fec6e10bf9484608080110465483e29c8c7ea41b4504634520b8e421a32904c3bb18e1481e2db8b79170e481c2438c7aa3e3196400b86e10bb946be136821699b71664427c5bf0e3e1ccc398416199b647ac8f8831323f2170c2db816106b6294c0f6829313d505868d78cdb23d647c42e18161181206cc8a78bdd18360d5460b920b182905862db8cdb109e47ac8f885b902c24822905c251047a47ba904ccdb235e47ac8f88c6d0b8215542db856703a623cc09b8a530842039c5a65205803a01240cd8162a35f336c2dc91af010a034c0b1817d2409481e2db8b62a40b170c8f591f106260d642db80f705d204c45bc8b4d172a2d8c5c38445090e35128d7ccdb062647ac8f89203185e038463682e90b6e2a7c5cb90c919b616dc15082bf14a62e548d782b0a407170c08b811306b1438e871849499b7336c86452018b720d2c1964cdb8b6e336c54f51e9891e) (ReplayFast.packedGroup 6 0x322c644836d8566493c130924307ea45c219dc0b301fe083c63c921d066e0f1491a922b0676096c1348c0d24610cee91582c105724904065805706da083432686e10d4e0dbc68983ed06750dbe05585b721be0f5c688835f086a0fc41d6436d816602bc2db84cb0a62347c26683b51a210cee5ce807d033a015c2d786070bba02a405f92530676005c345836d06de1c5639987150aa148ae920819d00ae48dc915820aa46b0f1410780ff016616e48d3832d056648d492bc25b04d2490c645523580ae067492f922b8c9a1b8430e921aa43b34648d38c9e98f30f1407f85690aba0c4c15d82e118f2487449445fd8bfa193290ec22522ff49646764c7985762a3c54b8487151530262dc8a60878b083c07f80cd016615a42ae85b70b72319464291a705c232c465f83c50cc611a465d90df197210d465382f11579198e2dc8a8f062a2b0a1e2cca7041e321405980ff234e32c40668c650b720bc455580b301fe083c64291a71962098c65f91c1078a32a41aa8cae878b0334632807d033a015c05f823b0515083e92b9235041e0f1490e82b3240232ba1e2d23524ae083c0e080ff195245fc1e286158a663302107c0bd019a067405580570b6e083c93b86150c7618f438d870b0baa17bc30c86490c0a198c604806d044a080c1008c6919da01f406580a9002e0fb41af922a981302f40ce80570002000c01a8103181208941018ced015210d41f691b319cd30260578057181233146768261230210d426583b519c9302605e927a8c2b49dc10780bd00ae302430a861b0e561c2c2f5865d0c0a31e40368035007649e493dc25b051949e65f483e519c131e605e80cd033a015c112820318d233bc03e80a922f214cc6784c09833a02f40e481cd0b72083c159832d0b86070493b835d019a30241128c6919da05a42478c17026233aa604c19d017a07240e685b9041e0acc19685c3038249dc1ae80cd00ae3024065816b24f6040c33092790e362fec2f7806d00760f946924c0998f6123c93c8c79020603140988c08a4f7059c0ce80cb02d205ac081927919da2fec613825b050e08e488a5279890e258a93bc20f056602f4066819d015e015c9008c6d1a0e01f4065803903b249d42f5872b0b9a185400b810306be10d41d78cfaa4eb015c111803900d949c6178831ca4d316e455552578b720cdc90e82b3065a48d2929c03500762fbc1f28d0ea48307746645235819a070407f81bea4530714564521d817a03340ce8057041e319403e921b0c2a186c395870b0bd6181490780a9007201b41138cc1245232a2907d1c1197d478e9078c688c9702f4112825b2231083e02b819d23c6486c30a872b0bd6186c385864b044602f40ce80b300ae16dc88c806d04c209a4002820f099614c466c51e3817a03340ce8223223209846335175886a31ea8a6c469197d03368a680cd23c632fa066c0b30b6e48748ba9233019945d603f807b01022f9c34fc3dd199d033634f9241036606ec0ce805724a6332464480bd246a02a430180cd0e36000c8ba523584d6097466c85371989033692081b3191202f40dd8cc9243a1a7c0ce80b30156015c2dc85ff0c061cac38d85f50c6e1864080923501860cdc19c8163198a059c14a80cd0472022a929d2570d3e49040dd819d00ae494c00191e10202098c8b25253a4ae487434f92410376067405980af0156015c2db85b924a6058c016802f01860f5c080861b0e16181435280a904c6099410c8d131a3e132c274917d1a21495e0d98067017a46c405b92691915494e0d9806724a6495c0dd925324e6059c90e869f028e07c40ce805701521814066870b24e21a0c11e822b06463372939c26304b23372929c167243a06ec0ce805724e649a406680a904c60994606c5371a3d033634f9241036606ec615819d00ae15a42ae85ff0c061814395871b0e1617ac31b861900de040406280cd181a494c0e58a8f05ba0b9c51f8b7b0af20ac488490b4981b2f8c8ee8c0ca4d3051c0f881b3017a2f8c1ee9269193549ce0b3823f24e302dc90e869f248206ec0ce80af00ae022c2fc85f70e361cb430c8601020e02a421a826304ca344468f84e90769487634f9241036606ec0ce80b30156015c2dc8d19193e334c05e807f04c6487405485ff0c061cac38d85f50c6e186491a8101066e0ce40618003018a33b40b18c27052a059c8ee823901162fea90eccd300fe02ac2db85b924de34ec86f83d71a6200bc1b983f302c634946a6816700760eec1ee8bfb0a6e487411e8ceca4df02cc2db83eb07de34c46a6925b89d214c234fc69f0566453465f8cd3028e07c405980af015616dc10b8d4b006248e41eb8d4d0a1a34ea34fd14d0d3e478e653914d238249040dd8cb123c6051c0f8819d0166015c2db807f04c602a4301871b0d46496c65d850d198614c4265917d1972499626e8cc0a4c314dc654525ba29a470492080ab00ae16dc86f83d719720d7c1b9843507520eec65a51c18b6e470234fc0b30b6e1a7c919c3f507e2352492d85308d3f49040dd92610d3e1a8c352872b0e361c2c2fa86030c364994664923304ca347c935d2391a39499693086a30e36180c0d9819d00ae49ac64480bd24ca335c0409239015249b61358cd8a4d74984351871b0c06051c0f881b3033a015c033807f04c602a405e91b119164994934c50d2485))) (q (q (ReplayFast.packedGroup 6 0xf74190825900d202cc2db853109d203343cc819d00ae089c6988d3b07d64472606c0692472070406685c30b720a141ad8c0d18fe267c66b4c0da4d601a24cfc33905e2267a190c069016616dc91980cd00d21e640ce80570642026463c822718190c860668799033a015c1138321181a31e6939825d19913036054911d0bfe1cac32e8bf5a4ce31e2190c0692472089c0668799033a015c1909149066e335c12c9246864306f40e085c30b720d7419682b3064209646634321819a01a43cc819d00ae02a4301871b0c3248f490d8c6c81ff335c12c80a90bfe1cac32e9267051a347419b91491a1501a6034861500d20c840da805701fe2fd464f80bd22e214dc6768339181a07746694bf597ea02cc2db80690a62132c19081b5019a067402b91712392318405e9173243b1e6463381dd067545ce2db83ed07e245ca8e4d17117ea02cc2db80690a62132c19081b5033a015c03e91c9243a48ac19d83ed07e24952915c0bf0a6e322a90ec1dd1911472605e807d22e203fc5fa8069033a015c29b921d239202a419c9244a43b02cc2db853107da0fc48f18339181a07742eb51e399de1374672517180d208948b851c980d245c629b90db8a6633ba07fcbf5016616dc034853109960c840da81bd01fe067402b91fb1926490468c807d017a448419d822521b544862db83ed07e2344c88fd0df1a212fd60348321037a2fd4133825b21b714dc66e4bf580d20c840de8cb104ba4982034c321037a01a4340c68104d209ac65846819986099c68f40698d020c840da81bd00d2330c6528d1f1a9a33640668c8100fa067402b8d490152180439686550c460bc40ee82310472445c0a98157000611a46a0919715e70f7460040698d020c840de80cd0b6e01a465f8d1918f6334c1788af307de2e661f985d38ba634ea579ccd303ba033463d807d033a02ac02b85b701521804301872d0e36195435182370a1a34ec86f83d71a620d7c1b984cd085f494469240698d020c840da81bd033a015c2e183f5085e0d6c0348b9900fa02a4301871b0d462bcc5fa8c85196232ec86d8ca897eb447c5fa82251989447e2e181bd036a0d6c9208cc51912333c86dc33908d22bd25fac3f5033a015c03e80a90c061c6c32485c3037a06d41ad820b0566332486d8bf5193611a433150db97ea0ce45f2866297eb01f41fa8af5223e2f962348ce69733170c19081bd036a0d6c1fa80cd033a31946378c6118d2089419c87fb223d01a619081bd036a10bc1fa80cd033a01fc0348c6518de318463482250672447a217c3f50d0203340ce80ab00ae16dc21781f10f32319c8b680a90a1a437c1eb8603233a31cc1af83730e3631c43519250885f0c840da8069191201a421780af0aca157466684ed876a14e4276442f87ea1a040ce805700fa02a4301871b0d4601a457986050e161b7c300872d0d660c840de85650aba16bc2dc839d09ea2f945cc8cb1197611a41b383d31586122c2448b770942140c1778433085e123485c4be5899a333c2348b7695e702ac02b85b7078e0f5c1af83731996329c61e85d680d30fd4340819d00ae01f405486050e161a0c301871b0c921a8c300872d0d6617fc39585f5064206d40de80ab0b6e2bcc86f83d706be0dcc1ee90db17ca01a45fa816b23912f9603e8cb517ca00ec0b5808c80d301f402b84cd23020eac03483bb232e2fc286dc057190a326464b8c3d899a4942579c07d07ea06745798d13181311a41e8c50d07a12bce2d785b70b720bc4561832315a211a4233845f0a16141465d8b9f057b0af415a90b8878b16dc2dc83c519251a0619081b5037a03342db85b9017a02dc6308c93193e32945f183dd19120f1664d82f10a1a11a4560432181fe0c8461c433ba2420832190c0ff18aa48ec61b8321019a30bc03e819d0166015c2db82610676317429884cb078a083432686e10c0e02a41b7c0bf06dd0f16112836f987a14d462c433b81fe30dc1308c552476033461785b70676313c234836d8a1a2de219dc321019a30bc03e819d0156015c2db90df07ae31341af8373099a312401d83bb07561a84351872d0e36174430180170152031c05e8c05186604a4620432183ba30e2107c2f1187103fe2b4855d01fe083c1e2833b06da0c4c170836f0576099c02b832103b2082a190c19d0c921c6c340832086df033411291e3057616e41b78c89127b0bc4530436f844a0aec60482f1198a331c1aa8a6c86db0f141b6924d019a0db4637820f19260f1492080ff0166487419d8057245633d486d836f1a3e24f491880bf181924f62db80b30a6215942ae8535127a13c21b7c0cd18de490402b85b704d245c4106864d0dc21a9c1b78d1308d22bcc91ac50d199145c62db84cd1a2224f686f8d1308d224f288fc26900ae02fc92350db819a31bc03e9241033a015c1aa9231017e096c6068d1f07ea447c63cc23b1991303612d80b30b6e14c4265820d173b436c146436d816603fc107921d06760f1406691a718c20db491a9257019a318403e819d0166015c2db8c8f0696322c05f8b9d194a14c4265828d0cc21c6c324918119112e7664583f50b9e32221b6c0cd18c201f40ce8057044a323c6458c8906da480219dc20f01fe03340598c79067631bc8d38c60867701f463c8337078a083c07f819d0166015c2dc921d0676089492591a7065a) (ReplayFast.packedGroup 6 0x33c0a485b91586033c606916b1a9203343cc819d00ae06fc197814b0152099489380cb1871052e0a580cf1891052e0678c0d22d635240a591270a05033e60680cf1a9216dc0e081b71946332468f848d188a10d4689850d08d22d420a4c149181a45ac6a480cd0f32067402b9153086e02a40df8bff065d10de60680cf01fe03340348799033a1804396862302aa032c21b8c44a2a70524606916b1a9203343cc819d00ae054462480a9224f03340ce80ab00ae16dc0df832f04ca30e4669843508d2075c667861b07ae1c2c1af83730d4a0ea41dd8cca9893180c38d86190bfe1cac31b8c0d01fe01a4066819d00ae16e40df9155191e312464bc1c922a6486a624cc0d22d601a405980af015616dc62a8469189e0f5c8e4837318913036067916b1a9203343cc819d00ae06f468c8cc91a3e099405486010e5a1acc24691271a25123606680690f3245ac0ce8057019e352468f8cc904ca02a405980af015616dc1eb91c906e6343a0a4c0cf1a920334034879900ae16dc0a68149091a07040da81b7194631146648d1f086a09945a8850d181912366a4848d065e06f42818bff84ca142661c8cd3086a2d4a281c48d037a03fc034915522d603343cc819d00ae02a4301871b0c3231040eb84351a0d12360b380cf22d635240668799033a015c6648d1f192609940b4816b0152307c5f78601222a1cb411c85d10caa2ffa219c5b915860bc461c8cd3086a122a217c0cd0f32076c11843d3a2d6352403480cd016602bc05585b7246e0f5c8e4837318e10e2e644816918290bbe282850b056d075e02b8102819f03343cc916b033a015c6a48bf10152181438586df0c021cb435986230b5e16e4217923703ae33645cd8ccf06ce325c64492090716334c23483d309122b0c0aa848b0a12140c24682ef019e10cc85c438b86ce180439686b30ba217fc39586950bd645ac066879900ae00e41f28ccb07760f341c580710296079c00b41d79a9210bc91b80cd0f3245ac0ce805717e202a4300872d0caa0bc40eb8231047248f20ebcd4900d20e7407f80b3015e075c2b2855d247e086291ecd49085e48dc17880cd00d21e648b5819d00ae2fc405486050e161a0c1ce80ff016602bc2b2855d247a48fe29c84eaa47b087414a82b3066e0c7291dc337052948e62dc8ac3157a11a421a8c4ea46f0334919c1f1246345b4640522d8a1a0f4a904cc89019a319c2e185c117ce065c8f5c16b19a611a44704c97833a06d461c8cd3086a11a42454bf184c649b2217d16b1a9203340348799033a02cc05780ab00ae16dc1e383d707b20f742178cd9199609ac8e480a8885f00c48b580cd00d21e640ce80b3015e015c13180a9085e47246388bf105e200d48f59197036a325a8f5c5b924c631228e4c6030e361a8c1af803100ae0eec91f83aa885f0334034879922d6067402b82630152180c38d86a3016602bc91f842ea2fb31c401d83bb00dd45c61598216a2d735241f983f11a99352629b80fe99df0f5c6674ca39a3206dc64f4c59a2aa341a21bd155188103fe03480ff086e337462c8098886f01a407f843722f233c462cd23919dd302628683ce973316dc92d43cb84c60bc4009801502b20f2c11b4437819a1e6407f8cc504c6067402b80a90c0a1c2c34180cd01fe31a4034819d016602bc0558ced198a098c17885b70b722b0c19184690566339c1eb82bf8062085a07fc0cd00d21e640ce80b30156015c2db82bf0a6248e426584e9086e097407f81b5173202a4301871b0d4634d46a58c5922fa10d469f83ad06be0f5a5cccd3507e2352a07fc2bf00d248e407f8ca2886f0afc034923901fe328c15f8069247206dc68e42bf857e01a404c8c79086e2e646044d2b85e22aaa5ccc3ef1731302606680690f32026463c819d00ae02a42ff872b0bd600e4113806c886f03343cc819d00ae33646a68d49015217fc395865d044e08ec14342bf80d2026463c80ff019a1e640ce80ab00ae16dc60482bf1902329491681b518ba35340658d4901521804301872d0e36188c351815908d2350486f83d71a6e0d7c1b9843507520eec69542bf80ae033403480ff013231e46048799033a02ac2db9171086e14345cc80a90c061c6c35182bf18c231ec63a81b521be0f5c6178c7306be0dcc21a9209075110be05580570b6e34ec86f83d71a620d7c1b9842e973316dc1fa8b98857f0bc42e185b9049a08ec4d542b7857e0adc85c44378f3206742d785b91912319c5cd916b036a02a461c8cd30c02180c30280cb0e5a1c6c38586230c321b7c21885d7086a042418a8abc8863032c23485090a0605640aa848909160bbc23d8437086242e28b8c799033a16dc90391eb056645c4644916b036a30e466980cb237e10d45bc84690bad45c617890c8a2b3437c69d4c098f3206746498c6f1a3e332468c81b52242311405480cb0c021cb43598c09181b067489080a90c061c6c35185b71a26456486f82b31a2210d48df4bff999203343cc80ab00ae16dc01c81db002e08cc1af8bf58a1a47ca07fc06901fe026463c8bf48c8b191469b83eb1a812fd602b8039044e01b42f7871b0cc22fd414443218bfe02a207fc2270642303411e8069247202cc2db853109d203343cc819d00ae34d407f8bff07d60f7469f514987ba344a606c0692472335a190c0692472335c2e18c0d04a2)) (q (ReplayFast.packedGroup 6 0x33fa304cd410aca15742dc86088d3f32ec67385cf844a173a304c4f5234a2b3a118c265002216e465d82311a260cd419882b30c1108c665d81dd04ca2e7c0d5807d0b5e0bc411882370646147c28582bc8c13015c891822519fe0d2c67345e9a352195a011c0230a66352a281c225173a448a246c34b1a0d08d616c921b17fd05462998d1c804711a401185b702a2437c1ec8533046a34d41dd8d28878b015c1f8918b078910c605f80b717d10f1602b86a30c920eac1dd8cb519c20774112820c80d311a40d5807d00ae056466285d7194e332c05b803507e208941dd806901510a462db83c4846b16e4556422d85220d2c2f24157a282339a0a8c5331a7d053e11e899e804705340a881570046053c13b822d1a31053e62a80110b7208b468c833506620acc19b9217193e44e46834023829a053c03e8057004608d412b827104ee0dbc664912119ba02dc01a823d232a022a11ac0110b6e08d41e2c08707ae00a405a42358a6611a469f409d84760a12011c4690b6e0bc404e8023005233ba0abc157045a346413b91db1a0d08b61788cd282af018400885b708d202740ab83d3046a14cc86f8d3e82af018404e846902a205340a7807d0022015c2db839d07e2055c11a836f1a2602dc01a808707ae0d7c04685f90bee1c6c39685d50c02005c11680a8846b15942ae85b70b7209dc29983350a620b64278415780c200446678cc9019f021c066c27701690276178814b05e211a40a6814f00fa004402b83f1199e056404380b7006a02d40468257232901a630191a900e100460668011017e02dc0348c6917c20f7429b923680d3055c2dc8ac3019e06dc00880bf00d20bc4924922480d301a404e80af199a0ed42728cd682af027400880bf016e46cc0ab8ce70a7234fa0abc469002203fe05f917e813b033c0db81b5002202dc2dc8157013a14241c580fe8293353421a8c5c81ff16dc68c8c451a3e2fbc21a83dd02922d4204ec0cf036a06dc00880b702b208d41b782f1078a027407f43c5878a0f2e1ee8bfa878b16e493140ffa47234ea04ec011016e033c0ac81b706de0bc40da82350196055c04e80cd0f320d9c2348d4d0a1a03fa1b7cd1917de11a48a4423597fe0f745ef415999a62f9c234869e82af033c0da81b7002202fc2dc836f02ae14dc9128ced086a2ada0abc011017e02dc29b8be919da0f745f240cf802202fc05e80691916033c8aa8c8e819f004405e80b717c60f7464480cf194a0f1464f40ff80ae00e40ed91f1046d033e00880bd2455004603480cd016616dc067801118e6437c5cc92368023033c07f80cd00d21e640ce80b300ae08d400881b5036e17a428180a90c021814396870b0c46195435986df091a2e642db848d21be10c41e58157019605641788608879731741e58d1e886316bc2db8b9b1992175c61c8cd319b210c45bc448d989a333468883cb81960bc40ac4007800e01ba0abcc45189e0f2c916401180d200446a480b3019e17a4197826501fe455466340119a9201a407f80cf0a0608d40668799033a015c054801122aa0cbc0ab8cc70b6e437c0668799033a015c05486010e5a1acc11a848d245a33fa246c0af0919055e0678cfa8023181438586df0c021cb435986550c461e640ce85b7037e00440ab8155002630341788d111a3e437c9168d12981b180439686b3079a175a008c19d0b6e0bbc00884891a22302686f860987a2344a244c5b907170bc45614011994a347c88b82f104720564008823085df32241c58cd3091207149018af4857f18240544235819e03fc06680690f32067405980af0156015c2db8235036a06dc1e985e90296140c17880a90c021814396870b0c46195435986831a920afc86f843717fe0bbc065815285df0bc42d78477085e34ec5cf846721920bbc1914bff98aa11a462744379a9a11a421b42bf82960bc42db8d3108d234b419183d705660afa2f4c5e904c609946888b991a3d17a66648ccd17322fc2246c35f075d10be1e58c08846b033c07f80cd00d21e640ce80570b72052c281848d037e17a41978265015217fc301872b0e3618dc30c8235085e315464b8c9e885f08d403480cf0296033424681bf0bd20cbc13280ff0a061e640ce85b708d210bc86f8c9b2236313a217c0cf019a1e640ce8c992236313211ac0cd00d21e6407f80cf0a06067402b814b091a06fc2f4832f04ca02a4300872d0caa16dc0b3814d085e08d4698442f829a059c06680690f3203fc0678503033a015c0a5848d037e17a419782650152180439686550b6e11a45ff90df193605a40b58c2317ee445411c842e97ff11a464c8d2d02d646ca2f4c0ff00d203340df9155019e02cc5cc8cfa891b01a407f80cf0a06052c0668799033a015c0de83d305e2098c054848d0c021cb4311865502a600441188239019a1e640ce805701521814385868301fe02cc91d831e8a0716dc29b925d1a6249bc8ac448d82ce033c0a581bd07a6098c17880cd0f32067402b85b701521804302872d0e1619543418d49091a34c46a68235993e437c0b4816b1a76309c5fd850d222a08e411a448d87a6098c17885b708d210dc18f848d1932437c1e2448d8b7248a221bc5b70bd10f4e2db8d111a32437c2348d128297175c2348cd2819f03343cc819d00ae35248b580cf1902319c1e98265015105262868d12819f) (ReplayFast.packedGroup 6 0x31e405486050e161b7c00385c30a12198c57a835b023a10ca284c2d10a11181e24585b704ea181c3f6853109be34723f6c27500c61f9600380110b720bc43f280b48c0f09d42db853109be335a245c48b13aa01f402b87ed0d0202a430386e10e1a30246618cb900ca2f92604c36d000e2e7611289628917275403e80570fda1a0405486030e3619241b6848b173a0bc4658845f044a13348c04b9d800e2d42245c0070fda15742b2839d09ea275403e80570d0202a4302870b0dbe2e742458cbe973b001c3f6855d0aca0e7427a850b19b11fb63f683d102a11fb666489d506da001c03e80570ad2157412e80a90bfe1cac32e8ca7044a0a3493386630fda32225cdc53319ad0db611680070b6e2e6c6048cf1173a2e7c1b68cc4973b02645ce4c09845a436a5f2c52b09960ed25cdc22d000e2e6c6624bdf85e20aec52b4b9f8b6e45da34fc2250d3d2e761ce855d0aca13d4654850b19e12e6e2448cdc906b459c1308ca8845b08b41368063000e004441a80b497330d9c9164b518b722b0a55fc43502052ade6888c0908bd27560d481ab1a310f460038488845b0f442dc826f00220cc40038835045920be8ae80a889db098489143d1800e00442db84ed07a214dc8f3882d223d0f462768d1909da001c03e801100ae16dc0d585370d02117c05486010e5a1acc4168d1121be0f44689482d88be32c42b2855d0b6e16e41ce84cd09ea20b44178b75157e02d4664828f04562752276c0070b7213b456182f1194d13b629b8ab700ca14dc2b2855d09d92ade00385650aba13d455b850b000e16e41c58cd88917122c5bb83a716352bce39686b2956f16e456182f11999267e02b80a90bfe1cac2f58071000a0cea1e8c3d119911fc627a850b899a2dda269c0a922c2040a246c26f0521119e2db912a885f143456843cb8a1a297a1e2c06309a503fe2b2855d0b6e03fa0abc6230caa1acc0ab436f84ea2e62191c339155108c602b84cb067608948f14157835201f421740ff84e214c429a84f080d30aec88c402384ba099c65440078b6e008c03480ff21be34c42338157000e34641189137033e460a118cd4d06de09941f9807d00ae077411884cd078a0cea003c15700fa06a40034157816e0f2a003cd4d04ca16dc86f8d3107e6015c05485ff0e5617d40038ced07ba0b645fd40078b6e437c0ab8d4d1a620fcc1328057015217fc39585eb0c061c6c35183231a9a34c41f98057197e133400383aa88cf01a466943c5844a33b20abc5b721be34c41dd83d91a4903fe03480ff02ad09e62668acc82af008c0348d4d1a76055c68c8cd30a1a09e41b7ccbf18b2026213cc0690b6e08c4676822512e508c600885b904de12341984157804601a46a683ef00fa015c0d4826b0152180439686230caa1acc2178cd280d3008c008815700d209e411883c5016e0dbc1398290878b01a4011815704f208c422f826524ba06ac03e8057015217fc39585f5078a026466e82d906dd0f160ab8279064700441368290846306ac03e82f1046209b428580870b6e08c41eb803104da098c92e805701520f1430286070e161b84341870d064614ac15980630996086a1e2d25d04c6015c05485ff0e5617d46788af305b308f415b427980d2055c01182d904f20f1405b836f04de142a1e2c02302ae01a416c827908be021c2db83d706e60d7c12b90df24ba06ac03e80570152180c38d86a30fe209bc23383c5099a1a7a3f8c02308be015c1e98cb1187a343a13cc5b704ae157486f856509ea49740d5807d00ae16e418982f104f21fc405480b723662bcc56784cd23411fc612b855d0aca13d40d585b90c0a1c2c3418323159e24e4102853919811a7e8868cae88cf117c6888cb90b9e339216cc157046300441484069804600442dc823100d2052c6648273066a0cc404c82b305b20cdc8a08c391912032c21a9217029a2af222fc32f1a3d01a611885b702ae437c011925d035601f402b8cd9194e3324134806908ce462c22f4069804633646538269046233240ab80870b6e09bc1eb837300d1117e30c80110b720cd4159915f1872476c663423182ae021c011925d035601f402b85b708be095c1eb8373046209b46658cc5007602fc0ac80a9011217fc39585f5238a023a285c3dd086108c60118cd908ce08c222fc157010e008c92e81ab00fa015c2db846708be018c0a58bf101520f6466591c907ad119e05b815888bf008c1188cd8856f00d404742318046497403e81ab06261a0402b80a90c0e1b84386814b194e1334295415788d2008c92e81ab00fa35041188ccf056e344c139826f02ae1a7a15bc469199e08c412b80231a822e7c22f846724ba06ac03e80570b5e16dc2dc82f115a2141428587f104da339c05f80a90c0a1c2c3418323063e0ce464d8cff056e04745ff47f1804611a46a08ccf05e208c412b925d035601f402b8cbb057a02a405e8c9b0fe20aec4cf8bfe8fe30c4c2b4855d0b7229843f6c2e1023a0b6a15ec469197616dc2dc82f115a2142c2828b9f08be119c0d585af0c0a1c2c34182bd064508d605486070dc21c342954231804611a46a0845f08ce49740d5807d0022015c2dc8ccf04ca1fb468983350566055c05486010c061814396871b0e16195430c86490d0608d41184157817a02fc0ab8c9a8fdb333c2dc82f10fe21fb405a499f823a)))) (q (q (q (ReplayFast.packedGroup 6 0xb4148843103e202041d98cb119921854286845f04ea0dbc23281af1a31119602b846501510dbe1f5836f1a21119602b86030e3618648b8810087670204003814923f631bc2dc8085002205940698c1f227a059c148843123c2337460885ed0e5a17dc1d981a11926453c0468bee87670a440a48cdd000e31bc2dc8085002205940698c1f086230442f5872b0bfe096c040805701520fb468c41498522001c008814907661854232822d0b6e437c0438007002216e45f285b7010e00442dc850307ae001c02b8c69185e1e6464080bf07e602a4301871b0d46119c1af837318e20eec8ba83a88a07001c02b8c2b18d21e6464080bf07e602a42ff872b0bd6119c1b9917c88cb018c13a896a8767001c1168291004616dc0a490df078e001c1d98b9f18e632e405f8c2b0a050ece14881490b6e021c00885b907660f5e0b2802f07ad0ece0118231078e001c02b8c8118d231948ce83f3017e0894233837318e20eec4cf85df001a0832118c0070022119c0179111173105261188465173a16e4042801102ca00bc0a483b31a5a018c1d743b3846211945ce85b9010a00440b2802f0292001c0f88063076614341d78ccc8767018c69b8d4f09ca0eca232c007045a0a4411881490d022e742188c2b08ca305c5cf446584621a045ce87f10fd90a2611c8288829308c4148800703e22e746158431156e2fc45ce85b9010a00440b280c318560e74322800703e2015c23280810152180c38d86190a0e143c28681490205143e02b8abf19a5141e4978c5c88cb015c6678c4f1a7601fc21a84d288bb339c662850d19e108c6003801117ea08c4031827506de31cc15ac085016908c6604829117ea0ad404280110b720594012802f046232e493283b684630a445fa82b5010a30ac00884310b720594012802f0046117411284650a0e0edc1188069189d141e0348c4c8463077403f8057099608c48c083ed0c9a315437082bb22dd11761488ce719ca020422e83b68a073054626446580d230e222eccc50a06077411842b58046001c63a8c65000e319c0ee81f10a0e143c0408c69044a02fc5cb80570b5e16e41168c7b22e60cec05486030e36192488e91230456162c15a8ac308ca117485c4bf5802216e45fa808502ca00946028275016930165fa8c2b18120a442188023180a339c60bccbb189e305611280689813001c1164431802202f405f917b086130161b383eb0102008c2dc8085002205940618c2b00ae02a42ff86010c061cac396871b0bd6174430c86491802301461b91bb020530162dc80850022059406980c31856015c0ee8017006e305c60282250576448a600c5b9010a00440b280d3198a30546088ca697eb001c5ccc53318fd18569398c7919890a4600381f1002216dc2dc8537052231bc22f808502ca00bc5fa8cc9052314dc008861504da0f441484615800e00442db85b90c2a2e6404390df17cb0f5c639802f02c92e6630a85370d0200442b4855d173a30ac1e882e10b7230ac00381f1045a1fb43f885d71976313c15d8a6104560a3c4ce47f18b7202140088165018630ac00381f100ae02041f7850d194e30e415d81010c361c2c30280a9017a02dc644914f17cd1fb6003822d0b7202140088165018630ac02b8cd91a9a1fc403f925d0c361c2c30287ed015118562ae85370aca0e7427a8681000e004402b85b7045a18541e3808707ae00bc1af8373222231c4640919d07760fcc1d588490d461c6c30180a9016e0f745f046158aba14dc2b2839d09ea1a0400381f10ad219145ce8c2b05c2185403f8be50a1a469469d8b99189d2f962dc8085002205940618c2b000e08b462e814919860aec8df87ed817a02dc3f643d18b720f425cec00724652e6e61c921719110a4600381f100223204148916c973310d45b046158aba15941ce84f50d3e18525bac2bb0bb51fc602b8c5d0fe2330a55bc1ad18ba313c497c50d18711fc615d81008fdb32948a78c008d3f33642668ca68c2b329c61c82bb1539181e1338ca687a302140b2838b804a02d21b6c6b70bd508b60d681b118aa30ac63d406b9962117c2b2855d0b6e13d468884cd16e9001e0038963045a001c0358b1a85b315942ae839d0fe108b6003822d05b20db41c5832f01321a7c5ce91c287170db416c822d002216e413b8331066a0cdc159838b0a660a4430380a70a060f44907450399ce0fb4676438b84ee00441488615199d0db600385b90a060e2c1b647e586722a921b6c2d906da497468c436d8a060b64008836d00c60dbc13a82910fca34441f58d1286db0b641b691211a310db63f685b9000e140c178836d197e089449747ed85b20db48e082250a060bc42dc8007125d198e3318af48d670ce457a45d38b6e174a34fd17919e1140e16c85030bae18561f68cd28a070fc466942d9845a001c1b682d90a06026434f89628a070b6400885b904ee0cd429985030c0f0b3468545038c2a0db45cd825900220b64245c5b9086709dc19a82b306620cdc1e8c0570a050b661b6822d000e01f402b85b713aa31e405486010e5a1acc303843305b2122455b42d98866181c4ea807d00ae0db41168c790152180439686b30bfe1cac2fa800707a2117c5cc8d1307ba0b645f743d187a210ce303822d0916331c2198ccd0a76142603184e5076910ce2458cc913aa01f402b836d045a) (ReplayFast.packedGroup 6 0x453455241598c0a02a20a7c05b0b8601ac1ad8023035201f42db85b904f2053c0ac82f105b60a442348c9f0672030455483c901521814385868324e20b6417742918b860d6c2b4855d05210b6e2b4855d19da11a4148c1490522198a0acc0890b860d6c6628c8902b21aca148c12105c1053e2e185c10b7209440cb829105e20b6c1978469193e053c5fd432f8b722a944d18339047a2f8a16dc5b919162fa4676816b08d2227a148ccc517ce3224669816b067211a44574279800e16e45d98bb7175e431c17887e4837f04cc0a4c5c30ad2157416d83570cc501ae03580ff8a6e0dba035c0ff199203fc29b845f0292344c035850d037e06d41e941bf837e052e0038bbd026633d207fc5690aba052c65d827905c2313c15d80ff199d09e60a58007065e2f12107c0b9232d052e2b4855d041e0b8429b806b073a052c17883d704f1052e6538c390576052a107c53700d60e740a481b503e2463c1488049041d0a460578076841f083c17884890b6e16e42348437193e2fec286816b114509e62db85b914be295c2868436841f2f9c8f58c8883e3001c8638489176503fe2dc893c80d703fc0f88d1308be48d407f806b08d234620cac12d032907c60f880ff0c120bc466741f181fe15742b4827905c20a442ae856509ea07c429c820f19810a4629c8d4e84f315740a480ff0b8615a40da829102420b6c1ac80110cc5083e15d820f04f107c62db85b903e20bc41e54027804e0af600f8076852315742b284f5000e2ec45ea8bc1218e142a118d195011d05260a489d5045a31ba0a4c007029214dc1b7823105220af45de8d1308be143467a813307a7001c5de839d00ca16dc1e98077009601244b091d911b90af62b4855d05c216e417882bd1976313c15d8a60857b0bc42b4855d05c216dc2dc82bd085e2b04283850d0576330a217c2ef05790f5e24482ef88d22ffc15d8cbe857b0bc42db85b914ae297c234850d1a990a46118853706de157400385650b6e16e427a8291177a344c6588d1108be017c266850d00d62b340a688ef12c201da148c55d0a6e159427a823106de15a40a482e10b720bc41488cbb189e35048d282bb14b90a46118853705220dba13cc5b70b720aec6268c5d0a0e09e2118c53706de15a42ae814905c233246538c39057607c41ce814b82962a3a0f8c5650aba333427a869f1539055e2b4855d05c2001c2dc8bb117522ef48638bde829307c429b836f05de046c0f8853706de0f5c1ce82ef029216dc0ab8d1319260f4c22f850d231e08c446e816b17dd055e1ce836f0f3210bc0ab8cbb1936174c02d925d09120af4054823101722fda0abc2f10b6e16e41f7850d0fd22b042348157193e1cb430080a9017208c45fd442f873a10dc24443d785de046c2ae856509ea0bbc2e185c10b6e16e41eb8d131962344422f882d099a1434566814d231a23ba1ebc2f10c120a4617885b70b7210bc1488d4c86df48c4903432f824233fa177c0070b6e16e45de8bc517aa0bc428690c715810b660908d0685230bc42348b5083e3001c5d9811b199e14dc66c83ef194e016c0038bb318ce05243cc8c8903e202a405c8be704630124030807683e3181438586df0c021cb43118cd907de329c669846905de055416c8013181905260a4826304c232c20a4c6071991033667f801188d2341a003c0cd0292001c0088524819b05242818007802216dc2dc8231010e0f5c0038c670522001c6348c65044a16dc11890df078e05240f885650aba033419784f5233a456c47f83dd22850336066809b01460524008848a846308c40088c2b0522052400381f106de0cbc22e8431229e450c8e2828488671c2c3084431819a001c0f891cd0a1a473a1b7c149002230ac2dc827706620cd48d38337056616e4042801102ca030c89e8167185603341b79217035e327a1b7cc33034a3152118c291000e31946348007019a026c0518149002216e45ce843318cd0336066836f046216bc00880cd02920dbc232823086df0524008836f091a10c2118c0cd010e00442db85b907ae033414885b721be0524003805718ca31cc634822504b608c419783f3099a4872287c1d306b903360a480cd002209cc03182b50a1d16be00881490a4b09cc1e8450f82920334281c01108cb16e41398335059a001c63640cd829215a42ae80cd06de30ac21883b3972247941a582de86df02fc05e8149000e483463040cd829200442b4855d0b72033412b8331066a0cdc159836f010a30ac89e8165234e0b7c0b380c3069620d45cd436f8b72052400882570662001c632825b23da31a2066c3b30522052400381f100ae019c2dc80cd065e11741f983ef238614942eb8225127208ac86e40cd8b720dbc042801102ca0094066814887670ecc03f8081199d0ece00381f1052205241b783b304ee11741978057015217fc39585eb180214342e78cba876716e4042801102ca030c89e81671856052402b8331066a469c19b82b3173601fc05485ff0c061cac38d86370c3207240808c3286df0a440038c6918ea31941b783ed18f50dbe112800718ea02040a4801100ae16e40548603173a319c38d82770c92467c19a42918292001c00885690aba16e41378331066a0d2c8fb82de8293001c00885b70b720524637808502ca00bc8f98007029247ec63785b9010a00440b280c3004a)) (q (ReplayFast.packedGroup 6 0x1a722a8c6e10e19100e38584028a4b1c2c368451b8e1618f2244c72d0911146639686968a2f1cb432045158e7616fa285c7390b7d141e39885be8a071cdc2df44ed8e6a16fa264c7190aa1131e389855088ff1b7423f44038d7a100a00bc5e1002d13162ee8016891b176400b448b8baa005a244c5d1002d11962e68016832b02f402b819488bf016c276445d819601648a84193833e064a21bc063235d10c62d991f8885f15f4262421780c6085a213c5b70a2d087e031821e8437018c10d421980c6086210ec06304390bf62dc82fc884b15ec2d344218afe1082211c5b70a3504460308110812f020c04b441f8afa13221ebc57d098d0f4e2bf842687a315fc21143cb8afe107a1e4c57f08490ede2db8518876b16dc28a43b38af616a21d8c57b0b550c0e2dc830285f716e417d415f810a057a0aec08502b9058e0428162875f01941da4011878e00421b7c007227d0d6e2c790e8865f0ddc8674323800e2f52177c007179d0b7e0038bcc85b7001c5e242d9800e2f0215ec007176d0a2e0038bb2850f001c5d84279800e2ea2116c007174907c60038ba2839b001c5de41bf800e2f4a0cad1b500d9064e03e80c702d2054a0c8c4b1006505962f7871b0cc2499a0b0c0bf1821055e185824c82a3064c2e48190829709740608339050d03fe0d4805b0576486a066c065076d02a6370868480d73f6c15d8f488023008c2b4855d002230ac1d940118152481c011806b240216dc0088b788153008c035920118da01ac01180a9240216e41968cc705262d4411589d88153008c900801080d701ac05480230aba15a416f85e5004606f413781be815303fc2e185c1004645040cb80cd0b7209bc2ae856900d60b7c0de8331029602a40a88c9e8153170c2e0819701520546234875f022a4762054ccd301522fea0a5c0230aba15a403582df037a17948ab41498d0e1aea066c06b052102a60b582930ea21d2a035c5b9004609bc1a58331015e0524897802304de0d2c8a38294809b1cac3104023832a33fc011819519e9008e0268c2b032a03340d981470ad2157416e8161004616e40428165004a00b410b827503e1008e02681470ad21574615819505ba058403585c306ae198c1e480cd02ae16e404281b302ca030c8a780810aaa052c0a88023026a08b42d58c410202186c38586050152073405d8bec839b33b4675842b14e22a220cac06b009a001c0668133178a2ef40abc081036644f40be8167229e30ac0038bb7175246f45d18ba504ba01640d6803d029e022c2fb872d0c0209e20a7c007047a2eca066c0cd02ae0134003814f1779055e0668063009a055c00382bd1789055e066804d00d6170c1ad8615032a053e0ab814e832b02046158007176e46c45d48baf00b206b419c8195174a03145e783ed015217fc301872b0e3618dc30c81cd0202040c15984870cc509e605483ed179d06560038bb3176e170c8ee8ba304a208f44db40cd809a001c13c804d000e03340ca8bc4819b01340358c2b0ad2157417085c306b60654331814702c20f2404080231856052c04280070b722ec45db91b117522ebc15d81ad067202a42ff86030e561c6c31b861900ee2e94069922102c501de062810080d70334136804d00d606cc1e8406b809a01ac6898cf5000e2ef46648c93028e47ec09c8d170a6e117c68c850d23d101ae0668063009a30ac0a385690aba01dc16e806a80ef0334031804d028e0a2c035c161235e007c03b806a85170334031804d05160af60ab807685170acc066804d1856001c5e28baf17522ecc04081a300b2098c29b8bd507de143417183b1047214a4384870f0e361a1c30c865b2421033602680cd185615a42ae82e10b7202140d98165003a051c0b0828b21860a420a8c15118810a460038bba851704cc0354279832a2ef20f8ccc70a1a3432066c04d185615a42ae82e1019a06568618157809602142e185c10b7248120a8c2bb195d052e02c805b186d03360a3816100d7001c5e2853717aa14345d9404d80d601341b7827523be474a026c0cd19ea033413c804c819b01340f8814b0266046c2b4855d05ba0334331414b809a07c40a58156809b01ac03180070b8616dc0a5804d177a344c66e8cc902a2117c2868077009601244b0824d238a476443c404d8b86052c1ad85b9009a339c64d8ccf067234aa0a7c06300ed0136035814b0b860d6c0a7806300ee1704024804d07d1053e0038bb723aa053a0a5c06b0a6e0524031819504da14e40a5419580ee00841d7414b80c615942ae84eb057a08620a4c0070a722f4a035c06b029231b40038133175501ae0a48c7500d631bc0118c690b860d6c6308c6f18ca481c0a583c90d65052e04080c10346016c19c828b18ce001c5d5805f047a44bc5f041498292052c0ca4279800e04cc5de4195829201ac689807d1926067c0a891e719ea337464980c11962016c12d80a90c021cb432a845f1992096c0038bbd0b8617040ee850d046608e411e8bef032a46420dfc0830169053e00385b70b722f545d98baf0a1a0bc4191414980d6001c0a48bc5029e04cc67f414f999e0bc467385c306b6326c19c9268829301ac0a78279029206fc23481331a0d055e2e1813306ad0526035800702ae431c08e814884f3334c2348149000e46b20a7c06b0b8616e41ad814f194e32a464282f10672) (ReplayFast.packedGroup 6 0x43f419f4c4d860e0bf2624c36107720ea2622c1d9188309a41064c3d84be02ec8c44c39a216085a35cc3cf0a4e154435c4c37812e2fde18490ba842709841094691834e032c0b486908467017426680810a1a0774119820d05072fdc3274233850608cc32d8bf78aba149a141c28317ee149a554c73d0b3916be28185af0a211efe1828aa88ee31dc43c181ed0f7d1dc60fb81ef0ee118b638f86f1097d05de3168176986716e418285ca985f0e1c615c49f097d2fbe2a0854317dd152e1c3854a984f12942134c23861e02541284c1fa0ae37fc1dd9060982f37147eb83bb1fb130561218e769823163c1d94c0d899230262e78410980b1c7c33491f49803020c1284bcf86162f3a5ffc29905612fee0418085090603dc0cc4bf78aa247f25fac57d0b952fc61fd841297df104c5f6c2b117d317743634be58106094a26ac4d50ae12f8e28185a7097d2f3e041921e979b2f345e74be18b0e2f825e6cbcd1d6a05bc7314bcf979e3dd25f0c2c517bf165c2f387288e2f0a6c38b4bd583a60d625e9c92f08212f3e75681711cb52f360b4816b1c7527264e48100849315e41248506978b42bc22484870daa1b9424a4bc380b607642324bc186aa0a525dec3ef06ce13341d64bbb8196134a5dbc08107da0c825d9c0bb0182355a5d8c1b701692ebe85b859897573b5c2868f129753096c12f8ecc974b14343244ba388d20f325cfc0b7006a07540b3808c8d27011434945298a1a14a25cec3d91c812e6e1398216973303140658e2e972f12242f644d380b2134a5c8c1a702a648bc0814b51847a077433c4acd86c60d8481a4ac184b2076c11d8232957f06e406c8110956f06848b281068d1b43943464aa9864a0a9417d4aa5890a02540cd4a5f87f211042094a5d8b2213f41d94a5786ee03324ebc57b217927562b285ca934710944cfc55f085d24f627e8738925f173c28548ff88e6125239ac51d0e69152e36086f1097e152c20848dd8b6e172a457c5030b5e144a44fc39307ad20d622287e9082520be25283b4905b16fc28547f18dca124a3f6c4a900651fa62e787270b2d1f9607d83c88f3312a425380328e6311ec398475f889e104c070819b038212623a8c28f01691d2e18385ca8e3711d438d473da4160cfa39dc0f7084105e607381788e731294217473785360bda39ac08100fe1c8a399c84f0b2d1cc603e807b0e5b07140bb472b88621b5c39085968e47127c289471b87f611ba353c05b0d4e461c894800da3120034106471981020fbc1904713833e032c234800880e30eac1b680708e2300f402c80b90e1e01dc3b385f48e1f05c4045431d84ba0ce418e470d8e1640dc1df902a8e170eec1de902e8e131c246db80b71ccd1c2605e80b91ac91c1e0dc80d902b91c160d682bb020117a605f822504c207742f446fd81a606cc0be815c8df72f0c2e541918966064237ac22308bd1bce1bd83790ae103fe15d80ff225a082a035c06b208d183e30786d708d51bae31385fb01191ba60ec92750f3a082a370c3510b951b7e87e833c8dbb129426146d988e613b2369c27105291b462fa808c8d9b092c2e546cb854a4362300c1db046618040fc46c58956108a35ec361075118e60e5808d234618e235dc4a508451ace2ff85f88d63183407546af809a0552330d1a90bfe458c330806e8d5b0a6c17946a382064354246469f856613f4175469d8af6172a34bc1030ece182a084c43502111a4e20780ea8d23040c91781548d0f03ac342c433091917a611e80350bd11a0e24085ca8d03062c04b45d18ba2132233ec3e70b9519d6065819f0bf217d42fd9163009a146c080815303920acc1768337065519be2fc91a900d9198e1b8839a8bd308cc2f4806c8cc303ac22181028cab17a403846518a2a179419f464d80da192e4e4845c8c93096411d81db235608ca300c6010cad19162f691a30119190e24286418316172a31ed185075518d61fa852a8c6706ac88d400981020022118c07b04610cee02d833a8c5f016c41746238b0e472a270c06509c1177e02e85de8c4306844eb461b80fe486230cc25d24cd01de0d0807683af06840eb46158342192a15bc07b056d184600390c680e3015c038406d80ae01b2039c05700e501be02b806e80eb015c03a45138b62144a288c5b10a2111ae2d9846a82a701f40a9420b80b6082a047c07b011d08ce03f823282ab01f40aa43ab80ba0eaa045c07b01150f3e04083ce875301741d443ad80ba0eb2109c05b0425083602d820c8423016c108410980b20422081c0590205041602c8104820f0164083410180b204021e6c0810799023603d808c856315e415844178aee105a20ac5770829104e2bb8412846f01fc11b45998ae61662179c5b505e511be2d9846e88db16cc23642f78b6a0bda17ac5b505e916762b9859c882315dc20844bf8aea12fa307c7230da5182639186ca8c0f1c8c33a46058e461bca283c7330a0d180e399862e89171c6c24546018e36190a2ffc71b0c1d0c86395832088cb1cac23245f78e561c1a2f7c72b0d61179634986908bc31a4c33e45dd8d2619ba2ecc6930ca1175e34986348bab1bac37445d38dd61b622e8c6eb0d99173e37586c48b9b1bac35745bf8dd618ca2d7c7110e0916ae38886fc8b531c4435645a78e221bd2263c73d098d15a639e86fa8abb1a1c38745558d0e))) (q (q (ReplayFast.packedGroup 6 0x125c24985bd08e6018c3a685330a72326c05e806300c2015401c81fb1fd6400479883d904be06840368ff70e3217aa0fdc1fb1ebe3dc41ec83f3099a3dac6228367079a2bcc32341fb83b2096c01c80bd0c2a01b415c85eb0bda0ac48a5851703f6083424e84be9937018c0308fd1205e41047a083d907e609a481d8c998102188264bc26700d1323e0ca83bd1756070c6474c938a66424a647c0630f161d3611182270a723f420cac1c3108e2eac40b81c300ca018c7f885330a72427c81b8269044a1e2c03280631fe214e481b8225017e01847b28d2f016202bc2ce871f0e4a1c9c33485a90baa0f0424b84930076068430a847108f601a415982b90b96065483d82b1066e0cac184874c99170ef48534bab8f4631ec5d581c3108e0194098909c97570ef463d87a30262429a3d1c7a31e2913ce0328f0289df13cc2af84ee8f47070c3d1884700ca14e476f80631d8a08945d54c2187ba38fa5d5c78b0b3a1c9c2ea849308e61dfa3d1cc7b102e0eec1de85e90e1300a400c857f0afa0e6c61045e98a6617a40318ec31dfa133413483f30e123bdc1b386b90a1a3b4a384c0631d8614e476e8225017e3bf413483dd1c7a3b4c11e91990bfa0ada2f4c53907b20f941f185cb19161e8c2f48f09026e1c222f4c709026e3b8c7218bab0bd23b5a3d1c0af00c6018402a80251d7e3a747638e33017e2ea41f580350f4608e4187830b046205740ea81a703423dca3d1c0631d9a3b1c1db8ebd047a14343d14c8b815e018c030805506120c140ea87091d623afc74e8ec71c6602f40d08ba907d600d4118823d1d791c2603080550e123aac7738ebb1e1a392405f822504b6068404083eb006a2452384c06100be01541f98c8f0e123ae47528ee11c820684112807b006a322a647c4cd04d20fcc030805501020d9c35c850d1d3e38d47678eb3006a02dc11281a1191701b48d48c3c98f701940318c7b1dd63b041dd8ee91de20f642998eed1de60fac1b38269099a1ae42868ed098f731ec095806500c632146448fdd20b60eec299905120da0f641f98269099a418c1b386b90a1a403a644c1c3108d321683583bd20bd31ee030805f0286070c032845b083a31ec640d0550776417a63dc0630a72320463983bb18f5320602f80650a66307c29c905318ff0194031806100aa0eec01d8fd91e8e3ea48118269017a068403685eb0bda17cc38c91a30cca416414683dd038a02347444c7b9fae31e611290208dcf088c3734c5d98ba003c1d64c75831a025a639c06500c63f64630853920bd31c60128019030a03f2637c41d08b531b60758c698812116a633c07b006a02342fc85f52352458c190806d04060402359c1710d6531966328f7902de3992632c17102d23972602c5cb02ce062c0468e928c5b18b42ce4bbb84960a52425c2bb04ce2ada423c453088e208a421c1c308b521061b383cc907b069c5dd4317815e00940af8bf7221d0bce1fd84110d7e43bc8dc846d02d2064c0e4831705e5205e02f82ee900f30142ce48039006355c0b78d9c900705c40b48d548d67023435980ea9003017c0308d8d034e06846cf8daf030243323fbc26904b637fc29a8de080e3005400280708fb30fe488247cf86160a4c1ae478389f61e0a3e5c3f908211f1627e839a8f0b0194031805f1b96089c7e747778eee200c221881c8eef110422688008ee708841118dea8c0f019402f8e29099a38620e1c78505d2070c30380631ffa01847b688250f8a1e1405880af05ce1ddc3b982bb066642023bbc225214e14e481e4607838620943e2878500ca018c03087cf1e663d9c1de82e70eee1f2c1ad86068fa314641c447cf8f0a0ba40318065104a10b47f981c30f8a1e1405880af05ce1f3c3b982bb066641f23e7c06300ca3fcc11290a10a7240e23e2c06500c2017c7128d97085a386a3d6c2230ef91e1602f8dfb03860184032906920ba3d341de842d10011e0e41087cf040a1df22d1c06100be365c15d8e088877400c85084cd2159070e0e185a500c63f7c0e1843b0b4a0194299905d099a41c221dc1c30b4a1164014801909f613f4403881310820e6c1c39052838710fc22c884705d2168c1738131026e1e0c3d687d903861e1441241c38876070a3c2c58d00ca018c3c284f1093612ac41e88170f8a210c425857708f20fe414c87f68f5b132c0e182050fa21f343d687ce908f31941d9858f104a20241d3884698cb019482e4aa58b720c1c23885ca900b08846f647fd861e2a923fbc51d0b6242e23eacbe923e91b9e031805f1b8a089c7e54607840a201a0e1c06300be070c4038839102620843ea847907f2163424986e50dce1b04304841108720eec6e941c380ca018c03087f7100220743a1880d0f9e1fd43d984790b160a647cf8f351fea3b2c24981c7038603141d286e709a6181c18d82c28fef1fdc40187fd0f5b11e43d684928fef019403183a71fe91eb61fc86e50dce1b043048411220a0e0c3d681f3083e201221dc83910261f543fb847909261b9c37686090bca088419e882107f2163415d843a8f0b01940318c648f07019403187810efa1ddc3bc847907f2124c37286e70d8218248709105070e1e143c18c65894613c2630c06500be37d411290228ba316242e89104863b068c18e4c5d84b61a9a62cc25b0675177e2ef820c98ab069c0d490fe989f) (ReplayFast.packedGroup 6 0x2ef48c38c3c8a2f018c0328ec504b609a476f85351e0d13ce0578025221e0f06184815e874b06240ca823100ca04c41ec8eff074a205c22c8383087e13cc418859d0a2e0f02279c06500be0b6423483171d5d0e96098845b00ca16947824231902e0654032805f05220f8c11883d9074a3bac279806518e641647c384690efd0e9602f8189074a35d402f8dfd025614cc29c85cd1b5d13ce63885ca874b06541f883e507b2018c0308055074a419c7a78fe11d1602040d78435016e13cc410902689e7018c7f080611e9e0f6483380550a6e41cc134835117790e96014801904620e6c1c18189087e13f429c86e70ef21e2c3c0859d08f213ca118c05f03120654032806300c210746ba8eeb1d423b0477885390c0e3b6a0c4c18904620e941f1806500be124e2498df5077e4132249c3bd077237ca1d2c2310312019402f8df920b60f8c1dd9050858316142cb42318312018402f83e30902121416083a5046204f417490cc874b019402f8d7b1e020eec77c42c189260622118c777102a20320c4cc85032a062411882c086d7166488482b08463001c05880af00ca018c030836b0f0614cc1188f01206e34bc7b28ff1213e02fc112825b0b9606bc1fa81291f76185403482b320f60d14195830705f20e9480c8f911d2601fc0b5863284631e0c299836b000e0eec63c85e902522f1c11883f100c6018479890011f3a10d412f87430e9a1882118c0bf0776018402a82250c0e3c947af81a507ca394c01c8230978f0eec0318fa70e9a326a410c0bf044a096c19084d30bd6000c036478386d6018c0308783207e3ffc3038f6e8f070dac032806300c2015481b8f651fe2328c05f81af044a096c1ec83e5212e3a4c5db80350efb17ac036436b80ca0ef41b5881d0efa123c78281291f7d0dae1de806500c6018421584471e7e0dac797477d80ca018c40e8c99091e3b140948f9a858306240328c85032a018c03082c120b63d2c7ee90250c0f10d4112877c858301940ca806300c20ef47a38fd918c210ac3be4189832a0194031805f194a0b041488df51b8a37e45dc84291bfa018402f881d0b96050c229818910464334880878285833294642819500c6017c16081290c0e10a4653881d1932123c6d4460780ca018402f8cb085830194030805f1bd638646ca83f1035e10d4713874300be2f1c0318dcf179601846ca80651c32015429981291c52181c6dc882101820d6c16088229953019402f82d90b9532960ca806500c6018402f8d771aea35b46b88d7b086a35fc64cc81d08a6208c1738782990b017c6428c990a7235fa64ccc8519320ef429c8f109933019429c8f04990b06540328ca5190a01940318061025214e429b84ef19320ef47ff8f6f215610d426688209933019465183d900ca018c03090a31fea3da47df909907ea09a41118c98994b0194030805f194a04a429c853719523864658cd911b6a10ac247881c9953018c03284ef00c2017c6538d951b9e181c21a8820994f017c214881d091e36f2652c05f0a7237f2651d08b077e427264fcd2f077e3482647c3bb077a4242644c4351039321629c8c8498f713346224c79902e348a63ac261233131be29c870c98b3088c37448158896110c40a4bf197e202fc03280631ce200e4337c2430cde0ada5f8c27b044a1e125d5c1ad00d120e6183815c8463096c0ec824304610e9600c8c74846308c404783a50bf2471c1064817805200643ddc57f0afa0e6a04ec09d05151aae031805f0052119c008c01105b507ee23a8bf0832b065435581fb0f7620e20fdc19503f61aac40b8c591756018c02f8c6f1b8a14e46f082210f0131be40b813103f531665d5805f026237f25d5c1c300ca2eac0988c6f19012eae01480191756107427b839a97570eec031878102623f5c29c8c78902f1aac0ca8817077a2ea4645481780be205c71247bb874e2072355cc5903f62eac21f86ab032a070c41d806500c60184098812b19023f647a38fa9103a1eec29c85852046165c423861498b307ec5d5806500be04c46fa4bab80ca205c84d4ba980c61d343c046ab832a070c41d8383102e0f0435585a90cd21c942cb87bb0a87150c1584817832a070c40b883a908f1c7c3348bfe902f112c40e44f38e3e1b0420b41fb89e63c540fd83bd07760654384805f045a018c2f485391d823b6c1b5c2250f010da603d80811aa20f846bc42c1899a09a48c49187075a004c1b58369237e0b0415c88058b2e131c38e41fb80be35f20cac05f032a07ec6be47a380c2017c6b681a100c635c40328d7700aa14e42998d731b022ea406083f3099a0d441d6800f0026134a1a8c6a5230e43548c4800b020507ee644819500ca017c0fd8df5026238620fdc195038607ec423805f06a237e40958dae86a304c40948db883f706540e1806300be07ec1a885371bfa374c6f682210f16114c0988e268c8f128c217435180be14ec6fe8817038604c402f835109262f442e54493804a0064240848501f90d461a880b1052a191c18784928ed320146e9464780be114c71341fb832a14cc29c81fb02621736031806100be37146c68dff1bc207640d083f3099a0884060874118b107ee0ca81fa8a2f173439344938ed207143fc41fb8386017c4238e24832b1e8c0ca813118f506565d5819507760ef4647859d0e3e1c9c37886690baa)) (q (ReplayFast.packedGroup 6 0xb6405880af00da17ac2f6876723462fc412d87050c663a341a686e903aa0acc2f485ca8d3f02fc01b806500c60184797822500da17b48d183e50c663942045c2430115198613e822d0cc2062233ac38708864222330c2890cc20d34032806300c204dc38680bf0d3e0efc7ad8fe70cea41d234fc0bf00ca018c0308f651fe241ec33ac22504b62eaa330c289006e019403181370e1a02fc64f86611fe205842f691a300ca017c16c90cd0ca63012330c0bf006e019402f82d900c60efc7f381610bda468c866865302ce172c046818b1d1d0a263308539051119861aa865300ca017c16c80af0b96075418780b11781194e057848503a90a260328d3284fb019413e82891f4a019429c8fbe85130624032827d00c63e6c11680af004a058412d85eb0ca619840b382891cca31940ae8fa105da2d42144c189045a09f4032866102ce018c7cd81610be6199412d8225017e006414480968cc301940308f23018a018c7cd81610bda18348d180bf006e015407586611f620e143a18fa08cc301941f2808d1cc918e60c480e100c2017c09d4331815e009400c81871072025a17cc2f9066109f613e81a100c201940cf8f1b00c20194625805f05b20c5a13ec22d031202f401b80af00ca009413e86390cc21a7c6548481090a0f8c0af8c650e7e1d4c33a83850e8217e434b8e950a723a0411287468e8302f401b806500c201548d4806d02c208047b485391e7d08068b180c500ee08042454675816202bc03280611d1e3d6c7c58697018a19d42fc907522c61c1234fc0e100ca01842be85c5102e312c6908bf3033603140b886b3070e1d82330c06507ca0f9c654857f0af634841df845b1a5d18e6116806500be0b640c48063196e18e433e8e708c73018403280631e5e031465b80bd006e017c16c81710d2e1acc2fc85fb0812458c330851b03ae3fc40e5845b0386121c2e584850eb509f6116818900ca018c13e86390a721a7c5f88fce8d3f14e411180bd006e02c4057806500c2015403685eb0bda17cc3b3804d2346199434b8e511d0201dc30c825b051a0acc746833706560be4176869e8c7301940318ff504fa08b40c482230c711a7e0c98e5c8c7302f401b806500da17b48d186971d2909f61168189017a00dc1f283dd0c721d342f8851b03920cdc01b80bd0e9a17ac1f283dd0c720384032806300c2017c3bc87770e821d1c3fe813b0eda1dfc13e869f04763f1a34fc0bd0ee21ba434f841e8eff019403180611f9e3cfc81580c5159a2f0a3bcc0b117751dde11187848e9b17242e3806500be0b64058806d18e61d343708bba8e9b49d43c2474581621b8414a463982ce006404b8169017a00dc057806500c6018402a8025060e05747c78f811f163dfc78d836324ea03143a185ec845b017c03280611b2206246fa822d0c7236d40d080c50206185c02f80651b6a1d1401e80451ac60f947074745a346017c03280611b2203140318dcb00aa1a5c6b183e51c1e0f743a28e168d2f05c434b474586c6376c3a1c07f03ba1222384c03d0d2f02e4046463980ca017c31c81371c3118e63bb805f00ca018421f80e1015e009431c8d630d2e368c0af817f02791a5e02f80650c72358c5df82d900321a5c04b875707ce206c0a6874b0fbd1a5e02f806500c218e46b1843f01c204f402f8065177e0b64321463980be01940308d91018a1c246d181a70d2e18e2384c03d00be01940308d91018a02c4057802502be059c075860b0bfe1d9c2fc8103013606840458db51bb608e411e8bc11bcd18e601e816f01d518562ff862486d302bc012818105f2057215fc1710c7108ce05c86b2845b017c03280611b22018c6e58df5045a386411985a50a720f0c6f385a90e4a1674110878a8467017c0328e1c845b10ac0cac4470896070c41d418980ca017c0ca818906d208b430a823300be04c46bf423380c2017c09b81311ada35bc21a87a2845b0da4116819500ca018c030805f00aa37d46e28d8d1be60fc46fe81af086a0d8429985390fee307c6f084cd075a1aa415f8d5f07ba37dc1198dd8857f01ec12d80bb057d18560988d768a2f02bc030805f0052009413c8467222210d4308881a86d30624032806306d2145c7ec81311d89145e1b481890a2e1854032813702623ada30ac36903120194775812b1f51145e30a803b06d208b40c4819500ca01540e080bd034a145c6408c730a6614e4036906118fe17ac1fa82690e8a0c8228bc1a5017a019402a81311e0a145c29985391e0e3b7c1fa822500da17ac5db83211dfe01ec61046338486023a30ac065045a0da4826818902623bd22f4c30906551736392859c874b096c1074369877606541f8822d03120194031805f00aa0da40d78435074a32047eb85330a72307c81084cd017e089462e8820874b062411683bb087e04c400387090bd23bea1b4c0611e8a04c475142318a724082116c231031204c402f822d074a08c440b8383031210fc0ca806106d210d46b685e91d510da602f822d032a0e9411888170706062421f83690bd21732303c0b10dc21b3414a45cd86d20fc4031806100aa3b2c75483d907ca06bc7858e47010217345de8f170a6e208477245cd816e02040318ecb00aa461c8c482611db10da602f83f100c235b41b483d907ca06bc6bc8d511afe017c0318d7100aa14cc29c8d811ae6) (q (ReplayFast.packedGroup 6 0x4dc047818903ae082405b80bf1cc108261ec8137041200dc0628055040e3982104c037018a05842f582091cce02041b38bc28413031401b8055040d075e006808f0776041403581371f4608943c6400d811e0eec0c48037018a015405e81a103ae0f8c1f383db041a00341168e7f205a05c41f58c6683af02f404783bb031200dc02a8209001a075c1f283dd045e14e429b908d212a0fac1b384cd04d21ae42869016845f0f741f281a1031203140478055206240b4299808107d60d9c8198269244e0764244422d834202f406285390a6e3a4484a817107e6319a0ebc0bd03ae43542f8927483af015400680c504fa075c1cf83a301423a6c29c8e848413023c1dd8189020a01ac0d080bd006e10fc062806300aa082410683d9051208b473a8ff902e21a5c35983eb06ce17e42fa85fb22c6122c02685ef0642146c13e807705460f3c1e681cb045e11cc179422d87b2068405e8037018a018c2d285330a720a341168e6b18d21aca116c063051208c4116428d87e60fac7fd428980f60204739423180c6097c12c8fc8845b02f401b8055231246a4113806c841b018c02a8fed1cde14cc29c807b0d2e3fbc7e685f507e6097c1904209834202f401b8007018a018c02a83e507ba3fb46598fe90b4a14cc30385cb01020fac7f78fcd0662097c7be922702d20822006c1a1017a03140b0822504b617ac8d487672296075c1d383a3001908263068c6c840f01ec0ec820724ea0e7c5cb420783b2088c03d80b724ea17ac3b3914b1786040c1d080a30419080e40683a7102508063d983a70f8504160c48105011e0eec01b83bd018a01ac07080af00c6018402f802900320804101843504fa185c411813d0c1a0ba40ea816701d61eb42048fff0f8a3faa101c08f0402080c08283bd031201ac070806100be070c09e81c1092e1bb42f2820703860ef41dd8c79000e172c031865307c60d341718feb20ee0aec3eb4207838202bc1a987f903aa0c3c3d3866b0f15080e41d8c89038508060478105077a08045d4808f0402322464581048403023c08283bd0312031403180550b3a1c9c2ea8201191e3ffc1ec83e5214a3a641f58367016e028424b8499035e11ec63342018312041404783bb077a018c29c82010e163fac649816104b60fcc26685eb0bee14aa100c08f020a0ef42ce87270baa0624031805507ca08041cf843507463ff474b80a1092d08060c48105011e00dc1de80c501c2018402f881d0b3a04f439381c10baa125c24c827d08f211ec3588616820b0414047842d1049062e1ee8d60820b0624070806100be04f402f8bc900c6373c16f806b031204141a683531c0e172c15d82e303a612043e6874f01ce1eaa082c05f015e075432981051ace059c0e08e25031200f4062808f086a09f440e87f50c2e468c306808d01d602ec23c834309321754347410580be2f2416f864080d701ac100818b0c3e1aa4047805f1be60d846fe80611b1a018c6e280650a66307c1f984cd020a0eb20c5c08f00be0194100806b1bfa18e42998c1f07e614e46f080631b8a1fdc0308d8d031203143828df11be601145dc8291015e01540c58d5f00f6080c05d83db0b960d2440081d50642059c368418b87ce172c0c583492199080e047805f00d637dc1f58081031208046f9804506c237f40308d8d018a018c6e28bb90522015410187f70a720c5c6f08d9f0176069c91342018312017c030806b1b1a03140318dc517720a44047805507ca357c01e83d907c637dc1f58367014236bc10186170e0a08046f881a71b3e0da42e5420380c6017c6e280550e863762100c06b00be06240308d8d011e03140818105886a37ea050c03d00f603140d08697017217e42fa916309160c84103810080d7019403580b7014232041f28e8a814301ac05f80b7011e0eec29c902107ca39f2035c18900d6023c1dd806500c602846408fd702c208c2050c189006e01ac03680a10a721b9a050c81701420f6483340a1811e01ac0c480631fc2058481380611e9e031401b806d00be0a4402a808107d60d9c05086170e0a412c0828fad00ee068410082032311041605880af069e075432990bd052902860318fe100aa0282035c08f031200dc032806300c201542f6806b19023f847a780c507b2419c1b380a18e86404a035c22d0c7217ac2fb808f00c601840358f2b0a660f6429c8f511e923cec1f984cd04be149c2868f3680d7205c2f58767031200dc047805f0522018c03080c50a660f641f185390b960a240818105014202940d382091f120da403542098bd61adc2f6805f0522018c02a8367075a122410483171ef50a260478435076e1b9c3c3907120ca1434808427d835e10d4081422d811e0eec0318fd70bd6452c032805f0a6614e460f9021099a097c11291992019023e0c480af00ca018c02f82d9045a00dc13e808f19f23f641448c810a6631cc29c90612046097c05f81610bda17cc8d18665051a0cdc0ea865302ce172c046818b1d110a26032808f20be0624047822d04fa00dc03280af07ca14cc7448c730a72418405b806d2046097c2f685f3234619941468337173d023e13e822d03120a2433085e900ca0f9474080b700c63f3c04785ed24e9023e05b8065006e468c047823f201117a6330827d031208b41f2869f05121ddc1f180c5017e205c01b806500be) (ReplayFast.packedGroup 6 0x18cc2fe8c448033018402f80631b2a361c6cc8c9908520652004c06100be0034035808f0012006402a81371b0901561dd816100c204dc1f18f2080330024030805f001a09e40478189003200dc1dd818b0386172c0c5806100be09e40318055062e0f8c1ed8f2d1ec2393c78c8f5d0a7201ec1f583a51e79070e1f381618776062c0eb401983120034030805f0032354c01e807b00c6361c5d3800904f2023c02a81c307b60c5c6c98d8307d605820e1c05f00c22e9c0e14105890a066a00cc00d0012017c0308ba704f219f2004c00d00d6023c0c4806300c2017c09b8019077601146c38d851b3214e42998d8b1b36030412d83f3020a0cc41ee8d831b26031c0b4819f001211a46cb410580be01840318d870a72362c12d8d85020a01546a9820f09e6360a00cc06b026e018402f800d011e062403180550032361c6c281051b1e0f941ec8d531b2600f41f584f31b06058610782611b11022e0b8808a803300dc0308063026e05841f282011e3a3c9c7258539016e3c7c113824304b60062100c06107ca00dc03180bd0402395479a86970bf246a493a420180c20f9403185390a66080411182271e51080605e803700c6018403685eb0bda452c8d186971c9a31ec72b416180c2018c7968f610a7214cc79e8f63044a096c0b084cd0bd6452c8cc8f3883af018402f81c384f2172a0c5c061102e311a0aec22504b62452082c06100be01fc6c440e989020f22054c47507f61042050c6c10dca1262014c03d057d006632f8632801b04140c4806b011e0034054815d026e03a40c5801900520e6c20480c500c6017c01e80a1046636a2050c08900be01540508db706ce070c0eb8dad176608040d78dba8387096c1348dad0a6e36fa074c1c3070604dc02f8055072603a429c8207014236f2103c06300be374a074c03d00f610fc062806300be01541038da91b8637340d0817101721a5c1f58367057e1acc2fc85f50bf611e42ff9163091601342f783210a3603a413e829d079a096417942078112017c02a80a11b5a36dc5d9825b06ce08040d7884284030154050803d00f6031402f82a3040d028601e807b018a068405c80a10d2d070e09b818b818a018c02f83e51aca355c6ac808107d6062c6ae825b051210d46b4418b80be0f9429c8d6a82bb0f6405440a18bf2468c8b182070206029c1cf80a081530034082806b026e0624062808f00c6017c02a8201045a070c05481a107ba05746e48de51ac2096c06081710e12468c103415d87ba01141b0806300be01540ae8435074635a40508dd082bb0684062806300be040c30b91a30d2e35646ae8d6904b60fc414440a98152017c6d9804500be2eb46de815d068a02c4057853307ba36fc1f982f9041905760148467045d02a6062805f00aa062c1b0828d014e029404f83f307460824081861d015208c416d815d1b7a14cc6df42db80be37b42998dee82bb018c02f815d1ba614cc6ea423180be382c2998e0c82bb02bc02f802506720aec18e81c905da059c0b8816902ba0f746aa418b818a018c02f80551b9236cc6f28e0104b606840608339041207240b8818a8387023c082800d045a0804035813703120314031805f00aa070c11883eb06ce0a346e48db31bca380412d81a101822dd2146c0c500c6017c02a8045051a36a46d887050c2e0a8e3a18daa851b0114062806300be01541468de31b861c1430b87431bad0a36062806300be0a346e3825d051210d46e8428d81820684062805504b6176c14484350b4508c6031805f00aa36dc6e68de91c0a0684060825b057638842ed83f30a66388a0e1c08f020a0034116820100d604dc0c480c500c6017c02a81c31b6e37347088de903420d8402280c104b6081c3a18ddc838701ac118808f020a00341168201026e062406280b1015e017c02a836703860d1414683310546011416d832b05660b7c30b807708ba367216fc0550912076c031805f03b2370216dc5c700320c1c61b42a387d6018c02f8dc91b6637946d080c104b605a43898e14851b17241f442898342030426941c3811e01ac1188105001a04dc0c4805f05120fa42e2848509020c5c401828d038610d43ab428d88b60412106c05f1006018c02a8da91b5a36f46ce8bb304b616940d3820c85130f9c2e5824b8afe15ec22d4231816202bc8e88022845b017c0148081045a119c16d422d846208b4040805f07ce0f7437d4231845a020403d805f174207c46b2822f87b6172a116c07b00fe017c6ad807d0102017c19883dd1b49081e30b8207244d083606283210c1631b2104c63b0c6e458c19082078746040a100c00d020a01ac04782010311080e86b83ac84031aac09b806500c6017c29c8bd10a6e13bc7158201062e12141f388030eca13346e9420180be14e45e8853700c60194277813703ae1aac07085cb040e11640e18203086a08043a287fd01ce1d5a103c6ab00be2f44370874500be08e412582eb05661c446b541d780be14e46de400d820a01ac09b808f03120eec00681d707ca3edc10385391f45081e031800707ca3e6464a8055017e058412d85eb0a660f9c1ee85cb1f723ecc1988719034e3dda0ebc00d031200dc082806b026e018c0eb8f9f1cbe02dc29c8f95044e19ba0ebc00d011e062401b810500d603140eb813700aa14e473480b7040d075e006810500d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a409c5730b620f1c3f28b8116e6279c28f872f21de42bc5af48038b0616145b047338e6611cc401480d8902202607b83c890071f945b944f5842a13d2399c7e517011c3e2b987328a87054c38788030a3a16c4240880907b2150a404c4052255150e2b984ed21ca0f2c1e4843f01c2150c3a045a3838a168a402c56d05f51c3e40183c70fca2bfc5c081c50e1d200e23b880188f62db23fcd0b70b2d1fd625184f709851fc60f689648edb11ec52447658a3a1fc23afc51f13cd1a5e0fb89e082a7054c34b8b4c8dc7147c28345e38bc6166234bc7e502a61a5c3718b37078e1d7c2398b408ebf14742d88b410af2142c2e990af16691bde28e8baf18551b8e0a98b468d9709ec3b2469782a628aa314cc2b18121bda302d0d31855054e0a986290c0a15ec34b462982a6181431487f50afa1a5e87b88f28d1b1d7c529462982a61a343718b790c522e52346c47508f22da2314c3fb0d19140e22683870821054e0a986050c521f942bd90f711da140c319c1f710f518a60a9857b0e32121437141538fca054a2d7c2991009054e30d8605078e18cc34b8153171e0cae0fb89ec82a70fec3fb85b10aee0bb4365851d0b5e0cac3b684ed0e5e0994072872121de11ac38d83f50356054c31485510eae14aa365c5b10aee23b44f38b810612147c227872f0e8243bc2c3871b1536051c365469796e607dc4ec46338fee16c42bb888d0f4628fc52a83090c661cbc15290ef0d2d1fde23a847916d9186e18386890dc518163f286050c361fd65298b8d0ebf07dc4f5461b82ce1b8a302c7e502ce1b8c3af80e70c3611f42bb85b10a3a13b430282bf03ee26f230dc3c716e62e0430d8b5e8e9f11f43a7476d8b6215dc3b647f18a3e26c2275c5530aae13aa34bc69721b11fb628f898c8ebf16c423e85770ebe293c3f2c37f22551f7e71f87d7886a39123e6c1ed129d1f165f684168f8707cc48247b3803e10da3d6c479112d1eae2b4871c8f4f0a642c584c68f47147428f89848f1b107c21783970fd91e2e18991068d631ac459c4787889228823c2c3d909850e961d282308f0708c4578478187f2188e3118bfe8eff11342208b16814311f4050477985ce29723bbc44508a22c423b8c57717a51d6e2c8875a8a0714742d88577111211e428185a7057e2202319c57713f229242c384790c651db628e860c8d57039c23e874b0d560cd23b2c1c106851d862bd8c328ebf14742768605057e287a3adc2e707651d5e2c185988ea7113c3a0474f8e9627823a6c445089e2d521bfc37f06e60f5a3a5c44f0e8f039c19a47458e8e1d145a0474788f211f4474474588f6233a328c1c50ca10cd65f783348683175c2f281c5060e0c0417d814706261cb41a0808904f609423a1c4a309ee10ba20ac66d0bba173c28a854708290cc619884148e8315e439946e387b61b8a39fc51d0a0d1b8e37183070e7e06ec3a0473f860e1cfc17d46e3860e1b8c3a0d0d90e7f156c38c46e38dc6057a2d7c5b1093e14742d74737a3ea0ac414c8a5a8e4712042bf87198b721d2a38bd1090b391c4e2c38a8a8e1f2d7c5e28b728df70dcc37d470989020e543f2470586161a7237dc45907951bb62b9857514991ba61ec83c88dcf114c2258b568dcb0c541d140098012202216fc58505bd1b8e017912a8dc31b543f846d181c20ac235cc27b06851ace91185968d63112459846ab888a2d5234fc51d0e451a5e0a3871a8d1b02541878b870cdf113c32f859c8cc3073c05a465f890a1c7c39386c10baa1d7a329c5b10942160c38a86188c8316d42bc87168c7306e406c815e8c67113c39943358b2e1c7c33486c10669188e5f484128c3742bc87882308c331c7c2cc460d8a0e13b438f90e50a861662303c1c502f517fe49784148bfb1cbc87790af16c517a62248453160d145e50a85171491177e07385de8a2f28fc4468a370a2e29522efc1c517fe1a341a145a38686482c2cc448987f21222293d0ef0dc5145e0e28bc4887b0fe421e44f389fa10ba24bc0e70461028622080e7038a028411840b1816200ca244c0e7087b161441a43b5908e166a1d2c6c70bba2ffa1d1c73d0b350e861cb83d6873f15cc2bb8a2886d30f6420f435580b22ada1a9c44d089e2c92195c575065505d60e28174869f430c09d434d81a603f21a2c44d089e110458a41d583660752195c5b10a3a0caa19ac4130663153c158432b893e22ba18ec84f0b390c5e2c389f885f311342278a1c85e716c452942df88921cca16dc3ef0d710b662da8622811703040454029817200a207fc26701fd06562c28194807f00fc31942bf8a3a30ba15bc26f17610a8e0658b90853b00f4387428d84c6186a13cc0c10c3108060ef8200846700f434b423188f2297a03bc05900ed08b605b82b6842716e40b1802f0b6e44ec89581bb0045083e02f806505b2145c177420d80fa01fc39b42098ac21092103c26d04390806164821a83af0d540ea414b8476052a038c0710bbd070e0ee8212832b11141fc843c83170764133820a831312bc0194161866a0ccc18290d8811f1374066406b89620f541da405580aa01ac43381f310e901ae0f681ef11150156429886103ee215200cc037017e01b2006c4cd1881002603180610312023c035800d001200641de803707763cc47af8f6f07ca14e47298f41016e08942998f71099a) (ReplayFast.packedGroup 6 0xa4c29d4b71860e0bea045c03d01152dbe04a8a588a2314742884a3b890628ea5b5c51d185502ee183824c807f02ec01f429d81720a72376c5790dd918d6135863496d315cc8ff484b80b6212a2edc0590bb52d9e0cf8c5486a301641a8463d899a18f4006483d83421a022fec07d107909265b382478b76091c12485fc96cf141c345824306852d8e07391f48e7b1cf42cc4b5d838a11ec24a4b578106021c1f440b1815a02c24f5d1410045237e8a285ec89e3164c27847778eee237a40dc4a9085d0d2e4f58b04841f083c1a5830f04a5083e107843f090a0d141c9881a829f0af40a781f0928b0e9c5b2437f84760cf2107c48506962514107837e95a316d42d88ad0928b1294107894509851b8623986e0841f0e4c1074b518b6616d456149c587261fd21bfc3e906fe20ea042c08521b108f660a9006841f1d0c5a88785041e0d2c4e2845b207e3a6411e901c96a31e1427b834b138a083c22d8b51201608fc74149c5863a27125a8c23b048639ea04ec2bd013a008a3c2c4a5164a1e1435d4b258a66309a1b4c47909310b6e0568294841f1d0c107848506960da414a826d04ae0fa486285390da6116c852909d203a42ac7ff83670a1a133416d43698a720da258ec31513f12c46138842686e714b4213428581660a520a7c14f0509083e186834b0afa12142e5856507ae074c0cbc20f032e066c0428b1101a6475c029802306e600ca58ac94d040a2cea340c0c502050d2e3408485061a44c42be85cb0aca0a441eb83e100460d2c15e83e10046025404e4b11806200b489a89d588ce008a340c68107ca2c44241857d13aa0f5a588c68109060f940c68a77879215ac1eb49458a66109a3bbc77708a62512537c4a507ad0e7e2bc839e93d72b4c18a8aa08d0312142be83e507ae15940488095095229dc89880830b960634340845b14de27ac0194a7787ca21d2537c061027925165378a73089e29da226c94512aa11344b342a98b260aa42b84a4b806e01ba4f4c92912720c544a047f794961fda4efc9570152258a154c2a7055127164e389e907f2273a4ddc9bb13be11344e249eb828a0bac086813c93d326ac4f689eb131a27a414d86538ae6194a4ecc9e113b2121c4e740d79622035a154c2a900652c4e13a82189043016c4104b11844e08846e24b079bfa409c1128fe095b3066c0cc81cf221d17a658385e89503043c09e48df91be2a023c3c78708a2113c56c4b0788a2113c5914339a092409419c8faa81af3f2c1118de081ab035406b857094b312141f4495985360a6452c481d8afa0c3c2db90ba9007259c1028b828ebf200c2cc4511893e14422a1c3f912b112b6137833286fb16c45a6431d8a860c74256881d06fa2ce423a8b6686fb0c74256881d06fa43e45bf8b5508962c721bec31d103a12b45be85b113b6147c87c8b7f14820df45aa44ad903a0c745c6831d103a12b42398b72895b2c1c2d8831d103a1d7c5af82df8ae60b7a0c4c4ad03110c76588831d0d2d2c4618e8a488e570e3c1e4431d8a860c72346c4490e550c76583861b16221a3428e831c9623271c0fb8a2a960f2c1c87c881d171d2c1e87c89ed21f207dc52a431d889e11e42ba831c8b9b17bc2fa45a78b4e17322d7c5870b5d2b36364871c956f163c27d83b28fef1fdc5a04a5f8122041252ec1f70f85292e23c8473166d1f0e3e1898c948b0ba45ea4a3d890a1a7251dc0f708b21082302c5b10c0928d62268387015128ce2d985b116dd286610284ce93631bcc066472b8b0a1caa4c4c5b11729253e13a82168fd3161c3f4492f87061fd23f4c7e90151186e2d8861a8bd317a45a048df952a113453b48878532161c1614787910e2b8a140c28106790be617c8a1d148e113451442f991be0be43c348df94321144511488788a62b523bbca7d08a229ca1a2c777068a17a444348af855a0bea3bbc8df0eee22ba46fcb2f167e112c58448af9642110c5ac48879666111c58648818b0e160c54e4875894e0f5a433c4491459215651f8853890e28da423c5730639210e04282fe855b0aac1568032907744ac1f448398b0a161c542483588b20ba42d646fb89061bea418c44908a62c5a370c4870dc242ba412c43f07a51b461fb854f0da1208e2c2844b0e8120762be90f68da31b441e4472f828e11ba37dc459103518c60f989008c3716cc5bc45fd8d160d0a28bc1c50c6205ea1bec5850e81054e28b81530afe0f1c240837d0fca17f451d8a4514961bb430d87191311186e23985b30a421cbc87790af146517f630d87e50a2e15e41e38b79170e1bec2d984730bf9206e07b83d28df727ac2908b8c8c6315e431885d721ca14542a482b082eb11ec0ba45178a2e054c1bec48122560df437d48178b221164881463384da14ea28bc153090215fc38c85170c66291c2d8898b0a3e28f423983c70fca1bb439790ef215e28d2409c593095e15c2319c1530a2e18cc391832a8c67054c3918632901320245b5847711cd2026239847b11bd18ce2bc85170b620f1c3f28b7116fe2794239851f0e5e43bc8578b5c8a8715fc87b44f58ad6158427a451782a6145c24083d922560df440445178a860f1c0a986330a2e1cce399888908ee28e2399c47308f6221a2a1c1530a8618ce2bf84811865150e39981530a8615fc87b81530e4618ca399c1530e461ccc409481588a6)) (q (ReplayFast.packedGroup 6 0x2a720bfca9b15fe0c54565410b936e267418a89aa8203166c54d40ff93da278422789c681bf0c1c62a40738496037c03989111791037e2e38c6681370684216810680ef430c01080cc80e714e403980bd0ab60a4c2bd82eb01fe0b3c16682b30ab2037c3318bd50bd61d9c8a580770446117c66a40778afe30d403b845d181e318c0c182b680e7156c149857b05d603fc166809b056600e46438c830446117c8a585eb00e503fe04d82dd0ab603fc092827b020225542ad80ff024a315c080c55b01fe04c408085391851040605e82930af6156c17582b30072042c03b40ff81fe14e466a40ff8ab2019c2bd82930ab6026c17580ff02fe04f42bf80df056e060c159823903b6040405e81a282033244618810118bd068e2bd82930ab6026c17580ff02fe068c29c8d1a8347076c2ac80670af60a4c2ad809b027a15fc06f82b703060bac15982390346314463b8101820211720d1c1db0ab2019c04d813d0afe037c15b8183007208e40d18c2d051a195c8d4806f0aa6198a0d1c1a3052615ec2ad82eb056600e4388810b020d05fe159811705a2302c6098c1d181e02f41318c5881ff026c149857b0ab60bac03380e1027a2a0403080fe8137156c2bd8293023a04dc09482eb0566156411c809b184a304c601871103b6075c0b3817f180e1174151861d05e244a460e82cd0dea303a0ebc1d703aa06740db8c07020e3074080c61723360a3204dc55b0af60a4c08e813705d60acc2ac82391222334462881db018a026c0808617233602540eb81d5036e31dc1468d148ab714e46844073937601ca2acc5c704a50c861fa8320856f013c07e40ff8b8e2f943a840df805e00742be857f07361fc407f80df0252156415b85391a4d156605e82dd8a72328215bc2930af603fc17582b301be034c06887f1056e0b722a9c27b12a90b76149857b01fe0bac15980df0262034c06887f118ee26ec628864b17a90ade1df8bd50bd61d9c29c8c5708ba31f207fc0df01a230fc0698c6b0fe20094015802d051e03fc15b8d05191a02f42ac8cf705ba154c2f581d90ece32ac22e82b3086d1566017801d0f75154e3f8802500560a3c01680df01a2034c63580ff056e323405e8c3f00fa00e402b80c3005e0b742f5876708ca09f41b18cf919fa03341b990de85bb26ec5ea40ff987e154c2ad82dd19e6085c655822303b203fa085d0d50a7217c4331806e81bf0a3c0168a290ab6156408580df0376154c149857b0fe2019c0d9813b05d60b8410c84cb0566030c29c85370cc617dc2f58bd5017a32822fbc19d0ece17dc0808c5b188618d46294a29804a00ac3a849bb8a72198a04dc2b30146026c0d68c591a2a0b3465e47f1803a430c52347118af615fc3f887110882112451447118fe215ec38889ba8fe315f42bd87f1137611145bf81f312cd1fc62be857b0afe110422487f0948f14e45e84711888a291a331c7111a4e198c889857b0afe116c5e88d33077a351a331c7110b8e349c33182528e230a4c11c8c6900ae0efc6a38c65056634240928131026e315c6148ca1018a01dc38890d517fa33541ee807f03b62ef469e4c698b8e2f44633d13104a531962bd82eb1a11318609c8d088cc70144331452984ca14a2009c4d306a2004c1d44c5d9fc2088c6fe4c55860206ec17d4c4b93ea26540fb8a9090b711e423d885a988f2a0c55a831515d52c4655e8a8b062a2bc2297cb110a5e14ea3d2c01f00620e6a3d0c51d0a421e941b987a0988b0fe422284129883166c87590b0987b12041c98b568ca311ec328401b8036430a61dc16b039530de240839314ed30be571847b11551fe63fc8b6a98570c1c13790d9037602d2400c80111c1308604386ba87330e641eb4b458952227a14fc29f01c60ac259fc47b0a0d2ce608f82dc92ab14e461d49118af615fc1a247f1968a07cc4aa46ff922229040f789828d2f1a5c3f889da8bcf179c37f46cf82e2015235bc6b70d9d26ee2be857f167225340f98a2286db0db45d746058a3a1812473c5870e790d4e47380e7167d0be62bd857f05f215f44dd81f7168a0d4c5bf46638afa15fc331485f81ce217a579caf307992eae0228baa85ef0a6c11582f69433162c50c4c1f9782081c29d4c158afe0c3c87d471781c247d421f8716981312041c983ca972308145c847698ed2088c1138fd297e7015c5f94c058b86093404e4bf380b201746c849a58442374a4bcc9a512f207cc47c47e9889e1fa215fc2bf08a21fe2255c7cb07f2439a1b9c4ab06e52fc62c5820516f12fbe2bb847d0a0d245e86780212185240e4b6891703ee240a526c1ed03de29325f6cbed13ee07b44cb4bed83e607bc4bb4bd5807201ba5e9c0cb0205136626c8570979700d403742f585420bd25e3c07f00fa39625e2c89710be0814471400f801e005419d42c780b2016c1634bc184ea087219ac0e708fa0cd247fc48711fd16be2bc85ae977f11dc28342b583660ad25dec363008e12325ddd10b04352ee60d7842b0d012ece1f88c48975f0fac1b383a8975b031c0cf815486930d242e54109835e04225d5c3610772103c1c44ba7974e1a2a5d4d1f517d208c231ec3f303b218f239dc4830e752e9e33d8b96974305342184b9f81ce2ffa5cbc29b05e92e4615082c2970f16d414d84c6970719a42da829b098e141c23886d096f30a8418a82c296eb) (ReplayFast.packedGroup 6 0x442031c0271c66018c0098d51024a089412d8069000601c41de8e4309aa38c408f8e2d035e3912034c0271c66018c092825b00263544112800300160004007811105660842031c4cd00c5003e0078063859e3922007c125004e38cc716825b00060fcc3eb800e804f391c0138069173a018c71a82751c920fcc294812480d3004c6a88e3d077638d4092827b05a9018e031812500263544000896b1c82089c0318001078e02d471a82cf1c92143416783b70f11009e2848e3e804b38b40d68068803706945db400b803638fc03a8e45001638cc04780031c6e09b4055400b814e38dc00d8e3f004a392426680ab003638fc0058e2d018609bc71a8e3b0576009c0844025814e009471b400f899a088400740a78006023e2ae800b1c5a029c0d7801b1c7e10d406184d2801f1a9c00783ac804b0094015800100bd01d61f88e44804f44b40e1401b805e433a005c02f00360304055800b1c9209c471b82751c66009c13b8e3b0006029c71c81211aa20a3408e807502ca38c2013c225004d006e0058e4901ba036c5ee8bd90346391a005c0ab01ba036c5ee8bd9001638dc136808f1c8e006c26b8e3e811f041c055800b1c6e09b4719805b01b238bc081807d014e02bc91381d71c72354405e808e820f036471780ab001638dc1378e3b1c6a0bc41368e3303ba029c017919b046e1404286912b1c81002e0058e33005a036c06e8bdd17b2391c71c82d1002b086c27184d880170884017801507e6002a00ac0030206016c06c8e2f00fa029c8c4802f219e38fc15180148207036471781ab1c8903060668e3e815f0fcc1f782ca8157009401580010169029e000802b04ae0e2a04dc2a709ea204a047c11d1c61017e13880b480370e74291853909dd004e22f89171c7e017c00080131c6e444c00d8e3d016a0f141b083b904e238cc72482630c79004e88989171c7e017c0008e3d06c20ee40098e41010e02d471c85f1075638c4060827b024238b40d0842d01360fcc72482751c6638d41278221011d026e1a883a88027245c71f8e3d077217c41d58e31018202041f58e39024238b40d0842d0025023e11d88fa80030004723402783ae3542005d0cf1c7d00060138d51075638c40008e330a7238dc12d80c1000238cc722808f013601f40058e2f037206ec7168e3b014e0aec89680aa811f0fc40478e3e815738ec0008e33031608842fb409b804e35440008e3300b606740ac90d503ae38b472280271aa20eac71880011c66029c5cc81bb1c76026c42540a7804e35440ce8103013710ac22f4027800238cc02d819d1c8e009c71d81b7037638c47178e45017a01f404d8e3f011e14e49098e371c7a096c112803b1229023e1fa83ed1c92023c720409b804e38ec0dd8e2f00fa39140de8e2d1c8e0004719819d07e210d441085f6804f391c01385f6811f0ddc0474027804e38b40da8e31017a06e4717807d1c8a391c0008e33044a0004719826700b6067429982791c920c8432e4027800238cc7238027044a17da013c0011c66391c0ce8c97017e17da001c0c1017e38c41d58d50800300040018d510ab6009a001c039000206d471880bd00ae39140de8e3b020e067403685f32352199471a814b014e38dc1fa85371c91000604d8e2d0002000a04dc2dd0135000e71881b71c7639140d98e2f0166000c10c82170c5e132c1598e4908ba18742a88634800738c40db8e3b036638bc08380b3015e02ac5eb8bdb03be38d418182f10cc207444988859125611ec0bd85d70b7e1454347824111f21ae412740019aa2041c05e80011c9218bc71a803900da17ac2f987670cca000c71d814b021d000e0ce81bb09d22e6408140019aa202f4083819d056e18841648001000614d2164c1070c4202f40ce82c900da002c4e442c980ae041c0ce80bd0c42193448a8e2f04d606ec71d409b804e0eac5ee8bd9027e0b24169820b0756390c7168027056638c471f842d0136187c3548e4507e2136a013c0b3004e085a083c1071c5a075c30b410786aa041c30b43558166085c00f90c30c2d041e2ed8e4709be13947248e3f07e60acc1d58e31020e38ec1aa80c10bed176e0598027043114d629a85da8c5f02cc10c84df1c8d18861598e3504ca01fc0598217003e08748618d510c42391c1f984e51c7d185e7238d51044e17de29c8e3686ab09ac1f987d706aa157603f8e348a6b099471a44e98a6a13a43ef4535806203343ef4203837a0442083c273075638c40d09113218638f400f8e4506c2086421a84cb0406041a087c10f1c6d14ae2ae852a85ab093c11d822711f50b2e7208a571c7d098e11081259c6e14e4723410f8a6a391a053c07f04c64622030c0a700c2047471c40a7824a38e2030c10f00c20acc7218bdd17b2075c6a8814505a20b541658e33014e38fc105c6f3219d029e04f80a7077a0fac1f98e411c92021c05a82711c6a38dc0ee822504161e7403a45f184b238d226dcc4909b5156e1688e388a531434560865b0aba14a22acc7b32185154e1978e3e89b7444c71e44d5834a3912108c2110c5e452c000877c875704cc71c4015899a0fcc8c391c707560054006445f9c860b7609c8e38859f14cc72342b787e60fbc71f832f1c8101a60348e2c820b0c2408242a39c720a3609081251aa20ef472141d7824238e20d1c4db09a9060e5808acf062a))) (q (q (ReplayFast.packedGroup 6 0x16c424f86df16d5131e83f8e0b077641e2205c573093e1bdc20584c69107112c2288b3490032004239847711d1212e4258b7c90bf21a423d899490ab02a43e58a2c8cc70e0c331484b88f623aa420d0d113b520ee41d847908fa238a41dcb3b08f623223a6c0e7188911fe548847b1131037e06f847e8d631d34358482da226107a3d6ca97089e2a0a1fac7ad14fa11ec448421187ea0842412c825132e14744cd48258a3e148454c48218b6223ca389c71312c9204e0e2866a900b11f407387c48fe32f7c44347df88a6166c39385d5038a1f5e23d84988a830f941e4813102f5104620885408a8f294c28f897c8823151c20847ad88fa1eb23eac44b08a22cc23ddc22b18811ece1c9841e86a30d44441847b14451e761c984c28f3316c44b9478d843209b412643ad875a107a319c219162618ca3c4c56d085d1a0e20f83910d051df62438b848ee32dd400180128ea7217c4a6475180aa11ec302474b8022053a194c33511d90c9e4688b2f066a28ba05ac327065202d2165c4810e9610841e5838f05951d2e240840503860b2c1ca83d28e5f120c2b580fb08411cb63d18a5286a311f41a8416d88e605b2012c3250049122623e84888e2711244ae415582aa1c4c45d472b8b6e3052389c15508f62c2225bc3fb096d1c465938a1f03e6251a382c9bd0dff07dc50f46fb81ce0daa331c4850cc5040e37d8a630df6040c55146fb955a0c5453c42e18c720b8237ac57517c505b6224816c82ef05dc23746f38706038441246eb97fe051607081448dbf0e0c365c6d10b5d05163fe86cb184505060a28141039e0442344c30f0d11179e2c2815c801300242f34535801214d2165c009059503ee00480fa821f002408746b9801225aa02fc00900bd000e00480028d6f002461542a980120aa2355c0090f311a9e00488ae856b002415a42ad80120ab2341c0090f1911fe0048750816b002405a4033801200ca0e1c009216505b624381c282ab11f423c88be81970a8417a831517c22d9c19f80cb02da0554026847e8a831dc42a0870e8cef0c3451e4663861e02545b78199078e1cba25bc14b096e02a2330c5b31635197640284228ae315c40c8c0090321196e1c7817a851f002404a8c23051e12143fe82b5033119361b083888c97416c7ee84cd20d918f671282231ff918d61fc82628c5f36f41118f9e86ff0c541bf90b08ba317447ab43a985320ea2314c4351e8118862c783b08bff089c6e7454f8ba23d52120c241056215242a785fe8c3b120c1e9461789fa11644d1460d85361c5424d842e8c0b1a5c37f45f790aa29222f9ce8b02e23eb204cc099004517c62c287128bcf42cc1e445db885a10ac81c45d18ba210d4215907a8ba341f421690808abb3f0c7df84cd1f3d156e2da8ad280db05f446f806c8aa70c1c1284027804e0c0a2a8ca7315260e9c542435586aa229a2a2c487162d14d625884b3059514a62bf86828a4f06940d78f268a07297427ac91903de07cc4c64445946e111451544e9a1ae069a036c037017a01b20bac17508f620b2271c42908563d4a26dc09510751366604856b113d135e22383fd090e174226acbe903f512fe0a682f4892b0c5436f8bf088bf313c5f8445d8aea181222ac3d707c2108a21cc4510b39105e45f84771631097612e803f807e45a48c944158ae618321e2c8e9089e233a1e0cba7067d0eb61f2824e87570a841d4c2b10bba1ca45b443a38106093a1c5c21904da093a1bbc02f004203f21aac35511710d5e58e8a0485eb0c5417a4355862a22721a8c47911110c862bb857912150bc6617847d08f222c216eca411116071450842d5968e1aac476420381b6080a169c58507fa121c2cb8acd08710b3e2c68aa0859703c407c8032843f067c10f42c988f2140a160c227134905e623e8178857711ec39642b787d621020c4c55703110a8e2db8704851b1204395414fa286053a141c0b71795055e149815684f310a45d9417d82d22eb2047c17d011d09ce03d8bc684e306e489242638aee3032120c577082908de28e8628832f170c0cb423588fa1d2a10fc0b91875069e0d38bd2842306c411a41898abe15b42b289b081f703ec079818883bf09cc10e41dda18228ea0ebc3930df507462c58b908387438c16041b788f613b20dac21503c506ce14b87148357127450c41a3862a0bd40b483a2833b08147fa40138616004a0b5c16b05f5062e57580e7117105ee24083ca82d709cc10f4165829a0bd20afc58702bb15cc66d414b8b6a0a8438a412588f21d4a08ec4490581043e0c884228213137c5e0410787e2123c21483a90d6e115204fc6a10bda0ea404f806e82070c5456f40cf87da2e8a060c05702b902be2768545097d02ae5c885e71431029e33b82fa811f034c0d9815e80eb1254293846a80e3108c1f0825280d3113c3874041808202e40b586eb02a90196183825280c740141118e2a80c30e54074402787820bea012c30506b1004e1498356801f11f407387d5082d002e2418091072a0fa2001c27717610006167800f1c7e002c0018e411c9238d428680271c660004092825b00263544112828318e9002e26583ae8007003c2a940019c8a04940138e3304b6000c0098d51044a002c0128e3b001e38fc032800107ea0fb472480cf1c81002e005800100c1003e005800100c60294007806180c2) (ReplayFast.packedGroup 6 0xe0c862905b10aa288450b83a7144d003627b8d030afa12d41eb90510ad6157c0c480471776416c7ee81d903fa18fc8a585330a7241b48128221001905562c385990e3a19c438f86690c06165414c8bff058e010c3a1845b01930bac0648383218a416c150829f02aa20ec1d3820510b60c9a150c5870fe23f741898207043a432c19c429f8b0e166438f86c1053e0cd43e588d5040a217214fc5870b321c9c2ea8b150297052c0fcc1c50931052e46388c9074e22ea064cd0317fe15f425a83d7029641442b5849b0abe16bc5dd80c906ca3f741c681d9162a1a5423287310ea90656305801682e7161c2cc871d0d921c942d5851f0a8e261c0ca897a82970f5c828849b081a16ba0a0c141002e01a42ca820f0e6612042be85b10b0e22340ae851f029628bc4bf81c50dca1c644fe414b87261fd4240857d0b0e166439385d50e3e15cc0b98983148628e425083fd029619ba0b9cb5d038a121c37289810e3227fa0a0c0170197161c32e8598802f05040658445002e1ac2065c1410b0e166439385d50542032c1a882bf14820b741b48a2481970a840a0806901960ca45a340cb8b0e166438f866917fe010c38e867105320b1c39485e50e4a16a4380867b0b62127c3fc873503f207cc0fb81eb0b361bdc2d7847b053e11dc0b9846107fe032c55486b308ca122c18d85eb0d2a195c35a8019071219e41e182b70d3d0a86150814105e229045188a2507f2100423187a28803290423c840285e301a415085870b321ca42f2871f0cd21bac18e82f08543059c0a0858700d216c428e81f902ba161c2cc871d0b621a2418e83f705421eec205897c87ef27ec23c8a0083f3161c3fc80470b321c7c3808735093e147438e86710cf619a42d8829917fe07ac3a085af0b360b1c28883ff08021a1a0a0c069028207e42c385990e5217942d883f710821c4c28f866b03da057c2488a4087ef16c428e801702be1814239886683f305042c380690b321c9c2ea871f0ae607e41fb860500aa038c5ae89cb090e274a1fbc5b10a3a1d440af41f9863a07e4178c2f1130a1eec50142f18b0e166438e867105e21eec18a88bf11f90bc64bc81ed126507e62d8851d03f2057a0a0c59505d60fdc178843f01ee1cec30e8407222605021fbc0690d120fdc25d857f05ba12043728719140512ee2bf85870b321c743388b27090212ec4b288bf062a1c6456244bb8fbe161c2cc871d0ce2218445f8719062a22821fbc6890b0e166438f86690b6214743fc84bb07ed19be38c8a0085e30bc400b83f78e660afa178c2f1102a2d52178c44b164d0afe2d8851d02bd07e624185870b321c7c2b9849f0ff21b7c1c1880d07ee052c500847313fd038e2d886ca80d301a456b82bf0d0a0bc42c385970e3a1b2439285ab0e3e1b040718a0b140e282433790e081c712d42c385970e3a1b2439285ab0e3e19a42d8857317fe141c021851f0e861abc5cf80e315aa2b843f98ae709420e9c0fc87a68d5f22a445688ab032a22d2342c2bf0b0e2b5c2cb87250b561a145058a0707261fd450988b112111a162c38ad70b2e197632e871e83f313441ff82051786076431f81f8857f161c56b85970e3e1a143578a0714220afc50446858b0e16c4387887f141e284423d86848e1f2b5c24086df15fd1abe17886af0def16c42b9873e8d5f2bdc572823511651a1628e815c8cdf0e0c0ca87f5142501a6034860b8b2a083a231c30f08c51556357860a80d3155403485870f0e165c38f857315c62bb457b83f9093e052c5538689063901a62c385550f0e165c38f868500d1118e04a866e80d3161c2d8846315ca01a4147876488c7161c2d8851d0d1201a423146858d8203841da8a090462282a2aacad70aaa196607b8c368aab155457b86890cb1155657f84830b62161c28e86df0e1e11cc50644038b0e16c40ae40178b0e166438f866917fe010c38e867105320b1c38085b10ae6147424f87350dee07ac3428bef02be1c5414f847706ca123400b84030aaa112c1c446858086166438f87010b6215cc24f87350dee07ac38a80c906ca1a14349485790ae22fc0f6888890af24041bf893488ff2d0c0f98952836f167439085b10ae606dc423847f03e6248442f8856917f161c2f18221110d22c62508205074e134232ec6690cba2ffa42fc47b108d20962b988250a0e11fc42f81f7036d1a4623c8c4a858b1a441624659941e07dc4d7459b8a3a166c38e85b10b0e0a6420587408a2307dc230446395ca26b40fb8a0888c3011c39a849f0b62161c14c8bff03d616bc16383650192131424686590806118423185110d3e0bd41328678915f0eec6fe42b993e229fc0fb8990832b0fe42c384a10ca60e9c26882b9032922461fc8652836f21f40db89f48d97147c59f44bb82be11c425d465d81c230da25dc38309761b2a2e0c0cd06f20f2a16bc579170d0a3e187828e859f161416742d388920b4a146c3070cb9065e2e0819684070b5c1014213880a0a32024c961003a084c2e185c10b7201240258ad88cdf11e433742498af2092232fc4790cbd02be2ba80ae8157162c055484380ae24521a0c47b0681030605f80c080eb11cc03a406988f201a235bc0830d6d191e27c86468f4f15e43d346a790861a9a445c6f10ae607dc24f8b6b1326263c1c185851705222618a89a68dbf167438f86690de2)) (q (ReplayFast.packedGroup 6 0x166438f867b142a28fc502888d097e27e2065c4bb09320034065830706e62f9415c88810b321c7c39485e502ba0fd41d4818b0347019423f80930559057625d800d06e622042ba8a49147e2854515888d14a216cc1fd8341093a06ca065c74509762d442f8859902ba1c7c33d86c107fe17a41fa80cb078a12bc1d481a315690ffe25d85f10b321c9c2ea85f7142a2924446844516b90fd61fa84b6878b2bec57583ff0f0505965888abd02ca236a065c3c5019510562408b51082912ee0ab8498896f22743d68747150512be3a380cb8aea229c467889d0196238224cca5d1492223418b898d08c611ec290815c892721ec3a789c689231244239847710e512464e8847b10e10aae1c3833883c70aac0f14489854a11fa20ac847015e1bcc20a447f96e21e2c05d40af8ae602bc29f853d17c5118e2d98a3e882b105429e854906d5078e25981e2836b12bc0da42dd8afe0b7215cc4b105711186202865a88ab16cc307417788ee05da227c4a508a911262d984d6842309ac10842478b7a091a020c19f008110f61dd8d22882311443a3440d85320a6c48d440b920a25bc0fb89188807444c09683d283c3078421342d787f20b5a200c3fd05ad0ffe0c58a1487870c34171850e854f20c41e18b22836b0a9c0da43c388962d6a1b4cdf9044e4092038c30700e10d965888103074e060a130c2610c010b861708c4c86a314cc1ec882e8673114405443338a5e0a52194c5b70ae10c9e1e386ba86370f9c128431987f6150a0cec3a703390bfe24284da85f7251459642f796662d241d38b0c85eb127426742f185f60ccc17d81bb21b10b7624088dc857f0bc416e82be85e341d470083bd20ed0b761df83b91c050b165648afb062a2a5a15bc2b717090afe70383bb20f50aee8f78b7285730f54211407587fa01d215bcb77090e2d82150cb8916f6121c5b2426d84da30e214fc02f073506de0db87ce845712041f440f7892603da0fecdcb077237220fac373184e13fa0ecc7730bfe3f420dbcbcf0ee105ce0b98dce832b1c3411281739fd60eec7f8416b963605562a28b2281ef03dc82841258ad21afa07cc4f9182103de6fc83bb20b502263d58598801b02240068a9e81d7114419a40898112003407580f70c160fd207bc00d0cb203dc44b8477151903de23d8473112903ae0068a7101ee02242de800d0b62167438f871d0e42209418e812501d61a4415c40eb82ce03ac07c412588e6312a075c4090cf619a409289f7132e296c39b82f703ea08ac06386ad01d60c642aa4125911627ca07cca69111627ba07bc089001a29c42de8689036d022607b8089001a16c42ca87ad0b3a211c38f871d0d82049407c8a7d13ea2a14244820f112d049628f800d01ee1eb4044899112ee264c24483f90f9616144348383063a1fd44c7899909420b5a07cc7ad0b3a1c9c2ea80f90c1604944f8887d028307140b941258c16049453d82351125049630587ad0b3a1c7c3608a83091210f41fc87cb07061fd444d82af0ca503e64f78a6514ce08d41fc8463111d03de04480f1987a0e4c2408a7701e203e4355889e811300342d880f701122a4428e883902b9022622480890a3a2a1a07bc00d0b62211c28e8a9a811315cc2d884ed0e4217c42cc400d81ee00340448a530b0e166438f87290bca1c74338867b10ae26d40f6893e81ef003404480f714a6161c2cc829906d6038438f8669063a04940f6814102aa003404480f714a6161c14c836b01c204940afc1ed10c505565cf89528283003452982990b0e0dac0708c3701ed04964ee8879046a30dc4e140f7801a022407b8a53024a161c18e814111d6278c4258b7d0b460914519815e828307dc4ee88790fbe26e2092c5870b321c7c33d871d0ce21ca42f2885681ef003407b8afc815f166438f87210de202ba07bc00d011226d40fb8a5281971b0425b40898b0e00340fe85990e52179438f860314a60a641b581d9019603dc0738b3d21e6168c189831504f62ac4183825501120aec0a382fe81ef161c00681fd0b321c74338871f0d8219ec529829901ee0dac0ec80cb1196239423c844f024a228c2da831505ea1b940a081550589049600680f714a6076406588cb11ca113c23c85870b321c7c36081250b760652092c307001a03dc52981d90196232c472844f08f2161c2cc871f0d821654092841107060f5c2b684a9094623bc0b582eb10c6081465641fd801a294c07b81d901960a642c381fd116d07660068a53053203dc2c381d906d60a8414f80e708fd0a7e475829f14a50a8652982a114a60a642c385990e3e19ec1b587230e221b9c0d187df158d0a86475829f83e6218a0ecca5303b22bf20fec6fb15d107660f9893e832b050446b40f7801a161c07b85990e3e1ca433485e50dd6294a0b9c44f06d105061fc81410f9503de0068aef061e00342c38af90892165c04a80f715d20fe432f40f781ee0a3a0aac44f07f61fa40a0c5af0706126c1eb40c983f602a40708662802f44c46e2400d801a005c21f84d90bd101a64e381ed12ad00360a080170b0e01a42cc871d0ce21c7c33486030b6216540ca800d08b6055414c8bff058e010c3a180c882ab161c2cc871f0d8216c41a8815f0a3e151c4bf8173125e1f2a006c1950282005c2c380690b321c7c36085b10b2a08e40aa835108b60bac83584f7001a) (ReplayFast.packedGroup 6 0x1a82095cbb921ae09e2089c01d1d823f7405c81a502e2123c0e583d90c763f5c8c382790225049e6e280b71fb63f746e2801d1d8200dc6558caf07ba0f6c1ec8e6d1fae0efc03780350bd6059c0b8816f0cfe1d9c7cb8f7b17720ad40ea8f2b04ae0cdc1a487071faa0bb40d8831e820b18e4082827080830f1c1ec83dd024e3f5c73685f90bf6468c03d80b922c6146c0208f7b065e04aa020c01d1d8210fc063821f00821b840d38252825f20f4795412b9fb2017400e8ec11fbe11140d280fb244e1a0412b8f2b03721ae2093c01d1d820f741198e6c822b0f647eb4113865e3f6207ec0c504f903ee214843504a63f7206ac1351b89023e7f1825f1f9500ee29c85331f963f8c12f9192806b0a0c05b8644803b00d400e812b1f2d007601d8035025e0074047837702323cac8678fd9182e2c5c046c4351fbd014e1ee8e6c8077014c01a8caf025e371405e803b031a063c34e403b803a3f5c01a812f1b8a00ec0b380531cda02342fc91a905063f8460b84fb14ae2962029c035011e116a01acfdd011e0d147ef85951fba00747eb80351f2e123c07d835b075e3f6201ac1270226371479583bf08562c5a00ec05324263f6400e8fdd1fbe10a408a401da4263f641ec8fdb06ce0f9473683e3011e04bc6e2801d00a632ac6578fdf0b9603f40b38185006a3dea00ec08f003a034479592131fb2014c6558caf02f63f7422d827501aa13041d942758b3e3f820bdc42d022b2c5c1de811482870f947364115a1863712047c275011e3f649098cab195e05ec2b0856f0415023e13a84611fba023c1458fd6811f023c7cb82751fba10241ec8fdb06ce050c08a8dc5077a041c7ef428f877a0a3a0a1c08f04ea444c0a1408f84ea3f7404783e507b239b47ed81270226371479583bd085a0a3e1b68282811f3f747eb808f02263f7c7bd8f2b085613a413c4275883a3f5c0978dc50076102408c812b1e563e5c0d080bd04ea305c7f0832f09523f6c7f1853901020fbc7e580d704be210a145d0cf1fb20ee458b828788523f7a13ac0bd007601bc2f685190c9a0e247ec835f219d094e0918f2a839f0fb41e741999036253a0a2c59d100e0514394409181220e5c1f441979afe088c765415b88861f62077c5650b86094c1f283d6804715f404a8023217e15940cb83170985008e40e820f09fa03bc011868281df1214187857d010e30044f585ca8047090410781cf02da0254242830f01de06640ad843d05fe0f64011869c84830e4443a421789fa083a10ac30f11b908465b1866721de0c9c38d41f185320b0a0a2c5e5028907362bb8240837f0c2c16e414f88aa153a07dc429077209e4352852508ad00d601a80b7019e173404640af88320e6a02dc90300b62934195898a80b725b452689e48023008401890c301f6016c0088c0480b70a1c02d83c706de0f740df81f10a7214cc03d82bd029e0c8c8db81cd099a02ba07dc21b173610dc10b828b0996073401182bd04ea01fc1e391b706460dbc02e80af84220bba012c59105ca00948804071894a01c4537409d88fe40da04dc05d01020fac8c44099937e1f34512400b86e602642c9800a8133062c006400b86e6132c005856b0936026439780fb01d20e0c147843f06e6026c290862c813710fc2d38b6b0c62294a04cc48316ae2fec1c1830f06121e8456882150de9002e24184cb0016026404d809d16ae0e0c34480ae813b1c242bf82a902c9026e1c7880c81331c2486181bf0a6614e404c83d91019026601180990e96025404e400b880a15bc2b38373090615fc265820b2256002c04d81c316ae0e0c20d828f015f1e84057821586b207dc0f9876e813715fc0b2809b042a14cc27843a19bee37ec2348d9e85770aec5af42f1860215b42114277860e129461383a105721a9c156827705e112de1968022895f127426844a989ba0eba24cd03d08ff176c7a184291e7d115627185d08753377c80c83bb20290a7e103824e803b007414f420984120f42027c04f075111167ec83f11fbd10f65818250886312a41eb43998ad60e640e1441588fa1d32205c097003a1a0a1ffc189218a130a1fac5b316e501d6243807487830ff422a432588860f02012c2a5064a2ce401240f5861a074c07a43c5854a2dc21e0c3f90b12098a1d4c09704550bee17d8b9286b31ef423987b8865305a42184165819605941878485031600342db831718ca172a18bc53918450c5603990be82cb032c0c58165062a319487b43158196062c006831502cb05940c5832d0b2a12d4175904b021607bc20541658b2a062c0b2800c862b0c2424285b70a66172c2ab842685b304dc09887fc838f44cc1ac41b383860ca20c5c0cb0a0605b61498c2281eb03d452f41658a6607d20aec43d1a5d02ee83f84cd1fc9019618380bb00ca0ae40418093055a1adc35340cb8932032c0ae84bb001a15fc240830711b9057625d849902ba032c2ba8b51100210540c581b3038e07140b685870532239c2cc84b9062a1c7c38a8ac30cf60ff40b2416d838a2a3c530816d029a2c441e041c7897600342808355113a229c4738587038e178c0f98649054e31020d9caf514da22e4555814d0d1a2c4416c418b952e0b144748ac916da053416c415d801a0c5c2cc87290bca05741838be50572292450a888d038a0d041a182ad04f6024c2a9415d862e)))) (q (q (q (ReplayFast.packedGroup 6 0xef47f341b18b5a13f43108971036207cc3108b8a83732d8454e8b4b11e22ca41fc847d0886188a0d8c62114a1069e47880e71695032606488e2834b18848808205002e086c103801f21860da20cccd951c4a10d470c418f89fe14b40fa4187802227520c2c1ed139506062258b5e82fb47d4564417b890e23820b7cb9702d247d20b3c32911fd058e172829082ab12943ce41498ef211643fb814902aa13f420f4155928e191c21f8383127a13cc24d832102aa241c489890b0b1a0e9c2558487121d05563cc86470af6058c492891d02aa0c920b1c799087e163414c863512a211244a54155a1ee10320a4c4590fee05344ab88651282052448c414d89fa0ba44cf83b28293071407382310d8e17942eb8343067e0974303414389aa2ffa014c227005102462428090821304240cc40af86ea02ba09fc4f3041d04be09c8402824f11ec12182450a2d044e5968b23118a08d458741058c8e2e1408280fb1492044c1758127027e1fdc5a08ac9025e0ebc4ac881b0436050c196814d017605220a6c49b09e505260a480ab12b505262da83250706107a0a1c551065a41fa09fc0fb020a044c30b82ea825f16d42bc8a7312862c5c58f858b03a219cc30683f90c2e2d02093c0fb020a044c1758313058a13cc2b68b708227206c10d8017024e044c1d98563025e04fc8258b71058904fe1968307014e021405b412f822a0cb4162904a824f1ce40064115984209da082c0fb149213f427b82eb020a10c410d8017022629bc006411390062a52082c4f709fa0e0c2608105002e044c08a8a95040a2e4a08ac00d113e01c45a0802315922f1400780e707561dda089c11300462f12089c9671286227c076410587ca0a7a07dc30b01de2fd4149830b063503b63fb84111681035610280138026077c00b40398d821b5401c40cf8af642fa064c0e71681031e3df818a817b039c0e640b781be14ea056ce75044635aa052c2a505c1027e4a88a2703da270204dc8270d45023606690c50119023e6ec8227200d02361bd83d6811340a41138dfe80df02b4298406d829a084202ccbed120e23dc0fb892280af140c029c96f009b279c0f68a4e808b2c145c481c511e901061028016807b23641d388c280773b241118d7c80730fec06440358b0602242674029817e2b0401c8654803b0f7c211401b8696412a00bc01b002e3f7a00dc01b219e0de41d7803b1fae00a46e2801d077e3f847ee80e9018d005e00d90cf0042007476080291b8a005c7cb8cab195e00d45258283017e39b47e583e70c861b3404b4035806a3f6c1f6803b1fae0d8c2f585ef02aa0f3201dd213003500a600b8f97026a444c00b8f97014a3f747eb8fe1007a007476080c500b2103c01a8fdb06c601140408029071a0104262848d0cca10cc07681f30075010601a8fdb06c60074760840f008a00a41c680c503d6079c07686130cca00ea014c01d1d82031402c840f006a3f6c1b1804501021a6c34a86990cca119421980ed03ca00ea00dc029002e3e5c00d80351fb63f641b3801d1d82046c6e2811f006e3f7414783bd1cda027c1f2851917563f5a014cfd900520a1c7ee4029802e3e5c08f801b80363cac7ec8fdf002e3e5c00e8ec1026a3f740958040803700a400d8dc51e5600d47ed8fd907d63f8400e8ec1018a005c7cb80351fb602046558caf07ca0f8c2e5806d1cda02dc26985fd035a3dec7ea818106920752014cf2b011a3f6200dc01d1d823cac06280351fb63f641f58fd7182e044c7ef401780a6023c7ef81a5006a3f6c00e8ec1017a005c73680b9046600a42fc85f5090e458c00d883d00ae0454795401780a6023c0268fdf034a00d47ed801d1d82033c7ec8017013601bc8b180d5182d033e07d80ce80df023c00e8ec1009a3f5c0228fdf034a00d47ed80170136461c8d4806e817b033c01a8fdb009a3f5c1b1801d1d823f7c1f681271cda03ec7ec8af3020901be0378baf017a371207dccab195e03ea093c363046617341e640fba19e008401783e70b96061c07d4105811e00d47ed8fdf07da0694040805d002e489a067c0351fb601347eb83631fbe00747608f7b08d205f43158149019d03ee0b18719012d035609180fb025d031e27d845a80a700d47ed804d1fae3f7c0e0801d1d8232ac6578fdd018e3dec029863904e20c2433e8104818f031c0b484690d2618540be40bd81f63f7a047c08f1f963f1413285371fc5023e12c8fc480db14e4299808e809b070400e804d222604ea026ccab195e444c0268f7b0c722fdc138404d9b8a02f400e8ec100ae035401a8fdb1fbe0fb40d2808108d201b40be8627009a056431b81c904fe3f2c29c8c5c822b048c6e240d5803a3b040b8814280a700740e0813e8083444c7eb403da26239b200bc0b9017a005c7364035865e0f7473680531f2e0074760817107b23f5c022803d0082371460b803480a7014c1ec803d026a03541978c1681ab007401e83d91d8203547bd816f026a37147eb80450069035603d803d003a3b0408f8f2b018a3f7c0d782b504ae0cbc7ec8445086a134c05b80d4822709f421a861f0d521af201ec053007a3e5c0898fde807b00f41e381271fbd00f619781151fb23f7408d8f2b077200f2052c11b1e5500f67ec8361003a3b0402e803d00f6031421681671892029435181db1f89059e207803d0fa2) (ReplayFast.packedGroup 6 0xeec01b802b0006424c26680f702523be400c85eb229631d41d440058342020404583a7000a01ea02ec3bd018100de1dd83bd00023d7c1ce8067000e05cc64782bf04ce02e402e400780ce0e7401b8007057d00de1dd83bd191e0e74016831303ca424c1f9826b002a000402e8f5e802b02fc637400780ce00b45cd82cd01ed00061ce80070776034477c8067073a036404b802b02e60054060807f057e0004051819f1f6a000c84983a9099a31d4295864e800306f401b83bb0002424c134808a800300dc02f80010e1501fe1dd80d11df20e740338173002a0304058807e81830eec64780b987e6324a03fc267006e022a00ac39d191e14e40ca400781ba036c1dd8d23191e001c033802d002a0b4407b405d80ce0eec15f805d016201fc86a80c304fa423a058c1a9035a3e3406c8f5e812f3e447c683bb1b4d000600080c081170004421408180020a2203fc00102b101f6000848a80f7000419d4079a0aa22bc82f406b81620862030c459002500d6898825480672c6c01a803316f6018451f806b11c20cd40788b3680d7083c019c0330c8e00d601a8b728067258c035803316e501ae5bb896309fa1d6c60f8a8f16a60ffc0ce406196da111c5a9403592c600ce0f98a3e805f08fc11e400b800244c474590c32226012c82a8ef120de245c82f83f1001617e431d802f20d6048c09a8f4f0a4e3eb42f980c5086a02e4045829d0392134c8138239066e095c14a402f86c2103c1dc812b020e3d3c08d8fac8017461c8b1827920d6048c07e8f4e8013078410d4001819e000438f8176800300040ad806503d5000600480011032033c21c880a8013000406780090eae2122004c6030016033c00481d5138a07d4063400b84460004067800b106e047440f400b819e1d5c00588488013031c3cf87310e9100063e38001027e19ec0f58009043e0e4c5374009800219ec10681f30ee9000609f848103d605e42bf866900020e5453786d121ee1b5403e8081005e07dc3cd80090e9100be03e808110561d8c004c47708dd000603c8669027e01840f5857f000200c4017840500d60f54258838f070206cc27383ae800304fc0bc81a3053215340f58079000201fc03d827301a60644019889f006a002203fc1eb00f201f4040807f1f06108c069819080f707ac03c83e114de002401a803301e6025a004c1b5019d000614c854d0902033c03c8c37000201ec1f08009006a06d60b287d280f7020403f82af1da9000603d82af000100d606781eb03c612cc0da842703fe212429180348347033c09f87250b5619a40f580790562038461b81a30ad6070c21381e30a4607fc0fe81b51092160c17a884483fb033c0b2884483eb1d8c3988836834704fc2408669056203841e483e500f6020403f8e790cd20ac407084810dd101862b78297056203841098061055905e606387290bca07ac03c82b9034504fe30180c7019e04fc0bc81f51022008c3d887550ffe1cc407641f5827e1ca42f281fc82f304fc36a860303d616dc03e808100f61c6c0fa81790eba080618a8c2283fb033c06382070912059209fc13f108a07f43cb81ef0ef507f64228233010201f436a81fc827f1b5403e8081040204fc3d881ed0ef504fe040807d0daa1c6c0f584a50c06031c09f88290e621d720f5c1eb019e2134108873483d7213406781eb04231c0c39080f883d707ac4248743108907ae06780c7010201fc2c184a10b32144c422871f0a3e180c3d4883f00461cc43b540c7818e033c0bbc80b216a20fa063c7fb04221c7c38086d50cf6031c103821f0e6a05dc0f5421f8f8208343f342078daa19ec03e808103ea087c106820682ef0b7433d830b02ee08ce0fb87c6843f1b5433d87dd041a07d2063c0cf018e0c142dc807d010220ac38d85291021084610f82108447182c067421f8f0a15f461987e5010201ec03f83e71cf1084638f815b8cf6056c3f742078e361f8a0fac07d010207d2100c79703fb1c6c3cd41f58f621c6c3db41eb94a608343f54177819e031c3ca820d0f2503e6153859c819f20fc067876b01f201f4040807b10661fec0e2817707fa209a067c851019e1ea43e381ed0f1d033e04a807b00fe2f9c06741e78906275a0adc20d0f8d03e641f88511066004c22c82e90af601f403d81e70db6175c2f080f9041a07ac0ad880f02f243dc3ac415b890e0ff4174801308b2079c36b8609087e2adc4249105101503e60f386d70c121b0c3da87af0f620ff424382c902b603e43e041eb83ce1b5c30486c30fba1f843ed83fb090e0b240ad87e701f303e442441e780fa020438d90af101d079626f8b1283bf1a348578147078e0bc20eac1d503be07dc5248a37143e002c52883a705a628fa0eac1d503ee22320efc1f70fee14845248a3708c60b7a0eac52103ee07bc3b68a49121e16cc16f890c82fb05f452441d18b7212da0e6c113143d06c660c8c1b0b9506961678b6482f705ec474401385d2004a0c2c1ed03e61a5c4bc8ba9137d01461cd805104a9035610081df16e101660f981848027016448c85ad09fa01640d88621220227e4527820503de004c4c640598b5a13f40d886212202073454d896f01aa16b427e81cd164e06c4880860500b207b40d28447139507360d8910103e624a42bc8947053212744af89690892258a0e5c30d148905ce0b981fd077e)) (q (ReplayFast.packedGroup 6 0x342c386690cf601940bf8acb02de1cf201bc2b3019623b42b989e700662da438f8729006e17941228343038a2e02028c5c700a201fc89882550102014403f85c50afa171c89890c304aa012c0468139026601bc5fc80831939023603f85c704aa01442e2857d1a0206c45f58135191a020e0cd86ce80df014409c812d184901462be857b0afe0234031809104960144037838307b20f941a28d2f1a722fe41f8836705760a840ea80f9045a1c7c2fa86f10bde2dac1e7406f82ba0efc1de8d2080a30144125809100c602342be857f242601bc4888d230a120aec65e8387044a255a037c06f1a8d01461258063011a01fc2be85c70afe33a41de808319c60dc40288080812315ec2bf824b068a350a046c57b0afe092c1a28bc8810701fc5da83bf19bd0206031857f11060be203fc53700fe018c2be857b010213fc5e891132186349c01080cd1a660ee46308d46810314e403f84eb122e2f4203fc57f0af6018c04092130a7201bc03f408180c615ec2bf85391a660ef403fc45b1a8d01be1df8d2680c7287c4a3806303e62c9a031c01900de2c9c03187f7187a2d141cc80971811018e596806300fe15cc33080f90e3e141c595851f137901fe0378b270002008c3d981cc80df018c59685730cc203e4390806f09da1474595406f965a07544de8689082e11ec23988bc80c701bc462806308f62c8a031cb2d00de231407c806315be1c9c2ea8b23054e07e2031c06f0b6e018c1858a1f0a52044a031c0630e0a2c9a037c06300de26f4039c485061e025410a807304a101be37f8b2680cf12940404063894a227c10781cc80bb11f405e404f81f6045400d404785260f0a005c139001500ee5bc837f04c23102017c23d005e08ec73e40378b662efa015c573109e03e2013c8a30a3e21aa00ec29b003a07b428f8862803b0a9c002886f10da224443b4019829a13f43ad84fd003a006413d8647183e0ebc031845900de1b4c02e804f008e009c5888183021606740f689f8804f007427e878900320a142568647183e01bc369802b008e20b416d831d0606432c205802701a602b4317803b006e05c40cb403b8032007427e864700de0b6c18e840b0f120a1425686d3005620b48658047183e009c31780ad0606034c1d7843b007605c4478404f82060c74027816b087501760238019003a13f432386d300c6116421f83af050a12b44168c1f210a05ac3fb84c7210e0e0c05d8b6100ce19cc345805c808f006400e84fd0c8e1b4c1d78c1f050a12b4023807f210d011e0318019003a01bc22c827b13d20c74023896880df006400e84a509fa0cca031c4fd1345017e0a78b610176421a01bc17b11b50066031801d09fa14ec3ad864700de04243c4893d063a054c05385c9134610fc22c87f708160fa430d8383222613cc3b4849b12e200dc02f801905320232031c4fd0a761d6c323810900c60ba441a801307661fdc21f8b510abe1604261911307060f6458386bb12e200dc4b98019081a1284041406389fa107c1ec86bb003a2b4427e875b065a018c0c38bf50622075c04890c30fee13f429d875b0212268c279841f0ed210fc24d838312e200dc02f8019081a02362c580838632098a031c4fd07c6107a00ec57d010200742b290be803b007400083ac803b0004040855f084a0ecc098875b003a03ec25384a3019a185c09c881b0c66020c13d8537008e0cb4031808d210a10ec0c1408d865a17dc03880bb032e0d540738c46810b162416b4083803a1de4082401d8afa1c6400e84a50081007600084c3003a010200dc0fb00820bac0068001065a006a020c0410103000421740478292017c01b80470032177c42e407181022942023c1491275010625183070ada029c0428001016d00de01b8a488003000418384f7008e10c43c6807109fa03ec041800d05d62e4c046843f09b211340208776811b03ec27b84fd010600040388307008e10c43c682eb07ae15b4253856b01de00345c9857d014e138404b864a8107008c0008307008e0f5c2af84f708621e345f280b50149011e000830717ca008c1c88393072e0ab4023834d21b1011e07d802300020c1c5f2839707220ab4014911309fa011c31c80970279011e000830717ca0e5c1c882ad060100a618390cb056a436200ac539049d000629c824f09ee0f941eb818901e20f94227808d15a20f74049808307ae1aac0619131004613f407d85390a66025c1a2801507520434023870d000200a484f404797e6384c70f8d951c4a06640ed804706c606bc04d4029817e027a00ac3450fee2c5c00a816b0bce389481e901b21521414014409f844e00045d29096811b03ec196913109fa13dc006834b011a0f9404b82bf1659025e078845a80df3084037408b8b661b62040c1a7037101fe05d897080f742142478fae80bb01745358281133101762c6807b142601740f8407b85820cf2033c6c10f96027a02fc91f0292248202ec20503da26ca027ca751182286c5858b1f0bbe2b6a01bc149121900ae14a853a80332d040a48948802b2c3458b8add143a2c8405088c2800f30dc027822a800b21e419a89c2800703e438f85730a0e16cc0194001873a019c647800702e6000c00a80008007096c6374001991e14e41ce8067000e05cc1dd83bd00023d7c02e80c30e1606540028fb5073a019c0038173077a) (ReplayFast.packedGroup 6 0x44f6408580022c12041c00115a502060008b6480ff00045c4407980022d3a02ac001135101360008ab2808f000452a403780022292015c001126d009e00088f4803b00044e6401b80022362003c001119900160008b9480072afc10181bd02c10006000800500e6000a002c0010b2a083c00d802b00990006003801d0002001c00e80fb00c6000c0038155000a1d7c38f86c10dba0e0c0138b4100c6000c0038155000a1d7c39385d50e3e1b0444187f70dba43141c18595004e116c575814b2139001e0038047006e000c0df801c806f00ac023803711da03e439385d50e3e1b5436086690f7e00ac02a8b31155e47d435880a116810156015841516c62ae2023c03700560b5407c871f0cd2011c01b8005005616545c588ed15962bfc5af91f501c2084c03184ff019a112c1d3905f213a04dc5c081c51f7d011e02380f90e5200ac00e82a511da2bfc1a08b80808f00ac04f40379492000c00e80f90e3e1b5405c8032804f0ce4019401d803a263400e8a49000e00143af87290bca006c01387bf111a204c50a4027803a00143af871f0daa29240588032803b0074013802b13cd007600e802783da006a00ec00301f21c7c33486d5092612041c986bb0da227641e38033092211aa006c09901ce0152002c3730007000c078800c8007001c00d803703da00dc006800301f603e438f86690fee16542b9860b00c603fc00285b1008e009c2838743138e2d8c00e40478f7e000a013c573004e141a01bc003001a03ec07c871f0fee15cc52982f30dc62632001c00d000600dc02380790102292407c87270baa28ac44681411429011e0068003006e011c00d807f00021ecc01b804701062b2445382351569020e00185bd01f21c9c2ea871f0cd2018c441808316c603b40fc8aea8107003400d8003006e011c03f800101f21c7c334842f09361d0c8fa871d034e233c04288da80ff03e403180f1004e07b443d871f0cd22d8c4e34027804e03ac4d0851f1561011e01b8003001a011c02080f90e3e1b04031803308a207ec03f887b0a3e23ca03fc0e700f31fb45294047801a010401b800301f21ca42f2801b01062bac5a08047038a19ac4e3404790da147c46540378c160032001c595001a083c001800d01f21c7c33487210ae61fdc61b808301c205f40458032801b00ac00688ed01f21c7c01b802b0ae62e344f380e3170100de00682a7005623b45c08037008e07040e28aff05c61f3a023c02b1702167439385d50fad003604a8079001a011c153802b1596293c0a28afe801b05b400640798056006c2b980f90e421814019808b0e5a01be0f689e68037006c4b4807f00de0c742b98973120a219407180a480df246403784a50b2a083c44f80788037024c03f89690066006c4af409380fe0104037407f80de2464049807f1271024e48c860b00f325a4432823512ad01be4b7802b8ae603e438f86c100c601e4037802b110600cc15580930a3a2d32049c54b06fa141a015c02b0e4602a2037c0a900de00ae03c8063016a03e438e803315a200ac04980b7015a12e441140b7816a07cc4af4093816a03e401581f301521a2401980790e3a11dc04980ad01521a2446d4093806611dc24f8862805702d40f980a900f21a245688093126a14740154093806611dc42c4087819a0cbc36240798152165405b8087096a0e8c24080630572093c1b9818f019a024c89883dd07ca043c03c84070a81021e29b83b7084e021c1ec856b0a6a03a205dc30f007102de3fb80631106000c07c871f0d8202d40f984bd13bd02d605a80b7015200cc52480f90e3e1b5405cca3703be02c205bc0a900e602d6529851d01f21c84019857301162922058c88d140a2e8451b40ad8b0a1002054c1d50f85029638f80f88147028c1248516814716f412386070b7e1a3c09383428137414c82784691f090146028822e812f0144136407d80a2082a034c0510c85010e0288bba80770144885403980a2172a00dc11d21da077a003c0370b2a018c00388830fee083c01c801b0076294c17988470a3e010a01dc8830fee00ec410884700d2057c00240698a3e21ea01dc3350075010e2ca801b131900ee0348a2a807300dc537803706a21ce401b4007806e001c592803a800f00dc01c8595041e001a01dc7b3006d00e601b8595003600040aa403782ca026c57f809b00720034031807d153600dc52789e70302014424185870a0204041da871f0e3a1ca402181ed0cf619c42f2803b012e2b2a03ec09b00fa027e01b8a9a80fb00e404d872b001900e604d8063007200dc44c89f701d629fa01ccaff149e003401c809f1106040438f871d0ce22a6c36a86c105da14042b9858705320ed41638043168e279c07281e900660fd41fd80a908ea0e14283807d048a189435a86b303261c6c0e7846c813f1f540bf800d0a02040438f871d0e5219a433d86710bca1cdc0218a9b067a161c443822100762b2a01cc88302021c7c5a3803308ea00e204dc05702da062c04d8063013e114c54d88ed0b0e0a6485a836b0e3e1c9c36a85d516be02860b38032813f062c5c0409b8316293a024c1630092430a04bc30911b9025602890f681230e1c031408d80a21c62041c041000f1f941c98006810300043d9407f89b21c5c61b406f80a22a9201bc2b301962bfc2c386190566032c527803711da))) (q (q (ReplayFast.packedGroup 6 0x17c826405180a201dc6f940a186ae012204fc77f03b1009624380248003030c000409b8eb60002001c00306c9026600181d08127000c4f4408b80060b12043c0031621021600190ca8107000c1aa4081800605fa03fc003021501e651d800080eb16b4000406d85ce0002035c0030621019e212800080c31684000405d8b3e000202dc591000101662c7800080ab000c196404980062852023c5a5000100ee1d88000805700ec035401980062bc2006c4590001001e0008007120a24640fb80c0800f000c4a08969005621940e28019001a255c4af879100021164165804f0966001c211402b800200642db800d03ce255a00cc001001a255c00c81dd10c90066001800112e600644b7851d0f3200344ab89190af225a44a084810ca2023440b89e8801b000448c802b01ce00344b4801912be2ea449c803d811a015a015c865000a1a2402b400d8056000c006896908f224644a081c512be110487a8496801b257c0068968805712144324025949225a4000801903e62e02009c481218a1702007c957000200645a381f314550036243803280070004174800d12be003401e89570002004c006803d0fee000c00780190055003e007800d0006011c36385dd173e2192009c001001e003401e87f7008e004c21f804900a9003e000800d007a1fdc009843f001e01640248b4112420fe4012809e80b3003c00689290002016400680250006011c02d886516c624e202dc00d007a255a02cc003001a00f43fb866d0b9e00144ab802b8002011c009843f0055003e000800d007a000c0238013087e21744a4891f004a24b40078091000a257202ac78116810036000801900aa000c0ab8001008e00f40f6860500b2026400683a5030a00944cb400d808e00f4006405583e6011a024c003008e00f43a9402b8f96125c04888608017002c000401181221f12001c001061a121433b80490396074c07a835d000209bc17480112186000c015813a8097001452740478002011c00c8a4e808f000401e87f7008e0244009843f009613d41518a5300660fec11b404b800229241748047012200cc1f1885320a5011e01e8a2a808b11745294041956e0002015c001068e1d8434e802b0066119c308403d80c2000200ec01d013500de10e821b016600b4088402b83761bf40e34027840a012a011c023004e380c02f907a804f01440318e06804741dc700807720e900761d080630109006e1ad8000800b0064000c0330036000400289c500820204053807f008a0ebc05b804f1f7a417409b802a803702fc02381f30125001e1e38075006500160ab80068003011c049800102ae07b40454001808e006c00280790fee00041cf85b50a16173c04087cb088201fa00dc01b012a020a00dc005000201e402e8026800b01e4002801b0046032a00dc0050706016c10b841e800b0014003c047011607b4049400580f2001c058839f008e02a4000800509da1b0c00d80370462028200dc0010152011c0638640800b001c02380011592031c0644001800202fc290808b02ae001c041808100f2000405f851d000a006c03980268037011c0738ba900fd000600d80050a3e0004011808a800301e403f801d008e02042de844100f20fe4000802701ce2ea4041401d8036001428f801d02ae022a00ec01b000a147c003808a8037116c1a2820f00ce006c1208087006600ac1b98047068a02e405a8029007a007407387bf02860292015c0a72135006e03c8067041e011c1a2802b014201b400d402b808e16f41fc8001018e2ea402a81ed00550006000809f88262fa40be401d8b7a16ec04f801d00362bc407380a280db01b40194085a0ba3e1c234905880971df45b04007809602fc05e80050a3a02b42ba8095000e051c3918027010a01fc0638174800f1c8c04a80a9009602fc05e80050a3a001c023830705fa0a5c2ba80ad0a2a177406382b0817b012c05f83730172127400383c516e202541468575052e0f1c05480bd0065012e02580070789031e0638078809b410c0319044806f00dc073804c817b029c04080bd0781032e04880be819302a432040c7808e039c01340c587ca0542060c01912dd029e03f84870101018e1dd806280ef0ef4031405f877e018a028c3b900c5013e22380628097006402740418032083a014c3a700c50086841842d1eb1002e02080c1001606dc09c8012801703040058021060e16e406080c3222600641ad84250b5a01dc60f85610ac6157c09683d104020144014806308460484053805f00960adc75380c5088e429a062c0c91491017e5788b61018e15740e28b5a809710ec1d38f6908564272010c0c10186444c00c90c32262008402590cf049e14dc00582090ab213bc19685ad018a0484277805e818314e406040c790ba22140f988d2818b018c5888365188e19d40bf40c38eb614e402080c1a262093a020c01900ad001e2dc820100c6001c0328004800f0c4c28080330152055c00285b100821c8c05f86ed0a3a13b487286c3000e29245a08001070e0cc2003c6ed017e28d45758651000d028e0e280a2800300041a940bf80022e3a05ec001034900f6000803c808b000402240b980022e4a02dc00100b502de00082fa816b000417b40b18002156a056c001131102a60008808814b000454440a180022aea04fc00116b1024e00089748117) (ReplayFast.packedGroup 5 0x1940508a05092a003413d85230012002a009c00309ea00445288a2b0122012401389f900262dac529822700ca1254502401380060044528802713f213d451580910f92012437786710ad22fc40d58a050026148c01880448027000c238808d07ed004600187f706e6294c22e8091001d003624e80aa80071204002803d004e000c00a80110382015400680290066004c01d801916c22a2c55e845f000d000e0108015010e0044001804f001a004c019802521350056006801500ce0164009802100aa005c0438003009e427200bc07b2105005624080550046005c00e8015005a04f455f80c507ca2f3446d4015804612041ec80990072106c03c806b07ca005200bc0330046444c0108087009e121c0118fc1002e3c3c09e8abf1f2605a40628082802f0084043804f1a8a007c015921508363894049863d0086025c11384e5002d008e00f8481004201541e583d30ace15bc01992150046021c02784871c4a423c031807d2135008e03e80228043022c5ad8055003a003424080670ac2016421080130041007602a801d003e120401f83cb07a6159c2b7807d006d00fe909801d09020154016803300770094704908100ee41f2010d07f0056008201bd2150045002e29d800b003a027c5244031884e0c1c2b680df0499000606a8000805f0b64000402d825e0002015c117000100a60998000804f01b4000401f80c2000200ec0470001005e04e849908fe18a2008c001026e006a000c041000a0004008802f0136003429c80170f4a0f9400380d70716015a00bc0070002004404d85330a72022400b83af003a023c017800d00ae093c1ee800f076e37dc048850d1719007603182272045005e6f982272041000600080118066001c0208011005e00dc00b8abf023e0464091800d075e001400e815100be3bbc013804c803b0f741f2801c80230104008848500160a4401c80bb012a0154002800b052200bc014821b183e007c016803100ba00ac06680af0076024c03f81ef010100a602a800b005214e462e8093209500a600b80550522004406b8093203e096c01f8e8700d2063409d4011805e003400287f70082016c003804d001e00bc21f8029053201d41d2801100a101d60f98b5e805329245288a37149e08142c5802904620494257405b8082038402d800700bf005c02f800f13f2039c44e405f840a01c202dc21d0436021400f834e80a32a443c08b54809b001c4fc81f3153500ee0268df0805f01d4005805f00360ebc019802f004a37ec03b905c805f006c02f83af00a200ec1f2805b000e035c14f802f139d017e02f80758a7201d202fc00b06d2001a028c0511bea)) (q (ReplayFast.packedGroup 3 0x2e2a006c00d0006001c0138070801b000c007801b087e0dcc000809103e6000c3fb845d0002218c4028299004e249a003c005001a002c476800b1702000c0058b47000e11045af40078006002c5a380270002001c2bc80331536050c14c80e100e6000c2c58b4707f616cc3fb8b8d0942132413185d30cc50036000800b000a009c54d8b810006003c00280e7074a2d7a003c00700160004002806e80170004004c1f3000d0006003804b004e000c00984f5145602440088a51009227e410280090dde1be433885d917e208a4502827b060e0234000803507c63722004c00313f213d40088a51145602440248b6b14a6) (q (ReplayFast.packedGroup 1 0x14c000801b005e000a000c001000e00245c54003801a23b40138003001a003c00080e708fa001c0088a9b173e19b42e7841307f22d7a008c43f0036) (ReplayFast.packedGroup 0 0x50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30565 : (runProg 6 (evenMask 217) (s30565,get4 s30565 0) p30565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h109 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u111 := (R (R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s30565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4478 u100 100) u107 107),Z7629,(R u1 Z4 1)⟩,⟨Z919,(R (R Z5333 u90 90) u112 112),Z919,Z919⟩,⟨(R u57 Z2099 57),Z6100,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4940 u90 90) u100 100),(R Z7791 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,Z5471,Z1193,Z1193⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6292,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3609,Z6985,Z3609,Z3609⟩⟩,⟨⟨(R Z514 u12 12),(R Z5069 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1498 u85 85),(R (R Z5646 u63 63) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2719,(R Z6554 u28 28),Z2719,Z2719⟩,⟨Z3803,Z7154,Z3803,Z3803⟩⟩,⟨⟨Z681,(R (R Z5200 u90 90) u109 109),Z681,Z681⟩,⟨Z1706,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1706,Z1706⟩,⟨Z3018,Z6747,Z3018,Z3018⟩,⟨(R (R Z4162 u84 84) u112 112),(R Z7336 u85 85),(R (R Z4162 u84 84) u112 112),(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4602 u107 107),(R Z7689 u28 28),(R u65 Z23 65)⟩,⟨(R u18 Z971 18),(R (R Z5373 u90 90) u107 107),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2185,Z6138,Z2185,Z2185⟩,⟨Z3441,(R Z6872 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z308 7),Z4973,(R (R Z7830 u52 52) u111 111),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R (R Z5508 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2518 57),(R Z6342 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7043 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5095 u84 84) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1578 u63 63),(R (R Z5691 u100 100) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2790 62),Z6602,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,Z7194,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z710 7),Z5225,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1768,Z5954,Z1768,Z1768⟩,⟨Z3106,Z6771,Z3106,Z3106⟩,⟨Z4236,(R Z7427 u85 85),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4674,Z7729,(R u1 Z42 1)⟩,⟨(R u18 Z1083 18),(R (R Z5397 u90 90) u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2243,(R Z6196 u28 28),Z2243,Z2243⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z342 7),(R Z4997 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,(R Z5562 u109 109),Z1361,Z1361⟩,⟨Z2589,(R Z6444 u52 52),Z2589,Z2589⟩,⟨Z3708,(R Z7097 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5773 u63 63) u112 112) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2940 57),Z6672,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3903 u84 84),Z7244,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z758,Z5272,Z758,Z758⟩,⟨(R (R Z1839 u40 40) u52 52),Z6004,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z3198 126),(R Z6806 u85 85),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4291 u90 90),(R Z7483 u111 111),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4915 u84 84),(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2300,Z6236,Z2300,Z2300⟩,⟨Z3547,Z6935,Z3547,Z3547⟩⟩,⟨⟨Z440,(R (R (R Z5035 u63 63) u109 109) u127 127),Z440,Z440⟩,⟨Z1393,(R Z5608 u107 107),Z1393,Z1393⟩,⟨Z2647,Z6504,Z2647,Z2647⟩,⟨Z3756,Z7122,Z3756,Z3756⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5168 u84 84) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1663 1),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4098,(R Z7270 u52 52),Z4098,Z4098⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1957 102),Z6040,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3327,(R Z6829 u28 28),Z3327,Z3327⟩,⟨(R Z4387 u107 107),(R (R Z7595 u28 28) u52 52),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7636 u85 85),(R u1 Z11 1)⟩,⟨Z932,(R Z5342 u90 90),Z932,Z932⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨Z3390,(R Z6853 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z247,(R (R Z4945 u90 90) u112 112),Z7799,Z247⟩,⟨(R Z1205 u56 56),(R Z5479 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2425 u63 63),(R Z6304 u85 85),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3614,(R Z6994 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z519,(R (R Z5075 u84 84) u90 90),Z519,Z519⟩,⟨(R u126 Z1536 126),(R (R Z5665 u100 100) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2731,(R (R Z6562 u28 28) u52 52),Z2731,Z2731⟩,⟨Z3821,Z7159,Z3821,Z3821⟩⟩,⟨⟨Z690,(R Z5204 u90 90),Z690,Z690⟩,⟨(R Z1734 u38 38),(R (R (R Z5852 u63 63) u112 112) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z3032 57),(R Z6752 u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4176 u84 84),(R Z7356 u28 28),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4623 u109 109) u112 112),(R Z7696 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5380 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2194,(R Z6162 u52 52),Z2194,Z2194⟩,⟨Z3447,Z6880,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z317 7),(R Z4979 u100 100),(R Z7850 u111 111),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5517,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2542 121),Z6408,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7051 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1591,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1591,Z1591⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6624 u52 52),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3864,Z7216,Z3864,Z3864⟩⟩,⟨⟨(R u7 Z719 7),Z5233,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z5964,Z1787,Z1787⟩,⟨(R Z3119 u128 128),Z6780,(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7446 u28 28),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4707 u63 63) u127 127),(R Z7737 u28 28),(R u65 Z62 65)⟩,⟨(R u18 Z1095 18),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2248,Z6204,Z2248,Z2248⟩,⟨Z3501,Z6900,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z396 1),Z5016,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1369,Z1369⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z6460 u85 85),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,⟨Z3716,(R Z7104 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z605,(R (R Z5148 u84 84) u107 107),Z605,Z605⟩,⟨Z1635,Z5781,Z1635,Z1635⟩,⟨(R u57 Z2944 57),Z6700,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4055,(R Z7251 u28 28),Z4055,Z4055⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5277 u107 107) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1885,Z6014,Z1885,Z1885⟩,⟨(R u126 Z3209 126),Z6810,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7577 u85 85),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z157,Z4922,(R (R Z7763 u28 28) u111 111),Z157⟩,⟨(R u7 Z1148 7),Z5437,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3564,(R Z6944 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1439 76),Z5613,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2658,Z6518,Z2658,Z2658⟩,⟨Z3762,(R Z7129 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z653,(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),Z653,Z653⟩,⟨(R u1 Z1674 1),(R (R Z5819 u109 109) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2960 121),(R Z6728 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4114,(R Z7276 u52 52),Z4114,Z4114⟩⟩,⟨⟨(R u18 Z869 18),(R (R Z5306 u63 63) u127 127),(R u18 Z869 18),(R u18 Z869 18)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6060,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3341,Z6833,Z3341,Z3341⟩,⟨Z4405,Z7606,Z4405,Z4405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,(R (R (R Z7649 u28 28) u85 85) u111 111),(R u1 Z15 1)⟩,⟨Z942,(R Z5346 u90 90),Z942,Z942⟩,⟨Z2157,Z6120,Z2157,Z2157⟩,⟨Z3417,Z6857,Z3417,Z3417⟩⟩,⟨⟨(R u102 Z291 102),Z4956,(R Z7813 u52 52),(R u102 Z291 102)⟩,⟨(R u120 Z1217 120),(R Z5488 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2467,Z6314,Z2467,Z2467⟩,⟨Z3619,(R Z7014 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5081 u84 84) u90 90) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1547 u90 90),(R (R (R Z5673 u100 100) u107 107) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2740,Z6576,Z2740,Z2740⟩,⟨Z3830,(R Z7168 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z699,Z5212,Z699,Z699⟩,⟨(R u102 Z1744 102),(R (R Z5865 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z3048 121),Z6757,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),Z7379,(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4642 u109 109),(R Z7710 u52 52),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5384 u90 90) u107 107),Z1044,Z1044⟩,⟨Z2202,Z6174,Z2202,Z2202⟩,⟨Z3454,Z6886,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z328 71),(R Z4984 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5547,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2550 121),Z6416,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3661,Z7069,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5108 u84 84) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1603 u127 127),(R Z5755 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6644 u111 111),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3874,Z7223,Z3874,Z3874⟩⟩,⟨⟨(R u7 Z725 7),Z5241,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5980,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6784,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4275 u90 90),Z7461,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4731 u63 63) u127 127),(R Z7744 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1126 u85 85) u118 118),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨Z2256,Z6218,Z2256,Z2256⟩,⟨Z3515,Z6910,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5022 u107 107) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R Z5583 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2637 u52 52),(R Z6478 u85 85),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3729,(R (R Z7108 u28 28) u85 85),Z3729,Z3729⟩⟩,⟨⟨Z618,(R Z5152 u84 84),Z618,Z618⟩,⟨Z1643,(R (R Z5792 u107 107) u109 109),Z1643,Z1643⟩,⟨(R u57 Z2948 57),Z6713,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4068,(R Z7256 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5285 u109 109) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1895 u38 38),(R Z6022 u52 52),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3319,(R Z6815 u111 111),Z3319,Z3319⟩,⟨(R Z4342 u112 112),Z7584,(R Z4342 u112 112),(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨Z164,(R Z4929 u109 109),(R (R Z7767 u28 28) u111 111),Z164⟩,⟨(R u71 Z1165 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2348,Z6264,Z2348,Z2348⟩,⟨Z3572,Z6964,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5050 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1461,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1461,Z1461⟩,⟨Z2663,Z6532,Z2663,Z2663⟩,⟨Z3776,(R (R Z7135 u28 28) u52 52),Z3776,Z3776⟩⟩,⟨⟨Z663,(R (R (R Z5186 u63 63) u84 84) u127 127),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5826 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2964 121),Z6735,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7289,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨(R u18 Z878 18),(R Z5317 u90 90),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u7 Z1995 7),Z6072,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,(R Z6839 u28 28),Z3355,Z3355⟩,⟨(R (R Z4420 u63 63) u127 127),Z7614,(R (R Z4420 u63 63) u127 127),(R (R Z4420 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4587 u63 63) u127 127),(R Z7669 u85 85),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2164,(R Z6130 u28 28),Z2164,Z2164⟩,⟨Z3425,Z6865,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z303 7),Z4960,(R Z7821 u52 52),(R u7 Z303 7)⟩,⟨(R u57 Z1239 57),Z5495,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6324,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3637,(R Z7032 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1556,(R (R (R Z5680 u100 100) u109 109) u112 112),Z1556,Z1556⟩,⟨(R (R Z2769 u85 85) u118 118),(R Z6592 u111 111),(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩,⟨Z3840,Z7180,Z3840,Z3840⟩⟩,⟨⟨Z703,Z5217,Z703,Z703⟩,⟨Z1758,Z5902,Z1758,Z1758⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6762 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R Z4221 u109 109),Z7415,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4654 u112 112),(R Z7715 u111 111),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1076,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1076,Z1076⟩,⟨Z2210,(R Z6188 u85 85),Z2210,Z2210⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4990 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,(R Z5553 u107 107),Z1355,Z1355⟩,⟨(R u18 Z2567 18),Z6424,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3668,Z7076,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,(R Z5768 u112 112),Z1614,Z1614⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6658,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3878,(R Z7230 u85 85),Z3878,Z3878⟩⟩,⟨⟨(R u71 Z742 71),(R Z5254 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,(R Z5990 u28 28),Z1820,Z1820⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6789,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R Z4284 u90 90) u109 109),Z7467,(R (R Z4284 u90 90) u109 109),(R (R Z4284 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4907 u84 84),(R Z7748 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5424 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2284 76),(R Z6228 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3524,(R Z6920 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),(R Z5027 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5591 u100 100) u112 112),Z1384,Z1384⟩,⟨Z2643,(R Z6492 u85 85),Z2643,Z2643⟩,⟨Z3739,(R (R Z7116 u52 52) u85 85),Z3739,Z3739⟩⟩,⟨⟨Z625,(R (R (R Z5157 u84 84) u107 107) u109 109),Z625,Z625⟩,⟨(R Z1655 u128 128),(R (R Z5800 u107 107) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2952 121),Z6718,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4087 u107 107),(R Z7263 u52 52),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6030,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3323,(R (R Z6819 u28 28) u85 85),Z3323,Z3323⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7590 u28 28),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z194,Z4933,(R Z7774 u52 52),Z194⟩,⟨(R Z1177 u85 85),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u62 Z2360 62),Z6280,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3589,(R Z6976 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z481 76),(R Z5059 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1476,(R Z5634 u112 112),Z1476,Z1476⟩,⟨Z2694,(R Z6542 u28 28),Z2694,Z2694⟩,⟨Z3783,Z7148,Z3783,Z3783⟩⟩,⟨⟨(R Z677 u30 30),(R Z5194 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1700 65),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6742,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4150 u84 84),Z7300,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R u18 Z887 18),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u57 Z2086 57),Z6086,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,(R Z6844 u28 28),Z3375,Z3375⟩,⟨Z4462,(R Z7621 u52 52),Z4462,Z4462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4486 u100 100) u112 112),(R (R Z7630 u52 52) u111 111),(R u1 Z5 1)⟩,⟨Z922,(R Z5334 u90 90),Z922,Z922⟩,⟨Z2105,Z6102,Z2105,Z2105⟩,⟨Z3385,Z6849,Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4942 u90 90),(R Z7792 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1194,(R (R Z5472 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u126 Z2393 126),Z6298,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3610,Z6988,Z3610,Z3610⟩⟩,⟨⟨(R Z515 u12 12),(R Z5071 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1499 u85 85),(R (R Z5649 u63 63) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2722,(R Z6556 u28 28),Z2722,Z2722⟩,⟨Z3805,(R Z7155 u111 111),Z3805,Z3805⟩⟩,⟨⟨Z683,(R (R Z5201 u90 90) u112 112),Z683,Z683⟩,⟨Z1712,(R Z5845 u112 112),Z1712,Z1712⟩,⟨(R u57 Z3020 57),Z6748,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4166 u84 84),(R Z7337 u85 85),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4614 u107 107),(R Z7690 u28 28),(R u65 Z24 65)⟩,⟨(R u18 Z973 18),(R (R Z5375 u90 90) u112 112),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2186,Z6148,Z2186,Z2186⟩,⟨Z3443,Z6873,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z314 7),Z4975,(R Z7832 u52 52),(R u7 Z314 7)⟩,⟨(R u57 Z1250 57),(R Z5509 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2535 121),(R Z6344 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7045,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z581 76),(R Z5096 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2825,Z6614,Z2825,Z2825⟩,⟨Z3861,Z7195,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z713 7),(R Z5227 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,Z5956,Z1770,Z1770⟩,⟨Z3107,Z6772,Z3107,Z3107⟩,⟨Z4238,Z7436,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4690 u63 63) u127 127),(R Z7733 u28 28),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1088 18),(R (R Z5398 u90 90) u112 112),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2244,Z6198,Z2244,Z2244⟩,⟨Z3491,Z6897,Z3491,Z3491⟩⟩,⟨⟨Z387,(R Z5000 u100 100),Z387,Z387⟩,⟨(R Z1363 u28 28),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2607 u118 118),Z6448,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3710,Z7099,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5775,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),(R Z6690 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3939 u107 107),(R Z7245 u111 111),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z768,Z5273,Z768,Z768⟩,⟨(R (R Z1843 u40 40) u52 52),Z6006,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z3199 126),Z6807,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4294 u90 90),(R Z7488 u52 52),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4917 u84 84),(R Z7755 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5431 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2302,Z6242,Z2302,Z2302⟩,⟨Z3548,Z6937,Z3548,Z3548⟩⟩,⟨⟨Z446,(R Z5037 u112 112),Z446,Z446⟩,⟨(R u76 Z1426 76),(R Z5610 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2648,Z6506,Z2648,Z2648⟩,⟨Z3758,Z7124,Z3758,Z3758⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1666 1),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2957 121),Z6724,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4099,Z7271,Z4099,Z4099⟩⟩,⟨⟨(R (R Z859 u82 82) u85 85),Z5299,(R (R Z859 u82 82) u85 85),(R (R Z859 u82 82) u85 85)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6044,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3333,Z6830,Z3333,Z3333⟩,⟨(R Z4391 u109 109),(R Z7596 u28 28),(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4511 u63 63) u100 100) u127 127),(R Z7639 u85 85),(R u1 Z12 1)⟩,⟨Z938,(R (R Z5343 u90 90) u107 107),Z938,Z938⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨Z3412,(R Z6854 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z268,(R Z4946 u90 90),(R Z7801 u52 52),Z268⟩,⟨(R Z1206 u56 56),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2427 u63 63),Z6308,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3615,(R (R Z6999 u28 28) u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5078 u84 84) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1541 126),(R Z5667 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2732,(R (R Z6564 u28 28) u52 52),Z2732,Z2732⟩,⟨Z3823,(R Z7161 u52 52),Z3823,Z3823⟩⟩,⟨⟨Z692,(R Z5206 u90 90),Z692,Z692⟩,⟨(R Z1735 u38 38),(R (R Z5856 u63 63) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z3033 57),Z6753,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4182 u84 84),Z7370,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4627 u109 109),Z7705,(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1032,Z1032⟩,⟨Z2196,Z6168,Z2196,Z2196⟩,⟨Z3449,(R Z6883 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z324 71),Z4981,(R Z7851 u52 52),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5520 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2544 121),(R Z6410 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3653,Z7052,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z585 76),(R Z5102 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1600,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1600,Z1600⟩,⟨(R (R Z2850 u56 56) u63 63),Z6628,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3866,(R Z7217 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5234 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨(R Z3120 u128 128),(R Z6781 u85 85),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4254 u90 90),(R Z7449 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4718 u63 63) u127 127),(R (R Z7739 u28 28) u52 52),(R u65 Z63 65)⟩,⟨Z1116,(R Z5404 u90 90),Z1116,Z1116⟩,⟨Z2250,Z6206,Z2250,Z2250⟩,⟨Z3503,Z6902,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),Z5017,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5576 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2613,(R Z6464 u85 85),Z2613,Z2613⟩,⟨Z3719,(R Z7105 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z606,(R (R Z5149 u84 84) u109 109),Z606,Z606⟩,⟨Z1637,(R (R Z5782 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2945 57),(R (R Z6704 u52 52) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4056,(R Z7253 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R Z780 u12 12),(R Z5279 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1888,Z6015,Z1888,Z1888⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6811,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨(R Z4322 u100 100),(R Z7578 u28 28),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨Z160,Z4923,(R (R Z7764 u28 28) u52 52),Z160⟩,⟨(R u7 Z1149 7),Z5438,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2316,(R Z6254 u28 28),Z2316,Z2316⟩,⟨Z3566,Z6960,Z3566,Z3566⟩⟩,⟨⟨(R Z462 u12 12),Z5043,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5616 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2660,Z6520,Z2660,Z2660⟩,⟨Z3763,(R Z7130 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z654,(R Z5179 u84 84),Z654,Z654⟩,⟨(R u1 Z1675 1),(R (R Z5821 u109 109) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2961 121),(R Z6729 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7279,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R u18 Z873 18),(R (R Z5309 u63 63) u127 127),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u7 Z1990 7),(R Z6062 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z6835,Z3351,Z3351⟩,⟨Z4407,Z7608,Z4407,Z4407⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4570,(R (R (R Z7650 u28 28) u52 52) u85 85),(R u1 Z16 1)⟩,⟨Z943,(R Z5347 u90 90),Z943,Z943⟩,⟨Z2159,(R Z6122 u85 85),Z2159,Z2159⟩,⟨Z3418,Z6859,Z3418,Z3418⟩⟩,⟨⟨(R u102 Z292 102),(R Z4957 u107 107),Z7814,(R u102 Z292 102)⟩,⟨(R u120 Z1223 120),(R Z5489 u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6316,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3620,Z7018,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5083 u84 84) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,(R (R Z5674 u100 100) u107 107),Z1553,Z1553⟩,⟨Z2744,Z6580,Z2744,Z2744⟩,⟨Z3833,Z7169,Z3833,Z3833⟩⟩,⟨⟨Z700,(R Z5213 u107 107),Z700,Z700⟩,⟨(R u102 Z1755 102),(R (R Z5868 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z3059 121),Z6758,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4191 u90 90),(R Z7392 u111 111),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7711,(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5386 u90 90) u107 107),Z1046,Z1046⟩,⟨Z2206,Z6176,Z2206,Z2206⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z330 71),Z4985,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5549,Z1341,Z1341⟩,⟨(R u121 Z2551 121),Z6418,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3663,(R Z7070 u85 85),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z589 76),(R Z5109 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1604 u127 127),(R Z5759 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 (R u104 Z2910 104) 120),(R Z6646 u52 52),(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3875,(R Z7224 u111 111),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z733 71),Z5242,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5984 u85 85),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6785,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4278 u90 90) u107 107),Z7462,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4904 u84 84),(R (R Z7745 u28 28) u111 111),(R u65 Z70 65)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u118 118),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R (R Z1127 u82 82) u85 85) u118 118),(R (R (R Z1127 u82 82) u85 85) u118 118)⟩,⟨Z2259,(R Z6222 u111 111),Z2259,Z2259⟩,⟨Z3517,Z6913,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z418 65),(R Z5023 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5586 u63 63) u127 127),Z1376,Z1376⟩,⟨(R Z2638 u52 52),(R (R Z6484 u85 85) u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3733,(R Z7110 u85 85),Z3733,Z3733⟩⟩,⟨⟨Z620,(R Z5153 u84 84),Z620,Z620⟩,⟨Z1644,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1644,Z1644⟩,⟨(R u121 Z2949 121),Z6714,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4082,Z7258,Z4082,Z4082⟩⟩,⟨⟨(R u76 Z796 76),(R Z5286 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1897,(R Z6024 u52 52),Z1897,Z1897⟩,⟨Z3320,(R Z6816 u52 52),Z3320,Z3320⟩,⟨Z4347,(R Z7586 u52 52),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4930 u112 112),(R (R Z7768 u28 28) u52 52),(R Z165 u12 12)⟩,⟨(R u71 Z1172 71),(R (R Z5447 u100 100) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2351 62),Z6268,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3574,Z6965,Z3574,Z3574⟩⟩,⟨⟨Z473,(R (R Z5053 u63 63) u127 127),Z473,Z473⟩,⟨(R Z1469 u30 30),(R Z5628 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2664,(R Z6534 u28 28),Z2664,Z2664⟩,⟨Z3778,(R Z7136 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z665,(R (R (R Z5189 u63 63) u84 84) u127 127),Z665,Z665⟩,⟨(R u65 Z1692 65),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6737,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4130 u84 84),Z7294,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u18 Z879 18),(R (R Z5319 u90 90) u109 109),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u7 Z1996 7),Z6074,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,(R Z6840 u28 28),Z3357,Z3357⟩,⟨Z4431,(R Z7615 u111 111),Z4431,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4590 u107 107) u109 109),(R (R Z7682 u85 85) u111 111),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5358 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2171,(R Z6132 u28 28),Z2171,Z2171⟩,⟨Z3427,(R Z6866 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z304 7),Z4961,(R Z7827 u111 111),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,Z6328,Z2507,Z2507⟩,⟨Z3639,(R (R Z7034 u52 52) u111 111),Z3639,Z3639⟩⟩,⟨⟨(R u76 Z577 76),(R Z5088 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1558,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z1558,Z1558⟩,⟨(R (R Z2770 u85 85) u118 118),(R Z6594 u52 52),(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩,⟨Z3854,Z7181,Z3854,Z3854⟩⟩,⟨⟨Z704,Z5218,Z704,Z704⟩,⟨(R Z1762 u100 100),(R Z5906 u85 85),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6763,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4223 u109 109),Z7416,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4666 u112 112),Z7719,(R u1 Z39 1)⟩,⟨(R u18 Z1077 18),(R (R Z5393 u90 90) u109 109),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,⟨Z3471,Z6892,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z337 7),(R Z4992 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5557 u107 107),Z1358,Z1358⟩,⟨(R u18 Z2570 18),Z6428,(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3670,Z7081,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5118 u84 84) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5769 u112 112),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6664 u111 111),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3879,(R Z7238 u28 28),Z3879,Z3879⟩⟩,⟨⟨(R u71 Z745 71),(R Z5256 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5992 u28 28),Z1822,Z1822⟩,⟨(R u62 Z3181 62),(R Z6790 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R (R Z4286 u90 90) u112 112),Z7470,(R (R Z4286 u90 90) u112 112),(R (R Z4286 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4911 u84 84),(R Z7750 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5425,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6230,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3525,Z6923,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z5593 u100 100),Z1389,Z1389⟩,⟨Z2644,(R Z6496 u28 28),Z2644,Z2644⟩,⟨Z3741,(R Z7118 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z631,(R (R (R Z5158 u84 84) u107 107) u112 112),Z631,Z631⟩,⟨(R Z1656 u128 128),(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2953 121),(R Z6719 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4090 u109 109),Z7265,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5292 u112 112),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6031,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3324,(R Z6822 u85 85),Z3324,Z3324⟩,⟨(R Z4375 u100 100),(R Z7591 u28 28),(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4936 u63 63) u127 127),Z7778,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5464 u107 107),Z1182,Z1182⟩,⟨(R u62 Z2364 62),(R Z6284 u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3591,(R Z6978 u85 85),Z3591,Z3591⟩⟩,⟨⟨Z484,(R (R Z5061 u84 84) u100 100),Z484,Z484⟩,⟨(R Z1495 u85 85),(R (R (R Z5637 u63 63) u112 112) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u120 Z2697 120),(R Z6544 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3784,(R Z7150 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5196 u90 90) u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1701 65),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6744,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4151 u84 84),(R Z7322 u28 28),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩,⟨⟨(R u18 Z888 18),(R Z5330 u90 90),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R u57 Z2089 57),(R Z6092 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,(R (R Z6845 u28 28) u111 111),Z3376,Z3376⟩,⟨(R (R Z4467 u63 63) u127 127),Z7622,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4490 u100 100),(R Z7632 u52 52),(R u1 Z6 1)⟩,⟨Z926,(R (R (R Z5339 u63 63) u90 90) u127 127),Z926,Z926⟩,⟨(R u121 Z2117 121),Z6104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z6850,Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4943 u90 90) u107 107),(R (R Z7794 u52 52) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1199,(R (R Z5474 u107 107) u112 112),Z1199,Z1199⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6300,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3611,(R Z6989 u111 111),Z3611,Z3611⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5652 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2723,(R (R Z6558 u28 28) u111 111),Z2723,Z2723⟩,⟨Z3806,(R Z7156 u52 52),Z3806,Z3806⟩⟩,⟨⟨Z684,(R Z5202 u90 90),Z684,Z684⟩,⟨Z1714,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1714,Z1714⟩,⟨(R u57 Z3021 57),Z6749,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4170 u84 84),(R Z7354 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7693 u28 28),(R u65 Z25 65)⟩,⟨Z976,(R Z5376 u90 90),Z976,Z976⟩,⟨Z2187,Z6154,Z2187,Z2187⟩,⟨Z3445,(R Z6878 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z315 7),Z4977,(R Z7838 u52 52),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z5513 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2538 121),Z6348,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,Z7047,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z582 76),(R Z5097 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1580,(R Z5696 u100 100),Z1580,Z1580⟩,⟨Z2837,(R Z6620 u111 111),Z2837,Z2837⟩,⟨Z3862,Z7198,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z714 7),Z5229,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z5960,Z1771,Z1771⟩,⟨Z3117,Z6773,Z3117,Z3117⟩,⟨Z4240,Z7437,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4691 u63 63) u127 127),(R Z7734 u28 28),(R u1 Z44 1)⟩,⟨(R u18 Z1089 18),(R (R Z5399 u90 90) u112 112),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨Z3498,(R Z6898 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5566 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2608 u82 82) u118 118),(R Z6452 u85 85),(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,⟨Z3713,Z7100,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5136 u84 84) u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1633,Z5777,Z1633,Z1633⟩,⟨(R u57 Z2942 57),(R Z6692 u111 111),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3947 u112 112),(R Z7249 u28 28),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩,⟨⟨Z774,Z5275,Z774,Z774⟩,⟨(R (R Z1844 u40 40) u52 52),Z6008,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 Z3205 126),(R Z6808 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7568 u28 28) u85 85),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7756 u28 28) u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),Z5433,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2306,Z6244,Z2306,Z2306⟩,⟨Z3550,Z6939,Z3550,Z3550⟩⟩,⟨⟨Z450,(R Z5038 u112 112),Z450,Z450⟩,⟨Z1427,Z5611,Z1427,Z1427⟩,⟨Z2649,Z6508,Z2649,Z2649⟩,⟨Z3759,(R Z7126 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5172 u84 84) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1668 1),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2958 121),Z6725,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4102,Z7274,Z4102,Z4102⟩⟩,⟨⟨(R u18 Z866 18),Z5301,(R u18 Z866 18),(R u18 Z866 18)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6052,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3335,Z6831,Z3335,Z3335⟩,⟨(R Z4392 u109 109),(R Z7603 u52 52),(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4554 u107 107),(R (R Z7644 u28 28) u85 85),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5344 u90 90) u109 109),Z940,Z940⟩,⟨Z2145,Z6112,Z2145,Z2145⟩,⟨Z3413,Z6855,Z3413,Z3413⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7806 u52 52),(R Z269 u38 38)⟩,⟨(R Z1207 u56 56),(R (R Z5481 u109 109) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2458,(R Z6310 u28 28),Z2458,Z2458⟩,⟨Z3616,Z7002,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1542 126),(R Z5670 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2735,(R Z6568 u28 28),Z2735,Z2735⟩,⟨Z3824,Z7162,Z3824,Z3824⟩⟩,⟨⟨Z695,(R (R (R Z5207 u63 63) u90 90) u127 127),Z695,Z695⟩,⟨(R Z1737 u38 38),(R (R Z5859 u63 63) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),Z7373,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4630 u109 109),Z7706,(R u65 Z31 65)⟩,⟨Z1034,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1034,Z1034⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨Z3451,Z6884,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z325 71),(R Z4982 u107 107),(R (R Z7852 u52 52) u111 111),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2547 121),(R Z6411 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7059,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5106 u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1601 u127 127),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u120 Z2852 120),Z6632,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3868,Z7219,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z722 7),Z5237,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z5970,Z1791,Z1791⟩,⟨(R Z3123 u128 128),Z6782,(R Z3123 u128 128),(R Z3123 u128 128)⟩,⟨(R (R Z4266 u90 90) u100 100),(R (R Z7451 u28 28) u52 52),(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4719 u63 63) u127 127),(R Z7741 u28 28),(R u65 Z65 65)⟩,⟨(R (R (R Z1124 u82 82) u85 85) u118 118),(R Z5406 u90 90),(R (R (R Z1124 u82 82) u85 85) u118 118),(R (R (R Z1124 u82 82) u85 85) u118 118)⟩,⟨Z2253,Z6208,Z2253,Z2253⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z401 1),Z5019,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,Z5577,Z1372,Z1372⟩,⟨Z2632,(R Z6468 u85 85),Z2632,Z2632⟩,⟨Z3722,Z7106,Z3722,Z3722⟩⟩,⟨⟨Z609,(R (R Z5150 u84 84) u112 112),Z609,Z609⟩,⟨Z1638,(R (R Z5785 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u57 Z2946 57),(R Z6708 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4058 u90 90),(R (R Z7254 u28 28) u111 111),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5283 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1893 u38 38),Z6016,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3317,Z6812,Z3317,Z3317⟩,⟨Z4330,Z7580,Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4927,(R Z7765 u28 28),(R Z162 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2318,(R Z6256 u28 28),Z2318,Z2318⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5046 u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1447,(R (R Z5618 u107 107) u112 112),Z1447,Z1447⟩,⟨Z2661,(R Z6524 u111 111),Z2661,Z2661⟩,⟨Z3764,(R Z7131 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z656,(R Z5181 u84 84),Z656,Z656⟩,⟨(R u1 Z1677 1),(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2962 121),Z6731,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4122 u84 84),(R Z7287 u111 111),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨(R u18 Z875 18),(R (R Z5312 u63 63) u127 127),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u7 Z1992 7),(R Z6064 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,(R Z6837 u52 52),Z3352,Z3352⟩,⟨(R (R Z4418 u63 63) u127 127),(R Z7610 u52 52),(R (R Z4418 u63 63) u127 127),(R (R Z4418 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4582,(R Z7663 u85 85),(R u1 Z17 1)⟩,⟨Z958,(R (R (R Z5351 u63 63) u90 90) u127 127),Z958,Z958⟩,⟨Z2161,(R Z6124 u85 85),Z2161,Z2161⟩,⟨Z3422,(R Z6860 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u102 Z293 102),(R Z4958 u109 109),(R Z7817 u52 52),(R u102 Z293 102)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5492 u112 112),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2477 u64 64),Z6318,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3632,(R Z7020 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5084 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,(R (R Z5678 u100 100) u107 107),Z1554,Z1554⟩,⟨(R Z2766 u118 118),Z6586,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3835,(R (R Z7170 u52 52) u111 111),Z3835,Z3835⟩⟩,⟨⟨Z701,(R Z5215 u112 112),Z701,Z701⟩,⟨(R u102 Z1756 102),(R (R Z5871 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z3071,Z6760,Z3071,Z3071⟩,⟨Z4199,Z7412,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7712,(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5388 u90 90) u107 107),Z1047,Z1047⟩,⟨Z2207,Z6182,Z2207,Z2207⟩,⟨Z3458,(R Z6889 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4986,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1352,(R (R Z5550 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2560,Z6420,Z2560,Z2560⟩,⟨Z3665,Z7073,Z3665,Z3665⟩⟩,⟨⟨(R u76 Z590 76),(R Z5111 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1605 u127 127),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u120 Z2911 120),(R Z6648 u52 52),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3876,(R Z7225 u52 52),Z3876,Z3876⟩⟩,⟨⟨(R u71 Z736 71),Z5243,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5986,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6786,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4279 u90 90) u107 107),Z7464,(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4905 u84 84) u90 90),(R (R Z7746 u28 28) u52 52),Z88⟩,⟨(R (R Z1128 u82 82) u118 118),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R Z2264 u12 12),(R Z6224 u111 111),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3519,(R Z6915 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),(R Z5024 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5588 u100 100),Z1377,Z1377⟩,⟨Z2640,(R (R Z6486 u52 52) u85 85),Z2640,Z2640⟩,⟨Z3735,(R Z7112 u85 85),Z3735,Z3735⟩⟩,⟨⟨Z621,(R Z5155 u84 84),Z621,Z621⟩,⟨Z1649,(R (R Z5796 u107 107) u112 112),Z1649,Z1649⟩,⟨(R u121 Z2950 121),Z6715,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4083,Z7261,Z4083,Z4083⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5287 u109 109),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u102 Z1903 102),Z6028,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3321,Z6817,Z3321,Z3321⟩,⟨Z4350,(R Z7588 u28 28),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4931,Z7769,(R Z166 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5449 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2354 62),Z6272,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3575,(R Z6969 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5056 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2665,(R Z6536 u28 28),Z2665,Z2665⟩,⟨Z3780,Z7145,Z3780,Z3780⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5828 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4135 u84 84),Z7298,(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨(R u18 Z881 18),(R (R Z5320 u90 90) u112 112),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u7 Z1997 7),Z6076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,(R Z6841 u28 28),Z3372,Z3372⟩,⟨(R Z4434 u107 107),(R Z7616 u52 52),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4594 u107 107) u112 112),(R (R Z7683 u52 52) u85 85),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5361 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2177,Z6134,Z2177,Z2177⟩,⟨Z3428,(R Z6867 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4965 u63 63) u127 127),(R Z7828 u52 52),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2509 57),Z6334,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7040,Z3641,Z3641⟩⟩,⟨⟨(R u76 Z578 76),(R Z5092 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1574,(R (R Z5687 u100 100) u112 112),Z1574,Z1574⟩,⟨(R u62 Z2777 62),(R Z6596 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,Z7189,Z3858,Z3858⟩⟩,⟨⟨Z705,(R (R Z5221 u63 63) u127 127),Z705,Z705⟩,⟨Z1765,Z5918,Z1765,Z1765⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6764,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R Z4224 u109 109),Z7419,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4670 u63 63) u112 112) u127 127),(R Z7727 u111 111),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5395 u90 90) u109 109),Z1079,Z1079⟩,⟨Z2213,Z6192,Z2213,Z2213⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4994 u100 100) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1359,Z1359⟩,⟨(R u18 Z2579 18),Z6434,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3703,(R Z7095 u85 85),Z3703,Z3703⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5119 u84 84) u109 109),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5770 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2938 57),(R Z6666 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,Z7240,Z3881,Z3881⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R u62 Z3191 62),(R Z6791 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R Z4288 u90 90) u112 112),(R Z7471 u111 111),(R (R Z4288 u90 90) u112 112),(R (R Z4288 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4912 u84 84) u107 107),(R (R Z7751 u28 28) u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5426,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2297,Z6232,Z2297,Z2297⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z428 65),(R Z5032 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5596 u100 100),Z1390,Z1390⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,⟨Z3742,Z7120,Z3742,Z3742⟩⟩,⟨⟨Z646,(R (R Z5159 u84 84) u107 107),Z646,Z646⟩,⟨(R Z1658 u128 128),(R Z5805 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2954 121),Z6720,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4091 u109 109),Z7266,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5294 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6032,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3325,(R Z6823 u85 85),Z3325,Z3325⟩,⟨Z4383,(R Z7593 u28 28),Z4383,Z4383⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4937 u90 90),(R Z7779 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,(R Z5466 u112 112),Z1184,Z1184⟩,⟨(R u62 Z2367 62),(R Z6286 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3596,(R Z6982 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z491 u90 90),(R Z5067 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1496,Z5639,Z1496,Z1496⟩,⟨(R u120 Z2703 120),(R Z6546 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3789,Z7151,Z3789,Z3789⟩⟩,⟨⟨Z679,(R Z5198 u90 90),Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5839 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6745 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7324,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u18 Z889 18),(R (R Z5331 u90 90) u107 107),(R u18 Z889 18),(R u18 Z889 18)⟩,⟨(R u57 Z2095 57),(R Z6094 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,(R (R Z6846 u28 28) u52 52),Z3378,Z3378⟩,⟨(R Z4474 u100 100),(R Z7627 u111 111),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4494 u100 100),(R (R Z7633 u28 28) u85 85),(R u1 Z7 1)⟩,⟨Z928,(R (R Z5340 u90 90) u100 100),Z928,Z928⟩,⟨(R u121 Z2119 121),Z6106,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z6852,Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4944 u90 90) u109 109),(R Z7796 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5475 u107 107),Z1203,Z1203⟩,⟨Z2402,(R Z6302 u85 85),Z2402,Z2402⟩,⟨Z3613,(R Z6992 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5073 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5663 u100 100) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2729,(R (R Z6560 u28 28) u111 111),Z2729,Z2729⟩,⟨Z3818,Z7157,Z3818,Z3818⟩⟩,⟨⟨Z686,(R Z5203 u90 90),Z686,Z686⟩,⟨Z1726,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1726,Z1726⟩,⟨(R u57 Z3022 57),Z6751,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4174 u84 84),(R Z7355 u28 28),(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7695 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u18 Z982 18),(R Z5377 u90 90),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2188,(R Z6160 u111 111),Z2188,Z2188⟩,⟨Z3446,(R Z6879 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4978 u63 63) u127 127),(R (R Z7849 u52 52) u111 111),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5514 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2541 121),(R Z6404 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7050 u111 111),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z583 76),(R Z5098 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1590,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1590,Z1590⟩,⟨(R Z2848 u56 56),(R Z6622 u52 52),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3863,(R Z7200 u52 52),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z716 7),Z5231,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨(R Z3118 u128 128),Z6775,(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨Z4246,Z7440,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4706 u63 63) u127 127),(R Z7735 u28 28),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1092,(R (R Z5401 u90 90) u112 112),Z1092,Z1092⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨Z3500,(R Z6899 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z392 1),(R Z5012 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5568 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2611 u82 82) u118 118),(R (R Z6456 u28 28) u85 85),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3715,Z7101,Z3715,Z3715⟩⟩,⟨⟨Z599,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z599,Z599⟩,⟨Z1634,(R (R Z5778 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2943 57),(R Z6694 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4050 u84 84),(R Z7250 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨Z778,(R (R Z5276 u63 63) u127 127),Z778,Z778⟩,⟨Z1871,Z6013,Z1871,Z1871⟩,⟨(R u126 Z3206 126),Z6809,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7571 u85 85),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z4921 u90 90),(R (R Z7757 u28 28) u52 52),Z141⟩,⟨(R u7 Z1146 7),(R Z5434 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2308,(R Z6248 u85 85),Z2308,Z2308⟩,⟨Z3563,Z6940,Z3563,Z3563⟩⟩,⟨⟨Z459,(R Z5040 u112 112),Z459,Z459⟩,⟨(R u76 Z1430 76),Z5612,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2656,Z6512,Z2656,Z2656⟩,⟨Z3760,Z7127,Z3760,Z3760⟩⟩,⟨⟨Z652,(R (R Z5176 u84 84) u112 112),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5817 u109 109) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2959 121),Z6727,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4108,(R Z7275 u111 111),Z4108,Z4108⟩⟩,⟨⟨(R u18 Z868 18),(R (R Z5302 u63 63) u127 127),(R u18 Z868 18),(R u18 Z868 18)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6056 u85 85),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3339,Z6832,Z3339,Z3339⟩,⟨Z4399,Z7605,Z4399,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4555 u107 107),(R (R Z7648 u28 28) u85 85),(R u1 Z14 1)⟩,⟨Z941,(R (R Z5345 u90 90) u112 112),Z941,Z941⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨Z3415,Z6856,Z3415,Z3415⟩⟩,⟨⟨(R Z270 u38 38),Z4953,(R Z7812 u111 111),(R Z270 u38 38)⟩,⟨(R u120 Z1212 120),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2461,(R Z6312 u28 28),Z2461,Z2461⟩,⟨Z3618,Z7009,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2738,Z6572,Z2738,Z2738⟩,⟨Z3825,(R Z7167 u111 111),Z3825,Z3825⟩⟩,⟨⟨Z696,Z5208,Z696,Z696⟩,⟨(R u102 Z1743 102),(R (R Z5862 u63 63) u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7377,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4632 u109 109),Z7708,(R u65 Z32 65)⟩,⟨Z1036,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1036,Z1036⟩,⟨Z2200,Z6172,Z2200,Z2200⟩,⟨Z3452,Z6885,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z327 71),(R Z4983 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u18 Z1296 18),Z5545,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u121 Z2548 121),(R Z6412 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,Z7061,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5107 u84 84) u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1602 u127 127),(R (R Z5754 u107 107) u112 112),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u120 Z2855 120),Z6638,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3873,Z7220,Z3873,Z3873⟩⟩,⟨⟨(R u7 Z723 7),(R Z5240 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5972,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3124,(R Z6783 u28 28),Z3124,Z3124⟩,⟨(R (R Z4267 u90 90) u100 100),(R Z7459 u52 52),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4720 u63 63) u127 127),(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z1125 u82 82) u85 85) u118 118),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R (R Z1125 u82 82) u85 85) u118 118),(R (R (R Z1125 u82 82) u85 85) u118 118)⟩,⟨Z2254,Z6212,Z2254,Z2254⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5020 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,(R (R Z5580 u63 63) u127 127),Z1373,Z1373⟩,⟨(R Z2635 u52 52),(R Z6472 u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R Z7107 u85 85),Z3725,Z3725⟩⟩,⟨⟨Z615,(R Z5151 u84 84),Z615,Z615⟩,⟨Z1640,(R (R Z5788 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u57 Z2947 57),(R Z6712 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4062,(R (R Z7255 u28 28) u52 52),Z4062,Z4062⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1894 u38 38),(R Z6020 u111 111),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3318,Z6814,Z3318,Z3318⟩,⟨(R Z4334 u107 107),Z7581,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4928 u107 107),(R (R (R Z7766 u28 28) u52 52) u111 111),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5444 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2320,Z6260,Z2320,Z2320⟩,⟨Z3570,Z6963,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z467 76),Z5047,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1459,(R Z5621 u107 107),Z1459,Z1459⟩,⟨Z2662,(R Z6528 u52 52),Z2662,Z2662⟩,⟨Z3775,(R (R Z7134 u28 28) u111 111),Z3775,Z3775⟩⟩,⟨⟨Z657,(R (R (R Z5182 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨(R u1 Z1678 1),(R Z5824 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2963 121),Z6733,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4124 u84 84),(R Z7288 u52 52),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R u18 Z877 18),(R Z5314 u90 90),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,Z6838,Z3353,Z3353⟩,⟨(R (R Z4419 u63 63) u127 127),Z7611,(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4586 u63 63) u127 127),(R (R Z7665 u52 52) u85 85),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R (R Z5353 u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2162,Z6128,Z2162,Z2162⟩,⟨Z3424,Z6863,Z3424,Z3424⟩⟩,⟨⟨(R Z294 u72 72),(R Z4959 u112 112),Z7819,(R Z294 u72 72)⟩,⟨Z1235,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1235,Z1235⟩,⟨(R (R Z2479 u40 40) u64 64),Z6320,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3633,(R Z7031 u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5086 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1555,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1555,Z1555⟩,⟨(R (R Z2767 u85 85) u118 118),Z6588,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩,⟨Z3837,(R Z7172 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z702,Z5216,Z702,Z702⟩,⟨(R u102 Z1757 102),Z5890,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6761 u111 111),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨Z4215,(R Z7413 u28 28),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4651 u112 112),Z7714,(R u1 Z37 1)⟩,⟨Z1049,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1049,Z1049⟩,⟨Z2208,Z6184,Z2208,Z2208⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z335 7),Z4987,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1353,(R (R Z5551 u107 107) u109 109),Z1353,Z1353⟩,⟨Z2566,Z6422,Z2566,Z2566⟩,⟨Z3666,Z7075,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z591 76),(R Z5113 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1606,Z1606⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6652,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3877,(R (R Z7228 u28 28) u85 85),Z3877,Z3877⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5246 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5988,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6787,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R (R Z4283 u90 90) u109 109),(R Z7466 u52 52),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4906 u84 84),(R Z7747 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5423 u109 109),Z1129,Z1129⟩,⟨(R Z2267 u12 12),(R Z6226 u52 52),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3521,Z6916,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),(R Z5025 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5589 u100 100) u107 107),Z1379,Z1379⟩,⟨Z2642,(R (R Z6488 u52 52) u85 85),Z2642,Z2642⟩,⟨Z3737,(R Z7114 u85 85),Z3737,Z3737⟩⟩,⟨⟨Z623,(R (R (R Z5156 u63 63) u84 84) u127 127),Z623,Z623⟩,⟨(R Z1654 u128 128),(R (R Z5798 u107 107) u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2951 121),Z6716,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4086 u107 107),(R Z7262 u111 111),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z811,(R Z5288 u109 109),Z811,Z811⟩,⟨(R (R Z1923 u103 103) u109 109),Z6029,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z3322,(R Z6818 u85 85),Z3322,Z3322⟩,⟨Z4362,(R Z7589 u28 28),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4932,Z7772,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1175 71),(R Z5452 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2358 62),Z6278,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3579,(R (R Z6972 u28 28) u85 85),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z479 76),(R Z5058 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1472 u30 30),(R Z5632 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u120 Z2693 120),(R Z6538 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3782,Z7146,Z3782,Z3782⟩⟩,⟨⟨(R Z676 u30 30),(R Z5193 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1698 65),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6741,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4142 u84 84) u100 100),Z7299,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨(R u18 Z882 18),(R Z5321 u90 90),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z3373,(R Z6842 u28 28),Z3373,Z3373⟩,⟨Z4450,Z7619,Z4450,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4599 u107 107),(R Z7688 u28 28),(R u65 Z22 65)⟩,⟨Z969,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z969,Z969⟩,⟨Z2183,Z6136,Z2183,Z2183⟩,⟨Z3430,Z6870,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z306 7),(R Z4971 u109 109),Z7829,(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),(R (R Z5505 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2512 57),(R Z6340 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z7041 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5093 u84 84) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1577 u63 63),(R (R Z5688 u100 100) u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2781 62),Z6600,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7191,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z707 7),Z5222,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,Z5930,Z1767,Z1767⟩,⟨Z3105,(R Z6769 u28 28),Z3105,Z3105⟩,⟨(R Z4227 u112 112),(R Z7421 u52 52),(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4671 u63 63) u112 112) u127 127),(R Z7728 u52 52),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1082 18),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2242,(R Z6194 u28 28),Z2242,Z2242⟩,⟨Z3488,Z6894,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4995 u100 100) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1360,(R Z5561 u109 109),Z1360,Z1360⟩,⟨(R Z2581 u52 52),(R Z6440 u111 111),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,Z7096,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z595 76),(R Z5123 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5772 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2939 57),(R Z6668 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3899,Z7241,Z3899,Z3899⟩⟩,⟨⟨(R Z754 u111 111),Z5271,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6792,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R Z4290 u90 90),(R Z7472 u52 52),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4914 u84 84) u112 112),(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5427,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2299,Z6234,Z2299,Z2299⟩,⟨Z3546,Z6933,Z3546,Z3546⟩⟩,⟨⟨Z436,(R Z5034 u109 109),Z436,Z436⟩,⟨Z1391,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1391,Z1391⟩,⟨Z2646,Z6502,Z2646,Z2646⟩,⟨Z3754,Z7121,Z3754,Z3754⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1659,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2955 121),(R Z6721 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4092 u109 109),Z7268,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5296 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1955 102),Z6036,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3326,(R Z6825 u85 85),Z3326,Z3326⟩,⟨(R Z4386 u107 107),(R (R Z7594 u28 28) u111 111),(R Z4386 u107 107),(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4939 u90 90),(R Z7780 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,Z5467,Z1187,Z1187⟩,⟨(R Z2370 u38 38),(R Z6288 u52 52),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3606,Z6984,Z3606,Z3606⟩⟩,⟨⟨Z493,(R Z5068 u84 84),Z493,Z493⟩,⟨(R Z1497 u85 85),(R (R Z5642 u63 63) u127 127),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6548 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3792,Z7152,Z3792,Z3792⟩⟩,⟨⟨Z680,(R (R Z5199 u90 90) u107 107),Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5841 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6746 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4158 u84 84) u109 109),Z7325,(R (R Z4158 u84 84) u109 109),(R (R Z4158 u84 84) u109 109)⟩⟩,⟨⟨Z917,(R (R Z5332 u90 90) u109 109),Z917,Z917⟩,⟨(R u57 Z2097 57),(R Z6096 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩,⟨(R Z4475 u100 100),(R Z7628 u52 52),(R Z4475 u100 100),(R Z4475 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30565 ok30565)
