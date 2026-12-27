import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s41685 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908580441292858) (lf 7305676356389798494246) (lf 90117)) (node (lf 106113677910173) (lf 136354475704416) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 1130514566271811592) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192058031) (lf 7453277314084833198088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13490069641) (lf 10469212184) (lf 999907981276201030) (lf 13490069641)) (node (lf 12416589961) (lf 139654620758070) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 1130522264061280282) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3227907) (lf 7969741114352389636108) (lf 3227907) (lf 3227907))) (node (node (lf 10805715081) (lf 8855211860285916020764) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 8855446067257749012544) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1130534360165761072) (lf 119311307530437) (lf 119311307530437)) (node (lf 3359031) (lf 101165002719252) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 8265006130714777223212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998013082) (lf 1867882) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321377) (lf 6051207670890045292552) (lf 15101321377) (lf 15101321377)) (node (lf 3506559) (lf 8191102050933888303130) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1138823) (lf 105562445267008) (lf 8191246172719034187814) (lf 1138823)) (node (lf 2886000675) (lf 981886979388424246) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 138001058463756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 8191210127429340741640) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000834017446539126980612) (lf 15301263384) (lf 909831585313407038) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 9371846811632964010042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 1130522264463933472) (lf 13758931085) (lf 13758931085)) (node (lf 3178765) (lf 999900281742016524) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 837755299711893532) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1144050657679884352) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1130512371275055172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162439) (lf 7010483406417541988374) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 1144039661221429292) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 1117024663613866074) (lf 140200686117039) (lf 140200686117039)) (node (lf 1062975421309026468) (lf 6493947543058389352456) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 15301926936) (lf 828753601639006240) (lf 15301926936) (lf 15301926936)))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 1071957877793341482) (lf 1409392645)) (node (lf 125906229436579) (lf 136352327270454) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 1130507970007253012) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114800375) (lf 972852293282758664) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 13690830872) (lf 972886378143219782) (lf 385035)) (node (lf 97318390292645) (lf 8855419042361449857082) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1130534359360454692) (lf 16040714443) (lf 16040714443)) (node (lf 3277079) (lf 7305586274501646270484) (lf 3277079) (lf 3277079))) (node (node (lf 954862087519248530) (lf 1117012564825030684) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 1144024264971468872) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967331868826) (lf 138003608305758) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162463) (lf 7969759134248457289750) (lf 3162463) (lf 3162463))) (node (node (lf 2214846491) (lf 864793395116638266) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 9372026979807314968678) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 7453205256490795139080) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035922481624170540) (lf 999900283084193824) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1105927) (lf 136354475335776) (lf 855780693203468336) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1144034160575987766) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1130514567211335702) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 6125012663782550487052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 126459138850840) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1144050657277231162) (lf 3288719399) (lf 3288719399)) (node (lf 16175079625) (lf 1130507971483648042) (lf 16175079625) (lf 16175079625)) (node (lf 3162407) (lf 6493974571253223391252) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233367) (lf 136351522848812) (lf 48930482233367) (lf 48930482233367)) (node (lf 170428463505446) (lf 136354475966560) (lf 170428463505446) (lf 170428463505446)) (node (lf 140202833862815) (lf 630578721601978376) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309935) (lf 8191237156723686408214) (lf 3309935) (lf 3309935))) (node (node (lf 14966579355) (lf 1736884) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 16846274670) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999)) (node (lf 105562444922934) (lf 972865487422292000) (lf 105562444922934) (lf 105562444922934))))) (node (node (node (node (lf 286727) (lf 102261695397895) (lf 891813892429758502) (lf 286727)) (node (lf 123705863938193) (lf 16644866228) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 137997836943368) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773452463) (lf 855785093397463048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 864785690750451736) (lf 118759604682840) (lf 221195)) (node (lf 101166211170440) (lf 105565599039546) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982089117834) (lf 1130493677161185312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3293443) (lf 7010528436916257636364) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 125356406439964) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 125357211336768) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 138003608961118) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211583) (lf 8191246162823429537812) (lf 3211583) (lf 3211583))) (node (node (lf 102814874558611) (lf 1117002670293975084) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 15435907174) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 828744803935240200) (lf 15369789635) (lf 15369789635)) (node (lf 85771235328024) (lf 792718203792261146) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1204363) (lf 1144019866924613643) (lf 8191327237512327004198) (lf 1204363)) (node (lf 15235063971) (lf 102261695397942) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 1130514566540247052) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507124990128) (lf 7969876220142187741192) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479126669) (lf 12482723864) (lf 1071961172301643838) (lf 112710479126669)) (node (lf 102815948431523) (lf 14228602938) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 137999447556128) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 8191210129628363997196) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 123158724870216) (lf 132504104607919) (lf 132504104607919)) (node (lf 123159866671304) (lf 1130514570432561222) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293511) (lf 8191075027137100775446) (lf 3293511) (lf 3293511))) (node (node (lf 1279039888305635348) (lf 9371981911925203976236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 1080990369707851878) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 7453178234893030866952) (lf 61029942616103) (lf 61029942616103)) (node (lf 139647305891864) (lf 7305676353091263610912) (lf 139647305891864) (lf 139647305891864)))) (node (node (node (lf 4630683653) (lf 15435874315) (lf 8781505956480817807402) (lf 4630683653)) (node (lf 12148056197) (lf 1035940071326974006) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775325369) (lf 5682263784414951669772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647215) (lf 16644735000) (lf 999910174930747466) (lf 647215)) (node (lf 130303739125901) (lf 125356808683578) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214409) (lf 138001058676774) (lf 13893214409) (lf 13893214409)) (node (lf 3195163) (lf 5903651739295679725588) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 1117015863359963164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 126457528238156) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3490145) (lf 792716004769005590) (lf 3490145) (lf 3490145))) (node (node (lf 2080595991) (lf 1144016572014116922) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272032) (lf 1144050660901109872) (lf 106115624272032) (lf 106115624272032)) (node (lf 197919610052710) (lf 8781370829800298774536) (lf 197919610052710) (lf 197919610052710)) (node (lf 105565197000768) (lf 7969849211738563002400) (lf 105565197000768) (lf 105565197000768)))) (node (node (node (lf 581639) (lf 1080990361923141643) (lf 891817192172601406) (lf 581639)) (node (lf 15503515811) (lf 15301689398) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 1130534358420930582) (lf 58829979623499) (lf 58829979623499)) (node (lf 140204310388959) (lf 693631315408535564) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7600842271574581133446) (lf 139653278580760) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 14228652096) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069697327304) (lf 1130522265135022122) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3309863) (lf 7453205263087864905748) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 125355868733484) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711688377) (lf 16644735082) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 6124985639985762959368) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457393) (lf 891795196571336726) (lf 3457393) (lf 3457393))) (node (node (lf 8191210140627843104918) (lf 131955623886960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 1130488177992351752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929839) (lf 747672311913824264) (lf 62129856929839) (lf 62129856929839)) (node (lf 15301959734) (lf 7010528450110397169700) (lf 15301959734) (lf 15301959734))))) (node (node (node (node (lf 548883) (lf 1080966174479351866) (lf 1071957877524906022) (lf 548883)) (node (lf 1008894837821505680) (lf 1144040761269928038) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 1130485979237498892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144046262788145326) (lf 972878683709308936) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1269899) (lf 94565113888792) (lf 7305793463174249873470) (lf 1269899)) (node (lf 25841543503907) (lf 8486367067296275890234) (lf 25841543503907) (lf 25841543503907)) (node (lf 182524098150412) (lf 138001058627616) (lf 182524098150412) (lf 182524098150412)) (node (lf 3514795) (lf 765688909446594572) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 981870486713974812) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 8855473088855513284672) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761551593620) (lf 1130512370872401982) (lf 118761551593620) (lf 118761551593620)) (node (lf 3375425) (lf 999880488116797460) (lf 3375425) (lf 3375425))) (node (node (lf 120409073901723) (lf 136353670332460) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956087) (lf 16644964464) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 7453160220494521352200) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 105562444922904) (lf 999900282681540634) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1597587) (lf 136353133191244) (lf 828759099868315690) (lf 1597587)) (node (lf 12013887651) (lf 918839882200645686) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1130485979774369812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 7969885227341442498568) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 12885426200) (lf 891820485338775620) (lf 7526974222789667537028)) (node (lf 837765199746654346) (lf 136353670447162) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1130500274499485732) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 891789699013197836) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1116998271173656604) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 139651399532616) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130534361642156102) (lf 1794139) (lf 1794139)) (node (lf 3342667) (lf 7305649325995941199894) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 1117024660526858284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287591070) (lf 16644866154) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526567) (lf 8781343808202534502408) (lf 131407143526567) (lf 131407143526567)) (node (lf 136349911965724) (lf 7453277327278972731424) (lf 136349911965724) (lf 136349911965724)))) (node (node (node (lf 11074084997) (lf 2031755) (lf 882806693846089776) (lf 11074084997)) (node (lf 125906229502117) (lf 139652204838966) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 1130493676490096662) (lf 14564270279) (lf 14564270279)) (node (lf 136905708208312) (lf 7305577262904345001996) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302673) (lf 15435874328) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 8855473085556978401338) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174932169) (lf 1130514568285077542) (lf 16174932169) (lf 16174932169)) (node (lf 3473693) (lf 7010456383720266088468) (lf 3473693) (lf 3473693))) (node (node (lf 86871553228934) (lf 9371981903129110954012) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517816152213) (lf 136353132920908) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357932669026334) (lf 6051162634893771505672) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3228009) (lf 972878684648833046) (lf 3228009) (lf 3228009))) (node (node (lf 6375596055) (lf 136352328220736) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 16845586458) (lf 1597507) (lf 1597507)) (node (lf 199018987479082) (lf 7305649318299359805448) (lf 199018987479082) (lf 199018987479082)) (node (lf 1474695) (lf 8191237162221244547104) (lf 1474695) (lf 1474695)))) (node (node (node (lf 1630343) (lf 1144040757645852683) (lf 104465953521726) (lf 1630343)) (node (lf 12416508069) (lf 1080990361923141686) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 93468823470106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1148555360443678942) (lf 7305631306099873546252) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3288473613) (lf 16643866648) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 16644571200) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069697294480) (lf 138001058758704) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3244331) (lf 6493992585651732906004) (lf 3244331) (lf 3244331))) (node (node (lf 32437539397651) (lf 7084387488397454164012) (lf 32437539397651) (lf 32437539397651)) (node (lf 172627486793770) (lf 126458467762266) (lf 172627486793770) (lf 172627486793770)) (node (lf 1144036915530023070) (lf 7231790284410349322248) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3449251) (lf 6125039693076896153626) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293661) (lf 15033860192) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342723) (lf 1130494775062216712) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826438324327) (lf 7305676339897124077576) (lf 69826438324327) (lf 69826438324327)) (node (lf 139646432886795) (lf 828759099465662500) (lf 139646432886795) (lf 139646432886795))))) (node (node (node (node (lf 1138821) (lf 12886040640) (lf 855775195645329446) (lf 1138821)) (node (lf 1008911880453062800) (lf 139654621200510) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172896167501956) (lf 1130493675819008012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856913457) (lf 7231979435594699227144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143932933) (lf 15302295576) (lf 8191246185913173721150) (lf 42333143932933)) (node (lf 58827831877675) (lf 9371810782835944980538) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 108862389141536) (lf 130305886871749) (lf 130305886871749)) (node (lf 3227913) (lf 7969786150348663422988) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 1144000075715231772) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 136352327614528) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1549291054346862616) (lf 1130525565012131902) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3522881) (lf 7969687076654419230742) (lf 3522881) (lf 3522881))) (node (node (lf 8043618172539944263818) (lf 139649520484396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251527134608588390430) (lf 8855473103149164445786) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 130307497435301) (lf 8781325793804024987656) (lf 130307497435301) (lf 130307497435301)) (node (lf 1138712) (lf 972862188887408666) (lf 1138712) (lf 1138712)))) (node (node (node (lf 872488965) (lf 16644735115) (lf 792726999885283370) (lf 872488965)) (node (lf 11611185315) (lf 1008911876090232886) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1130494775867523092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 7969903241739952013320) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 1144019866924613656) (lf 1071964470836527172) (lf 139275)) (node (lf 26941055131685) (lf 139650460008506) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 1130512369127571492) (lf 1827023) (lf 1827023)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925))) (node (node (lf 117110136348821) (lf 1117002669220233244) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174817457) (lf 136354744303688) (lf 16174817457) (lf 16174817457)) (node (lf 122610245066907) (lf 138002266128458) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227993) (lf 8191102048734865047574) (lf 3227993) (lf 3227993))) (node (node (lf 87971467575436) (lf 105565196386358) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926223028272) (lf 139654621593726) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 828750301493461000) (lf 135805189808295) (lf 135805189808295)) (node (lf 864785695783780396) (lf 855785095008075808) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 13221601413) (lf 119856096428122) (lf 1071957878195994672) (lf 13221601413)) (node (lf 1368103) (lf 17046683702) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 138001058545686) (lf 13490495625) (lf 13490495625)) (node (lf 2056379) (lf 6051207673089068548108) (lf 2056379) (lf 2056379))) (node (node (lf 1433739) (lf 136354072313880) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 136351924961338) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758963857) (lf 1130534359494672422) (lf 13758963857) (lf 13758963857)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768341) (lf 900818893063913516) (lf 18143619768341) (lf 18143619768341)) (node (lf 828761849185206420) (lf 1867988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025195727) (lf 7010393326728413020168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3441003) (lf 7305766419586253045782) (lf 3441003) (lf 3441003))) (node (node (lf 12819112095) (lf 125357748813896) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 16845766704) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 6272640657369000624136) (lf 15906676941) (lf 15906676941)) (node (lf 16644472971) (lf 891800694129475616) (lf 16644472971) (lf 16644472971)))) (node (node (node (lf 79791760533807327459983364) (lf 136355549110384) (lf 999906881764573252) (lf 79791760533807327459983364)) (node (lf 12416508041) (lf 16643866678) (lf 12416508041) (lf 12416508041)) (node (lf 113813212455107) (lf 1130507970409906202) (lf 113813212455107) (lf 113813212455107)) (node (lf 3162371) (lf 828752500785184780) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 7379472334386467536924) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8855419045659984740416) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130514568956166192) (lf 14295916691) (lf 14295916691)) (node (lf 3211569) (lf 855785094202769428) (lf 3211569) (lf 3211569))) (node (node (lf 50031738707987) (lf 1116994973712465964) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 15302656096) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 8191020976244990836744) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359103) (lf 7453205266386399789082) (lf 3359103) (lf 3359103))) (node (node (lf 87046200935750735069642768) (lf 16107602032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 110620845065368920025317422) (lf 765686710423339016) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 864793392365174842) (lf 855774096133701668) (lf 864793392365174842) (lf 864793392365174842)))))) (node (node (node (node (node (lf 155653) (lf 125356808953914) (lf 8191120071929467584550) (lf 155653)) (node (lf 123705863954589) (lf 126459139489894) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 1130522262853320712) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203907735759) (lf 7969786148149640167432) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 900799099506311300) (lf 981870486713761816) (lf 108864000032838) (lf 900799099506311300)) (node (lf 828759099600830600) (lf 7379562422871689527354) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 927853687049044106) (lf 1130525562596212762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3252619) (lf 747674510937079820) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 1116987276057215004) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1117015865775882304) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 138001461477438) (lf 119311307530389) (lf 119311307530389)) (node (lf 3359035) (lf 7305793440084505690132) (lf 3359035) (lf 3359035))) (node (node (lf 87421711769747) (lf 1026926279699988524) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126002723126591642) (lf 16107995248) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272225) (lf 6124994647185017716744) (lf 15101272225) (lf 15101272225)) (node (lf 3539327) (lf 8781397861293667696666) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204359) (lf 1080969471201902599) (lf 891803992664358950) (lf 1204359)) (node (lf 11208532131) (lf 1008908577555300406) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1130507969470382092) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507192107185) (lf 855758702970912776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000834017453136398098442) (lf 16643440664) (lf 972881980096708670) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 8043699252721969889338) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480269) (lf 122056528871456) (lf 15906480269) (lf 15906480269)) (node (lf 3195149) (lf 101164465848332) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 1116994972638724124) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 1117004871196311624) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 1130525565414785092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211591) (lf 7305631311597431685142) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 1035922479409578028) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 9372026973210245202010) (lf 140200686117023) (lf 140200686117023)) (node (lf 129757741613220) (lf 828747002958528520) (lf 129757741613220) (lf 129757741613220)) (node (lf 15301959704) (lf 7010510433512864399392) (lf 15301959704) (lf 15301959704)))) (node (node (node (lf 2483134469) (lf 1867911) (lf 7305766430581369323562) (lf 2483134469)) (node (lf 12148121765) (lf 1144019866924613686) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 1130512368053829652) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130791) (lf 999873891047030792) (lf 16712130791) (lf 16712130791))) (node (node (lf 647179) (lf 136353132675096) (lf 999907975907491910) (lf 647179)) (node (lf 97318390292621) (lf 9371927876426256826426) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1130496976098770982) (lf 14966972615) (lf 14966972615)) (node (lf 3293463) (lf 7969669061156398088212) (lf 3293463) (lf 3293463))) (node (node (lf 954862087049461892) (lf 9371927859933582409756) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 1144050658216755272) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331803290) (lf 1130534363252768862) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277151) (lf 7010555464011580047382) (lf 3277151) (lf 3277151))) (node (node (lf 2214846487) (lf 900822192135667770) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1144050660230021222) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720617126) (lf 7969714090555602108424) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94567328989228) (lf 101165808025632) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 73735) (lf 136354475368544) (lf 7305793455477668479024) (lf 73735)) (node (lf 10847144912193109417990) (lf 123152416636982) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50033081294923) (lf 1130522263792844822) (lf 50033081294923) (lf 50033081294923)) (node (lf 210015244632158) (lf 6272586616372495335436) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1433759) (lf 15301689368) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 9371846814931498893376) (lf 4228259887) (lf 4228259887)) (node (lf 15101141137) (lf 1130511270018580522) (lf 15101141137) (lf 15101141137)) (node (lf 3211559) (lf 828750302298767380) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 837764092583657516) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 15302557802) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612367) (lf 5534689829625983565832) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342703) (lf 882787997316579350) (lf 3342703) (lf 3342703))) (node (node (lf 12819095703) (lf 119860995981402) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1130480481410842632) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929895) (lf 7305658325498614562824) (lf 62129856929895) (lf 62129856929895)) (node (lf 1105974) (lf 999887085186564128) (lf 1105974) (lf 1105974))))) (node (node (node (node (lf 548871) (lf 102263641948218) (lf 972878685722574886) (lf 548871)) (node (lf 123708011454621) (lf 139653279023230) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 1130534357481406472) (lf 125907840311429) (lf 125907840311429)) (node (lf 1144046262788341966) (lf 882806691161735176) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 352267) (lf 11543085080) (lf 122058139566174) (lf 352267)) (node (lf 101166882275464) (lf 8043645209526441345082) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679437) (lf 1130494776672829472) (lf 1679437) (lf 1679437)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163))) (node (node (lf 1450129) (lf 136351522717724) (lf 1450129) (lf 1450129)) (node (lf 35737416622125) (lf 136354744238144) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761551708308) (lf 16845832296) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244351) (lf 891794097059708948) (lf 3244351) (lf 3244351))) (node (node (lf 120407060603027) (lf 1117004869317263404) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 16644882534) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 7010438362724686807048) (lf 15369789603) (lf 15369789603)) (node (lf 94567328481304) (lf 855785094605422618) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1335435) (lf 1144019867797536832) (lf 972868785957175334) (lf 1335435)) (node (lf 11476983971) (lf 136351924568118) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 1130525561656688652) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 102261695397912) (lf 7453376426261984362564) (lf 95118293049477)) (node (lf 102816082649251) (lf 981901279482298426) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 1130534359092019232) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 855760901994168332) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 8043645193033766928412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953460909) (lf 15302459464) (lf 12953460909) (lf 12953460909)) (node (lf 136354476007636) (lf 1130522267014070342) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342663) (lf 720658410730946582) (lf 3342663) (lf 3342663))) (node (node (lf 1279038238836817932) (lf 1080958476085968940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287689390) (lf 136354878750822) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 57731273252903) (lf 7969687068957837836296) (lf 57731273252903) (lf 57731273252903)) (node (lf 98966516621340) (lf 765699904562872352) (lf 98966516621340) (lf 98966516621340)))) (node (node (node (lf 4630814725) (lf 15436177510) (lf 882798992432857130) (lf 4630814725)) (node (lf 15369412773) (lf 136353132675126) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 84672461881366) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712122584) (lf 5903624713299868942348) (lf 16712122584) (lf 16712122584))) (node (node (lf 81605370723245044590002182) (lf 14630469656) (lf 1071967769371410506) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 136354744188986) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190349) (lf 1130507971215212582) (lf 15101190349) (lf 15101190349)) (node (lf 3244315) (lf 6125012668180596998164) (lf 3244315) (lf 3244315))) (node (node (lf 10256524826167014998022) (lf 136354743943196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 837768498751226002) (lf 16644669516) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701915) (lf 5534653800828964536328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 855785094336987158) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 12886376512) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 16845438984) (lf 106115624206496) (lf 106115624206496)) (node (lf 197919610052680) (lf 6125057697579801018376) (lf 197919610052680) (lf 197919610052680)) (node (lf 109963243479112) (lf 855771897110446112) (lf 109963243479112) (lf 109963243479112)))) (node (node (node (lf 1122439) (lf 1080990363735162982) (lf 909831590682116158) (lf 1122439)) (node (lf 15503581351) (lf 16644866102) (lf 15503581351) (lf 15503581351)) (node (lf 58829174300739) (lf 1130491477735243802) (lf 58829174300739) (lf 58829174300739)) (node (lf 140204310388927) (lf 6272613637970259607564) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187857) (lf 1080990361923141656) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 136353670496320) (lf 7449468971) (lf 7449468971)) (node (lf 1008919579920498832) (lf 1130525563669954602) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3326247) (lf 7969714097152671875092) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 94565113970732) (lf 48930482233353) (lf 48930482233353)) (node (lf 136352328261812) (lf 136355549708400) (lf 136352328261812) (lf 136352328261812)) (node (lf 1144037465621479582) (lf 6272559592575707807752) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3482023) (lf 8781541974282720559126) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 16644735156) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1130491476527284232) (lf 1613893) (lf 1613893)) (node (lf 69826572574823) (lf 8781397851398063046664) (lf 69826572574823) (lf 69826572574823)) (node (lf 126453166161974) (lf 7305676355290286866468) (lf 126453166161974) (lf 126453166161974))))) (node (node (node (node (lf 548899) (lf 136351925231674) (lf 7305766428382346068006) (lf 548899)) (node (lf 1008911880453079196) (lf 139650057355370) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 1130488178260787212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9372026984762097385646) (lf 999900281473581064) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1400971) (lf 136350984929304) (lf 7969876249829001691198) (lf 1400971)) (node (lf 32438747504683) (lf 864793390150582330) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 104464342564896) (lf 13758980293) (lf 13758980293)) (node (lf 3383707) (lf 828759097855049740) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 1035913683047727132) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 1117019164310814784) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 1130514569895690302) (lf 1777753) (lf 1777753)) (node (lf 3408193) (lf 5903651740395191353366) (lf 3408193) (lf 3408193))) (node (node (lf 120409073868947) (lf 15302230060) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 17047683198) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497681093) (lf 7969669054559328321544) (lf 130307497681093) (lf 130307497681093)) (node (lf 109960491499544) (lf 7305766421785276301338) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1597603) (lf 1736839) (lf 7010555475006696325162) (lf 1597603)) (node (lf 15235113123) (lf 116561117970486) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1130488178797658132) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056419) (lf 8191246156226359771144) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 981890277923356696) (lf 909834883848290372) (lf 7527046280383705464964)) (node (lf 837764100167843978) (lf 1144030866067931194) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 138001058660388) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 999876090070286348) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283283) (lf 9371810766343270563868) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 8486484168583169130568) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 1130522267282505802) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391821) (lf 7969732112650693017622) (lf 3391821) (lf 3391821))) (node (node (lf 88521223348365) (lf 9372026947921477763116) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019321196232862) (lf 139653278580842) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 127008828350631) (lf 6051252706886319079432) (lf 127008828350631) (lf 127008828350631)) (node (lf 94567328563244) (lf 7969786161343779700768) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 13221568645) (lf 17046790270) (lf 891813893100847152) (lf 13221568645)) (node (lf 125905692565637) (lf 14630469686) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 1130494776001740822) (lf 13490512009) (lf 13490512009)) (node (lf 16711876792) (lf 7453151215494289850380) (lf 16711876792) (lf 16711876792))) (node (node (lf 1433745) (lf 868376) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1117019163908161594) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079631) (lf 1130522264866586662) (lf 16175079631) (lf 16175079631)) (node (lf 3178785) (lf 7305604288900155785236) (lf 3178785) (lf 3178785))) (node (node (lf 86871553228934) (lf 136349911695388) (lf 86871553228934) (lf 86871553228934)) (node (lf 101716973625493) (lf 1117024662674341964) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424664121374) (lf 6124949611188743929864) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342697) (lf 999900282413105174) (lf 3342697) (lf 3342697))) (node (node (lf 6375858207) (lf 1144019870549000256) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 16845635616) (lf 5033730115) (lf 5033730115)) (node (lf 16175177957) (lf 7969732104954111623176) (lf 16175177957) (lf 16175177957)) (node (lf 1474571) (lf 882793494874718240) (lf 1474571) (lf 1474571)))) (node (node (node (lf 1122313) (lf 1144040758518464614) (lf 1071961177267748926) (lf 1122313)) (node (lf 11208532105) (lf 136354877718582) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 1130496975293464602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1148555360443678910) (lf 7453205258689818394636) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214731785) (lf 136355548889112) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 139650862661696) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069563076752) (lf 1130507971886301232) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3260715) (lf 6494019607249497178132) (lf 3260715) (lf 3260715))) (node (node (lf 50029725442067) (lf 7379535393577343860780) (lf 50029725442067) (lf 50029725442067)) (node (lf 172627486793754) (lf 14630600794) (lf 172627486793754) (lf 172627486793754)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 6272613645666841002010) (lf 3187075) (lf 3187075))) (node (node (lf 35736342700049) (lf 1867956) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853827) (lf 1130496974085505032) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076833871) (lf 7453250292487068925960) (lf 61030076833871) (lf 61030076833871)) (node (lf 139647305891894) (lf 7305703376888051138596) (lf 139647305891894) (lf 139647305891894))))) (node (node (node (node (lf 1204357) (lf 981890277923356679) (lf 8781505954281794551846) (lf 1204357)) (node (lf 1335331) (lf 864793387331960886) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1130494775330652172) (lf 1630279) (lf 1630279)) (node (lf 202317723713640) (lf 7305766411889671651336) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 42334217805837) (lf 16644472856) (lf 891817186803892286) (lf 42334217805837)) (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1130512368859136032) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260681) (lf 792710507210866700) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 7084387479601361141788) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 1144019866924957760) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 189122443157528) (lf 138001460822078) (lf 189122443157528) (lf 189122443157528)) (node (lf 3547567) (lf 693636812966674454) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 981879283881033772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 9371981937213971415130) (lf 106115691405487) (lf 106115691405487)) (node (lf 129757741859012) (lf 5903651732698609958920) (lf 129757741859012) (lf 129757741859012)) (node (lf 119856096296984) (lf 7305649331493499338784) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1409359877) (lf 14630838362) (lf 855785095679164458) (lf 1409359877)) (node (lf 12148056227) (lf 125357210992694) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 1130496974890811412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 8191264170624869285896) (lf 1859763) (lf 1859763))) (node (node (lf 139271) (lf 116561654906904) (lf 909835983359918150) (lf 139271)) (node (lf 26941055131661) (lf 1026940574290886714) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1130514568150859812) (lf 1958095) (lf 1958095)) (node (lf 3162391) (lf 6272568606372032331796) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283269) (lf 1117004868243521564) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686353) (lf 1035937872572366920) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 1130534361910591562) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342681) (lf 8781397859094644441110) (lf 3342681) (lf 3342681))) (node (node (lf 86321998758028) (lf 14228553782) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926223028256) (lf 1080990361923174502) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846534) (lf 7010483398720960593928) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 918828891312324652) (lf 882806692772347936) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 11074183301) (lf 136354072715354) (lf 7305766433879904206896) (lf 11074183301)) (node (lf 56628003266595) (lf 125358956036150) (lf 56628003266595) (lf 56628003266595)) (node (lf 119310502109321) (lf 1130507970141470742) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056429) (lf 6272568601973985820684) (lf 2056429) (lf 2056429))) (node (node (lf 1695883) (lf 1144034160575987736) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 1144016568390074426) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16175079629) (lf 1130500274902138922) (lf 16175079629) (lf 16175079629)) (node (lf 3293473) (lf 693635713455046676) (lf 3293473) (lf 3293473))) (node (node (lf 13745439023113) (lf 116560313548844) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517749035156) (lf 2031828) (lf 99517749035156) (lf 99517749035156)) (node (lf 140202833862875) (lf 7305541231908302716936) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457387) (lf 7969849206241004863510) (lf 3457387) (lf 3457387))) (node (node (lf 14966595743) (lf 136352865091656) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 16845881406) (lf 14161584323) (lf 14161584323)) (node (lf 15906676909) (lf 6494001586253917896712) (lf 15906676909) (lf 15906676909)) (node (lf 139650057461886) (lf 8781541979780278698016) (lf 139650057461886) (lf 139650057461886)))) (node (node (node (lf 9740205138888510980100) (lf 139654620864638) (lf 1071964475802632260) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 139646433312822) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 1130511268944838682) (lf 120410416455883) (lf 120410416455883)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 8043555121041219354652) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1117012567240949824) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130525564072607792) (lf 14698569923) (lf 14698569923)) (node (lf 3244337) (lf 882806691967041556) (lf 3244337) (lf 3244337))) (node (node (lf 85231410240267290920763402) (lf 9371783753541599313964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769312) (lf 666607518621007880) (lf 193520556769312) (lf 193520556769312)) (node (lf 3383707) (lf 720660609754202138) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919820304) (lf 2031796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1130511267736879112) (lf 125908377182403) (lf 125908377182403)) (node (lf 110621361578709332299202606) (lf 828759097586614280) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 12483387450) (lf 7305793448880598712356) (lf 12483387450) (lf 12483387450)))))) (node (node (node (node (node (lf 286725) (lf 1035930177937129530) (lf 8781415882289246978086) (lf 286725)) (node (lf 123708011454623) (lf 15302295658) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 1130525561388253192) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203907735727) (lf 792708308187611144) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1138699) (lf 125354794778648) (lf 1071965575314260038) (lf 1138699)) (node (lf 101166882275492) (lf 7527136375461634375738) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982156300426) (lf 137999044902938) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3260675) (lf 8781397853597086302220) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 9371720694350722990108) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 9371954901322555981888) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 138001998348358) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391803) (lf 7453376399873705295892) (lf 3391803) (lf 3391803))) (node (node (lf 102815008792731) (lf 1116998272247398444) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227823600260169882) (lf 2031844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958062240) (lf 6272568599774962565128) (lf 123709958062240) (lf 123709958062240)) (node (lf 16644136967) (lf 828755800259641370) (lf 16644136967) (lf 16644136967)))) (node (node (node (lf 1335431) (lf 136352327884864) (lf 909818391173873702) (lf 1335431)) (node (lf 11476967587) (lf 125356808290358) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 108861046964236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175194289) (lf 8781505937789120135176) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017453136196747268) (lf 139646432886808) (lf 999903577860980798) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 918836585679126586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1130525562998865952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244301) (lf 1071957875780075532) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 9371783744745506291740) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 14228717640) (lf 12953460911) (lf 12953460911)) (node (lf 136903762026697) (lf 138001863475268) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227975) (lf 7453205264187376533526) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 8855473077860397006892) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 136354744500320) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 7010456377123196321800) (lf 1892455) (lf 1892455)) (node (lf 16644104216) (lf 6494019613846566944800) (lf 16644104216) (lf 16644104216)))) (node (node (node (lf 4630618117) (lf 1867915) (lf 7453340383171314171946) (lf 4630618117)) (node (lf 11611185285) (lf 136352864206902) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 1130514567077117972) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114783975) (lf 1071931485487693832) (lf 17114783975) (lf 17114783975))) (node (node (lf 647175) (lf 1736728) (lf 1071965570348154950) (lf 647175)) (node (lf 95119232770189) (lf 1008908578226700346) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1130500274633703462) (lf 16040714439) (lf 16040714439)) (node (lf 3326231) (lf 8191029990041315360788) (lf 3326231) (lf 3326231))) (node (node (lf 954862087519248516) (lf 1026943870812553244) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170899) (lf 136353670594636) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 15972810856) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1035930180957028410) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 136355548889194) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 8191075019440519381000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 136350985707564) (lf 1071957877122252832) (lf 136350985707564) (lf 136350985707564)))) (node (node (node (lf 188423) (lf 16644866187) (lf 891809490222497840) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1144037459110920246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 1130525562327777302) (lf 58829174317131) (lf 58829174317131)) (node (lf 210015244632126) (lf 7010456379322219577356) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1695903) (lf 131956697071640) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1026932878112030784) (lf 7449485359) (lf 7449485359)) (node (lf 16174882961) (lf 1130512369530224682) (lf 16174882961) (lf 16174882961)) (node (lf 3227943) (lf 7010483405318030360596) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 864785690750533676) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 16644866260) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202699612319) (lf 5682263782215928414216) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375473) (lf 7969885235038023893014) (lf 3375473) (lf 3375473))) (node (node (lf 14966579351) (lf 15302557876) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1130484879457419272) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574827) (lf 7453232278088559411208) (lf 69826572574827) (lf 69826572574827)) (node (lf 1138742) (lf 1071944679627227168) (lf 1138742) (lf 1138742))))) (node (node (node (node (lf 286731) (lf 102261695397899) (lf 999900283486847014) (lf 286731)) (node (lf 123708011454609) (lf 1080990366486626406) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 81373255860236) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144046262788341934) (lf 891813890416492552) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 614411) (lf 1008900880973791256) (lf 1071978769453793374) (lf 614411)) (node (lf 101166882259080) (lf 8265006138411358617658) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 1130496975696117792) (lf 42336231399437) (lf 42336231399437)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 837755296490635292) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 1144039662563606592) (lf 35737416605713) (lf 35737416605713)) (node (lf 972894631594852500) (lf 138004682702958) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277119) (lf 909808495569223700) (lf 3277119) (lf 3277119))) (node (node (lf 120409073885339) (lf 14228488236) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 139653412798566) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363)) (node (lf 9328574488) (lf 882806692369694746) (lf 9328574488) (lf 9328574488)))) (node (node (node (lf 1597579) (lf 13422878792) (lf 8781623047872106397734) (lf 1597579)) (node (lf 12013854883) (lf 1144016568389681206) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 137998105378828) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 882780300735184904) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 136351924568088) (lf 7969885260326791331908) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 125358554169402) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 1130494776941264932) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 7305793435686459179020) (lf 3211535) (lf 3211535))) (node (node (lf 1243008891726479364) (lf 1026926278626246684) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11879686289) (lf 131954818023496) (lf 11879686289) (lf 11879686289)) (node (lf 136354006204616) (lf 1130525565549002822) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397525) (lf 136350985437228) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287689374) (lf 1144040764491153510) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029808136231) (lf 8191047997842755108872) (lf 61029808136231) (lf 61029808136231)) (node (lf 10470121500) (lf 7010555469509138186272) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9463472261) (lf 1138794) (lf 891806191687614506) (lf 9463472261)) (node (lf 15369281669) (lf 1144026463994478646) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 1130488178931875862) (lf 13490512069) (lf 13490512069)) (node (lf 16712122552) (lf 6272559594774731063308) (lf 16712122552) (lf 16712122552))) (node (node (lf 1187979) (lf 15033171992) (lf 999917871512141912) (lf 1187979)) (node (lf 130304007577765) (lf 1144039662160953402) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174932173) (lf 1130511269750145062) (lf 16174932173) (lf 16174932173)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856673923078) (lf 8855473069064303984668) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101716973740197) (lf 1117012568046256204) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451407) (lf 5682227753418909384712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424615) (lf 882806692101259286) (lf 3424615) (lf 3424615))) (node (node (lf 6375596059) (lf 125357211942976) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 16845471756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076604459) (lf 6272631650169745866760) (lf 61030076604459) (lf 61030076604459)) (node (lf 14228553863) (lf 8781505950983259668512) (lf 14228553863) (lf 14228553863)))) (node (node (node (lf 1237127) (lf 136354878021734) (lf 972881985465417790) (lf 1237127)) (node (lf 1035923583015338118) (lf 139653278580790) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1130493676758532122) (lf 58829979639883) (lf 58829979639883)) (node (lf 140204310257855) (lf 828750301761896460) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1140957193) (lf 136354877718552) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1144030866470584384) (lf 4228243495) (lf 4228243495)) (node (lf 1080977173958426768) (lf 138000118644778) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3162411) (lf 720657311219318804) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 136350985011244) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 139654621462654) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 6493920521460625080328) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3539313) (lf 909809595080851478) (lf 3539313) (lf 3539313))) (node (node (lf 35736342732825) (lf 139652205281406) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953832472922519257092) (lf 1130493675550572552) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856897103) (lf 6494019600652427411464) (lf 62129856897103) (lf 62129856897103)) (node (lf 9060565046) (lf 7969759141945038684196) (lf 9060565046) (lf 9060565046))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144016569262653498) (lf 7969849215037097885734) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 136355549446256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 87970325725196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712428351662) (lf 101164197412872) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1663115) (lf 14228553752) (lf 8191237178713918963774) (lf 1663115)) (node (lf 58827026571307) (lf 8855301948771138011194) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906480331) (lf 1130507970812559392) (lf 15906480331) (lf 15906480331)) (node (lf 3178761) (lf 7010555458514021908492) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 85769020948508) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 9371981922920320254016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287234073) (lf 1130522266477199422) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473729) (lf 828747003898052630) (lf 3473729) (lf 3473729))) (node (node (lf 6862900449933387776138) (lf 131952938975276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 136354744451162) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497681061) (lf 8191029983444245594120) (lf 130307497681061) (lf 130307497681061)) (node (lf 1105944) (lf 855768598575562778) (lf 1105944) (lf 1105944)))) (node (node (node (lf 7158066364012550996100) (lf 1736843) (lf 7305703380186586021930) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 12885426230) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 1130491477332590612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056403) (lf 891787499989942280) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582794) (lf 125357210992664) (lf 972885278631592004) (lf 7527046286980976582794)) (node (lf 837765199679471754) (lf 119859250413626) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695947) (lf 1130507971080994852) (lf 1695947) (lf 1695947)) (node (lf 3326223) (lf 1071933684510949388) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626117) (lf 109961632350236) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 1117012567777820744) (lf 132503030833297) (lf 132503030833297)) (node (lf 190221820584010) (lf 122059347443786) (lf 190221820584010) (lf 190221820584010)) (node (lf 3457357) (lf 828753600967917590) (lf 3457357) (lf 3457357))) (node (node (lf 720662262378037388) (lf 1144050656337707052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 136355549839472) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 6272613635771236352008) (lf 135805726941351) (lf 135805726941351)) (node (lf 837764092583575559) (lf 792721502327144480) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 10000375941) (lf 1035947770123173978) (lf 972878686393663536) (lf 10000375941)) (node (lf 125906229436549) (lf 1867830) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 1130496975025029142) (lf 119310502125705) (lf 119310502125705)) (node (lf 2089211) (lf 666609717644263436) (lf 2089211) (lf 2089211))) (node (node (lf 1695889) (lf 2031640) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 9371981919621785370682) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101173961) (lf 1130525563401519142) (lf 15101173961) (lf 15101173961)) (node (lf 3211553) (lf 7453178241490100633620) (lf 3211553) (lf 3211553))) (node (node (lf 10134634630) (lf 1117024659453116444) (lf 10134634630) (lf 10134634630)) (node (lf 101167217918116) (lf 1144050658485190732) (lf 101167217918116) (lf 101167217918116)) (node (lf 12913288357932668928030) (lf 6272523563778688778248) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3359083) (lf 101165136936982) (lf 3359083) (lf 3359083))) (node (node (lf 10805829787) (lf 116561655791688) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 16845684774) (lf 5033746499) (lf 5033746499)) (node (lf 16175177933) (lf 738665112659066888) (lf 16175177933) (lf 16175177933)) (node (lf 126455917928550) (lf 7453376406470775062560) (lf 126455917928550) (lf 126455917928550)))) (node (node (node (lf 40133852209157) (lf 16644137066) (lf 891820490707484740) (lf 40133852209157)) (node (lf 12416589991) (lf 1144040757645852726) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385855918090) (lf 1130500273828397082) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1148555360443547838) (lf 7969714092754625363980) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3288473609) (lf 139654620758040) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1026940574693539904) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1130511270421233712) (lf 14698586323) (lf 14698586323)) (node (lf 3309867) (lf 7305676346494193844244) (lf 3309867) (lf 3309867))) (node (node (lf 50031738724379) (lf 8043618180232095678508) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 16644784218) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018337) (lf 7453151213295266594824) (lf 53332690018337) (lf 53332690018337)) (node (lf 3219847) (lf 7010483408616565243930) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293657) (lf 15436513382) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 1130500272620437512) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324303) (lf 7969759126551875895304) (lf 69826438324303) (lf 69826438324303)) (node (lf 864793387331960839) (lf 7969786163542802956324) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 1335429) (lf 1035933476740448320) (lf 882796793409601574) (lf 1335429)) (node (lf 2617548835) (lf 918836583665713206) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1130496974353940492) (lf 56630151028807) (lf 56630151028807)) (node (lf 1657386792662138928) (lf 7453340364479616499720) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 80999653353768227677749252) (lf 102258474139672) (lf 8781541996272953114686) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 8265042167208377647162) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871693) (lf 1130514567882424352) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293449) (lf 891813890684928012) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 7527109337371195686940) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 1117024661869035584) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 189121973256216) (lf 130854635290686) (lf 189121973256216) (lf 189121973256216)) (node (lf 3178821) (lf 6493974572352735019030) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539877081226) (lf 1117012565898772524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 1080983764853407834) (lf 106115691405471) (lf 106115691405471)) (node (lf 129757741858980) (lf 6125012661583527231496) (lf 129757741858980) (lf 129757741858980)) (node (lf 123154631229464) (lf 7969732118148251156512) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 972878685991010346) (lf 2483101701)) (node (lf 15369281699) (lf 1035933474257109046) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1130500273425743892) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 909801898499457032) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 13422362648) (lf 8781560015069509140550) (lf 253969)) (node (lf 24741897609229) (lf 8486484160886587736122) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1130525563267301412) (lf 13893198023) (lf 13893198023)) (node (lf 3211543) (lf 6493929535256949604372) (lf 3211543) (lf 3211543))) (node (node (lf 810733704834072708) (lf 123155772080156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607889) (lf 9371981927318366765128) (lf 132504104607889) (lf 132504104607889)) (node (lf 120410684874907) (lf 1130525566756962392) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755))) (node (node (lf 87971467526284) (lf 131953475846198) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926222913568) (lf 136354877751398) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846502) (lf 7231844327605877866504) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 11543863340) (lf 891813892027105312) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13221666949) (lf 1144034161180262490) (lf 7453340386469849055280) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1035947767908483126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564270217) (lf 1130511268676403222) (lf 14564270217) (lf 14564270217)) (node (lf 2048236) (lf 6493929530858903093260) (lf 2048236) (lf 2048236))) (node (node (lf 1302663) (lf 125359358738456) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1117024661466382394) (lf 1433647) (lf 1433647)) (node (lf 15101173905) (lf 138001058709546) (lf 15101173905) (lf 15101173905)) (node (lf 3178789) (lf 6125039689778361270292) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346069) (lf 12081004588) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167217803412) (lf 136354073313370) (lf 101167217803412) (lf 101167217803412)) (node (lf 123710025195679) (lf 7453115184498247565320) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539307) (lf 855766399552307222) (lf 3539307) (lf 3539307))) (node (node (lf 10671579287) (lf 1144024268595511368) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 16845979722) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 828753600028393480) (lf 15906480301) (lf 15906480301)) (node (lf 102263909990454) (lf 909815092638990368) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 9740205143287027277830) (lf 774704900767711256) (lf 909835988728627270) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 136355548889142) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 1130512368456482842) (lf 120410282221763) (lf 120410282221763)) (node (lf 3195139) (lf 7969732107153134878732) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 8264916049926136627228) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 9371927879724791709760) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 11812012080) (lf 14698569875) (lf 14698569875)) (node (lf 3260721) (lf 891813891221798932) (lf 3260721) (lf 3260721))) (node (node (lf 85232590831888008332066826) (lf 7379562415175108132908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004372998078634) (lf 16644833376) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321433) (lf 5682272789415183171592) (lf 15101321433) (lf 15101321433)) (node (lf 3408255) (lf 7010510430214329516058) (lf 3408255) (lf 3408255))) (node (node (lf 87046201075363972919787536) (lf 17047126142) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747322053) (lf 108860778528776) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735783) (lf 7010555456314998652936) (lf 140203907735783) (lf 140203907735783)) (node (lf 981886982408585274) (lf 8191246171619522560036) (lf 981886982408585274) (lf 981886982408585274)))))) (node (node (node (node (node (lf 548869) (lf 1035930178205564986) (lf 855785095410728998) (lf 548869)) (node (lf 106113677893777) (lf 131956697628784) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 9127657480) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203773452495) (lf 8781442887394336833544) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 106507) (lf 136349911056408) (lf 999910180299456586) (lf 106507)) (node (lf 96768164659336) (lf 954868686601584698) (lf 96768164659336) (lf 96768164659336)) (node (lf 981896882577490058) (lf 1130534358689366042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3285391) (lf 828755799320117260) (lf 3285391) (lf 3285391))) (node (node (lf 11879587985) (lf 12080873500) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1035953271506518080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 138002266783818) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473723) (lf 7969885233938512265236) (lf 3473723) (lf 3473723))) (node (node (lf 120407194837147) (lf 9371810775139363586092) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 17047519358) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 6493929528659879837704) (lf 15504023779) (lf 15504023779)) (node (lf 85770966892568) (lf 7010555466210603302938) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1597575) (lf 1144019866924613639) (lf 8781559997477323096102) (lf 1597575)) (node (lf 12013838499) (lf 1035930175722176566) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1130512367516958732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177905) (lf 7305793433487435923464) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293082253) (lf 864793387331960856) (lf 8781650082664010203198) (lf 95118293082253)) (node (lf 102816082665643) (lf 1117004870256787514) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 10738270240) (lf 1695823) (lf 1695823)) (node (lf 3260685) (lf 7969849200743446724620) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 7379562406379015110684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 119860189937736) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930377) (lf 1130534361507938372) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260743) (lf 7969714098252183502870) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 1117019162968637484) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 126459138883686) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029942616135) (lf 7305604282303086018568) (lf 61029942616135) (lf 61029942616135)) (node (lf 16644136984) (lf 7010528447911373914144) (lf 16644136984) (lf 16644136984)))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 855777394668585002) (lf 2483200005)) (node (lf 15369347237) (lf 1144024264971190326) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 1130525562193559572) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654621749478) (lf 5534689831825006821388) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 385055) (lf 15302557720) (lf 972888577166475338) (lf 385055)) (node (lf 130303739125925) (lf 9371954898024021098554) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 12349390886) (lf 16040845519) (lf 16040845519)) (node (lf 3162395) (lf 675621314945531924) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 8855446047466539712540) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 15302492236) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 138004682096744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342687) (lf 7969786155846221561878) (lf 3342687) (lf 3342687))) (node (node (lf 6375612447) (lf 136351925567546) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272048) (lf 139654620758122) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129454243913) (lf 720650714149552136) (lf 62129454243913) (lf 62129454243913)) (node (lf 1144008872681259052) (lf 7305766425083811184672) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 319495) (lf 126453166194790) (lf 972874283515314224) (lf 319495)) (node (lf 11745419427) (lf 126459138850870) (lf 11745419427) (lf 11745419427)) (node (lf 50032947060803) (lf 137998776467478) (lf 50032947060803) (lf 50032947060803)) (node (lf 210015244501054) (lf 7305604284502109274124) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1695919) (lf 16644866072) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1117004870659440704) (lf 3154468903) (lf 3154468903)) (node (lf 16175079569) (lf 1130514568553513002) (lf 16175079569) (lf 16175079569)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 981879282806997036) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622837) (lf 136354878619750) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479630) (lf 5903624711100845686792) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408241) (lf 8191246163922941165590) (lf 3408241) (lf 3408241))) (node (node (lf 14966841503) (lf 126458065748070) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929871) (lf 8191102041038283653128) (lf 62129856929871) (lf 62129856929871)) (node (lf 119856096297014) (lf 828755800930730020) (lf 119856096297014) (lf 119856096297014))))) (node (node (node (node (lf 286739) (lf 102263910383674) (lf 101166210678822) (lf 286739)) (node (lf 864779649745649808) (lf 136354878357606) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080995317645164718) (lf 909828288926007304) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 125355868651544) (lf 130854232637544) (lf 1155211)) (node (lf 1400875) (lf 1026926280639512634) (lf 1400875) (lf 1400875)) (node (lf 182524098199620) (lf 1130500274231050272) (lf 182524098199620) (lf 182524098199620)) (node (lf 3482023) (lf 7969759128750899150860) (lf 3482023) (lf 3482023))) (node (node (lf 1543675923) (lf 864776894657511452) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 1035933474525855808) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112082825364) (lf 1130511271360757822) (lf 117112082825364) (lf 117112082825364)) (node (lf 3350935) (lf 972858890352525332) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776339) (lf 125358554054700) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356211759) (lf 2031722) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 102263909990424) (lf 891813891624452122) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1335443) (lf 981894679258415176) (lf 8781650069469870669862) (lf 1335443)) (node (lf 15235080355) (lf 900825483422728246) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130534357749841932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 1144016568389681176) (lf 8191246189211708604484) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 116560715661370) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1130496975964553252) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 882782499758440460) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 8855301932278463594524) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 16644636744) (lf 16174686381) (lf 16174686381)) (node (lf 136354476007624) (lf 138001997692998) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260747) (lf 6493992586751244533782) (lf 3260747) (lf 3260747))) (node (node (lf 88521223397517) (lf 1144008871808679980) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588751483038) (lf 131956697071722) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1612349146718330918) (lf 693629116385280008) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 125354795687964) (lf 7305703374689027883040) (lf 125354795687964) (lf 125354795687964)))) (node (node (node (lf 10000343173) (lf 2031751) (lf 8781541985277836836906) (lf 10000343173)) (node (lf 99517413499013) (lf 16644735030) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125765) (lf 1130491477466808342) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905708208312) (lf 7010429357724455305228) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1187975) (lf 1867800) (lf 1071975465952804952) (lf 1187975)) (node (lf 130304007577741) (lf 1035930175990972474) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101190345) (lf 1130512369261789222) (lf 15101190345) (lf 15101190345)) (node (lf 3375389) (lf 828747003763834900) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856606773254) (lf 1117019161894895644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973740181) (lf 8855473095452583051340) (lf 101716973740181) (lf 101716973740181)) (node (lf 12913153249393756454942) (lf 5903588682303826657288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178857) (lf 891813891356016662) (lf 3178857) (lf 3178857))) (node (node (lf 4228112407) (lf 1080969475765698624) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 16845553686) (lf 106115221553312) (lf 106115221553312)) (node (lf 199018987479114) (lf 6493992579054663139336) (lf 199018987479114) (lf 199018987479114)) (node (lf 14228553867) (lf 7305793446681575456800) (lf 14228553867) (lf 14228553867)))) (node (node (node (lf 1368199) (lf 1144040758250029158) (lf 999903583229689918) (lf 1368199)) (node (lf 11879637157) (lf 126450951569462) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 1130494776270176282) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203773386943) (lf 7010483400919983849484) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214731789) (lf 131948912394264) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 15302393920) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069697327248) (lf 1130534359763107882) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3195179) (lf 6272631656766815633428) (lf 3195179) (lf 3195179))) (node (node (lf 32437673631771) (lf 1144008871808253996) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 15302606938) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621381278) (lf 828743704423596040) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3252619) (lf 972859989864153110) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777241) (lf 14631207002) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459205866317692932) (lf 91268592222216) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 69826572574799) (lf 7010528434717234380808) (lf 69826572574799) (lf 69826572574799)) (node (lf 16644137014) (lf 765702103586127908) (lf 16644137014) (lf 16644137014))))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 8191210143922015158310) (lf 1106053)) (node (lf 1008911880453079184) (lf 1144046258828066928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 1130491476795719692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 1071957875511640072) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1474584) (lf 7969885257028256448574) (lf 1155085)) (node (lf 32438613270563) (lf 1116998273186922554) (lf 32438613270563) (lf 32438613270563)) (node (lf 13758980237) (lf 1130511269347491872) (lf 13758980237) (lf 13758980237)) (node (lf 3211529) (lf 7305703363693911605260) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 136349911269404) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1080969471202246720) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 189122443157576) (lf 122058542137406) (lf 189122443157576) (lf 189122443157576)) (node (lf 3506497) (lf 7010456384819777716246) (lf 3506497) (lf 3506497))) (node (node (lf 8043492070650799079562) (lf 16644407340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608856825886) (lf 1035947768177016922) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 125909316706469) (lf 675614717875765256) (lf 125909316706469) (lf 125909316706469)) (node (lf 196619) (lf 891797395594592282) (lf 196619) (lf 196619)))) (node (node (node (lf 1089541) (lf 16644735111) (lf 7969786166841337839658) (lf 1089541)) (node (lf 1315075282931302404) (lf 981890277923356726) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 8781541966586139164680) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 136352327270424) (lf 999906876395864132) (lf 7527046286980775231620)) (node (lf 1417261) (lf 16644522042) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 1130511269615927332) (lf 1695943) (lf 1695943)) (node (lf 3195157) (lf 5682272796012252938260) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670533) (lf 8043681221830785957916) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460881) (lf 9371954905720602493000) (lf 12953460881) (lf 12953460881)) (node (lf 190221820583962) (lf 1130525565817438282) (lf 190221820583962) (lf 190221820583962)) (node (lf 3178841) (lf 7305658333195195957270) (lf 3178841) (lf 3178841))) (node (node (lf 87971467575444) (lf 102266661453878) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356162593) (lf 1144046262049292400) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 6493974564656153624584) (lf 131407143297191) (lf 131407143297191)) (node (lf 837764098019508268) (lf 8781442900588476366880) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 11074117765) (lf 119855827992666) (lf 999900284157935664) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 868406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 1130500273559961622) (lf 14564270277) (lf 14564270277)) (node (lf 2056411) (lf 5682272791614206427148) (lf 2056411) (lf 2056411))) (node (node (lf 1302667) (lf 17046683672) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 1080966172667363386) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174915785) (lf 137999850209318) (lf 16174915785) (lf 16174915785)) (node (lf 3244321) (lf 7969687075554907602964) (lf 3244321) (lf 3244321))) (node (node (lf 10604437638) (lf 1144050655263965212) (lf 10604437638) (lf 10604437638)) (node (lf 101167217918100) (lf 15034122336) (lf 101167217918100) (lf 101167217918100)) (node (lf 12913288357382577569822) (lf 6493884492663606050824) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391851) (lf 1071957876451164182) (lf 3391851) (lf 3391851))) (node (node (lf 10805829783) (lf 13423247432) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 16845717546) (lf 13356277955) (lf 13356277955)) (node (lf 16175177901) (lf 8781388844198808289288) (lf 16175177901) (lf 16175177901)) (node (lf 12080734314) (lf 8191246169420499304480) (lf 12080734314) (lf 12080734314)))) (node (node (node (lf 9739988966106397196292) (lf 139647305891946) (lf 909834889216999492) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 131948912394294) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 138001058578458) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1148555359906676926) (lf 720652913172807692) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3288604689) (lf 7084324429206577840156) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 981890278997311552) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 3178801) (lf 7010555462912068419604) (lf 3178801) (lf 3178801))) (node (node (lf 50031738740763) (lf 837764095804915756) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627285327898) (lf 139652607492186) (lf 172627285327898) (lf 172627285327898)) (node (lf 1585320401457315872) (lf 7969660047360073564168) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3416479) (lf 7305631313796454940698) (lf 3416479) (lf 3416479))) (node (node (lf 87045020344130017658339344) (lf 1474666) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 138001058430984) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324271) (lf 8191120055436793167880) (lf 69826438324271) (lf 69826438324271)) (node (lf 864793387331960843) (lf 792723701350400036) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 1597573) (lf 105560230330375) (lf 7453376409769309945894) (lf 1597573)) (node (lf 2885984291) (lf 12482723894) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 1130500272888872972) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 202317723713584) (lf 7969849198544423469064) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000833945388945089052676) (lf 105557411676184) (lf 7969903271426765963326) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 900822187169611834) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906480325) (lf 118757993938976) (lf 15906480325) (lf 15906480325)) (node (lf 3326217) (lf 972878683977744396) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 8043618171436002656284) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 9372026958916594040896) (lf 11879702701) (lf 11879702701)) (node (lf 1549291054346862616) (lf 1130534361105285182) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3195205) (lf 828750302432985110) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 1026943871886295084) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 1144034160576118874) (lf 140200686117051) (lf 140200686117051)) (node (lf 125909249589412) (lf 6272586614173472079880) (lf 125909249589412) (lf 125909249589412)) (node (lf 15301017607) (lf 738678306798600224) (lf 15301017607) (lf 15301017607)))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 999900283755282474) (lf 4630585349)) (node (lf 125905692565667) (lf 105560230330422) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 138001058529300) (lf 57730333745223) (lf 57730333745223)) (node (lf 1126035161941164210) (lf 8191327221019652587528) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 385041) (lf 136352864206872) (lf 8191327255104513048646) (lf 385041)) (node (lf 26941055082509) (lf 981886980462428218) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 137999715991588) (lf 14966972619) (lf 14966972619)) (node (lf 3227927) (lf 828744804740546580) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 16644276252) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855301943827497320592) (lf 136352864485448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331868874) (lf 1130534362850115672) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490139) (lf 7305676347593705472022) (lf 3490139) (lf 3490139))) (node (node (lf 1302559) (lf 139650057355318) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1117024664419172454) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071983720075411622) (lf 7305631303900850290696) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 981879286095626284) (lf 972878685319921696) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 13221798021) (lf 1144034161448697946) (lf 7969849220534656024624) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 119853881704502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 1130512368188047382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2089087) (lf 7969669056758351577100) (lf 2089087) (lf 2089087))) (node (node (lf 1433735) (lf 136354475016216) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 9372026955618059157562) (lf 3288719403) (lf 3288719403)) (node (lf 16174915729) (lf 104465013653546) (lf 16174915729) (lf 16174915729)) (node (lf 3227941) (lf 6272613642368306118676) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768329) (lf 1035926881885274156) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 125359359688800) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 7969624018563054534664) (lf 140202833862863) (lf 140202833862863)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 136353133527116) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 16846143582) (lf 13624729795) (lf 13624729795)) (node (lf 1080994217999302828) (lf 7010510420318724866056) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 105557411676171) (lf 8191327234213792120864) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 13490004101) (lf 116558701756440) (lf 972886383511928902) (lf 13490004101)) (node (lf 12416491657) (lf 1144046255204073526) (lf 12416491657) (lf 12416491657)) (node (lf 120410416439491) (lf 1130514567479771162) (lf 120410416439491) (lf 120410416439491)) (node (lf 3219847) (lf 738667311682322444) (lf 3219847) (lf 3219847))) (node (node (lf 1187981) (lf 774704904928591900) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 1026943873228472384) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 138000521297968) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309873) (lf 972878684514615316) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897477251082) (lf 8043645201829859950636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004372998078618) (lf 15436906598) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 5903633718300100444168) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473791) (lf 7305658335394219212826) (lf 3473791) (lf 3473791))) (node (node (lf 87046201075363972785569808) (lf 125359359426656) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840344261) (lf 1130512367248523272) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507192058063) (lf 7305703361494888349704) (lf 132507192058063) (lf 132507192058063)) (node (lf 981886982677020730) (lf 891802893152731172) (lf 981886982677020730) (lf 981886982677020730)))))))
set_option maxRecDepth 524288 in
private def p41685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46bc643805722ba023c05882df01160adc32c865507560ed418a86f70cf6128424b86790dda349c69d829f007e0f4c0b88014a2f7195c32a917522c645ea8cbc1af235d45e68bc9197237e302a8cbc6c7017a0b1467791870602336411080df0596340416f808b0cb219541d583b5232d46fe13f8d0c8d8f1b1c06b91be8d8f30bc05e91bb236632ac07780870cb61b1c67782d9237e079c0f181df1a8631a464391c302be47028e1c06522c6456c8d080cb05ce09bc66c51bf817a46ec17b86590caa46fa8e0c27d181546fe8c683aea37b1dd436446c7985e02f48dd91b3195603bc8ad82f7010e0adc32c86570caa0b0415a8cc1005e00cc021919d190e068c04e86a10cf61b1c8de83af01ca079c0f184891a8631a469d81130a6605f28dec0bd231a46ee32d865905ae0b6c04982fd236d46e616d91b7844a0ad28dac4bf0ae11cbe3b987208d0f1dd4356400b82fa1b24366867f0d0e1ab439780cb001611c28d9c1d90cb2195417b83c3075d02f605e8d0ca363044c032808b0cb2195c32a91a101960a4c14a8adb02f62afc363854b0cf61b4c0fc51a1822601948d051af8cb2195c8d3c0910331459e8b381a3011e30ba8cdc3b305ee0f3a05ed18b19de196432a80bd00d6037406f8c0b075e46a41df8cab234e340205ec6590caa466c8d480bd1a0246b61df83aaa35719ec34a8076a353196432a81d907820eba05ed18b19de02f415c8cc1233632ac13f8c0b234f018c07b915b05be022c8c381e703c6077c6a18c69190e458c0af91a58226468e06591a18d5e467e34186bf029546760ef9156a33702f48c58cef0116196432a80d301b2038c16e830105ee3364680822105720aec6608c2f00ae02bc0cf83ab076a0f04655919704fe302a8cbd19702ca057c6248c69233304540a8519781ee456c03381f70da61b5c33d86830d561b8434c80cb04be01f403b85a5083a00fc69890ef1a4d465612e91938d821d7c3735191829201dc35d87730d291ade36a87750d6d463e2458470933319544cc518d877e34328c5c65922fb024c8be5189892e12128c3c659230b19541d95111812a44424c9c6c30442097434586e8817b02f44c951838efa1d5e3bb8756a3031ba4065868b0d6545fe32c8655075545b632c865722d945f617e82b0a2f743b46a15179995634348bbc6590caa45a61e083aaa2b706fc32c86570382070c6438c69012245b247dc22104b905be2b88d42817b196432b865507560ed48ae916901b2038c07382dd06020bdc17e8cd91a0233bc03382210116456c05e83150dee19ec376829f22ee350c2b69179190e05dc0e0816f1956082c47d51798cb2195c0cc819d0416047465581c318d145de32c865703a207346348c8722db04740ce515b876a196c32b86550c6645b465590ed1a86458c8ba80f101ea30bc605915b016612842cd5175862a45ce06591718dee45be3b986aaa2db196432b865501ee0c5437b86fd0cf61a1c35586d90196458c6a1856d0ae607ec0cf91670332321a8b4d15d0cb2195432d86570c660ecc06b80e5037e079c0f181df03b2350c6348c87022645a469d848922d70f642cd5169990e32ac8b391630112195c29988fb02fa06e40db86cd00aa02cc343848b0e5e11c41e984a11a4d459e0cf81a103463124617916580aa02ba8b1c657095e12ac8b0cd31226234ea8afc6590caa037406f83b2a2bb196432a80d10ed3034c1d9468f8d1e1da28adc65b0c66014402985a0a2b3092c89751578cb2195c8aac0910339454e2618570875b18cc31585bc87570eb407183aaa2a3196432a83050c2a03941d74f6b8bfa19ca1fec3fd0a1108be116822f0c7d3cde7b58f370b523da28a7c641229b0da4326514b8a4a192a0d4c1750351223e08482148e2f07d4447471181ce15ba349c6930e211a463a486910e2e0eea8a4c6930e220eea380c7110ef61c028a3c6550c8219ca8a2c109079d0cf632c837f07020d1c1574329867a0ca40745143805e00c42c85141840e02a40dc513f8c66197289ec2fb055d44ee31687798a46192a279c7790ef61d92274c4e901aa13ca89cc01b0062104289bc37f0706024c11282fd055d44d61cf837ea2670d4408c813ca1eb0f7c87a5131812a12f41ef8488a25f0d8c1aa512d822a04f2895c31722531b84893c7730ded0e0e32c8382a24b034406a8568a247195432e512181aa0394108511f80e210b288ec06b0202020a88dc75f0d8144661a08354a22f036c0708034a22b089c114863ea22701c425e842ca22312fc244510f8c82159a886c3530279442e038864b0c8610d2884c06b0212441e22e8082a20b131c0745103823613fa880c4b903b615a2328c6430ca115e62a58578a1ff0404035845b01051d06298865521da43ca10cc7730e81084e10c80d1042543f62938652a1f712e427850f98caa196456d50f785f2184a87ac095097a1202879cc010a663012878c24b0b45439e04a83d921cd43be25b856b80e211341eb842e8acf15ac0728566a1db076c2c084b90ad943ae03584b708a610ba874c06b020a116404150e7892612d424050e5896e114c21650e384aa090401a50e185fe0ac286fc63521bb177432e50db899e138c07450d98ef61de286bc125032d435627b84f9006917a62f385e90195434e1c48370a14f429c84c85ad202d434611582fb04d9) (ReplayFast.packedGroup 6 0x489403d825f0d2a004c33d8721084145b625a916c8e5712b42588d288d1b1cac065868d0d69489637086e90cf61a2c34a872923b5488e34192218d5e032a90fc0cb0d561abc33d86830d2a1c948edd1db00f5487617e8cdca437078c8c3521980ce01a4667521584be482610d82b4a3ab088412f404b809647260f1918980da055a8b6c08f0cae4622025d16d00962fd407991d5191d02e60d9820e8097002c05e9209009647248b680eb19e201346628cdb011e196c319862b04fe16f467f859d05aa16a405c80b2a4230a6456840b9892e33e42e68ba68097315c8b680eb0172482405e92070016331417786330c56038c07281df03b231d4647811301e62fd48f6827f0b7a33fc2d4804aa3db196432a91ec8097013404780670cb61964658821d04be1b8c374867f0d1619f4394921100660f4415a801505aa012c05984a119e9484632b848921d633e467b920b87aa109a8b6d209011e02f4903800b198a0bbc033865922da038c0df81df18ea022406586af0d061b9467f85a904be086c11082b519b545b6904808f0016331405e92152392336c8c380e7242245b4905521184420bbc0339211136631d490382ef00ce1b9434186af019607344d58cfaa393196432a91c8a42b1964044808b18ea336c8ab82fd242700bc15a520ba40e0bbc03386590caa032c35786830dca0ecc17e8cdb044248428eac6590caa482c1d5516d811e45b48ea920da32e323a904c0bd240e002c66282ef00ce196432b86552376307c8c5808719b60eac90692132412032c1d980d901ce45b4647921518ae47540e891af19f6485e105856ca2db07040e18c7522da315a90ac6570caa26cc63a81cd0ae233ea909c22105de019c35786830dca484612f920f8b5233fa906c6590caa0eac60f80ef191e482e1e08cf0a413021c0df81d9019603bc64752078cae12b4258920599f244c467b520381d200a40a951b18b9a0f542998476936702448b649ab8cae19542b8400b8cb21954180800b134b06fc1d940c58caa26944d989aa801702f48d8800b0602196432a80c5240307641d949b38be226ca062c6590caa47b4175808b2376462c18086590caa09c413c83ab07660ed40f381e3018a48048ad8c17182230644cd8be2a403323c6588bf51336315a8adc08b057603c400440c58cae031425684b30962456c8ffd1311a5946c600591bb23160c0405e86590caa46c41d951fd8d7e05228fdc6570caa12cc8768ceaa3f30434089919d18e547de63e913118fd47d603b8003029147868f080caa3e7027418a86a323e31dd437c51ef812a478e25a80e88017002c13886590caa478c0ec91ed879e0eaa8f5d1e7019547a63b786be9623195458f8b170be22c428f3c6bf23cb1dbc35751e38602461a8f0c6b30632477e34586fea3bb477464181d1189947760e481cd18c9476e003842080130b9432b831522ea1bdc004806500d219ec62a8c5f0dda44c415091d98b9a31828ebc089011631ca005c3010cb2195400583b2a3ab31d40e48c56a3a731cc0e48c54a39f473c65951d1811e06cc8b251cf857233728e6c7730d75002e180808f0d8e02f40df81e703c6077c0ec91b101160bac0058cb118a231b46448cbd01ee12cc8d2815f196609e45f6516f811e067c0d080af00aa30da005c0bd0602023c36391b105d6022c0ec81e303ce06fc0058c8f18ae33ec259899b22de2fd28d2c065234945be13c8cf09337019401e80f302be02ee03b80cb22de1a52005c0bd0602023c363800b2362087c175808b03b2077c0f181e7037e039432d82d500de196432b86550c6618ac15c80bb075609b41da83150b761bdc898867b0dda0a842e68c6100ca456a05dc08f0cae02ec07b899b231232728d8c1d903be078c0f381bf19b631cc62a8ceb191a0b940448065096603dc06586ab0cf61bdc17286590caa0eac1da831b231b186467651798ebe1b324cdc2eb0116195c25685cd13360a84377867f0d5a032c07b8c6b0a663292005c02f233a00cc00e865b0602023c36382d5017a196432b865504d20eac8ae83b3076a02cc05780e5037e079c0f181d90916067c24483cf04f218a4005917918ae31446268c6118ca0ae42e68533133545e632a806522b617348bc89af135617ac4d151798b9a12b432b9179057231b465e8cbf0a6618645ce5179991e31d45fa8cfb02be03cc8d8400b8016315265bccb717da10f465c515b85d6022c67c8cbb193a34dc15c80f7096645d2005cc8d19b631cc6758ce701ee0b940448113096614cc00546c78cb2473205ec65b0cb202f4363808f22f2456c180918d05aa473611582b4a397087c04584a1092e349c69d804b07a600528e3c5a5084d46b632c86552359456e8bc80bd0cb6196432a91c7037e456c65591b305aa472617e83b2a38f471c680918d8cb219548c683aaa38f45e466c86c7011e02f415b865b0cb20c2416a82fd056a00bc8ce8c870112471c8e280f7195646a468651c78cb20bf4363808f056a00948ae84a722c603a40f38d42a38b0b8403386590caa47048ba5179a2f206fc36380bd058a33bc04582cb1a020b7c0f38d4322c6078c634806503b232ac07b80cb0d5619ec37b82b7062a470e32c865523830ed41d551798cb219548bc91bf86020eca8bcc6c7017a0b2c68091bf181603d41628cef19b208840339179033e)) (q (ReplayFast.packedGroup 6 0x17149278c530d06196c32c83b50782322c0e180090c52335c14c86190b4e2b42062c6572262333c2588c530cb219548f683ab03b249641da80e705fa485c661915b249902e68e480bd00960b9432c86570caa019c05c915f23da0eac8ae925901b2039c17e80c52262122400f803107a20f648ce886918be317462a84b10b5a4754374868b0e52108421b843d01062f9a434c65722620ed466e8d0518ee12c40e4915b22da3082062c0b90cfe341a05cc0670d0619fc8e480bd00960b94005865b0c6618ac062827f0c5216f405c8c61180234e430c85a911d6057c64e91a905fa339c90889a8817309fc32b9131249602e44d1916d237519ee3bd87028173195c898924b23ba2eec17280b90c3248b414c8cec8173019c32a8bc110d223ac90885f517e6339462a8ced169e056c2218c8d1876489c0ec91a90782307406980b8818b1a0c33f804b001602f432d86330c5618a42de80c5197632fc8ee86190b520b54657921113450316319865b0b3a49ac33d91dd05aa031430c85e319da0ae44d140c5818a0ae467285ad1751477604a86590cae19548ee467b843a019c172865b24ae34e4932825f1346186437082d50cf60bf437b9259062e03dc64e526b8cae44c469c86190b522ea2932c2b70572462c6735263821248762c18216977703d4078916d17c525368ce8c6e8d07196432a83ab0cfe472432c86570caa1a0c4a68c6118aa02548ee494d8d0619fc025800b017a196432b86550c6618ac4a68095226217145dd8cc323bb0bf415a80330912474e07283b29777474c90e8bbaa3a7195c898809500ca0b941e08bbb01ce0bf42448ce5191a00c41e884b10b5a03dc0e1919d084e1c948eb92229777195c89880950cb219541d980e5091200cc15a8ce50b5a2e224a6c6590caa339c668809305fa0ac415a9259056e00bc64e919d01ee070c63f83b30112079c8e284b31a6d1a0e33f86831a0e472434191ed24b2039c06c83b5017a012c32b84890062467432b9131051e19548b690ed23ba25348b48d2d0966456a4a6c28f0962456c6104683811619fc8e4804b001602f432d86570c6618ac1e086290b7a2eec9329263129a070c69c80f70d0644c42588d2ea2d3195c04a9131090a125c6134bbb8cae334466b91310c32333c2d38bba91df03dc07a8bea8cff012c00580bd11de45a433f85cd23a603dc8bf83c11299474e05e867f0b9a49ac8b488ef095a023402582e500161a0c0df81c30392474c15d894d0782196c319862b0c5216f4587830f177616a4616919719092c3e32a8b0f162217ac58d51d38442196432a82a10dda19ec37b91c10629253632d86330c5618a42de926319511a0e03382e50cb2195406586ab0d5e19ec34186f70dca47541d583b506c60c6c2f58a128cff49ac8b488ef00ce02f4256808d00960b944a6918b24de19fc64681c301961abc34186e5169e2fcc13f8ced195e16a410e825e969f019c0e180cb0d5e1a0c37286ab0cf61a540af8077000a33b42d4825e8cff02f402591c9011a12b4477916924d625349378b4f231647e403382e50016196c319862b03b246a41e080d301ce083c0cf867f232e06b460e8c3b057e32bc13f86290b7a33b45f986190b52056c475467f811a195c32a91d318e6032c356867f0d9205f4299857119d549be8c580eb01ee03d40788c8d17e630740ec83c100d60134041808f016645de26a8216969f462c5a781c322ee32325a7c06705ca46348b9494da4d645a44778067017a12b404691c900960b9432d82b72376253416a827f19da2fcc30c80f522e606fc0e191d3232e32324a6d1bb011e0adc93588ef017a12b4046804b0016196c32c86570c6618ac17e82b524b200bc8ce926d238a03dc63586290b7a32a430c85a9173225345dd8469015a2d3a936c1c3039231aa935c8ef017a12b404691c90096002c32c926b18aa024c17e82b1056a496415b802f189e467407b8c4d03824712935c5cd24c949a63779267a3e20c5a932c65b0c6618ac31485bd18ce498e30c85a9177545a68e48c5923da496407381d90cb219541d592630392074432b865518ee45a46845263a39247b492c82fd0cb219541d583b503b202f4256804b0cae33742e6915b1842465c63b90ed1a1249862998b72a4bf0ae460c525d809e447253bc65514f629dc2f58a6e91df002c4778cc8a4b700ec03b52178cae19540e481d118de33548b4d217235d23be00586590caa23bc8b48c8a91df02f4005804b2392496c66185cd18a60194256808d05ca196c07b81c30c52335c30c9173057232b413f8bf102be23ba92dcc5300ca12b404682e50cb2024c17e82b1056a0adc017919d18de072492c8c8b01ee45cc30c8cd6a4b3196432a9200a4af33442d68d28a4ab1dd43515173a2e60c5a929cccf24a3169c66b524f81e249368b68c1aa49716b42d48d2ea493195c6378c7f0b5a44c463e524781fe491602b80aea487022c033822123aa0a8437192418eea1bba91fc5bd172d48f6026923b88a6020a8f2d1e50dc948e610583cea46f130c4d552118cb248445dd52358bca2e6a4d4ccd11802475407a912a934719544d189a90bca0312919c1c10346032c04f92318d561dcc350522f811e0134057522d8cb2195456a85e5159d253632c865717322b440ba894ca45701b40419229809a013c0dd52278072) (q (ReplayFast.packedGroup 6 0x203651f880d21f11fb6404804b18f225ac4058c7505c6196c4d283c70fda31cc8eb8a7b05aa31bc13f822117d20a8407a8a5f8dda449c18a47ed9016012c63c89a507960f1c1b187ed0caa0bfc6438a130cae195452f49a58cb2269252fc66121da320a3f6c04b18f2202c404921b18de2b243f68a5f0795486e53186c714f731e432d896b05aa09c463b496b8caa19644b589768fdb20244058a6300962b241da83c707960da43f64a638cb6024c04782d70f85297e32b865503ae076c1028c4d19060d7c53d8a5f0a96298a3f6c80b18ea012c63c82e31012195c32a921b0fda29ec4d786e10ee61bdc18a80eb01d212ec8768c870cc2320a90dd201009631e432a8393178d480632c8ad89593012c63c865915922b5e95090f89593012c51f8c78935f019c32c88fb04ba482463949a5947e2a4a025c6550cb20eac4058809009631d44d780b9250e195432c83b5134a31bc1708067250e195c8c391a901ca06fc0f38c6b24f6320c07b913118fe02342559174935f0c748dd808f250e196c363920104e20b52405c8091016012c404880b0caa19641d583bf18ed202e405865517b628fc195896b935e0e4c4b54a3f8caa28fc1c48393163528fe32a8a7b071a28fa349c3b90d261c0a405c65921f225dc195831f1526202c56b9298958b16f42e084c50c21202e32c8655075e077c56248099016012c4058809251e2b1663b91b318d64a1c32c828124364a7c455480b90124a3c319865b0cb2202c5648c76901743e432c8ad71452202c9458a9290171964405880f0cae2afc87c83c9064a0cdc0ea819901d2082c562854b0972342256bc6330cb61964564c27b0b3a2b22404d28f21f219649528ad7101233cc94892a1901a2a4a948c2b7252a336c4d98c5719e64ab432c83cb14520754948835f04e23312404d2ad0cb22024549836915b1202695690f90cb22024406c39114512026186830b056e4a544d98659101a202462d8ce125420ae415d8ccb196a308c110827f25060a945fc8c410de24a240ad876f0d3201da956d0f90cb20f1c549929994524a2e1c88d0295af31dc63a928f254a31e432c880f21f20adc32b86552516034c07180e7253231b415c82bf18e6304c15982ff003a321c05980af0cc2320c2b684db15ae0c3c54992ab84160f2a94cd28f254a31e463a928b0cb2203c15b827104fe2fa407a929918de039c63c8c7505c61964406880921f21954639830704424aa615286f10dde1dbc3ba86e50df223ec8ea83910b4a4a9e18d86170c154a2e1718659251e2034407880921f20adc32a82b118e60ae49458c6d17d209c407a8c6f190a088415286f10dde1dbc3ba86e50df223ec8ea83910b4a16a418d8c870c2e1832952c2b70cb2462c943804b18e631dc8d4921b251622ac635929f989a057c5f4528fa51e4a7c5e852a39a064a861388275196a0ae4679529f80962f6a94ed1691a254a6e68984ad1a3d4a56048865925294a6611282b2a52f077c1d9529585660ac401780e322ad4a4e224803f00f54a3e32a8a5707260e249478b1aa5230a3c1e29197169e307c15e8cb0a51f1954315928f0c9a2f1a947c65506d22f1a946c1d5232d4a2e140827f18ea0ae463649b383ba26ca941c0910cae196494152898122195c32c80390076308c6209283822e06c40cd404ba50e195432c81df2506012c1d75287860a4a1617b80b88097077c32a865900960c941d9404b83be012c1829186a507077c32a8659061202e418283b2a5030e4c1b951d181f6474293fc4a1016549f663985cd18fd43ce8798be8863b0c74900527b8c6618ac32a92798b821852939c4bb01d149c616f82e11985480618480b9060a195432c917f134b48041e7431da3160c2432a8659134a02e418291a92436461c07281bf03be079c30a861123ae185c93882790b6e23bc1d583b5063a1bec3b7869924f231545f38c4f18ca0b7c031927322e549e6477806524ea32346528c9b05be12bc8b9527580ca49dc16f917324e634b460292751a8149de0328bf319da339493ac15f088601f2939c4af09562ffc9278d28a4e3195c319862b18a6330c6458cd50b82019416f80f7226245cc2558cd08d0712bc2558682a4df03e4917526d822e46728b2c0d101ae4592607d26d24de303c0d08c12a4df069c0d18c32a4db30d463581a5182d44ae07b8c16934b49b403589a524ca0c148d48259231618cc3158655230e44ac06880e501e203dc30a8c17247b48f42e04c37986e0564628526d934a499418291a9231623bc895c30505c2096403386330c5619548c380e503ce1854308861703be17048eb841b225645cc90b84ab19d549ae32c83b2a38b01b40f18150a2570c1417080670caa471425386150c22169430b912b23a9269693283050caa19644d25265861202e292fd26d189a0704627525b8ee61bb25a7cb4f24be3072927c657226245a462f8039244f057c03b52178cae339c8988ce4a423195c2429169091647b601c809ea3bb315461d8bf322bb056c0a44cbf81ea03c45f14b4f857e0aec65749a98dae268e3b78698929b195c600913117fd23ae033925a90d31734668468b8cae12b4258868399a244c4667467f80ca032c8f3814e818b0434089894c8173196432a83ab0172002c33f8cd1017a012c8e480c523ba330c04586572262333c258862b0c66) (ReplayFast.packedGroup 6 0x17343ef8c68a3b7039407180dd01ae018c32b91310912317c01983d107b209b462e85a50fe310f421047df81ca038c03186550c2a16dc2d28c5f18ce110c8ed40c183aa07840ef89b3037e038c03180c10fe2313c62d8c6501e60bb497287df25ce032c357876f0dca4a8607180d70cb223ec12e920918a91f7e4d981df0fe2316c17681d5189e03cc060816d0096018c1e58c57076e1f7c63147f183aa01cc3f892a125e303cc4778c8ea54303040ea81e1136606fc07280d700c6195c32c92f105da4bdc948815f186a32949418117182e066c043819f25f61ba43a292a0a5f7038c06b865911f6097497cd20919194bde03191f50e8a1ba412e800f000a46423f8c0c103aa07840df80e301ae018c32c92f105da4bdc3f88ca502be47d43a286e911f609749048ceaa3eb018c34e86c323e94bde97882ed018207540df80e300c603cc0768c1725064b2461a8c8d02b6043c47d919302911fc697882ed018206fc07280e300c619543f8875f0d621b9c12e8263001a1694065861525eb12cc8b147f1a5e20bb4060816d009607540df80e501c6018c32a92e925ea1fc497b832f0c2229fc65585e30bd247968f28262a5ef195432c8a2d252a25bc14c8c8ca5eb075407280e30caa1984979c70319554bc606081df03aa06fc0319289192a03cc0af80770d2a1dcc35d814ca5df195c32a865914c20e3451052eb993a44c464d52e98d8206fc031815f02994b8e06583990d621d7c38647f7837e035c03186570cb2057c0a481f7021a4b8a060c0c102da012c0ea81df1366018c32a8659189e316c07982ed25d20f2c96f83b718c61fdc1c9882898c726cc0ea8c4f03be316c1db81e118ca4b940df80e30caa196406591750d560adc3b992950dee315418d82990c2e318c54c52e99366078463292e503be316c17681d5189e03cc0b6804b037e039407180d700c6195c32a865925ce032c35587730d424ba4608803925d64a4461881170336067c04f809d09160adc242929518c231542e692ed8e0631a2975c9b325d2304401c81e118ca4b940ef8c5b05da075462780f3037e018c07192e7017546ae8d586aaa5d326cc0f08c6525ca077c62d82ed03aa313c07981bf00c6038c97380cb0d561dcc34a9283186200ec0b28076a5cf022c0438c5525923042972c657095612bc630913118bd03060ea81df01c6035c03186570cb20d7c9448c9501e6057c03b86950d2e1dcc3ba86ab0d761a8c97080c105c20b9c6798ce1252a4b2415a82b7184600bc04e92e3833e066a970c1df03aa32540af81bf00c64b84620810f02954b860ef81d5192a03cc0f08d19037e039406b80630cae196494181171846066c043819f019612ac25792111a254b7e679835f18ad4b7632a865905ee4a5a343c01501961a1c33e52db8d660a7c37ac7450de94b6632c8cb119b6024c8db52d7822a4b4a968d2d1190d4aee11292baa5ab039c27852d380da07940a952d186de33ba967c22505ad4b361798cc2a59704548e252c9811e196416182b0a46348c406552c78d5a032a962c0f301da322c9468c1aa58704440878c6f1366314a92fc1bf235e497a960ccdb06de33ca95fc09324014af60cf81a32436308295dc65901260b04159529182b64a42404c9a903ed1fb640487eca57329c41c98bc0958b18cc315865515894ade1b7817aa56b018c076809d00f2268c35252b382260522958c08b053d4abe8ab811703794ab632d865905b60b64952c2f30569480632c9200a5431acc35480cb095612bc9088c9ca53f1df4382c7770e094a6603180f3038607dc0a491e90dad4a460b28c4ea51f1bd4933c7450d51486e04780fd05964912900c22b05f60ad28a4c43d18f5449e37a801519431d143444c639366195407281e10c22298e632866118d125ae00d804d037a066a405c75f0d6120264048c4f02d62f9a404c16302c22faa3f6cc631942057c60147038c4a1842376d1490e051b1e35980ca833331e44d98c5a8097195c32a86591012202c0258a630fda26cc4b58cf318b601943768c9501ee070c0cc80e301ca078468c912719c20ad43638033199612241708d13011a12ac8b986170c222b265648d1ea24f03dc32a808b05be449c68f86110c2a185c2d29173248612bc66585b71a21449e2599126833326cc4b58c5b0dda32540e1806519e6298c32b8659033a066401780230062045c0de921b19c248049338d1f224e129c256928b8912344a893c2df011603dc8935267897603fc074520199e6338416f808b01ee298c32b865501ce122468992010606332c92182210b4a0a8430586ef0c2e499a900ccf319c20b7c04580f72402347a90dc9b318b6070c07b80650cae196494a82b5015a039c16e82ff090a347c689808d240312b4893d1731593186468d46ed94c625ac4d98c5b00ca33cc32b86550cb207540ce8199232e00bc0188117033e308c620808701e2010404e86a30d421dd43b986ad0dda2b2415a80e705ba0bfc2448d1f1a2612b406590ed03a23462564cc23010e33cc67082df0542088410f8ccb196a29ee1388d02947f33cc32b8659076a0f2c0ea819d0332465c0178117033e308c620808701e2010404e86a30eea1be418a82dd05be284e15a8ce092d7195440689a5078e0da41b18a1324020e4c53c480d876a196440647ed8096196463c87ed076a)))) (q (q (ReplayFast.packedGroup 6 0x307c01c8076a3d7057c07982e125ed108e031815f037e4acc360875f0dce1aec3b9869501e60394071865508464bdc03b82ef000a00f43ef826184c2169430a497d834602723efccef25763302211c15f037e03cc1c5c2e725ed030e06181eb018206e40a6c06302be06fc0a692b30d761dcc34a86c10ebe1b9c0af80f3037e039407180630caa4bdc03b82e105ce0bbc002803d25b2098496485a50c2a33ba0a6c15f01e603040df80e325ee0b841738c75259231ca061c1eb018206e40cf815f01e606fc0318c6f0112044c95986c10d7e1d7c3b786b10d9605ec0be80c322da3342061c089037e14cc66a81e7199620341c5846d019503060df80e501c6035c32b865903be07840ea80c10fbe030c0a692c51996335464591db244e330c94a82b5056e00bc019819b0912067c668808d08460edc66292e925921d7c60d86a70139108e0af91db258a07dc94c86d925861d7c61c86a72506027460d414d83aa077c07280e301ae195c32a865b257e108c8f5814d095612cc2579163242e185430885b71a5e326c6888d290c4a12148b4916d09260f2c16b8cf709ae34841db82bb089225f28f5c08b010e023460e8295a2da339a0a6d2bf01861f7c0ea81df037e018c0a68ce1191a03cc0af91eb01961abc14a876f000647f28f5d2bf01ca038c32a82f105c633bc8c8c70319b50a563ef81d5257e32340af80f30fed05363ef81d503be26cc0df80d700c6195c32c8295029a4a440af8c91192a1c8461a82e90072045c065819b0d56067c3b986a1013a0aec970414d852a030c3ef81df037e018c0a680032512052417491ea829b0a5406187df037e035c03186570cb205340cd810d23210a560ea807301e623bc0768295191d05360ea8073029a4bc40ef814d235606fc93ac063017546ae17482df19e505360ef81bf01ca038c0318655029a0a543fb80cb05d20bac3818d1e8fef018c8d54721982e4a0c61a429582da012c0ea80e501c619540798c1722da49d464e414d833e05b402581bf00c603b40a682950175053607680c30fbe06fc031809d0d4a1dbc35f814c88474afc06187df03aa07840ef81bf00c634646528ceb01e6022c174842301961aac35787730ede1b4c35f87f7076e342413a8cfa88474afc0f08ceb01161f7c0ea8ca502be039407180d70cae195432c93071a6e44c42448d2d00620f64258819b1a46350c0cf803f087a45b43088c2b0c4a4ad415d8cfa81871f7c06081d503c2077c0df80e501c6037406b80630cae030c66a8d19194a4afc079815f19d6342404582e904e232f401e899b00ee1a543b98721260e34dc89884891a5a00cc1e883d904da348c2d2843d08454c1e07280e30caa12a42568d2d1a864c162db8614a5e7350c1c7c5cd1a6d030e3ef80c103aa077c0df80e501c6035c03186570cb2030c9628ccb1916057c34191db244e330c94a82b5056e00bc019819b0912067c668808d071e1dd4351809d18364b2466283b705c645d21c7c6ad0daa032c1c781f6a44f03048ed86830fbe0754645815f03be332c96281bf00c6022c17480baa3b700e401d8c1b250630e2454c063007e112403c46838cae1a0a061c7df03aa039407180d70cae195432c92bf1152030c25584b3095e458c90b86150c2216dc6948d2f19361214244916902be124c31280310072348467b819b08920aec0cf92b491531f7c0ea81df00c6476c39087730d2a22a401e92f3244e3252979c8a9007a476c39087730d2a4afc3ef81d500c64bcc646922781e6489a981c2f119dd4bce8ed87250ede1abc0ea81bf00c601cc04582e9260a032c07988ef25c309d464752758b9a4bca454d1db0e4a1dbc35781d503be06fc03188a904e24bfc65a8c8901160ba498148a9a3b61c943b786af257e07540ef81bf19ba22a40459305196922a60ef87df257e33748ed87270ebe1b04392876f0d5e1c843b986950d4205b402581d503c226cc0df80e501c603740398655044609b413788a91a0e02342e692e70c2216dc30b9305192a4b8467980f3052a49d2982c06305d23244981c0f301954c0695f865b0c2e18a42db8ce519ee326c68882e901ea4bf61db831a915305b402580e501c601cc32b86330c56195489885bb0c22196c315864d03aa26cc07280d70cae1964242916d09ae136c16b852f0fda22a4445829919b9476e07280e301ba035c031865723b64bf465b822304e209b468385a5226212246858d0507a2110c2104cb781ca035c03180730cae32ec898848919720f441ec8cb7083d4bfe95f8cdd04e232ba97ec06303be476c8e392bf01ca035c32b92ff19ce485c24492fd19d9471e07280e301ba035c32b8d1322621224688803307a2471c13652ff8116476c3ef81d5037e039406b80630cae0ba44cd8c9d226212246548c9b25fb0f44221841ea3b74afc3ef816d009607540ef81bf011a476c2e68ce1191a0bc466e827125cb266c65751db80c6476c97285a524164b9c2db8cb904e23412973ccc104e23432972c0e501c6037432a826d0c2a088c66051db811a4afc3ef81d503be06fc07280e30caa4b9430a808d257e018c2d2920b0b6e344464d91db19c94b9668f8cab19de476e174899a8fbf03040b6804b03aa07840ef89b3037e018c6298c4f18b6319495f80f325ca315404582e901961aac35787730ede1a5439291db18c2) (q (ReplayFast.packedGroup 6 0x22450981bf01a2038c06b80630cb208041e292df01ea0b8497c8d1f096645d415b82b119c2456c15c8c23248a32d297cc2e101ca038c32a86150c22169430b825f225344a418d525981c6000435d80c301ca195492c917f25f20b8417382ef191e3234655918b0666184297cc0e501c6035c03186550cb232441df8c8f01ea4c2c65586150c22169430b831b0df61dbc372825f23aa4be2986c2b519194c2e2f080b8a613076c0f38c948d771aec1da917f17b54bc6217843700f54bbe07280d70cae44c42448d1107a212bc21352e98b52346a962ca13022606fc03192c525c34af412e52c581ca038c06b86550cb20b8417382ef19e6338468f82b1065e1842961c063022606fc97d92bd8dd21d14361814ea56b346492c8ca48d771aec0615267837e0394071865724ce098c37487450d66032c23685f51a6e350c898927aa4cf039407186550b4a17c430a8d4299a7022417680e301ae018c32c836f02ea33ac15a82b12592086c15b8c2b04ba03b401c809d24ce1ba251bc35f05da051c0df806300e6076c51b87ed19a64aca8f6c2b7053d334e360875f0dce4bea51bc6570caa4ad24becc8303b631aa35dc35f0caa17b41c68a588bdb196450f40c38002030407280e301ae195c32a865918de322c92c81db1996335406180c50a6633442448033056a330c1b78a1f07222ae2062c6570caa1964977838907222b0a061c0011916076c66a868301c6496466580c118de02240df80e501ae018c32b86550cb2030c66c86110c2e031466182b5056200cc15b848919a214cc0a68333198a03d417191e0829b195c32a8659146e2bf41c98a8a818b000464580e324b2332c0608c6f0cb20dbc54480e30002322c92c8ccb05d2039432a80c319b2184430b81db19aa1a0c10080c5198a0f1466440c5818231bc04481bf01a2035c03180f523c20adc15d82b91836491465640c38002322c0ed8cd501c6496466580c118de195432c86610186330c1b78ab88187000464581db19aa038c92c8ccb0cc20bc434180c118de02240df80e501ae018c32b86550cb20ad41588033056e1224668853315fa33241e28cc501ea45d2000c0c3029a000406291ad199103160a680c3000203140af80f3037e039407180630c6618ac32a80b90c2a335c2e091a100fa01dc4548437089600dc01c803b199a334c60d8c3909420f5c28384108003057c079806300021b5c3b786990d7e01dc0af81bf00c6000c0a5400192fa057c07981bf00c607dc0cf91ed0d761b043b9875f0d2a1bdc35886e700ee00dc0008005007200fc95e81bf01ca034407180d70caa0b8418a831b0196097c15b86170bda02bc3088c2ea57b034406b8c1f244e33d28f6c1bf01e6057c0fb819f257a196432a83ab03d625f41e780c100c647b4636814b021a043c619910d80b6443295ec65912fa057c07980c101c6035c03186790d2a1a643b9876f0d761bec8f68c7505c20c5415b82b9056231ca8f6c1bf0226052a4bec1e702be03cc06081bf00c646b463b8d09022625f4659867923431a543b986bb029525f60608c770112057c07981bf01ca035c03192bb257a33740fb91a105ce1b64065875f095612bc35392111a0d19e6031897c829b030c0af80f3018206fc031814d0cf247ac8f68c7919e6044c95992990d76067c0d187731a2a308c34a8079243600f465a51ed837e053433c815f01e60bb497b4679829a07ac0a380c103d2030c0af80f3037e038c0318c6f1996044c959867925321afc60d819f03421dbc61c870b22ca47b466182e925230dbc1ca414d818605345ea51ed856e018c96482c5198a32b4171803d062a01dc8cfc9a30df519e60608c6f0112030c0af80f3037e038c06b8659034607dc13086d906de1d7c66186a705620adc01c809c84c3044c04491fd02f50536060815f01e606fc031835f18f2044c0a6819f233e07da0a6c35f0cf1030e32a8659076a030c1d5814d06be098433cca131a2a030463c8113011207ac0a381e902be03cc07280d700c6195c32a929100f21a543b98679002a0f4424485671a2615cc8f6529181a2035c01b8039007e308c9138d0ea3db030463c808901e606fc03180790d2a1a643b9876f0cf21b5c00a81f907a64a446874a1381c6035c32c821b0442284a68ac1eb028e03040f486570caa10dc8f68d0f088e345495ac57d0acd47b60608c79022602240af80f3037e0394068806302961aec3b986a10da64a440fc857309d6122c25091ed18454a4606880d70342068c6208c2300aa489e25080b084c3030432c865507560d7c63c811302be03cc0df8063033e09840fc919fa33e1b5a130c1eb0182196432a83ab028e07a432b8260a3fb195c32a86c90eea1b54211c1f904c315cc2b3414d876a196432a80c30756057c6658389072222ba061c15f01e603040df806301860534637808925661aec36087730ebe1a5435882610196108c656897d807a01da211c0f301a2035c0318077006e00e460d921b015e33141629270871700e44be426181ca038c32b86330c561954345868319b2335430a81e719964bbc406846d19a244c42e0414d82be03cc06081bf23d6053463a826118da4aec1c58c7284c3057c07980c1037e039407180630caa087497b91f505de1d1464386e904c105360df91eb029a057c079806325661aec3b986950846) (ReplayFast.packedGroup 6 0x320c3948ceb06de20a425684b1161f47fc69b48298e5233ac11080c1190602240df80e501ae018c32b80cb0d5a1abc3ba876f0dde1c9415285cd1a6e44c42448d2d07a20f642d687f18fe2348a394c0c1190602240df80e501c6037406b80630cae196415a8033043608942448cbd1a6e00f42568399019616942d686ab1a5a1dcc8c0438b8bda0e540eb81e3037e018c32b865509660e2c1e587291052022406586af0ede1c946338b0f1916332c6688cc50cc24962933c3b715f92c3e58781e303ae0f2c07180d70cae195432c821b043a284c15a92d90cc232346739259876e14cc57e4b0f896606fc031808903c6075c1e583990b5a499c3309259161e327429980c4a4cf169407280e301ba035c32c8d1119c20ad40198434a4b3198458783b7242a0312587c0890966195c32a8afd161e48562998cf890530e540f181d7079612cc06081bf01c6035c32a865918de31e46358c7518e619841db82b51052086c5874729872a078c0eb838b079612cc06081bf01161ca46378c7918d631d411083b7161d0e2e25985ed018206fc07280d700c6195c1c5804b18de48548eb8c7324fa032c2e6913109121abc9248c7d07a20f643b78c7b0e4a1fc290ac0c1037e039407180dd01ae018c32c82b5259200cc10d8c13010e00e406583990d5616942d6877318fa460634a92f087170e540eb80e301ba035c32c87290716323415a802f02a90e2e25985ed037e018c04480cb0d5e1dbc392872918ce1ac43af87430d561dcc34a86a1072a078c07180d70cb2460492c8661242a14cc67382b125920adc1c58c28a4b3022407180d70cb2338415892c9056e0e2c61152158bda0e540eb81bf01ca0374319862b0aa615d490a8ce519d21144927c5bd0865485606080e30cae195496492bb0372250c0f781a30cf230628c0c4b30bda06fc031808901961abc3b787250e52319c358875f0e860e540f186330c56106c2e2918119963344908c6610a66155a8c0c4b3037e018c04480cb0d5e1dbc37280e301ae19642d6921522f7195c32a8ce119ce19842998b9a98cf039407180d700c6195c32c8461091200cc1e883d9056a338c6618a37242d1ca625985ed037e018c04480cb0d5e1dbc37287250d561dcc350839503ae078c07280d70cae1ca489884850912122c1e883d922da319c8c0917b184e068c90851818112333460d803f0346027a8bdc06319a716b48ea4c6780c6322c64d8c97146f16b43f8472997b6195c32a86590cc20dbc56186bb8a662f722f4c6570cb217a464a45f38b9a2afa2f6c39503ae078c06180c101c6195c32c80f301ea03b46358c95194a32ac6478c17259245b464685e9993a0dbc2e68533157d0e668c0825e872b00045e740c38002079462981e718b6076c62780e501c6195406183b7101a031462b92ed07320304626808905da03cc0df80e500c60e5437487450d661a74065846d0962493c630439585da097c2d48c66818700040f28c5307320304626808903ce316c17681db189e03cc0df80e501c6018c32b86550186097c2d285e90c2a315c63485ad18be44c463084ad01961aac35687730eea1a84377839518aa0dbc2e682a48bd30e640608c4d0112313c0798c5b037e018c18483cb134a4be463485f3161d0e6607180d70cb2086c11082b518a9030e031800103ca079c62d80c1189a314c0ed8c4f01e6030c04482ed037e039407186550dd21b843a287730d661bdc1cc92df07960c6c4d286170bd21844634439983ca00040ed8c4f01e60304626808918a6079c62d82ed037e018c37487450d66032c372876f0e161bc435480e501c619541ca8c5504420dbc1cb82a50bea4bb21cac0c103ca313404481db189e03cc07180d70cb20ac496482b707163042061c08905da06fc07280e301ae195c32a865925421ba437086e50e8a1dcc3b786b30dee1c2c065839506de315415a82b100660adc244831518c2315c25692ec8003000406186bb0e5217b41cc497f837e4af21ccc35f0732044c1768387028e03040df8063146e07a4669897f043a4b828adc657095a12c49754cd3870e030432c81e91a1233ec1e2814d19a6286a2f6c00101861aec394835f07320bb403180f5135e17b451b915b1a8528de1af8a370731456e04482ed0cae195432c915b19d60dbc5108a2d24ce28a28adc1bf01ca038c06b86570cb20ad41588033056e12248ba84ad1a6d17b603182ed06be03d44d78399011203040df80e301ae4b0c2f6915b0cc212cc971515b8cb245ec9689129856e0ac24d7c0e501c6195430a86110b4a185c894826287330bb406081bf01ca038c06b865512fa26bc37086e50ee61dbc37b870b0732198464386110c2e2bdc63a80f506352bde072865501c61c0a4bfc0e30caa17b41b792d912fe0f140a68a4302ea152c4878203147125fe66e92bb19651ca6060925918f2000464a80c31426051c0719309256a1aec03192c51a06456c3948d1f12fe4b7c07a92f892ff039432a80e30c22185406b86570c6618ac32c85c12262344c2998a8b15ee0cbc158897f05323382394c0c118f202245098147037e038c031865705de12cc58792df25d2097c37487450d661ca406592ef01da344c611853325922bdc922c5cd19c12c3e177806301ea032c35586af0ee61dbc37b86e50636097c30b85e30b4a2c3a8adc0c118f2))) (q (ReplayFast.packedGroup 6 0x195c69b9131091234b41e883d90fe122a632b915b096622a254ac65506de261e32c8ab8829f475c0df86550cb2323463991fb03ae076c0658c5519d61abc08986610ede1afc0a78389157122a625881db161d1cae8988d368df306fc8ff80cb0d5e1dbc39291c68bdf000495f8ce10182475c07280d700c6195c01e821f002a0a841e885cd251501f600080e501c6195403e861100161be42f783b7159117be03e800101ca19540718611001607ac1e586f90e564afc50980c123ae06fc03186570cb6196445485ef190e33bc96888f915162a4c16b917508da45b469d45ef8182000495f91d7037e018c2f748a98182000495f91d7037e018c68f85efa2ea19542f385ef16351cae072865501c61844564830f134a0c3c072865501c6184400092bf0cb21cac54c85e519de0ae4973472b81ca195407186110182000495f92d10532463237cc1eb0002039432a80e300fa184400583cb257e030432b86590df21cac58f8af9152a2c5c14c8cef18e63384330817902ea0e4c67581e518aa057c94c472ba57e0edc9518ce08df3000495f80e50caa038c03e86110016284c0f583cb018206fc031865b0e560edc37c8c79012e068c0dc82d712011cae8eb86550cb2478458f8a95162e17d49688d1e8df303941db8d1f0df212b4258929c8df3030400092bf23ae06fc031917280fb196c03e862887171cac69884a91a75030e68c81e518b501f61c580c100024afc8eb81bf01ca038c03186550c2a16dc37c82b7130e0b7c15c82bb1152030c0f38d41185601f48b686951a6e1dcc983917f8d56032a454c0011152079465e82711a11030e37c898705760adc00080e501c6195430a85b70c2e030495f91d7037e018c8bf807d1a5e030c61684a922da34e28bfc6f9130e0aec16f800101ca038c32a86150c2e07ac06092bf23ae06fc03186950d321dcc3b786ab0df6032c98092fd0952308c53dd16d1a2522a60af8c5104e2316203ec0d101ae018c03e88a900ee110c690803724fe309a4c3c00101ca038c32a86150b6e0e2c30b92bf00e633ac0f381e51426338462a92fd233e49da37cc65b0002039407186550c2a16dc1c5861701824afc8eb81bf00c6261c16b916d0df233ac6728ce703ce12a450991728df3196c00092bf130e0b5c8b680e501c6195430a85b70716185c06091d7037e018c16f917f03ce29ec37c83b718fa31fc25491e0a2ff000407280e30caa18542db80c1257e475c0df80631a5a34dc25491728df30b7c32d8001257e261c16b916d01ca038c32a86150b6e0e2c30b81eb0182475c0df80630cae19641e58a7b076e0dbc8f0831915162a4c37d86f908da1dbc3ba8d391a521a643778443053e001403d4987800219541c5861703d64afc32c831d0796284c53d83b712e325c44c3839312c929ee00080e501c6195430a85b700c6346468d8d1103ca110c62d831702be1bfc03e87450d3923e61db836f12e10e2e0f58001257e030407280e301ae195c32a865b071612cc25584af23ee458c90b86150b6e34a4697848522da439c8b484d703720b5c69081a30576112447c438b8c2e196c31480c100024afc8eb81bf00c60e2c50980cb072a1aac3b986f725fa29ea509d1ab05c633821cac0cb22e61aac3b986f725fa338415c8cb48717000407280e30caa18542db80c1257e475c0df806322fe0ed41c582df1426032a1c5c00103c64afc0df806300e631548fc815f234249da061d2bf19da0b7c06586ab0ee61bdc97e831b2386346a000c0c1037e039407180630caa030c1ca81e303ae0e2c3088617230200046378c8b19963354341808901e6032c35587730dee496497e8cc4a4b3039432a80e30e060e2a000c0e307160e540eb80c301ae018c32c800124b232940798af719f60edc97c821b04420ad46755259a30203940718655071618542d2839503ae03040df80d700c6195c32c925918d603cc8fb92c5056a00cc10d84890732023463f52c5a3ae31cc961c221073147de32b84ab095e47da92cd18101ca038c32a838b0c2a1694308839503ae06fc03186570112496495092b5073212ac25792eaa56b03d43128c8ea543038c06b8659043608849865259811200048c080e501c619541c586150b4a18440df80d700c6195c319862b0cb203cc2e0841b2262496410d800f000a088415a9217095614cc06586ab0d5a1abc35887730eea1dbc3af86950d921b943a18077030205f4131839303de154a92cc6170732097c25586e10ee6189437b92fd19f145c606583b7142745c418d4001a30203940718655071618542d2839503ae078c0618001037e018c0cc8c951426346404480f3073247fe32b84ab095e344c8988d10a303039432a80e3071618441ca81e301ae19648c082ed05c20b9c670882919e54606072865501c60e2c308839503c6035c32c8ccb05d20b8c6618cc510530cbc158438b872a078c1c585ed8bda0bbc1788cca8bdb33641768d1e871717b41ca81d703c6030c06081bf01c6035c0318659071633646438cab1a3e350c8b1808901961aac3b986dd105233bc15a82b10436089415b8cc118cf00f411b48298182321c04481bf00c6458c06586ad0eea1bbc36480e501a2035c32b836f04420a7c15b916702f605fc00185331a76121424592330e5345b4617438b8bda0e540f180c30182195c1c58cd51a32) (q (ReplayFast.packedGroup 6 0xc01c803d02f632248b78c1884c32bdc1f6922706de030400092bf23ae45240df8063152a032c357876f0e4a1ab43ba872d0dde1b2406880d703ae076c1308bcf1a4631946a18d3707a6044c2e6817b054611cc0cf82b70916026c05a8c2a979f018c4c386611a4e34ec21e83d3083d09860ed81d715ee0fb4913836f0182000495f91d7229206fc0318a9501961ab43ba86c90cfa098401b805d00be01645e789870cc234ec6348cc107aa044c10f8014979f31946238c2b022606940bd426183b62bdc1f6922706de030400092bf23ae45240df8063152a032c35687750dde098410d82a524b24bca130c1db15ee0fb4913836f179e030400092bf23ae45240df8063152a032c35687750d92037406b8035021a060413089870a66198469d426195ee0fb4913836f037e030400092bf23ae45240318a9501961ab43ba86c901ba2f3c06b8035021a05ec0cf91f90e5a1bbc1308d3718560f5493b4bcf95ee0fb49138001257e452454a841b0c6618d400f83d107d2471c92c8261179e076c5ef4bcf979e07945ef4bcf81820e1c0f48bcf06de030400092bf23ae06fc03180cb0d5a1dd439686ef0d92044c0bd819f23f2456c60b8c9d24ef1734151809b08e5456e0048001037e057c8ad426186de002400081bf1a86076c0f28cab18d2057c8ad8261033e47e292cc36f0cae19644c386611a7614cc55a522780024afc060921f809649f464351fb985230bc29984778b9a11da8fcc0d101ae489a8e3c63308360fb431a83e9003e030400092bf23ae45240df806315ee2a5406586b10ebe1d0c357876f0d7e1aac3b986d301a2035c6778c7319ce467c64691c3094202c40cf918da31a46860608001257e31cc0df80632341470e00092bf191a030463981bf00c630740dc81a3128633ac8d0c1e518aa057c9598261071207da4a1c6570caa19842998942a33f06fc0ed918da42233aa54ac2e926050fb68a48af70182000495f91d7037e039406b80630cae1214244849322da122c1f68cef19c60bc48c080ca87db0f448a48af70182000495f91d7037e018c17480cb07da46046938c7b0cc22a524c3c655130d460635587730d2a018c8b143ed8182000495f91d7229206fc03182e901961aac3b9869507da076c6919163807e1c7621e807a87db030400092bf23ae45240df806305d2032c35587730e3a458c64b803f087a0fb28b1c2e92292030400092bf23ae018c8b181e51906348c8c08c2aa2c70ba41c391490182000495f91d700c607a48b18c5d182231348c0c03f2465458e0608001257e475c8a481bf00c60ba406586ab0ee61a54004815f22b631ec01f843d00f1456e1b78261034609d4610514995ee106c00092bf018206fc25884af0716321c67780bd1a8645b468f81db03ca30bc1b78cab18d2068c58fc15f04c12bde57b8008963719543814b178912339a4b9d3091a32076465247f1a35a3162004c00917b11a3632a9304829f0ba41b780110026060423782a480fb198455c40098182000495f91d7037e039407180d700c6195c32a807d0012185430885a50b6e185c0a782e30fe2075c0ed868d01961abc3b7872512e62be49058d39084e0f442444af9888610924b9c0c100024afc8eb82e3037e018c06586ad0eea1b240728c7d1a5a339462f836f022606048b98533057645a4694468d8cb6000495f80c101ca035c32b86590d1a31f46968ce51a5e12ac1b78d29090a45a48b690e709ae0aec16b8d21089225ca346c65b00024afc06080e501ae195c32c84af095225f46758d411a6e0dbc221848522da135c61582d70d191fc60a782e301ca195407180090c22196c00086150b6e169403e80c1257e475c0df80d70cae19646358c8d1952326c1b78443084a12a464e848522da135c16b8c170d1b0aec4b9442580c6487a0a7c0090002039407186550c2a16dc2d2807d01824afc8eb81bf00c64c242128c8d1952326c65282df029d109603e93090012000407280e30caa18542db85a501824afc8eb81bf00c607645098d1b1a2234640a7c443095e1a3421240098002002c5ed814f00024afc0058a1300fa03048eb81bf00c6195432c8b171152032c00486af18d632341e5876f06de2a6454987250b9a1fc2454c4ad115100260ed807d0002002c95f8a13029e2c5c06091d7037e018c06586ab0ee61bdc004866119d634241388af9197900260608001257e475c0058a13037e018c06586b10ebe1c340eb814f072e002462a836f189900260608001257e475c0058a13037e018c06586b10ebe1c340a783970d561dcc37b869503ae01f458b865b0012337497f8271007a0b5418a8077169e056c8e88c3a8013030400092bf23ae06fc1b7804b0532002258bc0c100024afc8eb81bf00c632ac67781db1a86458c06586ab0ee61bdc9738af985720c520a7c001257e002c509807d0182475c0df80e501ae018c32b8bdb029e321c65592d103ae076c6348d430226458c06586ad0d5e1dd43b786c90e4a06042998d3b2262122469883d107b2203620f843d1a4d053e03180c1000201f400592bf14262f6c8eb81bf01ca035c32b880d029e173445480cb0d5e1dbc39287f1152a31fc898848918fa2b261e883d92292107a3f8c8a901ca035c03186570cc217c43f881db193a44c42448c9b07a20f64210843d192d1fc607280d700c6) (ReplayFast.packedGroup 6 0x7942398af7019205ce4548caa8193000495f81710df203240b98175033e002406091d701ca034406e80630342068c58d84ad22d231846228c291a52057c90d916519760adc01e821f053e1bc43b786810d32005403c83d1086e10b258dc1a3019205cc0ba86590846459c617846d08c60adc1658aa5054633048e586f113371dbc34046f9a42e12b467744738bde07940f38001257e1be42398973952a46c2239c5ef03ce079437c8175033e05c400480c100024afc8eb81bf01a2035c031865701961ab435787750ede1b24377872d0d7e1fc438e913112e632ac9848c9d029e173423982a30916026c15b80b5182d25ce0b98175033e079400480c100024afc8eb81bf0342068c1f68c311822486c5e7471d833e326c0d081a31886309c90d91650e3a32e23f8c0c100024afc8eb81bf00c6032c357876f0d7e1aac3b986d302e200246709217191a315467791c324364b9237cc19f02e200240608001257e475c0df80e501c61a3464d8c5f19ca34440d182e9184e486c4cd8cb88bdf05c400480c100024afc8eb81bf00c6195432c81790e4e17bc0f487f1017a0bac06586ab0ee61b4c37c897318ca467c652497380024afc0b88179018217bc0f487f1017a0bac004872723ae06fc32b8533163644c464e897318c12c6e0b880c100024afc8eb81bf1936317c4b9c15f23491be60608001257e475c00481710e4e06fc03181790bde07a43f880bd05d6032c35687750dde195c0cf817512e61be4696497382ea067c0608001257e475c00481710e4e06fc03181790bde07a43f880bd05d6032c357876f0d7e1c9435687750dde195c2998973226232740d081a3188a30a490d8cb722c925ce0b981bf19360fb462f47f18012000406081e9235a05c407280e30d1a34122f7c001001205c439392bf02f203048eb81bf00c6195c0f1826106de0ba406585ef0d5a1dd436486ef15ee05ec00782a50fe234b46a19131071d1fc60008171001218cc32a865b0cb214cc211866104de1674566472781ca038c32b8b1b25ea34b4983872a8bdf067c00092bf02e205e40f1826105d20dbc06091d7037e018c32b80cb0d5a1ac43ba875f0dde1c3457b85ef1a5a350c37ccca5226206840d18d37188e30ac2e69165056e0a8a2f7c26105d20dbc32b8533084619841cb85ef193644c42f445ef8caa19640f688ae8847195c8b042618cae344468c91310a66344a0bcd2170a6633aa0b8c0c100024afc8eb81bf00c62bdc8a48171190e31cc68582eb019505c61308af700024afc32b865902f205c42118abf0bde079c6708d1f0df217de2e68d128bdf195c0bc81710cb2108c55f86551586463457b841b018218cc31581e9017a17c42dd8abc884705e40b8918d04c206fc21185ef03ce4c2458f8c5a8bdf05e48c6914915ee030400092bf23ae06fc03181e9017a17bc06582eb0e4e044c62a45ef884605e462e442382f246348a48af702e617bc0f3872722dd05e61308af700024afc32b81eb03b225cc6708d1f0df2344c2e6926082e305c48c6826122922bdc0608001257e475c0df806302f2108c06591c10cae19540f485f70179108e8c682610012030400092bf23ae06fc35687750d9205f408987f118b505e60b8918d04c2452457b80c100024afc8eb81bf00c605e421180cb0e4e47060f391b199c20bac68f472780024afc06081bf01ca035c031865703d202f41758c8d18aa33ac29983ed19ce1b04244875f07a20f64393841f087a338a211c261037e195c32a86ab0ee61b4c62e854903ce4c24061c0c302be108a62ec6ab0ee61b4c8c68009018206fc32a865903d246b46488c5d233f057c8e081f698bb463407280d70cae31942998c61091246041ec8c5ca31b09848a48af70182000495f91d7037e018c0a381e30186338468f82eb01961ab43ba872d0df246c468946f98182000495f91d7229206fc031826115ee347c67082eb0196039406b8657091246041ec8d0e82e3098457b80c100024afc8eb80630cae05d40b8918d03d607644b98ce11a3e0bac5b985cd0df1463657b85ef017a195c32a916f0bef2dcc2fb8b76a2df17bc0f18009000246b48a480c1257e475c0df806301961abc3b786bf19220fb462c45ef833e09848a48af70012030400092bf23ae06fc0318ce11a3e325417581a10346032c6208c230d5a486c8b28775196a0adc33e86ef0bdd298e8eb86570caa19648b78ac30302044c531516fa5a20dbc67585578cc2155a65bc2b70182000495f91d7053e0a8c10f8cc10b9a32da8adc0cb0d561dcc34a807a9a172bdc06080e501ae195c913848923020f6463d4caf8916121260cc15b02952f3e62a8c1118a2459438ec21f23d90fb6031815f029509860608001257e475c8a481bf00c62bdc54a80cb0d621d7c3a186af0ede1afc35587730da60fb4913826119de339c8cf8c8d2386463435587730d2a002400092bf00c6067c0d0921b187632bc02a803d23f21c74671426195ee0fb491380c100024afc8eb9149037e018c54a80cb0d5a1dd4377836f179e0a7c15b8260979f2bdc0608001257e475c8a481bf00c62a5406586ab0ee61a5400480051832110c03d426184c22bdc1f6922706de00040048bcf0886306613a8d0a979f030400092bf23ae45240df806315ee2a5406586ad0eea1b2435587730d2a0024068826f00f6))))) (q (q (q (ReplayFast.packedGroup 6 0xae418e407d8a66195c32c836f00fa0094010802701be038415a8b1682e3000432a865b0cb20dbc675809305fe0ac415a8225097605c22fbc4df01d101f629980010caa196c32c836f00fa05e404982ff05620ad411280c11a5212dc0b8c61101d21894061c0ff05b5030632c809305fe0ad401986570982122205fc5a5073101f61b7853302ea05dc044800100c6195c20d84af00fa042425d800919ce0a5404a848501da00e4074848b013e0b74918407d895e106c299808900c6195c32a84bb0012339c6468295012a12140798039091648cc16e82e32321002625d86330c561954049920105fe49e2000c65501c60394060800901ea03b40008c75182645b43819226800301f432c8657156a05c407180e50002002407a80bf0bd201f407691690186076432b836f0bee347a0b8c0e301ca000400480f5017e17a403e80c303b6076495f81708bd31954308868d0c4a33da03ec00901da039405f91690186076c0ec80f500024afc07186550cb209840bc836f0bd205cc34c807d1a6d1a6605f80c303b6038c0728001001203d407685e902e64afc0bc81d904c20dbc0eb86b50cb214cc2e68d2d0d3234f40b188aa8d3300240ed80ed18560394068865908a2160c54f84eb0942348c2248d408bd319542398610817f030c0ed81d9001203b400092bf0cae19642f480bf02e21a6432b8d1f184645b42fbc5f716e505c632b865519c233ac677866116ed02fe2f480c303b6076400480ed01ea000495f82950d960dbc0b886f90a6602fc67d41718e5205c438ed16d18551be669d8d3702e319844c340bf80024afc00480ed0186076c14a81d90d960dbc0eb86b5022617a405f80c123ae0f542998d430b9a05c41378cbc8d973464611853314f51ad62f7916d18210a566758c1d0a660a522f4c0c303b2002407a8001257e039407186570caa196430885e90c4a4b0455a469986de2ad22f4c00901ea039432a80e30c22030c0ed80ed08e7189460f8cfb22da4852216c62519b5030e00480f501e6323c06191ad1921030e00480f301da305c8b68c9d00024afc64680c31956173432b8659192a10b41b783d3157e325c23384a1154910b600480f301da305c8b68c9d00024afc64680c31956173407a8c8f017e03048eb8c950bd20dbc65281e5189e044c0b8826f191105c6031803d043e449c15240c3801203cc07280e30caa4ad430840098002030407280e30cae05c40048c7d22621a34913400982e200240608001257e475c0df80e501c6018c061842d03ae07640ed88a90e4e032c35686b10eea1d7c36486ef0e5a1d0c239868d0cae11cc898869908ca1fc4089818106de2f6a232cc6908ca347a34ccce1242e33ac9088cee88e7317c6728d1108cb044c1b78180885b030c0b880c100024afc8eb81bf01ca038c03186570caa196421681e703ca22a457b846508e644c434c86b50d921dd435680cb179e4a6c1b78ac3157e2c7c2fa8caa8d6b05f40bf811306de316a34cc0e301ca00040b881e71152030495f91d7037e018c37c86990195119657b842d03ca079c06181710182000495f91d7037e039403186570caa19640cf86b50e3a31748988bcf2536044c1b78ac3157e06042fa86cb1956108c3b781a308ca1a046178aa323964b9a62ecc9b0716068c8b4471d833e1ad457b80e301ca00040b8842d03ce22a40f280c30012030495f91d7037e0344031865701961aac35687730eea1a5436486ef0e5a317438e91310fe2044c0c0836f192a344c68a815f08ee001c03c47f198b631840a784768e3b34441b7871c8d6b2bdc07180e5000205c421681e71152079495f86f90fe110b600092bf085a2bdc07180e502e222a405e82eb001246b466e442d95ee000400481710e4e030c06092bf23ae06fc03180cb0d6a46b40f180bd197232dc64886572262030400092bf23ae06fc03180cb0d5a1dd439686ab0ee61a540618c5902be10b423b8d06885b039406e806307a2001c216843700f132e60b88d04996f000495f8cdc8d6b1ac43af87430d5a1dd439686ef0d92475c0df80e501a2195c35a817f02fa004465b836f1a22347c89884771a2532de358875f0e861ab43ba872d19c2339490b8c8d19d633bc23886610916154c2b9857519d2114427546b5837e034406b8657033e1ad462e8cb71a22325489881a10346344c6208c230b9a015423a848b016132de32b86550cb20dbc38e8ac3157e44c41c7c661071d31766558d1f22ce0dbc15b8181001e0a7a35ac6570caa33846468ceb19de19842a981ef11b5032635a80ca818705c400480010cae030c0ed80c922622f7458dc53317bd17be632853318c105ce6a185330845032613a8d04818705c400081bf01ca038c32b85ef03ce079406488a901862c6c23991310d1a4a6c1b78bcf163e05ca5e7cc69095a3182239c1e503ce05c40608001257e475c0df8c9b18be11cc0af91fc96374afc672868d0df122a645482e905d634443468d1e91534afc6708ce50d1a2a52061c0c90bde07940f381710182000495f91d7037e039407180630cae032c35687750d921bbc23991310d1a1a64061817b001e044c15291d918d1030e2f780c90d321aac3b986d303ce15240df86570caa0dbc0618c948d331abc3b786bf0d561dcc36981e700024afc67091a1191911ce62f8ce51a22044c95b40c98bde) (q (ReplayFast.packedGroup 6 0xe5e0e6808906de1c9c17a8b17012a195c39380e709120f641e882f505d20a3c89892f500c6195432d865901961ca435786b10d6619843b7875f0e8a1c943868761072e45b416b897b14f617ec51b830f19ed29ee32c86550cb62b6c2f1862915bd28de03185fb08420c3c21e8cf48e4f1c9c000809500de03ac8f1472785d201bc14786572262025497a800100c6195432d865901961ac43af870d153e1ca4330839722da439c25a872705ae12140748adf12f613641878cf5154210f467b4729a5ea0ba403180cb0d561dcc3508d01012a195c394880d857612d424dccaf14f5098601e86bb00fa126c406826101da1b2c17b8b1684c301f435d803d0936203404a865701ce12241ec83d105ba4bd40e6808900c6032c357876f0e4a4a1403e86ff00c609846658a371a1d203604a865701ce12241ec83d105ba18ac89886330b8a0a3c97a81cd0112018c32a8659070e0dbc183880d019603b48b487290cc22b542d6924c901b18ac31985c50caa1964406866115aa2b6c2f1832715bd2036357876f0e4a4bd4031880d1a61126e35d800109361be458b449b807a01f424d86570d7644c457b8b1f25ea02240e686ff05d6018c06586af0ede1b9466980b919952c7e05c8d1095ef2a7c35d46f9812a195c37c449b80fa1aec01e81cd01120dbc24d86610caa196456d862b0cae44c431985c515aa178c56f80010e4f12d4393449b893603b4394449b99b2088417486572262025497a806301961aac35687730eea1a54377829f153e340455182bb07b230bc24d8486953f195c04a80010df312d408586b58df21222212c5ab1a8d00f600086550cb200f421292bf237e3382212c07d007a1bfc35d809525ea073404486570d6a2a7c07382dd05fa0bcc2448261199633cc1ec85ad01ea10946874a9f8d6a1aec32b80950cb22a7a37fc0bd1a3d1ad601e8ce10e1601f46778cc305de1aec04a865701ce12241ec86fe807b1aec04a807d25ea073404480630cae00f407382dd09120f6435a92bf05ea05e46718cdb007e10f407a915a8d6b1aec04a8657007a039c244803305ba196435a82f305662bdc58bd16d130d2bde15b807d0cae1aec898809509120f6497a81cd0112018c32a865901961aac3b98695154619848b68ab90112018c06586ab0ee61a8404a8657090a122c0ba80a317992a8e0318d3122c6349a35ac07d19de1ad40768294807b1aec03e92f5039a02240318657154600f495f8179152a032c873918119c52a8e04a80010cb203ac0768295056a00948f1403d80fa0e1c2f686570d76025497a81cd0112018c32c80cb0d561dcc350803d0d6a2a7e15a8033153b12d42444a7b8072028235ac66100fa4bd404481cd070e17b403180cb0d561dcc350862b0cae1aec89886330b8a025432a865902f2330c2d68ad502ea0a5425a8039195e027a01ec0950112195c32c8cef05620ad415b8033044a121c660848b092e00f40508c2e885b34ec319862b0caa19642e2925715a901f6044800100c6195c03e842d0d6a025489884c1018212246968ceb07b2348c01f843d22da30ac07688ab05ba0be41818cfb19aa0aec110829f00f6268c37848ab812a130432b8489004e19540b8c1710c211ad6216807d0112018c32a8d3709761ad416e82f906060c1417f8cfb19aa346467580f50442072c4558d2d14f611b495490f894f7018c06583990d5616943b990ef0d2a348c9498d40915712a41cc85ab1a811ad625d842d1a6e01f404480010caa1964308862519f6030c6a08ceb0d6a0b7c07a86550c2a169403187f11a5a1a3466a822123aa0e64372846d0ede1bc415247f181ea12a457c46b583961ad2385c001230d10b604481cd085a0b7417c8303060a1c2c1308cf3199622a468d470b885a0bfc18182f905ba039c06c8533039a01f4044865717ba44c4242916d092612241e886ff130e1c2c26d84d70fe222ac69084491a5d22ae221843d1a491c2e03186550c1616944558ccf0e1633da455c063095e488c455498781ea03b460f48ab80c61c943728421087a475466646ff8a6607340448063052a485c67180ed007212bc37f48a981ea12bc2d58af88e17088432a86590c16169412f83990dca15343b78adf0de21c2c14f830f072d1bfe21e915a884b10f4212442d8a660734044800100c6195432c842d0976184430a86170c4a169406187271a26339c67c83af01ea0b7c1da831b0df61bfc3b787450dca1acc8ea80cb19a212bc3468d288e4f195c39347f18caa1964550854b153910b6299807d0002195c32a84bb0c22185431285a5018610b42fb8727812a122401381708bef000425d86550c22189406185f70e4e03a4037807124f51c9e67c865b0cb21c9a216c533039a022490b8295085a33b425780ed05c62be2061c65901260ad401280c28e4f023c61482d705761eda2fbccf919ce0e1c32d8659021203fc64e83cb18520b5c0bbc2bb11f105c632b80950bee1212061c65b0cb2024c15882b501d20894061407d80fa05dc06f830502e234620bbc0010caa19640bb86b5876634620bbc65906de05c4675802500420ad203ec17502ee0224031807d0d6a0b7417c830505fe1b2c67091ff19e603b401c82bb2462027235ac4bb0002195c32a86110d6a0254242848909be1be601380e88d6b195403e8533000219641d98d128d33) (ReplayFast.packedGroup 6 0x467e2de8b9aa323053c5ec518d86de0d7c510516f8cae481201bc38d0635001e044806301961ab43ba872d0d92002c01b8007000600e4238817d22de30bc245819f056e02da8c0c2b1056e45be0448063001603148ba515f8002030a692c617018a0c6a65cd235172d32de33085ad17352e66044806301961abc3b786e50d5a1dd436486ab0ee61bdc34a800b0caa330c6708d2700f6169400180050c16060412e861707120c6a2f4c6570caa2e8c5ce85f11731155e6798d211a01053e00580010cae1954184814f00de4afc17a8557094e32dc2f48cb90dfe042c074885f0bea216265cd2f5001600042f98485a46e121265bc4a705ea106c37c87030715155e0a782f50002155c0e58cb9236632dc0e64557829e0bd400086550cb20ecc2ab814f05ea4afc0378309001600048b185e91a5634948af91669a571bfc08586f91a5603a28afc6570cb2457a8b3c6570caa33bc67086610216217c0745163897212ec4b98be1224e34842f95127896e3442690c6570caa19641b7866115852f8625d84b71a6125ce25b8ce48aaf053c17a80010caa19641d9814f05ea4afc00580890002018c5f0870312e6032c35687750e5a449c690808900c6053c95f82f517c21c0c4b980cb00de002c00086570cb2155c8afc36f0ffe042c0744be1829e4afc044806317c212ec4b980cb22be12e468c515f8d5a1dd439684bb029e4afc25c82ea97c3053c17a92bf001602240008063097625cc06586ad0eea1cb45f0912799c21bfc37c87611a252f8604480630196002c32b86550cb2155c1b78ac30cc22f82695c72b1a25349695f800b0002195c32a85710be7195c32c8d2d19d6350c898836f0be634da690c6ad0eea1cb40a792bf0002195c32a8c5d8ae20bae00580891a8633ac1758d370ec30f5423b45578d621d7c3a1800b0aae1d820e6c1cb039a346249bc0010caa0bdc32c83af077e46cc648485da3ca032a0a7c14f0002195417b926a829f053c5ed472b8cae024c9228858829f002c00086570caa053c25385710e55121632b84a70caa00042b6800b02da0e2c04a848522da439c876857d09aa06e46908c5d1a56111c49b472b894e195c42e92f51a8612c4256872b1a5d21762538702829f20340a7438f86660ac20a7c00b0002195c32a8659224e1c0c0a78cd519b219840858ac310ba217c074836f2599053e0e5808900c6449c38185ed01961ac43af87430016195c32a86591a4a106c898814f22be0dbc55f838f1585457e038800122be4586675810b21f1457e0e5800b0aad250e0d18942829f072c044806301961ab43ba872d0dde1b2400586570cb21d84211810b06de08840a784710ffe05fc14f848b0136067c15b80b5185d349600580010cae18cc31586550cb217146978be10b5a21545cb8abd17360dbc33085e519d634945cc47038caa0be43815127897617b489384b71051449e00586570c6618ac32a841b0b8a449c66a8cd9229319849288b9aa24f072c044806301961abc3b786e501ce036c00586570caa19645f085ad157a2e6c1b783930cc233ac9048264a1f3024c17980e89a7b0254242446582a61192697c6570c6618ac32a86591a5a34c42e2866117362b0c5cf885d0bc60dbc5d18ce51a4b0bcc6924d2780c6032c35587730d2a01ec00283989a4b196404982b11a470cd40744d1f820e0842414c0e701b6002c32b86330c56195432c8d2d1a6217143308ac3173e2e6c1b785e319ca20a45d14d15998600f460d4d0b884a336267bcc23007a3382385c3050e1533d632b86551999338e319862b0caa0b7493c4ccda1da325265cc6550cb207041d98c94996f195c32a90ec995f195c64dc0950911325e8af80e895a319649168ad098cf0d7c5eec5cd14512f3e03782f501d12f3632b865521da323a5bbc6570caa43b4646803d182d2dce677803d185d2b3e319862b0caa2b3a346c3030d192c7e1c386570caa196467b90ed19360f2c58bc3b715252bde57b8570817f018c05f46bb8396022435d4af78986131c6984adfa4ae4b0a567c2f924f1249e04a8657097e12241ec8655000215b42428461070e05b490b8ce3096210f4677916d115643b426a8c1d03720be464683cb0346336c1db8926953f00044d5400b901a002a53dc0010cae19548a98cce8dbb024c35587730dba196415882b5056e086c1128c67195928de10d83988bf7018c2fd480d8002201632b86550fbf12e42b847618d5e1dbc3728cef0126480466c83870bda000403186590fbe0bcc10e82b504ba0094017835f02a231a2394c72700123392393c41b09520024673471d85c60bb466240c385fe030a365c6570caa000426385708d77044c1af867e8bf716b41cc42eb8bf602240e5836f05d517ee076871c85d7350c1758657226234b4258809500c6032c35587730d4217ec67d916d096a126c61545fb8cae44c46a18d2d09620bac03180cb0d5e1dbc37285fb1a860bac696800100c618cc315865919aa171411085ad04ca20141af815718c90e5e2d38ace84c333546a186330c56196469685c500fb16b4567403d85e64b22005cbdf00fa000435d803d04c20e5c39380ed0d960c0437c800a8e4f00f403e86bb04c20e5c37f82eb012a4bd40e6808900c6195c06586ab0ee61a84393800b19e62034365449b8576126a393c6bb04c217ee00082f50df1))) (q (ReplayFast.packedGroup 6 0x2e6a1d6c00701ea053c0048987011e336c90083ac829f0004005800701da002407986330c562dcc5bb8cf7029e01bc95f82f519d61be48b384b722c633b42dd85a722f5053e00380ed1a2a03cc5bb800916e6000400580eb0cae18cc3158655029e11dc697807122c219845cf885f01d20c9c8d044778cae18cc3158655083616b42e28855173619848b0414f8016002432b86330c56195425b85c5105216b45cd814f0cc2110c6a0414f8cae19545cb8b9b1666179426885e8801312ec381800701ea00040758987011e196432b800b001233cc1b787fd01d20c0c6628a2102ae4b7a003c14f000e02e43858006806f0edc5454007800e129c00086570caa00dc8ff84758ae2346201bc03706de196400586571569119615d8974829b03140a64037800e129c0a7800b000200dc97a80c302fe12c4256848505d5108e1db814c85d7195c587417f8002195c32a86ff1a8615b4876857d079632ac69f83b702d622ca061d2071a0100de003814f000200446708037242e12ac3658cea806f12bc393892719d5004625380c28013030c66d4007829e001c05c870b000f46440a7800b01120004031865719c6001c95f8a1301961ab43ba86c90dde1cb4004803705d605fc37f8d112262344c39585cd08ee11d40088013091605f4150819f056e0aec61180ff016905fe8b18a1319c6022432b865906de2afc3ff818102fe003c088819f053e0adc15d82b922d2108c69085cd0be648dc69442eb806e0024671808900c646440a78007257e284c06586ad0eea1cb435587730d42002c32b82eb0dfe1d84689809522da12d424d8c2285d700dc0048ce30112018c8c8814f000e4afc50980cb0d5a1dd439686ef0d92002c00086570caa19641b787ff030205fc008800f0222067c14f82b705760ae417584231a423172211cc49185e330402d8a9e85d7196432b800b06de1ffc32a8ac30112035425c84b505d647ec33080af1892016c660431b8c322e8a01bc007257e33840048ce30112018c8c8814f1426032c358875f0e861ab43ba86c900de002c0b680010cae1954062814d079643b40ab8a628013338c04480632322053c00392bf1426032c35687750dde1b2432a8303001200dc25d86150d1a16946888af91a3500de181806f0016022400086570caa19641b787ff0302003c14f82bb097622ac30a80e90bee169407f8c2d0d1a1fc4613400986064afc32a84bb0c2a1a342d28ce515f233b2003cce32322002c04480630cae00242f680cb0d561ab435787730eea1dbc37b86c90dde1cb4372831b000e00dc6888ccb0dfe44c468991d508ee16941e990ef1a1d00de005828f22c617b467180890cae19641b78abf0302003c14f82bb22d200dc4348cd8806f338c044800b06de060408686590cae1ff432a8ac30002018c8ea803708c9001e18d8ce30112018c00485ed01961aac3b98695000e34448938071075a43bc687803f19a5001e18d8009029e002c32d800719b229ec8d88cd4800f0c6c671808900c600242f680cb0d561dcc37b9191029e002c32b86550cb620340498aa31972037c07385a5000e00dc5cf85e30c522e8a01bc6570cb217c42f58037157d001e8c8808900c6032c35587730d2a108c698800719a701ec21b8432901b0c6c0049191029e002c00086570caa0c1c6778ce522c601c440685f30cc2217c07481090796499c6464cb98126032c35587730dee19641cc821b018a0acc5ccc2b706292a8e04991910cb2460218dcce30112018c00485ed01961abc3b786e50d5a1dd437786c90d561dcc34a919108360c6c551836f1996334c37f4aa38c5618cc2e2800b0112195c32a8659157e2b0c3ff818102fe2af40078111033e17c414f8c4915460adc15d805d185e2a7e07f80ae863718ac0048633083617142f68ce32322002c04480630cae195432c831b1996338437f80930b5a2e5c1cc8b9b0436179436ec2b3056e45ca18dc00b001218ac319841b0b8a338c04480630bda032c32b86550636336466186dd153e452466a46dd81ce1b7218dc00b0012338c04480630bda032c35587730dee464418d8d250c5618cc20d85c50016195c32a8b990b5a32e42f44b998112464454f8d431152351a18dc0090c5618cc20d85c519c6022403185ed01961ab43ba872d2322196406d80e7097212d48c08cef05d616b48bd400999c6053c044806300120c6c8d580cb0d561dcc34a8b991a22332c11080bf21de343c9498d1a9733022403180cb0d5a1dd437786c90976464400586570caa19641b78ac30ffe06040bf800f033e0a7c15b82bb057246fc03180cb0d5e1dbc37286ab0ee61bdc32a88fb017e0e44953431b8976053c000831b0186338218dcce3001212ec8c8814f0112000403182e301961aac3b986f722be485c6618b99086e463c30b831b25fa33b41da8c8d0896042490e8ce8a31f022403180cb0d5a1dd439684bb00161954308860b01a602fc2768013231d338e0e581c119ea0732004c009029e46ac8c8800b0112018c32b865901961ab43ba86c90dde338c665836f0ffe06040bf800f033e0a7c15b82bb057246fe60d92471959338e357876f0dca1aac3b986f70976018c32a91d50b4a16ac30586170636031468d40098836464425d800919c633840e58b99088633b28d8c6610c52195c32a8b9f0c6618ac8d0cba30bc6) (q (ReplayFast.packedGroup 6 0x4b7c62b808d0cfd0bae05f89b30fe2106c1c5806305d61c0c393808b15bd053e32c80e7056a053a05fc41b0716001c32b8655190e31fc63786f90b5a02340038c7501ea2be464240bb800e000432b8659097617ec05d806f06061a3463e8091235e06740748117115502ee25d88290976000432b86550ae2002c25d86e7012226cc00091af0fe2195c32c819d0046045c45982ff0e3a018c05f8cc323b6314c61c8cd50116056c34180ba817f002c25d85fb0dce02444d98001235e1fc432b8659033a008c08b88b305fe00c438e892710d210d443782210116018c2d280bf23aa12ac3748c65188e1d141af815b23e922ce00088b290d3317c4348c42924f30ec4348c548dcf001c5e845fb8976000432b86590dce02448d7819d0046045c2fd8303116703a4455c109115303fc0de45fb89761b9c4d9882900161fc432b8659012200040ce81170e3a17ec17f82eb10e33344437cc61188a21a61af815b25ed20a600380010cae19542b880088fe3000407980f5241a261a175c3d50952023438e86570cb20244000819d022e04344d9806301961aac35686af0ee61dd43b786950cfa1afc37282eb0fe21ff66298c1918711fc632b8659012200040ce8117021a26cc0318221002a00ec618835f11f50bae32b8659012200040ce8117136630ec62a82eb19851b9e25d800b000e195c32a8c7518fe0b8c04686e7060618542d28c850fe21be60e2800921da31aa373c00b000e31d400086570caa15c40038c6f011a0b8c0048c83115232122fdc41b24f512268d58a1319b50bae0ad88ea8017001c02580010cae19640e982eb18f21bfc048819d0062002c2e68477953a344a005c2eb00160bcc67042eb83a600042fd82eb257e0bd423b86f885d717ec00380010cae19643fe82eb012a44c42448c7d00620672175c7fd03a617b42fd80010cae195441484770ae20baa360c06318d233bc66c81cf06be264c3b642eb85e6195c32c80910002067408b810d1366001c02580630caa00243938857242e0bac6688c61188a0884330835f02b628b40a482990d8225bc3af83230dce29fc2f1826490af195c32c80910002067408b810d1366001c0258063011a12b42e68cc3187631540ad835f02921b043af86b1019603cc0768c8d232e3072393c0070012195c32c80910002067408b810d1366018c6778d430eda022c97a86c10ebe1ac439380ca9053001c000865918fa2034038809305e60ac419680e88ffb17ec00086570caa15c431581d30c66106c2e285ed0bf6001c00080630cae195400487fd08c20254244803107a20f648ab8c7b190e320c924843d0962198421088710e4a1dbc35780cb01da45b460947fd8c56074c319841b0b8a17b42fd80070096000432a838b105226cc23b82f30e06022c42a85cd24ae1ff469b48558cae19640488001033a04344d98007001231a466c835f0cfe1c9e07980ed0e4d20a631586330836171400380010caa321c6378c83101a042c33085ad01260bcc43780e888ef195c32c8476901b001c90f45fb800e012c00080e70bf64afc406882917c1203607380e103a64afc37c86570cb2036c000819d005e09b4319862b083616ea37cc0070096000464386f924f917ee00384b901ce036c02580010cae19642fd8be1101a067401782b5105325cc2e686f9096e34a2406c4b718f917ee07380010df217ea3fec661171917ee003800903a617b407380db0096000432b86590bf626cc0ce802f021a045c15a814f01e603b438187270b9a32748cb8c288e0718ac319841b0b8a33ac38587028bf7129c07380db000e012c32c8c8718de31fc93e808d007a0ad4609821b01da17ea0a7c4a7000e012c031814f0116032c357876f0d7e1db42e68cd118c21cac622476d80c631a4624872b19b1053e25380e701b6018c039814f19863154046835f0196479c8ee4761839e31a4630872d8b9a3152395c35f22b91c9e6559197185d1c2e67785ad19851c0e32a8cef19863154365c66106be29d22fbc2ed1985155e2d58c8488ef02448d7819d0046045c23b80e8893700ec242c15b00ed11de07e810703790eb6397869483a712ec381400b800e000432b865918f23384048800a829f001c00086570cb231fc673800ba4260672004c1cf03a631944d98c82800f000400380eb0012002c4c3808f01720c1425d8c968017002400380f3126d002600380f501e6002c004814f075a2f342ab8cfa875b053c000800b0012195c319862b075a01bc17a86f908ee1bfc6958d13096e449c2e68d1b0b76169c5cb4477829e0dbc00583ad0cb2195c319865b04de167455d43ad829e0004005800701da002407586570c6618ac32a83ad18461bfc047916d1a2617345cf8857084a12dc0748327173a17ac91f442599961bfc32b86330c56171468885ad172d0eb60a7828f0016001c00480f30cae195432c836f157e109420d9131075a34842e685f321da32721d6c6570002001c07586590016053c1b787ff0ffa03cc00480f5051e0eb40748327064a2b04545861f0eda1c6c38c83bc884b196432b800b029e0dbc004865515862afc319862b0b8a2af42f88cd9084a34c21d6c6550cb2195c5618abf0c6618ac25b91630b8a2af42f88d0a829f002c00380f5001203cc32b8655029e261c5e68cf31a02336c0478cfb2402198466283ad241e) (ReplayFast.packedGroup 6 0x53e0a78cea818305c400080c082e319640b8809305e60ad401286dd02e20a3c3608cf7257632d40218ccb00ce074c94d86ff1a26022432c809305e60ad410d8d1107aa16b42ab8c5b0226005433e87750e46482a360c65902e2024c17982b5004a1b7436046cb8caa1b2c53b85f10bc629fa36ec10b096e03a2360c65902e2024c17982b5004a1a5436046cb8cae2974537846914911b06315855703a618cc2e286550d8233446308d3b24ae1b2c69b46c18cb205c404982f30562155c2fbc6c10bde17da360c6571636294a34ac10b0d0712e407445578cb205c404982f30aae0ad22fdc62b0c66171400086570caa2fc46058bff21e632dc60245f7865605322f9c99b0d49155e017802502a1126e91880a082e300048c481d3243e2f5c24d84250cae195432c836f02e233446308d3b06be28b433091531a6d05c61b7841b0cae19642ab81710be62afc33f85cd06be33622f9c41b0aae195c32a85710bdd05c62618170878b17bc2f9814d1a420f1468645ef8a6617bc1af8cd48aaf0dbc32b86550cb2288451485330b9a2bdc6a1449b8002126c212c42517f1126e31581d30c6617145eb921f231219641b7849b19a2318469d925706be289a24dcbd703a6487c402816e890b24341c8891a80fb19641af8c5f18d219fc03e4477800219645f88be718ce302a0bcc6570caa33ac0bc84758cc22982212c2811a05098600086570cb22fc45f38bf921e646320bfc32701d105be1b786550cb205bc2e68adb0cc209820b7c62b0c6617146988d430a6605ba0b8c4b702e2344c69b8d3b06de1984216417182e234646a1836f0b9a09820b8c62b0c661714299916302de10942e686fe82df195c32c836f1a42342c55e414f99de18cc3158ce50b8a1c2c8bd40c5818a0ba41738cca818b17dc67040c197d20a0463b40bf8a66342205dc5330299003e14f800f04420604668853319a90036562860c800f039c1d94001800e4a1c32c8001230a001a005c2f70765001e00380010cae19640068c79012206740188477000e00340cc8c790cae19640488001033a045c620815b00161fc4944804b0caa023405d8ccb257e338424485cd0dfe02fc93a81d10386333468c40bf894e12a43468d108177001c0068199017607440e18cf51a3102ee005800d19e6001c0cc8c790cae19640488001033a045c620815b0fe223ac34a87730d560b8404680630caa032c25384ab08e9003600580070002195c32a80bb001a4afc24480c50182195c8988095000e000432c814f017e31f20a7c657012a000432c80bf000e018c63a91d7190e03d425880cb0d5e1dbc39284b5159232ba062c06f0caa13041818170801b195c05d80070002195400680c1a36a0022006c00b0e3a195c05d9131012a118400380010cb200348b78c7d199e03d44d9819d022e21a2006c00b0176195c04a80010cb2003405fc19d00622a72006c71d017e11840038063190e31d46379249096203d425a8caf07b231ec21e8d27244a003412f40bf8cae44c4003800100c613040608caf00620f648ab8c7b18ea31f46378c73007e10f407a807b0d2a1dcc370855723a902ee003804b017602fc95f880d13661d8405d80bf257e203432b8659012200040ce811700161fc44d98a9500c619540628c61188a339c01d815b01161fdc06584a725ea15c469b40c5817602fc95f880d0cae19640488001033a045c00587f113662a540318655011a031406584a7095612b40b740c5800e012c95f867f00c61aac3b98695018a173424d8c3a818b1aac3b9869500c6126c62440bf817e02ec00580070002195c32a85ed0bf626cc06281cf0012454c62f40c5801602ec05f85ed0bf6195c32c80910002067408b87f1136621c405d85ed001602fc2fd809113661fc432b865900020674017810d022e053c003804b0d06031406184ab095a11b40bf40c5a52a023432b8659012200040ce8117021a1fc44d9806301961aac35787730ede1a5435f876d0d8203148ed8c53090a30e2062c08d00c6032c357876f0dca1aac3b986f70d420adc003804b062e45d42f180c50732098c2348005043a0d7c0508c51058a3042360c06318ae30f43958cc48d07195c32c80910002067408b810d1366215c36045fb800e0004643880d18ea31fc63e8c6f011a12b42fd9237001117ee07a8093000e012c031865901961aac35787730ede1a5437b86e50bf631341af885d04ba178c10d86dc8bf703d40498007000219642fd802f022a0acc15a8c33056e034c475831502ca05a41da8c6b243a32022fdc00100e2054a05fc0bb0016001c02580bf257e20344d987f10ec22a5440686570cb20244000819d022e04344d9841b0716001c02580630bf6023406586af0ede1afc33f86830b9a3064624468380c6306461d467f8e5a31a22fdc06319ce3184622808b02b6468a175ccf919b6173468040bf800e02fc00484b9105102fe00580bb0bda02fc32b8659012200040ce8117021a00bc4d987f10caa053c2b880bb0bda002c05f809113661fc432b865900020674086811708360e2c031868301961abc3b786bf0ffa02ec00585ed017e26cc34186570cb20244000819d021a1fc420d838b05d617ec94a82b70cfd1a0e315841b0c6617140468d3b24ae212233fc41b0c5618cc2e2806310aa45d48b985ad245a0e2442e45fb99f2)))) (q (q (ReplayFast.packedGroup 6 0xd7c50d417983ca0f120bbc07d0796003c072865501c618540a881e5029a169438e81cb0112196c32c82d703720f141b78179053e322c0bb8c1a853f019c8ea822100ce1ba437287450ede1acc37882a5053e11b415d912b019505e632c8cc5191e4b7c0bc8c1e878b1c7466d8cc3191a315403383b701ee0d7c4d741718cb60b5c0008bf30aae2fd20a8c07d079600dc1c7815106de0f1466a8533085905461e28cc2801f01f438e81cb0112195c32a815119a2339c033822106de0e2c23290ed00023004026836f19a21c740e5800f0eea1c240b8830d897604040358083061a085a0b8c001180201ac0e583b525220d7c0ab8c60801f0004600810101121b24377800f056e48bc8e8819f02e23112232cce719f2195c32a865b0cb20b5c61482bb01e225d414f897b0dde1dd435680cb0a9a43b469b438b99ce0dbc67c83cb193a0edc0b9430d8c6618ac32a845309c20e2a0b9c6591511054603e86570c6618ac32a865b097617b487681090be617ec0a7808f02a201ac02681730bee03020b9c04d0bf60dbc08486570caa43b438e81cb0112196c32c853319aa019c0b987750d5a1b8c3848465019617bc360830d1a12171447d46c180d60dbc0848659152611a45429177010517be03586570caa43b438e81cb076a4a440ab85ee88cb195c32a90ed0cb218d4254846d08c634b45528453094249742878aae82e7022436486ef02e6003a0a8c1090cae1954876807d0e3a00045f8826121e60884060814d00da023c1b781cb01120004319865b02a200bc00d810d03021b343af86f3053e0adc15c80b317da12841b1859b04ad053e1b7807d0e3a072c04486570cb6196416b8465029e0aec07889750f6a25dc299846d19aa032c11092da88cb000432b865921e611945f145fb86de042432b865521da000432d86590c6a2fd467d806b0a6603043ff827f05aa32c44ba82bd183e0134059808322120ff455545f38212195c32a90ed09761c740e580010c6618ac32d8bf319b6330c675806b00ce12ac29980c10be6023c02685f7810609fc22982d50b8202cc26b860a8be700045f986570caa43b467581090112307407880cb0d561ab435887730eea1d7c35086c90e8617cc10885730a9d17ce0788089033e05f413f8003169e02722f6c4bb00fa1c740e580890002195c32a8659079617b45f88cc3198a322c035810506de0edc07b87f515262a2c234846d0a662a140658cd50d5615b43b9857309aa1b4c0fd81a1034630e460d8055010517b625d86570caa15c41e245c5872225ec13f82d48aaf000432c8beb02ee2f8a23ac6b101950f16033807d07961c740e580890cb200dc1c783c506de11d42168533194a0edc07b8a9308da032c35687750d921bbc00782b9197a09fc684442d809a195c319865b0cb210b223ac04d0cae18cc32d865919f614cc216c0c121d209fc2d08aba878b025c1e58cdb191a0a54211438f8cb6196416b81b9071e0dbc1e2842d0a6632940bb8c2a885b195c32c8a8b12ea0edc15d8c16878b195c32c8c8f183e33ec0d18533123d0e3e32b8cdb183a323467581a3076e14cc49540378002195c32c8bf317ea2fac879836f006d0e2e2e0860a82e70adc91791d1033e311c0b8c11102f5053e32d82d70cae196460f8c2b0a6625d45a7827f01830f1c0a6407d8caa196406080d701c6034407281bf00fa31e463f8c6f011a019c17681d3243e321c95d803d056212b46368c13056e010c0a7849b01de25f4635866103ae31341af8a58829f00045f4848b091a31ec22c832f09d901f60a7807d000230041408d0680fb074c2f6807d0182038c06b86330c5619641c5817303b605c495d803d056a06e4019838f0112000432b8bf117ce302c5f58bed17c6019c1af84ad0086068c0778915246611a44884171818218ac1c581d300fa039406e863302e2114c92743978b9a2b5a0bcc1a3121905ce315838b03a601f420d80c101c6035c319865903d205cc15a803302f20e3e2de90ea82f3000432b865517e22f9c60590f3180a0d7c23a417382f20dbc1e2817282f333bc6618c5506be05e21c5c1d300fa03040eb81e50716114c07280dd0c6618ac92741738cae19645148a210b9a05ca1c5c001181643cc6028beb1a422fcc01e81b912862f8a132c35f02260bb40338221257a09920b7c6570cb228a45108469143901f603e814f8002109203ec62b0182039456786330b8a038c06b86550cb201f46688d3b24ae0e3c0728acf1a76495c31586330b8a195c32a81d703ca34dc330842d17360dbc0ba8ce712a200f40dc407d8182039456785ed0c5618cc2e2838b243202240df80e301ae19642fd814f03b605bc03e828f257600f415882b503720adc10d83970aae333c6298c8b1a2a32b41ea81130346010c07780150be602722abc35f18be313c60885ad01de0e621cbc39724a6492c1cbc6570cb2289c52e8175122501f631586330b8a19642ab807d199e330c66b836f0b9a0e5a0b7c62b0c66171432b865919b231a4698835f1a8e16ac5138a5d25a205d401e81b91225053e2fd80c101ca2b3c07180d70cb205bc0a785f7056117ee06080e5159e075c0f285fb05020f2405f814c871f31841af8a2714de29d41b7838d0bca339c51e838f14e101f61af807d06de31522abc65917ae11de1b78bdc82e300045f9836f08ed) (q (ReplayFast.packedGroup 6 0x7a65a7917282e3195c32d8659009e01349148053181e129448f892108d22472061ccdb191a1ca467280f700d245c2060c655060612ec3088617020a003c0e583cb257e12248eb806f0cb20e3c04b808f01d207a40a68533052a11cc6528d2d260e0dbc1db80f700d22a4c8f08469056e2a1491784d7245500de95f80010cae195432c8bf317ea2fac01b817106de03041db8303098e003c5498a8b0c222ffc2348a851812135c2508a8308762fea03ec0090002030c004800100fa074c00482770002302c00092bf17e609d41e480ba818709dc5fc407d84ee3002007c4c50d19002632b8655018643b4061800f18fe023403e8c7919060024643866118ee321c63a800117d218cc32a865b04fe18a4642859d0c322eda004cc79054a31dc6378c750976320c8fb800900022fa4080806b0e3a18cc32d827f18da1674130829f01e2304c0268083061a114c071927a853f08740338655073245cc2d282b9053e1852130cc750976195432d861704c21844189831105fe0b544c142a598de31d464191f718f200240008be90202019c035871d0c6618ac32d83b5078e09fc0f98c6d0b420a94609804d010632142298c7d0b8216ac5bf429f85fe31ca061c00f18de019c63f808d00fa31e438e8c75009619641e58c6b038a0edc07b829f0186487c6438093095a032c35587730dee45d497e82b70bc628dc15940c398f231bc02580c308da108a061c08d018603dc0e2806722e10bae04990e0853f01f40078c7918de1c7463a8c6b01ee31fc04681c500ce320c8fb80cb0d561dcc37b92fd0c2e098464386191909098603386550976184430582ff0b4a4b120f9c05321d1003e0078bda8187131c32b86550c2e18440718570801f195c32a80c321da003a0b7c65502de0e3452640bb8cb20dbc1cb400f801e01f405d8d3b1a6e198469d8cf919a218cc31586550cb60baa05dc261001e01f405d81f3053e3354319862b0caa196c31485bd1a8218642d48b1115a20e345e0429f8c6618ac32d829e817702ec6a14261801e01f4319862b0caa196c1308cd119f234ec69b866105d718a42de8d390c3216a45e0426180fa0f1c061800f0c6618ac32d826105d6335414fc6290b7a0a7a175c26103e618cc31586550cb618a42de829f1a8218642d492b915a10a9615f80f122e90a7e32b86550a6619842f48b9f04cb178c5cd42618002195c319865b181633646a1827f0a66167452d835f18d2075c0008c0b00d6055a0f9cd0119f614cc3308d01198a195c319862b0caa483c8cf4179857225d2061c00f00fa1c740e580890caa19641e5817901ae038c0618cd119f234ec64e8067076e03dc1328d3703ca31844d2835f1436290c1b785f50bca339c89491e0818705e407180d700fa0f2c0078659018607940f982b117a60adc0a6871d039602245ec83b701ee26942368bd500ce45d20f9c3cb0e3a19640a781f3191632346558c4f06be11da0f9c14d039602241db80f7134a11b433f806501961ac43af870d03e6173435d8cc283e7072c66c8cef06be4a420a7c65905d64b0456b40c380fa0f2c00781f3198a323c0618d0119f6019c0a7417980fa0f2c007871d0396022432b865502f2334467c8c9d00ce0edc07b838b04ca34dc2b884a704c109960008c0100d6327469d81cb0112195c32a865925ea19840658afd15321aac0ba877312661b4c91481b903f603e42ba91071a6505ce1b7817282f301f400786570caa05e43ef81f284c3019c049865901ce0ac415b917483e701f41e5800f0cae07cc130829f076e099466c868b19aa14cc40d814e853f195c32a865b1956329429986610c520c6c654426581f201341e582650396022407b80670e3a12b406586af0ede1c941e5814f00d648ec25680671a5a0f542d6842684cb350c299842284c3000432b865518162fac8798c05076e198457e41f3879619540dc8265076e09840f98067104e198466a4265879602ec6524261876e07cc256814f17bd07ce32b8d43185e14cc0d1892a82f30f2c32b8655198a323c0618d0100ce053c3ef8cfa82ef019c12f41518126196c32c91b90561053e38e81cb0112195c32a85330cc22bf446d81f503e6154c065880b0e850306000865918162fcc5f585cd06de2c5a007c07d0cb61964007809305fe0ac415a8025044a0b6c06080fb24e601f4007809305fe196415a80c1043600cc012871d0c6618ac32a80e50c2a16940a781d700022fc45f3806704be044c1af897e818301f4007809305fe196415a821b00660094319862b0caa0304072861502a2053c0008bf117d623bc03383b725f105460198025000218cc3158bf5029f43942e040c18cb6024c17f865905620ad411282db004a0adc008871d039602240a780c100022fc45f588ef00ce0edc8ba414f80022fd4060c0f924e5003e0e5807d0caa003c07180e50c2a16940608cd119ce053c0eb826518c1053e673822100ce33e464e83b701ee4be2060c655001e0394071861501a2037403e86330c5605440eb81db0182053c91e8260829f075c2d2871d19863154033811306be25fc13140c180fa03040a785fa8183196c16b80010cae2fcc66d8cc319d63154299835f0182259c13f8b4e82a3195400780e501c6185406880dd00fa18cc31583cb02a207940bb817906de48f4000865917e22fd45f58be7076e) (ReplayFast.packedGroup 6 0x2946814009801e00240ea91af035a465c046816d13660294025800d078e05bc0a6846d08d200dc95f848918b201940e780c104e62d3c6598c3f1842011c078849a818300340528cf0806f00240b689b3014a012c00683c7001e05bc0ea91970cb603040ce80c2801f02946818009001a02940b9808d02da012c1e3814d08da00dc95f82730912003c2448cf11922073c03280f7076e473c8ba400f811a26cc6278c5703960edc0074037801205b44d980a5009600341e3814d08da05cc04680910cb201f4060871d029e00dc06280e3037e05c467881e9192246dc32c80f7076e45d40658a1b0d5e0a643b78c3b0d7e02ea0f4c0090cb64a0c0cec1f3094905c64d98c4f18ae03dc63140c5936605b4025814f02e201ac04886570c6e18cc32d8659235e06740178117037a0d5c07c80ad04ae166c1ff8082814b003400489b3000202946008d1319f2318413c827f0e3a01946688cbb06be087412e86e90e8a1aa406281d5232e46bc614819f0333021c07882bf00860272062c009001a02940008c0104f2334413f8cbb043a344c38e89b318c201941af825d0dc21dcc37b8cf902da012c32c83cb193a03dc1db8a1b062a0a6415b929519cd02960b6804b1366024432b86370cb61964046814900d609e413f807d033207548cb8101235e067416d819f035a006c94a835b010603140f480a5169e097c1da820b147e023432b8655039e09848ba84a7095611b42b68cd506be259a130c6330cb616740788c1b06be25a212fc62b042e0dac11bc5270c950296062865b05b601f40468657198a30f460f8cb119b64b7c02382bd043a09744b386e908d21d1435480a483d3314c62b8c51182230c45a7821d01e2010404e86a50ede1b7c11b4199936601f40a4808d02da195401b8199199632546798d1b196a070c17080f7043a07a48ab80e301ca078468c91ff073216942d486150dfd07a610e82e1011a05b40258031021a045c620804703d20e6412f846b053d07a62d285ab21d6344201bc3cb136601f40a4808d02da012c38e814d08da11bc23481cb039e0a5407180d103d2323c6458c8906be4a8497d86e90e8a1acc34480cb01e21c84087803683d3073c38e89b300fa0a9494181e901ee0edc06591750d560adc3b99295245e1b4c0cf8260854b0a940a8830d076e2d3c8ba430d983e32c466d82bd0086126a14ac9b300fa1c740e580910cae19640ce810d022e0a546458c89186a0d7c10e804704ba0a7e00a8ca10dd10a5632b86590122067408b91af033e073c38e89b300fa07a407b83b7019645d435582b70ee64a54369826183ee056461b82b9187507a603e8cc5187a32c496f821d232a02ea0e5c9b3189e315c62881c501ee0edc8ba82b705724a5462a416f811a07548d781ad033e465c4d980010cae19545fa8be7197e2f8c5f282e300ca073c020816f013a1a8c3ba86ad019612ac8768c0482df000415b82bb252a2fca007d2bf00d2207c62f800f0cfd05260008bca8177043c0ac8148801b0004006827504ee2fda01ec031082d00de0238014801b00240008037084a024432b865903aa067401781cb0062006c8d781ad232e05b402589b30c6618ac32a865b0c6a00f40b9827d255a167400681d30b7a43b488490eb0a1605bc0f484a5017634ec6148cbb1a6e0af4330899883d300c400d8459082900364d9816d0096075404886570cb2067401781cb007a05cc060801b0046041c192833901d2003456280831a0e13243658d0c807b0a0401e41cb8cb24a92061c0c3029903060608c5882e700045fb403d800230045f985cd03a6302a01bc001084a002431b80910cae196401b810302e20a0413e835502e600f417982b5005e066c0bc81bc829f053c0a64173801200dc14081d3079205ca0bcc06b0c6a020c0f9814308ba14220b9c0370502040c0b8806b02da012c4d9808308a6341c32b8655017613542b3816f0b9a34320b8c04f0122195c32c896a82df1c0c67240bb829a19fc23480bb06be330c2e68cd8801b1954006414f88d2316406080ba818711a405d40c186be332205dc16f146101f6032806718a500de0b6804b1366024400086570caa19645f88c0117d62f9c03382ed011a07141af81d3181612b42e68bf3252a4aec01e82f3056a0adc5f68be3005e03bc021849b22ae11a40f08a610cc23012004c001001200dc5f4827918ed00de004800100fa00dc00492bf0cae195432d80bb0182030c13c827305aa341c876836f0cae19646788d090a6625d415c8cb2818703041b780bb006e002495f80010186053c1388bf6829f00045fa86570cb619645f682d502f1030e00087408183002495f800117e609e466e40bb801209dc000827517ed00de01b8009000201f65fc82791a0500de03e83cb00124afc01b8cf9193a339c1db8172806f01f41e58009257e196c32c80370182030c13982d5029e02ec6558cc1057223e2061c1cb07964afc24491d70cb6336c6778c8d095a03dc1db82730c5233b430c882307290306004807d079600dc0e592bf0912475c32a865b0606003c25d86110c2e0304061836f02e209e4139814d05aa0a5414f826103d20a9464780f1182d0a9607b80ef183d0a7e254846d163d0a560348d0484c3041432b8655011e02cc26d856683d3032c35587730d4207a46478cb1183e068c02182bd0139))) (q (ReplayFast.packedGroup 6 0x3a8c0208f0080a301440414a31884e0a1a516ca1301d202441c146718ce21a7a514c2b925610a862e682a0943b016c0a14a1b8b6e09b20bdc1c9022605ea509c09305fa03a24d7c12322a9269603291a293370aec18b499980be00d24c9c21f057a4ac233fc0d501a619bc30840c385be0c5406192b083bb077408e8152883312f420c449183be0dec17e83a88357026c248867f03551cf639e86810bca173a167c2cf130f03f4059497f85321794824497d815a06f24bbc735079d25d62bb86890f0125ce19583ce92d70da4329496984860d520a2c117032905060a2801b0281259e31c859a92a313d41fe494d85fa0ec24a1c4f50a1124de291891e88330f7c217440f881e007c20c492b81fe02ca493c64b0c5a1672490c63b0b41247e27a850a923b0d041c1491b89ea143a48ac25106b5244e19c862892231004288490d84960d7247dc4070b4123e610583c891d706342a048db8b1600d2459c339079d22ae09b850e90e3162c2c4803490df13d423b48698c5e11da42ec3231a45202e30286031015215e30280e890ab082410180e8909304e41ad482984960d52367c4010a1119ee33d86ce904f0894157482386560f1a40fc1eb0795206e336837e901b12e4405c4e701d11b4617e837b252d19fe33f86d0895b0234256868c9013023c07d80e8900b0164058442187aa110c1d6c421075a01ea3fbc7f71bfa0bc470347fd83b6042434147f785ca0b8c71247f5809a02c23f8c2f90c4a1ed625d860e8ef714e4239477781aa034c308477582460d040ca4773822e07540d68194824b06548d3812508ed0a8615c821f05411dc607384ec8edf076410b476da1ba13b23b5c5310ad11d8e25c856e8ec30bdc19f475f87c60f8431f475b893e19723aac3dd08211c0e16787028ea7180c2a2475183b20ea23a6c581042d1d2e071820e8e93189419f4747807201da3a2c0e709d51d0e313865c8e83079c1d4473f8baa197239dc1d9041d1ce61ce80e88e6b0bdc0f386948e67079c39941e9827e051408c835483c7078c03681e88e670c148824731898610ca352c6a30d491cb64d481f88e57130c88f4723896e1c8a394c45708211c9e06980d107511c9625b911e802b052c88d80148e470f5c88f47218b32197238fc03308251c7601782568e3704bc11d80348e1b1c341d44719a22a095a387c9a300f51c3618285448e1712dc052470981ce0ea2381c4a301650a8616f926905411be6337830507611bc6017811f06ae095a377d13f0b351ba64d180768dcf03fc25080b28dcb0154371c0ff015d073e15d82df01161b3400281ce8dc31a2c1dd43dd87ba0f6c31f42d185a2197236fc0f100860afc36646dd821213aa36cc1152219073e16f81ce8d9b021c8f9449b810e126a1ccc06707311b2e03392f882f3013c0bc46c980d24892360c2e325f91afe32c91368177070c05d43ed83860fb235dc1c323d51ae617392428d67000487946b18cb244d203dc06300f501de031807680f3018c03c417b811205ea050c08701410a8604582a082fb02240be418181120602210c06908410276043809c883f01a420f426380ce098a0a5c065029511c60468470813f021c04f40a3810e028a151c08b05451abe3b8874c8d5b1ddc39945f58ede17d2355c76f0ea11aa63b787388d471dbc35c468d8ee645fa345c71b0e311a263a587488d0b1d2c39f46818ed61d6a33fc76b0e6919f63bd87548cef1c3c3b146758e1e1d4a339c70f0e8d19c6387873a8bf71d7c36c45f38eea17ca2fbc7750e3d005634280148beb1a0400a45f38cfa00520cec0f300c606720b7c1c102dd17be94391868bdb190c8a545e98caa3daa2e2c0932279155e02d91328903025424040b7811e02da059c08f0165120e04a8482890f0254243426d80de09b215ac09305690ab604982ac855f024c15742b181260ac2159c0930565153632a86768a8f1954339437f8cb20dfa2a2c6550ce1150e32a86748a83195c2a0453f8cae150a244c6570a8911de32b853e885f01c4217408380d6020a058c08f016102be04780ae816b023c05a415380da054a1c2c65907090e0632c838086fb19641be44738122435a0cbc091032d06560488194833702440cd446f8cae151a218c071086110ce0388432801b1184006446b80022532232c6430c9510d61ef9112885b014c87f442780de4342212c0011815108e0008c04878b00046014397800230021cac00117fd0e3e0008bfa871700045fa431b80022fca189c00117e10c360008bec854b00045f5429f80022f9a14ac00117c909960008be284c300045f4425f80022fe212ec001181107a61829272839f297c15041cb8bb219720cec80900ed05c60eb806d233105be0448111034205ea0abc11502ab01b40aa414f894619720a6c5dd05a9032e06581a30342394a065ce73034a3ba2062c06d03ae055a061d1f10ddd03062c09100817f160c10940bd83b615fc10840a580e210d2025c1db0add00de08484ec801b002496e800905ee195432c83b301ca0eac32b86330c5600340258b9f067218445ce85bd006e02f2025c00d014a012a006c009235a31dc00482f70caa19641d980e50756195c319862b014a0ce4308800c814b002417b86550cb20ecc0f391ad017d00de2f58b96801f1c3c398400d8b7a02f42f485e504c900260528d070012) (q (ReplayFast.packedGroup 6 0xafc6e647cd857a37b233cc07100d638fc719843f1c85170e2e187cd086e01c40358027002e19e42be84231c66390c21d8c091c55300e600865c8d331a6418d4c018a0e300a33cc5c30cf2112421e80711801302e24a84ec980315f486146798b8630043e6857d0cf1300e0138017082a17642084679800210dc01380170cf230242c18fd08cf3300c038806d0046005c0798c0b215e42047b385070386050c09f8353033e19e47fe4c0b886e110c6058507216d302e85b8001180b009c00b8c048cf31cb433c4c03800210dc0138017180630262838c05882a072c2084c0380da15f42c18f6102be3f42430ce150876382a416c44921811f364168c0100d601c46b98f091e16112c783857d0f9a2182416c06b052a10dc416844308823c3c788857d17d520b60358d79086e300c3e6882d0a5e35da601c06b00da358c2c08d67180615f46bb4c0382c21e52600c5730b852ffe21b8bea97cb161c2ce45c3886e2f9c5f2865c8b7f170c31685be97f73d340af8fba875b069c1d64bf997f23ddc0d28e7097f3069c0d08e6697ef009c00b85d50ba6104a5ebc64517ad2fd6070802700252fc60e491a497cb038406e806b0caa195c2b684228d4b1a946b38d4903463592352c6a51a9e06946cd46a5834e06846a643ad813e1a9409540138baa120a002c013000a0eb2423c5d30b35205e036806b17e11f8e2ed865c8f9b1f8c40b87cd0c9520fe7998dd302be3e72416c795107e1454416481781c203745fa47e38f9a211c035883f17ee2fe471f87e3102e1e5406e80cf00d607d410b8dc48fc701b40358d950f2a1f8c0b08be5078237125fcc84706d220fc40b8bf90f2a0374067806d03ea085c7944bf98f9a205c41f80dd019e085c3ca81f502c63f7a5fbc06d00de01ac8148de71e72058c3ca48478f9a2fdc038806f210240343278643108e16ac8454bf781c203743278bf58c8215ba5f0ce1102c236223e6c0e101ba1f342b78be097e32fb45f88d6f00da01ac5f9c1591b112fc60368bed00d636e25f6cbed02be059475f4bed9dc6056c78f4be180d6108c5f08beb97ce19725f4c15f1f812f9e07080cf09e217542754be580da01ac6ca835f1c412f8e24a865c97c314944194bdf86ce050a5eec3b917b71a2c3c14bd9831a06da3e6cb1b06ce1f34067865501c21494278873f09d52f5e038806f0bfa170a5eac15f0f292f4e1cf83ca9243176c128892106a92f462c385c08d930b841cc41778d9205da5e6c04d01f2020a5e5c0e501aa085a375c3d909011ae61f3863e8cef033c06683d900ba00d22fcc1b102890c4604685cd04420e640bb86b90dd60c4433b85f8978306e45d1c1bd022e45525cfc4c107ce120a5cec06d24052e6e320864a972f196432e4b7f8bfa2dde32285448e171c2c22f4b7389ee104a5a7c52507f91cf639e8534966706e40db805501652c462c3859a961f0d14099835a8a6b152c29a4afd8bba02b416b4af787ea101401a403d803600f2562c39107752a8e02c80b6909b41ec70b843d210920d641a87ac907b023c04985db04a20b6241ac08f01260cac3f3c24305a51f96121835c8f5b1fec3f2883515461ef455e87ad15b61f9c0ba884d012602447c247e795b61f9c426883c8fcf0e4c3f38ac110a51f9e1c387e70c820f24327857f0a8520f606c80d7012640ec1d98ac110792a8e41a8abd0fca2b6c06d80d901ae024c3e287b11546136c43c8ac510b62b041d9887b0c222bdc43a4ac58f8a2af43d88175158a21d2551c83101362a8c14c88749547023c0498e86906b20d457e8875155e216c3e2808f01220a6455181750f621f6409c81ba95fb20d441c45e98c8a17a2420c2bf1d0d20d656d884115fa20d406d80d7011e024c0488aaf03721ef42b48ea11f2240fc1b782bb20de0f0c82b4afd8f5a210456d8b0f01b6035c048883d0ad22c42420cadb15fa2b6c420864c963f0ecc1e348418c8220f4420854b10a52c6e320864c962f190c3264b1182ea3e42587cadb15fb193406d80d7012a024431786410ade11ba57cd0d90cc92bde1c9897e95bf174c32e4adb86d22142552ca9f150a0dbc5524ad78a421422568c24705a51c1e047809306661c1a567c08f012206ea55ec08f01222af2426c29910992b2675582bd1ff12a960478091154a2a12562c29915452b0e14c8a9e95830254048855b0a7d2a7e0498a9f1582068c0d28ede95832a7c04780931c9a06847354abf81b2035c04a86550766002255ec20b03712abe04a8091155d2aee75b8e4703463ae255ac08f012206e2557c4f509112a96552835f1d6e3c4c0d38e56955705d47c54aa5811e02447b88ecb034e3982551c093012231c2383c5d705ad0dde14c83770ba21a063408706953f023c04980911cc63dcc0d38ecc953b2a743f9838d0fc12a761c4885f872620aa3f3c85f07261f9a210c4a908412a66347861e952b090c16c4a85811e024453fca8514fe3b940d28e6e950b2a147ba4a9384fa0f3a545c02901ae054a542ced1034e399253fc1a10346393a53dc54b0ffd29de02c80b2846308c4119863e94e318fc11983828d8f022c16f86c694df042c2774a6381e203dc6a74a6183be0dec0ca4a5f820e29760ec80e88933126432e4a5b8a82439a529c107149b076c0744a49898a10ca521c2f3058208941564a3f83b20bdc1e183a8946f) (ReplayFast.packedGroup 6 0x13d41ec850e982f34f4241803307ca23ac1594c07803a007c15780e7090530162a2854d0c5e0dec2a04c038b5a00125fbc18d0a7d2fd600f8beb896a120a5f3c18d0a8218f41c14bdf81a60354157803309052f5626382ff01d12d061798286967b18c41be4b3b831a1b1a4b3c643229921862928509107718bc32548338c76170240bc34106fd05de26082ff0c1d001600281768feb171c5d547958f2a2cf42f18b408f2b17ac2f28b3a8e5b161c2dd46f587060b0435f46e981f21fd2363c4f50a811b0e0f081448c1b18fc1ee860b8b1e00d22e2c38307650c5e11585c4862304748e242e5844609b2067c60b01ce1832044c089022607243434017887e365a000c001002e033c221843d086e01b47b1806d00d60a7c5fb40cf80da01ac000829f002e033c32e419d8a663642067c43713562f52000c001062e033c188800105ca005c3ca8159033919ce0d780b0833b1b1c21b806b033a1b0c21d8dbc819f0c441728673086e1ba4067884e8dd33014363c06b18560a92067c4370a46033c42146c380d606746e340cf81c2033c35ec40709d519ce00081590f2917ce29d8196895b070c07b89a4893703dc70243d3a5621bd4363439589fe18fa18bc15b0f290c460008673000204a4188851110650c4621b806b078a2fda172c00100d61e54172831102b60574708431185ca005c036806b1b1211047a842e580d61e540008129102e05cc21b819c8587423484385cd207d01c60e8814a802f307c21b801700e201ac1ca819c83f30c3c1de419d97be197200bc01700e2326206fc1c3033901260e180f30e59005e0388017000205940358395025210dc32e804917ce06f43c3408b85ca12b2030c6e90dad01260388001002e01240d38437185e26ac75684491d610126038806b072a10dc188401780e201ac1ca8001086e01b46c7810f107636fc0ac81c3029647a436b8017009203bc24d40498ae601ac038806d1b1e070c0ac839503f2069c24d401780d601c40368d8f000220ec6df81c3021e05640a586c323be1af421b806b00e236fc07080cf09d613c430b80df002e01040248d5b0942389a00bc48b24aa01ac038806d1b1e043c0378de300c217cc6ad84a11c4e125c00b8e2f1be20f4c0454017819e005c05782b700de01c40358de3058637fc17080f7062d17ce0d3886081bf122c92a806b00e201b46c78dbf021e01bc6f1812901be0184012819f12fa259c6ad84a1092e389c717804907a6022c1578df08117022c11085f292cf0104430c0ef013d20ee038806b072a10dc5f5806b00e220ec2c18e30907701ac038806d1b1e19ce0ae87948b8701040d2812a896718bc28543ad808203bc1d642958c72143a022c40712ce143a000c5c3000210dc0138bea8003000414a8c1700e201ac02284b30b0636fa259c06b0966160c6de44b380d610ec2c18dc6808b000414a807100d601144308e0c808b19cc00082950b8601c4035883b1c4e38d4038806b072a10dc022849b9ab60c465f3865c808b01ac0388395038e10dc07780450cba037c038806b004a126c31385d70c422fd46ff82af1c6e38bc1708df1096616a4188449b81c2037c067807100d6018401284ed0916177424a82af1c5e37c425582e709360aec15e8dff04f6374241dcc171076148c4274be781c2033c2518c1d09d920ee14a800100d620ec6b8843b17cd20ee60b84370046005c0a183670a59009e2a480e101ba01ac01380230cae32bc8ab86b310752f9e000806b180d2f56036806b1b1a10ec6cb467380020a54038806f00d6378c6f0843b1bd1000633980010cb91e961af86ba8e5b057c39680768ce71e942248673182e10dc038806d1ed22f7c5ea8fd897bf160c5f347a5800210dc5f58071052a19cc83a8c171e0601b47af8023002e160c7e7815f0f4a148c5ef4bff8ba62c42339cc1717fe160c3ca8443087a0a54339815f1fa52ffe0008bfe9803057c7b1467380da3d8a14ac673182e10dc0138023002e0a542838c01082a050c1a9859d0c66300a61acd631867110c7634295886e01ac14a8bf6986317ac611c3910cc91b160af8ee68ce710dc4d5806b02e619722aac6c50ce6155260bc437182e000460f843d088611046114c1f982e01c40368c1f1eca112c7b44c1f982e000421b80710f2a058c60f4c1780e201ac60b8e31078a10dc720843b17ee38a260bc43700d6305c4d58c2f087e097432e4c2f80e201ac616c3950cb9111621f84451c4d30ae07080df004e32bc614d1a90011309e6bb843f1af5304e22184411e1d20b641690ad089642c2416c447105919e621e8443088242d22e1c5c30cf2304c2208443087a000421b8c238cba26ac85a4c138b8619e4000843700e2304c60fd0c108922fdc8564c138cf2112c2238001086e01c48588bf78cba26ae07080cf093e2fdc27646798b8619e421b80e1019e01c40358c1309da307c611843f088a389c5fb89ab0cb9308e60f8c23135610dc06780e109da2fdc32e4c2380e201ac610ce35087238b260fc0cf086e038427689ab00d601c471884370cba39045fb843b1c51307600b892b1833175c32e4c138b8601c40358c131832306e7188e290876390260ccc13182f01c40358c171c4e111471a4c1780d610e421f8e2c9827170c33c875b1357038406e89aa9823477c18a4c0f82c2070c0fe4c098576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c2462cca101a6020c4628381062e2d02462c30105ee0a1a27fcd010a4a339446280e303b20cf226ccc61197e0e0c32c873f09fe253415580d1067e0c5c00e86bf16ba13645a78c7089ff33d423d8cbf006600bc67084fe94e319645388cbe88f7318423d8be70c7a2d825f3c18d11d6122466c8d1496c306341c18b6119b2253223dcc6117ce11ec27a8d8c88f7063424488eb08f633642b74d2f85fe451a5f3c341031a2f9a67dd147098e30ea672d263118913666978cbe8993132426c4cd5806613fa630cc17046627ca60bc3671635301e17f82ae97cf1afc5aec36722312c9640b864a918b06dc0dc886180aa050a40bc457108d08ce430823313c10ef64628b2484670ef40c6834104660ef440b8b5c96c314fc60b8c0717be03946304817831a205c1d38861068234fc1c182fd062e32fc01286bf1a622d842b18a2d010229bc1434b6b9a2a12225aec341031a1afc40b838322322d7440b83411c0d2d860c68be70a7d08ce65f802504652d760c6839d07822ccc06a8bdf0ade2fda5a2c68f0e290ef666a83bc95d7039427543bd8cb22b7c43089e1077a0d044308e4f16c10ef61de88611cae2d72464c12102a90ef61de88611cae2da21dec34122b20ef241bc36516350ef61a08861077a393c4c846ad8212085c247c0e509dd0ef643083bd1cae23221decb6b0682391c67288611c9e2bac5a28837061e07d42348cfb0496167c1f583bd0d5a123a5b5c34110c2393c5b54e578682393a729c4bf1a79393e1b388289c9b092c2cf42338682176411981891c8e339467d859b0b3a0fe487148c58a2a2312723c13504aa0d6a715c01d005e050a714cbe51c5219326c6c18d1b1938a602f858708220f5c13885c09c4f18c43264e07929a03440ec8b32929b0e0c4a6837e8c3b0c3c30e4d2f803a00bc6974de1880a167a6c6c63d09fa32fc00e8d2e85e70bcc1be4d71897e120a6a7c2690b8135262e98be49a8f174c2d14d319a621afc65f801d006610442cf4d43836e06ec07d80b29a7f174c1194d3b803a00cc2084d3780a60a1a699c24d0b4533ee2c5858919f534c631d858b197d34be0a18cf49a5b16b43644cd981ae3362695c0cd01b613c2694c09100423412693ccf906f934960738d23a23e16fa672c091005632fa430c861080e10046724233997e08cc1c148619a46218466a8ce49a4727ec1a081391a43092c1ad4d1b8bc6174268ac4bf0add344e2e38a0e9a2317042dd826b0c21343e4fe854b13dd34362158d0b980a0fa2684c3c904f60f2a67accf506fe341e0ec81b69a0b0dfc1c0809319f1340e04880930701340606680d7042e2ad267dccf9006a062465f4cf9868e0d2401a4c7798ee33a267bc8d308d2230267ac1b7037603ec10b4c6f98de1292679c30f077133c617982ae99df0bfc2a34ceb898e151a674c39f0a851cf6234873c99cf09c43264ce599ba13a2671c62f0a02192a670c62f0a06192a66ec5d3172d336e2e085bd098a447a66cc0e303ce0cf266bc5d9080e2c4266ac5d9172d1ab6356871299a7161c2cf460d8cb200d41a3860c992b0f642434c3f987e3252668c407199f17642cd4ccd8bae2e5a662c3d917d531ae6358cc49997152c5b74c6b93c22cec27a854118d632f45f54cc98c0216fc17a8628998b32f46024cc38b1e18fa660c54b16f932fe1c1837f05fa0aba65ec5d5172d32ee27a8509123e32e61ec8cb780ba104a3acc58b047a1672357c5d3190108fe2c5823f0b39028694780a08b5f1d6435785ae996b13d4659c05f1963016c2874c4f8ba6313a656c5f118fe460c3324cab87620df2652cc7f23063292654c143037932962f8866299430ec419e4c9d896a136c69e4c99855e0df264bc6310c7616ea602c4b51a792f9e5f38c170982301264ac39f167932460c883a70a8218bc2a14c8f8b46167420588da991b0ce41e34c8b8d564882644c2ff06f905fe19d817e990f19042a24c8380ae02da35cc3e50d7132066278bea98ff17c42e74c7d898203a263dc62f0a81310662082ae98eb0cbc63a4c79851a1ba416d4c778c621ac2370c6e10f0531d612382d4967b2cf42a14c73896a13c246ec1f103da2372638c083050d31be25a8c9a9887310c4964c6d81ca0ec2635c01f07b231aa455c409115531ae2878c69822e04f2633c7730b0931960178031056a039c64d44d989b203a22bcc6890af119f633e876498c700c400f814298c3085c0dc4c4f87ce45aa620c2f3188108ce1198c4e98bf04242784c3f873e30fa62ec4c10c21316e2c38c5498b31d5c3b3861a98af0cac6224c558c8616ea629c6410ea531460718216989f08942ce4c4d8bd61992624c1d501d11f2e38290d2800300043e54c47848e168a622c24705b5310e0f788b498830bfc31442fb84560bec15a4c3f8a9a150c3228176987b11442df4c3b8c82150a61cc6570cb930de94f86648e37092438d46f1822a1bc2366c0f10d99073e07881ce82f304140bc482d8c760dfa2e1c1110b8519e633c882c94bf0bdc52f46c181ee1b022f9c1e10be5298e07a8a6294370c0c50d4c2f8722199a37cc1e70df130ae1b1890c8e0703fc38140bb80ca02ea070c6570cb2066c01891a701ca326c0ef8008804f0374035865701c2195401385710845307e1a0837c8ef707843bd4abf8cb22afa603cbdf180e02ca60ecd3d0906) (ReplayFast.packedGroup 6 0x151a884c7f10a9943fe2cd875915ed438e02e8410a17f04249394b078a8e0bfc58383810246065a845c20d1fa1215e3018856a10f0be45294fd187460e840744eff9dfe38440ad8f508ccf152c333489b80b201740da437581c6039430840018ba60004125889a80030dd420585d30eb22d6c20385ff0b3618e428781311e1e000401a4f0f811e02542524f03812202542444c1b8cf2306a71fd0cd217e110c71f4c4f8c5e18c4093440b8ba6102c6994c2981ae03641d88d2886eb174c1ba8247113744fc2ce40f981f202ca2ffc58907f6166a1bac5d319ba27ac44d9107189e2ffc1ba86290bfe18042738fd12116020c32e8ff9185205ca1bac5d3189e27ac5ff83fb220e226c3ac83751e0600047724f03819a28821bac9eb189e2ffc1fd91070ba61d6428090870bfe422c1ba8f0f1e050dd666e8c4f210e17845ff89eb0a0e174c44d90e3220e350c0b68a1912c20dd457850878ba6226c3144c4f9136174c84390ff189d3ce60b281591b0d313e2e984d31e7219746278caea10f174c44d9086a20f174c2068d32a1ff244c871820b09a63e741e5489b93d6174c87f8bff17ca161c1fd840d047a09bc44d8cdb0c5e142c09891170c4a348a44dc5d321fe2f9413d827d06762ffc53b89eb0a0e14bc2c1889aa20b46cc00450ffa1fe09f413d817315bd440606d84eaa1ff0c9c19d833913d6174c2d1859d081a162c136836b01060a2244dc1b503ba226a87ac0d70add43ce2b88584a1d316d431f50e5841606f244dcbf3113522761c6889ca1c72884068820701fe42b255bccf9156d4386082828a9e1710347854ab7956e00d2628c0d318a143660ea9154a1af06f40dc81171439434602e81429f233e4459050c183b206d23a2c0d30e8942d601a81891a0942be048915501ba00d281bc1bd037204bc81b4bf397da36e45f98d6e8d6f1adc095505587160c6c132503d980a002281dc3fb09ee143a81bc091006940c6048809307053f9e2e9859c908340c44208fe69d3f40f482a82bb1d3d3fd68aa81b89fdb025481d4e8f83ce0dfa73ece7d206e3a6415e8ff49cfb39f415c82bf1d1d39f673e82bb1fd9258e1c8838d12c51a661c580090d320c324dfc389137d27063178cda8317062c4e050ad8cba4abc0dc508d8ade14fa845cc4f09050dde2f8837695d703445755087944241ee7b18628a0eb017c2cd431ba3160c7415d831aa0af0d041ab503f83be45526a7cb751a9e2e3a7fcc027037206f40488ff9022e49b402e800920770f6401a4eeb9e4e3bac6bb815f1d853c9e8148d9302ca3c9a814c15902b6370a7fec2fd05691a668be86989ff300cc017865722aa46740728481995e00221f2c3e509013f7e6608b749cc318f431d8e6096bb03445ae4fd189b624aa7cec3050c291aee7f08e4120ce3dbc35d902a9eeb3dd44da4f9195c20e245404f8b871a0eea7b0cd7109113c0e23b85410906062c88b4cf5830e150255bc131031233d2510cf610c510dd655b8a2106ea1df414c87051f153b8e7718f029f174a0453c4a9b871a2a6a7c2c1210c7d3dd65e3829915c13dc62ce863b0b12162c1ad8f6b825e00d27b2c343068a00d2785c3fb1e151b9e02c86e69ec7034c06a86149e1f159c27a8f0e9ec312ec2754f5f897213aa79cc65d0c5245440044f0f8ace12240c387629e1704e456c4f03952e0e4c520437586ea2ada56ccb0f06b60d0c01a4ad395b217c45694ee982720d72510c6651442198a772d0d5006a04c42854a2198460e34511854b14410dd61c68c3706e9287e1c68391143d2aa61c68aa8950f41b482a83b71f7d22be1c488ae89ff13fc4664a33950e0e4c5194ee387220e345154ecd830e1222765c119023618fa5e0c85501d2029c5e049c189fa15024dcc9b907262702750c1e707611ce61cd87389d0f13ec2414e6f904e307a735c18d0911399e10181ad1299399606980d1076139861f48cf89caf0f5c2184e4f89a6139c51646b589821ad2703c28b00a20a126c6c1bd00ae24ac0de4d4f88d22d2a69fc20b1a2934d6678837c9a631d0c1e54d1586c622ca677c2f707613396572835499c300640a18ace99b3156c4754ca589aa14b2650c365079131c61b483ce98c32f6c3324be787222dbe3708c2296c3190c11b4b5d81aa15c25a3c3a50c0a151a584c36307912c1e1d28cef06f911ee26e84cb01d108ce119847a95f318e427b8cda8c1716343054af58b1e353a577c3f70a1d2b9611d8249006929a618283010b7d11ee23d8b84940b17f45bf87350c510f4e16f83d292eb177c32e476595f21d9223dc47b04662de2462c30f17b91cf62928b9a8d6b025435a447b846627cc23d823306820d941ab813916b11a164ba86668a6b0d2465f44d980b61c7223dc47b04661364630856716de14d45c38ccb168e2814234873d1a6a31ac50345358466318423d84d90ace23145b78341170e332c5a38b810cb211a465285351a6a1a1424383e507ce1e0431f8c2f0c86299a462cb09161a2b9457a8469199634d46528d3d21ea121c26083e718aa2c1a29bc3670c9d136632c873f04662e0c119847b18c213640b68b8719962bbc5b785370d0a1e0461786630bca29a22bcc5790f0122ae5e6828689ff152c46544d989b218c43258c6109b20d041a48d01068e18f432c873f046613fc29488ab04ae23145a0c0d101ca)) (q (ReplayFast.packedGroup 6 0x146e28d84431af214cc6ba451b9e2214cc78641fd8afa079428584f902a5030e299894080db10dc3918c4a802f07ac0cf81a3034e01b421b80170e46030c0fe89a91dae110476941fd818601b421b80170e46068c0d385730afa2c240d381dd03fa0c660e381c31d8907f60d381dd086e1c8c1da81fd18663b020fec03901de2aea061c06d086e005c39181eb01de07cc40f819f0346051c0d383b50ae635cc6b281dd03be358c0e189a90a4615f46bc84af01863b3c0fe86d70da647a410c814b0a9e0434151c531032d030e21b87231ae615f46bc84af00d2021c1da83bf0cba35b424f80c3230645d2061c2dd05be0b846b58d6906f608ac15a4017903e07cc0cf81a3028e01b421b81eb076a15cc28385850972037434a836d172e0e6c1cf83cf2596022c08b8a610be61c8c03b80c30546005c6c742a381de0ed460781610dae1aa428d40c381de021c6c98e311c72380c6fa8065038612a415d82df22e901de965805d054600e407780c302d61104607807703fa3d1479f869d018e0aec60840c3807203bc061807703fa1a7406381c323be3d1c7a082bb0629030e0af813d1e8e3d041a980c31e650a8e01c92cb01de1b5c36d89a323be01dc0b5815f1e823d1c15d82df0629022e96584371356079c07785731a6234a403281c303fa1b5c36a86db0da6268c92091df0e8e127c25c8da10546367c049880d198a18446d4808b1b610a8e04382bb05be0a8c34683190bce185c3088db08d2b07ac2838585033e1b0c036843701de07cc0d1881f076a15cc9658d291a62070c0fe86d713461c8c3a386951b4d34c678c8d7d08963c6a694d1971b56057c78c49a98b0a1dec285481f83e6067c0d1814700da10dc0f589a90b0a140428387231a52207c32e80dd093e039c07284b508ee04940cb802f003600c4091841306fa176c1574abb82be2aea694c1a3034e312e6b28b099da6110c76d4abb80c207f24d4c1eb00da10dc0f9819f0346051c25c80dd07952626209803102791a5634a8441087e36ba34acdab08863e620a3c0e104c1037632e849f131101b60f5806d16122aec0368133235a127c32d81eb0a0e161425c81a303e615cc06e89ab13120f3c1b281470d2926263a1810b09d91a561da83652596469445f4147833e025c0488a610e6a0f3c4c4835305a503760f58abb0a0e16140f3806d026612e40cf81f309c6037404881450e72213c08ec3650ca503760f5858503ce068c2b98153076a26a406e83631e2903760778161235501b60f58abb0346051c03683cb2596312c55d805d033e31a2036c573076a03bc0f98abb00ba141c06e8147235a127c32d81eb0b0a12e40d1819f010e1d0c08584ed07e6113403691a10d3631a408e40058b56001208ec3b50bf607f40e2811d077e468a08ed2d71e2901b60368c691b4d03760cf8c69235101b60f585850ae601b41df8c691b4501b61da811d00da1b0c8968d7c80db34a403680dd03c2341208ecda51b16047409e406d821612e45e781c503fa1b5c2fd86a91a620b74176869500da360a698c06908ea12a428f8dab1b26457471c41479576141c02e819f03e60ed42b98c69028d146627687391a61051e0e1814700ba068c07791a9135214640fe51af889a1c8a8d6c1eb1576141c2c281a3033e07cc5cb86c304c219728d5cc0f0a331b5c3548518a353068c0cf813d022a46968cb89a8a34744b478b51a1807201e28cbc16b02c235f24d4c0ef1b563c6401c81c302be26a40fe4abb9576142c2909196a33f1d0c26984e71fa20f2a8ccc0d101ca13b255dc1eb01de07cc0d381a3033e025c1da85730a0213e42c2877b1aca3b5c01c816b00f21a6c2fd8c0f03fa2aec0df8152a32f069c0d1819f03e607ac59785230b0a142c8c7877b231a22f24c4c98901362c8a8cac09b1125462e0ca918180364602767d18b03ba3b3a8c8c1e10329463e0f291889d7b3af479c8d6ca31b3adc0af8d64a31707ac5f9518780be00d41fd916c8187087c15c80c2a30b265c8c1c09b16951ade08786b6a30300c4209517f806600c48bf46b7838605640d380410d6e07f28bfc34b07b9073e2e681cea2fb013c0a14929a3120554068801b010512f625e83df014922c645881f503e22202458c8b103de24a28bdc3d91ae1244e2e98912a2ef175c16a51718ab615022acc559096a11da87cc739183e43e41e3516f86060b928b6c05f04ad45ae1b3824b1c4e0d528b4c5bf22cf114c1455163820208428b0d0d50a11316662c85cea2bf017c7f6515b8b5a16a484144718702024c5cb85dd06790a9e153823281930754048810923c5028e0ea8194801f0f542548069011a072406492c7001e490492a8471256205d4051468380c6456a035c10500d6079c341441f89520f5420f4111822207040be515d823a17ca8acc45d020a15f47af4ebd82ca057c75e515382be3cca805d00b06be41b2794c15b02ca3ca2475c6310c5e063440d88ea97d33d4c5f48e1283ef03cc0fb89a9935201e28a8c401108d4526001814aa27f056c0ac8dc68667175c19986289a530064694513d8ba634ca89bc65515bd311e2ed8c4691f7176447d423f8bb608fa89ac4db09050cc6197824305190c86198832101d144ce02e9139027d44ae2c6911ea25319042a283051875449e1238be4a237013c04151178a421612889c6450c12) (q (ReplayFast.packedGroup 6 0x15cc1e580dd0e8610dc200812d0bbe0adc04e86a70bf607ec0e281c31b1504b60af812c818f07ac04b81b91a1206640f585850972017407783b50ae60efc13882ad013e067415b85d7058e05ec0fd80c7038607dc0e780390d99073e6c28d91039e36620fbc3050c2105ee16382b7013e03bc36a925502f6027416f82e1007237620cec599093e45b4019841309c2177a0bdc6db23be027c0778b98804703bc0f980410a0e04ac001819903d61fb42c2805d002e0ed42b9817b056e19742ee819d00ee0b341a98463013e0f2c09e81e70052008c08b90db1a520b740e0831503f617ec37e419d81de010c04e86a10d4e496c2fd81fb037e031c0e281c1038634a408b814506da264c0ce816b1e820dec7ad419d9b1629846c2419997c205ac0af8f5082f705ec001812b03d60104283858503e606640f980410a0e07ac09580030fda14141fe840109c225d2096c3b502d63d441df807b1eb61a6c0e2812c82f7000c09580410a0e005c0f983b50ae6027c0bd81eb079e07ac0f980410a0e04ac00187ed00ba0d4c09e802f0e4245b204fc09f02d6057c7a3409f813e361a0ccc1eb0fda12e406e417b829601de03b816b22a5052e07781990dbe1a9c063812d8bf607ea04fc1611c0501de6e981611b01000e09581eb0082005c07781f3012e0ed42b981ff0dae1b548f49255033a07dc17880770006027c004838b23760c6a04fc0770cb9022e017813c8007141c085858509720ce4276848b013e000c32e925f02960a7a03bc2f1043607f40fb819d076a15cc00b80ef03fe1b5492a91bd025607ac02085070b0a12e40f9865b093e03741e783cb06320db41cf839b08c60a440cc83e502f6022c08b837b00ee04b21f2cf471b0e11047a24291893e12e402e81e707ca13b41b691bd0a0e03bc14886d1011605ec7998d8108823cc2231c05d06a616644c44291a4aa025c169867f0522027447f8901120a00e42f28dd6889b0fec2ef43e59356127c2e9880d005a104a18cc5070b0a12e432d80dd0796079c1e789ab093e141402e86c309120f942e98413005a467c2b84291812e39f4148831887cb26ac24f865b0972017427680cd16ba19b41f280311d96164c20943e58cb601741f283dd0c7e236c20943e580ba0d3c09e43199baa11047ff42f183d6010428385850262025c0dc81f7097207848ab80dd215a4aac156849f033a141417885d709da034c0f083b31cd62d72178c1eb0082141c0fb80970b0a06e40f090ad1356127c55e81310272017417885990e3e461a178c1eb0082141c2c28131012e06e40fb84b903c2455c06e90ad25560ab44d58abd0a0a06740f982f11cd62d7439c42f187660c0414342ad83c2156c1cf9154852310fc2258c091bfd086e0fb872283fb03bc1da8573002e07fc36b81f70d5207ac02085070b0a12e40f9851f078a22fc06e8c7083ef06741da8573002e03bc0ff86d7134604ac020850703e6025c0438437080211348d08573076a07fc36b86a903d61b4c2c288850372078455e8573086e1e843cf90db05ba147c6c98e311c72070c254868c833b005c0f580410a0e161404b90e70a7606e4440416f9d9604f2095c1eb0082141c095412d808606643e6809c82574b5c2c2406d84620ab2020c1f303d601b40958167008216140fe8eea808315f40204111893212fc29d86ea80831404290806d025603bc0f98017012e43940208573076a1adc0fb81eb010e1c8c0968d95053e363c5f981c700d212bc0fd86d50da646f492a82190d1a02740888d7d02de06746c2821b1b160bc41718d991d7a12ec06e421b83be0dec092419d85d20aec6c583bf1d7905be0e3829f096a439c06e85311e72154c17182bb0cbe362c3688d84822336540b6811114b60672096c5210e46140403680ef03e6005c0208573076a07dc04381dd14b604b40e081fb0daa1b4c8de9255022205bc04f809d05220c64034821b0d190c6671985331c5d0a462318e3b095e38ba10dc2b706da0b74149821b1bee14cc6f9421b855a00bc0aa412d81de07cc0ee806d03ee010400b83b50ae636b40e381fb0dae1a8c2a7812c825703bc0f98017012e439403680410ae60ed435b81f703d607fc36b86d50d46495409585c3013e0434245821b0a4214042be8155028e1e243c381eb1afa0a4466284768523065c0cd80d101ca146210dc585135207f46be41f78ae60ed4077806d0082005c0b2806180c207fa036c1f3012e439400b806d043600e40fb82910382071c18c81dd1db10a4607781f3002e025c872806d043600e41da857303f61c3c36b41f7876a0a440f5857d03fa26a47618eb702d607040fb42918386057c0fb421b83d6086c2be81fd0be5086e2c28521126901b60f5809721ca005c03689a90a4624fa061c15f1d8d01b621b872303d603bc0f9809721ca005c04383b50ae601b40e081fb0dae1b5436991bd24aa146c6b98039013e027410d85850d8e3c2429190e701863c1210dc2b70916018c0e0857d097207f4285891f1e0e3b041f2816b02f6044c782888306da119c23185f50d1a086c14882dd055a3bd228dc3b501de005c2b981f300da07040fd86d5237a179c28d45f39aee358c0b088808a3730d4089817d0a62439c28d857d1826309a2f3c3b501de005c2b981f300da07040fd86d5237a07f436390e70a3605f42a7c10d02a9) (ReplayFast.packedGroup 6 0x1f6442287a1001e05f42318475073e1a1c1b680d9005609b406b8095010a00a404980911736054c36881810f820f4c0898dff1c0237b46d08ddb1b0e12a4173822103920e62089c065012a0214049809106160aec18781131b3e37cc6c285c9039212a464543d3812a023c0428093012235546ae8d5b1a9a355c6a98d4b044212a40e486c88303023c1e9818108db356c2d58d5287a737fc2d58dda8303019406d80d9012a021404980910226169c2d58dd91bca36746c18deb05760b7c25481c90c1e185c8b9411380ca025404980911c5e37c46d38de31b1e0b9c11082bb0392044c3e192b107a61bcc23691790301118e04784630f0d1a1e00786d508ea0e7c3e4447582fa003c06c80d7012602441d885c505371adc318914d10d905f6007884501b6036406b80930122161c14d85930f421e1c23a817d0b8a18c466e8d1082fb1e1c1cf88250f722c6c138817c8b27036406b809301222f443a386450b8911d62c380db0126024413982791a920e0c3188e271a220e7c412429b908a161c00780d901ae0ed41d883a90c8a1b542e0829b04f20a7658d87d88537211400780d901ae0ed41d885870c8a17043d083a90daa1f6458d82710f7a05f6047809301331b3404c8d510572355a04cc2bb057a373a007c845012a023c042809301221ebc38785930f0a1fbc43a88251a062a2c40986c3071236946f78d591c3a37f46c5829b05320a7407884a907aa0724089800f08ea1a1c2349179013205f2383c6c3071216ac6ef4593908a1c3c3d780d900561ca43e3826d103a1adc5cd8c3b0b261fe436185ab0e0e377a2c9c57d01b6035c0498091070a18f42c947c78f5e024c04887d70f8e0e043fc4729908a1c3c010802d0052006401580910fb6200c3208b9b1636451c40285870b8209c48b58d0506961ca2402d14701b60364015826d0c1e20145fe85ab17dd20162e98b97100d200e422870f01b603643eb86150d6e1fb437ec5d30c511ade06c80db0c2a00ac13686fd0d6d1fb606c80db0c2a21ac43987eb10ce17941c88e248faf036c06c87d68fb7211438780db01b20db43e386c30dd61f5e62d87cd0ba61842375c6eb0dfa219a361c093012237c43618da68dfb16ac37e47cd8b0e190c2e08ce717c91f1e8a38c3b16362e6c320836d157e036c06c80cd005200ac8b5834b0e5209c45e8860f0ba615f43e385971e1e13ac3e5c5250f9d1f1e2e9863f102e166c28085288e532afc06c802d003200ac143826d0b622f94669863f0bb21404394470f81b60364066801910a21c3c5cd8b1b228e020c13f87cb08b6174c669860e8e1f1c3c3e680930f8e0e343ed916b0fae1fa614c8cde8fb71e843de47c78fe61f6c3d087c68fb70e2443b808f01260a647449033057e3fa412587da8f9b340c3fd47cb819a00643e5470f9a061ebc3fc87af10421f8406d80d90f421ee414c87cd0ba61c3c3f48393105619048a3860f0b0e09e42e047e98126337a3e6c8210f720a6406680190e1e1f2e13f8083124e116c2d1470f9042036c06c809316361934415864307261c3c40e47af811e024c6818ad10f591e86047809315a11b5e56d86d68f3f0e7c19587ac8f0f036406b87ad07511d1e31888328e73023c04881b50fd21ebc55288028e470254048862f09111c7e32580cd00321174041470f8c2a17c48244707812602446ec836f1b391bf606c80db0c2a0364015826d012a379404987071bd6169c43346eb95160364015826d01b6024c30a86eb0dfa1c1c2d587eb10e60e4c40347079bb217346f546fd9bde173471246eb81b200ac13680951c3a36446f2804306be1faa36fc0db21e91b6e1c88e088daf340c41187ac8dab024c048891c8da3035c04786d11aae498c53146d181e203bc9318db68d9b35546e682bf1bd91b0e1b78e1a8d6f38dc2d48de28d53024c6f880951c5e38dc2e6887518b6219a353c5d9191d1a8e019803106950a56203829511f51a8632a864519851a7601884fb0d3712248c884768d330b6407e80b08d2b090c16a4693871a31847c5467f820201422fdc39f0e0e1eb22fac20b0b0917ce07f84a11009179e13682828b87181431445939e0615a227fc4ff11ad154e8078f5506be41c22a7c363191914ee0ed81d518ed147e3e587128a37122436184768a33007438f446780aa02da231c2470bb60b6a1fec2470bb616721f2c4070a110e6e263908686f70dac142431b83c23a3a032c06300c90c6632d82d50d31019603280691b1d0096019802b004a007469340f9990e1cd48a3404d809a03e218ac05712550bc624083d900110bb602e8508858f0e4c1b842ad8bb6449a148c5d90b45098e08b811b0a81086e04982ff217d07fe83485ab200d07f61768262839f11f41f441a5962a2a441c98a3c833b12c4601417b81da01ea0a5c0cf0c1e131c2a1412d85fe0ad2095c4b70865044686983890d2503767e88542818f2f6c562409d8212161203bc043204a42ec2d690ca8087010c80f85a7204d010e2d585a9217901067288ee703463b4a011ceed1caa068c76d4017834e06947bd400383d60ed42b9809703e6005c02085070b0a04ac00187ed0332008c09c81310372197408880c700ee010c1df814b013d010e07781f30082141c0958003002e008c09c813103d61fb432e8585012e06e408880c700ee010c24f84b9076a)))) (q (q (ReplayFast.packedGroup 6 0x10f47e945c9824606522d2c1052235164e5288ab307122bb223acab914b20e24579446d83da2f9a231c0530105108619c828c87ab04e456743d385320446187811085d31764174436f85320dba1ccc08f01262a521b7c095011e024c048809b1d1a398c2348175101d0c2e1258d4885d3101c78742e78a422442076c019005603b214bc5210a15031e06c80d707661b5a039c0c7185d003e007807305ce216a010caaf0042023c0168029003200ac14b42e7955e20e214bc13f206e050a065c6d50f5901ce00780cb0f6201cc14b82e7106a3402173c00f0fb1032e0078875001e1e9c039886303de035c066819f0422032c0478093012211a441882e71ee61f6436a881305321f142ee8a9485cf05d440982978daa1f62065c19f012a023c014801901223de40ba80cb10261b5409e40ed865e095a042c0db01ae0254048908c801f003c06d802d014a003c06d802d223e02140074089857a0aec778408588a21192039c00f01b600b4428911f16c20292031c5d7065e18a2007c063010a1b5406c80d7005609b40be83a9001e204c3fc880706ce2c6c40a83d303fd003e042817d00c6003c0398089104a03b440e417d8daa20d2044c063010a003c03983b501122144076c0d901ae1b541d4802b04da036c04a809301220d9c58d828901da090c1cc864d0e4615c430a807702fa429c29981810f7d022606c80d7010a1b541da83a900c600ac136800f00e621b43f5836707120a2404482430f820a644334063810a018c149c367162d03b6076885f0fc103b61e983890fe50226047809301d9018e2d280850daa003c047809310261fbc03185bf192e02243d687c50f0e20941c48875053203b6744803901da025404990450842410a044c08f0126090c4b4827505a5018e00780850daa018c41e886480c72a2c3f7881300c603640668095011e024c04887ad0f8a1e1c412838905ce21e419f830f1f0e40cc82d8e9520ba3d0c14b829309520f54076803901110b9e2f085fd10ea21ec14c82c7253e308a0bdc0390b9605ec33a869e853b3ee40af8f4a8393056c77c4085801e21441b782e708da072406b802902a60364066808f0032024409e820f010a0ec45cd829d0f12010422187cb0f250a76039847508c5021600c8029027a035c0a98091010a1f3c14e82e9061611d60ad81651e250c2e3d483910f190ba60488f17150a056c3c44085812a023c04280910616392476a8ed11da63b24076803905d2071422184a90d0511b61b7881888c7463476443d3871a0e443ee43999f2616ac7be42e785ce07260e48ab4853b2e6c14d8c3a83930dbc06d80d901ae03340168029003200ac10b815307320f4c61484630ca6192c321872304da15c40e487990ff6206414e8389071a1fca14ec853053a1f52231c0d724c50f4e5cd857f18750e6606c80d700520ec4320877919c10b9e1b780d7019a083c173436f81b2035c0498091229a1b5c31886410b890b9e00c8029027a036c06c80d7019a0e643e78b9d155e023c04883d30a4a0a6c1b7878905ce1e4a1b7c09502b605947948f251e4614cc1b743d380e60f4c0b48f2687a72e6c06c80d7011e02443c487a912d61e341d88791072229fa1ccc019005204f404a808f01221eac02080cb0f320e6440c80d9011e00ac0f68e4b01da00e421085a50b5609b476e439981ae00a41b4815317d90dbe221882e8617024c54f8edf1d76057c3c442e78886010214ec5a90b561a4c0af8f588537036c06b8aaf0a4615a20e4c0db01b2024c04886430c9218540e490212006405c8178f8106de169c40341c981b2036c30a884b012a023c0428093012205f402184ab03923a147c18f3b203640b407682e902c62fc20e4c0910b4e17347bf853310b106063ff829910b105f60be85a90b4e40020bed04f0b564012089c5ab1c6d003e42280db01b2003c089817d04fa09dc6a481c882fb161c1fe818105360364066833f02fa352413785928537161c06d80d901ae024c0488d03073e171431883391a2106062c3818107fa1eb20e4cbd10b7e191430841818b0e036406b83a907fa05f606c80cd067e35242f4827b0fae1fbc41286db10f5044e007884501b2023c049802b04da044c0be818105361e1c14e81c904f60b9c236830b07320af43d987b70e0e1ee21cccdd10b56372a185cdf10b563762173c7870126201c3f5881d10ce1f0414c83891bdd0a760be829b0f0e2114007811301b6036430a86b70dd61aa214dc845019a03640be800f0302337419f41c9908a003c08980d9005609b458d886d1bba16ac7064181908a003c0be81130126024436b87ad0f3e0a6c1c1417d908a176c007811301b6036406b808f0126024462b83fd065e18ec316860f07060ea42a386b70fda2072089c08f0126024408985db18ae0ff4140863b0c5a0e0c0e4411381b200ac136827d0502044c8b586d50fde204c43687870f5a0604412411381b20334089833f0ba6167431d862d02fa072632680d901ae0ea4015826d0fde2094409886d03030e240ff417d81b2035c0498091070a0a741d84113812602443d683831c4e1f62007c84501b2035c0498091001e118c36a811302fa0e7c2e28631229a1f620bec4630daa036406b80cd0032024c04883b10fb22e6c58d827f0106116c1c1863b0b3d01065fc80408227211400784630daa) (q (ReplayFast.packedGroup 6 0x2d762ec8be4967315141d943af81ae1b541d74b319f6a3a6c0d18f88908b21147ee4b1da1aa143a1dbcf2b1eba0edc7a44b1589fa13ec01a4add94fa2c741c48adc952b18e454a4b098a8e15c2583c505220526a62a189a90b092bce06880d30ab60ea42a64aed8a0e0502571c57d09d107260e48e08924b1304241490f81262f522e4c1df06f21722122c245121e249256dc54b16612b561cf837c95a331ac4374acda172412c2e690b283a3071c0e88f2a811302246064941821613c249ac94112692afe1e3908b079d094e2ed8253047e2bda55dc63d09ee13e457288488dc31b84626451591aa2cbc28a8b7c9573201c60e4ab381aa03941074aa587ca18e447d436186c20eea376c17506e70e24376837295432a6c55041a1897613c200bc0171cee06847344a9f848e0cbc6a385f305b527260ec870c936f05846b14933811e0b4a129c2530b352466014813c890b007c637425390e2094c2d14245921e121211cc239048a00d2487c91912660e4c487409d813a083c2c2438d87220e344db49bf937e272254ac1270c150dce1c4837292330e341c48918952307c47c54a8f9dda44fc79546938be21a4a4ffc1f10d2524264ff890903e22732546c1df0e192a168c0850e8f0b2e7c23b47298e521e12502c6310c6e18f43d6433d9a060cf24d4c10913511a7623e869c8633196418c474d83b61d324e0c639138120e632c8ff88f6728142f4474982161eca35ac10b0e9113168dd9054836706cc41c431d88ba16920c0c6550c5618cc06785c1098a195c89881f70011009e0ec81090cae0c1435a80271352003c69c8091190a19548768d410a6619648d98cff011e196c10d82d7063a06046764a75874a2c1a009c0130cb9270627d89c0940b2f5c50246f180361bc2536c15d205129862b28c9094bb176c63a47c187ae1f02339c6f3051503ee07d867294b704f40a0805d1285296622985a4943b016c01a8a1d04ae0fec8b047c3896a1f0a528c1370262182a526cb7f10e617a251ec9ab046528ee5a7862f229528e619b8207079d1d4e2b18752946b190c5f2827117a1289e87d8121897203442b74115822a0484285497792ee23e2512c3a50701288e26386108c3f190c2c38be519ce336a279c66509e6187a4d5c5dd172d26a625d87069347148c4b54999847a207a4c9c303051525ee2ad8c8692e30274276496f9202109c1be4963a0823a9415d9058928325045df85f1178925062f285eb177924d65e18bc90bc62f1a14ec29d1c1124767e28f5702be385a3d9c4bb0f65227e2c782b48ecb14ac270852c8c371d9430d43bd877a2d5a364c507113d025e04b86c91cb5245602e85072272050a488c18d197d24167d08f3502be3772480c30104d923fe0ef83b08cf711f443741a982ea07b41c481a90cf60dca3dec5230ca51c06137862887370e6c2a143618e020d822dac5b50f7a08bc1a548db866e0f3a337c1b90cde079c18284c70ae206341d948b982be05846af40df82be037a311c6230cb922be322855f0c0e1512453c3ff05210e6e1e483c70736151a452c77d0e0a0dca44fc05d18c6105204bc0970d923cb415f8f3c913b025c15d884091071d7c88f4877803a00bc09f487386021d023a5c0d30e9521b601780331a761a9c20a486b86a62872433c6450a851c36386854290cb0e241c98ae28d0306e402a81b686e31744340837090c7166c2c48c6e90bf175c61c485990e209442d0485384a22b62425c117032d211673b848d1fa520e607d883580aa02c2419ce2706ad20be326834d0c7d20ae50f8a348feb2ce43fa8bb48abb157467a47998bae1e62410c1e70bd1207e438859e903b04d43e345c3864e170a40cd0ff0eb221c457b8d32902f167c31d835a901f1024287480d8b0e3782403c031003e04f2037c09500de0c0c63e4805896a125c69e4803812a12fc52647d58faa3a6c73f82b91d2105a677f88031d7e05a46c4480382c605746b745af8b5e31fa375c5d70bba13b20ccc1990dd51ffe1a2812f12291fce2f185c70c3516862ed85a08fdb40ac1af8f6e8fd70a6416347e18a16115c28747dd83ce15ba127c24f02760d6a3edc1ed061e3ec47db85cd1f491f5e37184a48cc73f7c3314707860a2972343c14117e507f6343870707220e4c45340bb86be02ec8c981fc8fab1f5481c82bd1fed1f5615f82bb1fdd1f2e0ef90c08e930be43a447c9892e2fd449547c786820d6a3e1c49309d91f061f0850e8f73042c3dc4221844234b23dfc2f504d916e61bf82b48b6716cc2dc863e8f7b16c487447b985f249ca3dbc01f01050b0611282c1055d1ece31284f08f5f00c40aa47ad84620ad23d5c45102551e862498aea8d1b054c08f8f8485c70714171868c85ff0f744cc417785fe13040bb848300660ad466682ae8f3f124c66247998baa2cca3c9c0e90f2312e43a946958bae0cbc34a41a5834a2b541c48a748f0b29b4586838915991ca63948a3b07262a3a394c391071a2892391c1a507220e34513470f92e2258c4b7838912f51c1e34388af11711bce172828c8d0f1a1c45246eb9f7e36e40b18f1e8db73b8c7c846d194720e4c54646cd82c605a40b58eb88d931b2415e82b91cb91b2672c82bb1e5d1b0e5fd8e0a81db03b416c46b783be049a354c38303be0df234fc6a30c7d1a1e44e889e8d070e341c88a228ceb) (ReplayFast.packedGroup 6 0x1c8e6658b78834b1c8c0d24ea586d619ca751c349074e063c1c24e9b801e092c6824b7b96e2152c5bd4e9186c63a1229ac1930a693a3e19c828d05160b9418083c69d0f05141ab4e8582722fb41ab8e7f88060fcc6734e799cf2092411d8e6e9cf30d541ae813519cd39be4278ce706ad180619c8c8d079e07641d9860104d645a2735c2991f4d23fe1a091191cd623fc35f4e6b86824464413837c9aab038c157839c983f0d0c6aa439d873a307a455caeb1a591a562eb869504860cbc21388ab05b52a7e2eb8a9e8f0b18b43c24e63a26e00022e1c5c304d934961208cc295b3146c48f45c98ab61722175c40d07f62b646738da904d208d41758d25056117262e485429cc30fec1a18da89cb72f341464e598bb2448a72acc33030e156c3864b5d84962d72728d1af0b7d393e071839d1cdd392e44186a30e49392657287c69c770ecc703c0d304d6381a3c2c6390ab61e1461f4e3781aa0cfa717c3f9199d3876765813e9c2f015c02d81bc9be3092c6f84e0b8a422b5c6f984f709f237d26fbc32b247137d6126823d006937ce2cf86390a1137c60078def8b3e205c6f6c5890b1636a26f0c0d301ce13ba537ca6f228a13ba0d0c7770341214e6d488529ae335c4635488f95d6223a6efc4df099a03a26eec17f050d376e1f98cec88df2c542374dd9803602ca6ebc6c7097e146a6eac201030e2cca6e9c4eb0dba042c1e64dd19236462c363451b89ea146a6e7ccc30c7d373632b84f50c7d139626884e501d1372e15482d49b5304ec6d44db98ade07842444db189ce03a26d6c5bf0b7a130c89542ed85da142a69bc05f1a6d36ae08b819a9b5304cc01a4da7841a236a594c6bf20ae2a8608b813e95370d041b18968914b0e4c333817511491da60ec876904212a0e593854b1651291e1ea8aba945f04e41ea8a2e80e701cc1b9854902da1b1a517cabb0a1525de1058abd12ee17d2432ca47145e291c4328a82948f2a841c48a9b148d36967ad8e1f02be3f2255ccab91ae1368611882b29b3f026c60a4d9da3021f426ccc5651876077c3634a8588e6065c4258a849b2730641194d91812e058c04c4d8f8296151a6c4ca610ab602724d4c9a90a89319e27a891f22e2156c633477181a61dc23a8c7510a99361e559860e9b0b1e1c6994c298ac230a2619d03f22aa15842a141bb986606ea6c1d03f0795360649581b89783157c2b083a117811a7e34f848296e704e442485110a16017c5b94d7d8272415a6bbc5df224519f614c85e31a3619f430e4d73a2fe104a04fc09f1f6535b632089a9190d35ae38687cb0a85359614482850206020a6b1c42d179a06f2454c855115203a26adc1df03b2466425181b89a0f077c6834d59821208426aac87706b5354e25c854c9aa3034c2764d4d841a03a20bbc55b02ed2c7607e80b48fa31f4458e490f8fa2243a5dec7d117792f563e88bd4962b1f4458a4a958fa22a524d4c7d113512aee3e88aba84731f4411c42538fa2094a528c7d114a125de3e8897687371f441cd4a1d8fa228720bfc7d102fd214e3e88852903f1f4440f48598fa22162401c7d1100521b63e8886c8c171f443054d4b8fa247ba17fc7d105fd35063e8915e8f731f443dc47078fa21c1a3c9c7d10f2521c63e8887081f31f4407c4d398fa2458210dc7d10435349e3e88d2686431f441904d338fa23f42698c7d1211534b63e890be81931f440644d298fa243e242bc7d110ad20663e888189a231f4485a4d0f8fa23982682c7d11ee12ade3e88ab699ff1f447f64cf98fa240da676c7d11dc9339e3e88f6499cb1f44785447b8fa211ea670c7d11c9d2b663e88ad897831f445e044c98fa21322572c7d115c933563e88cf88c1b1f4430646a78fa21a9a57bc7d115ed294e3e88a5294271f445094a2d8fa228b252fc7d114bd21763e8885c90131f4440448558fa22152405c7d110151ff63e887fc8e371f4438d47338fa21cca39ac7d10e690ca63e8832881d31f440744cc58fa2436a01ac7d10069330e3e890d49923136c647c55b22e23a1c29f44d38fa22b04891862709ce134c7e892aa991721a461f4c75958231d2642c1250a7d31fe3e887b9247131f6317855881bb1f4432288af01b931d63e8855b225231d461d42fd856a04b417e854698ef195460c4c6186c60cac1218c6098eb0e8c23d4c718bba448a630c7e5051a49741e74c5b805e335255fc7d117aa0cdc55f4c57816e2a8c02a850e989719042918c498fa2156c56089a9187f156c2a24c358fa233925a2c1f9168a18720bbcce90c5e0e7c433854d167a11dc8918c3f0baa05da348c55b0b0915ee348857a93331f444cc4c33a1b206f2617c1d5035a083a5e7c3f70a11213e3e881351ed50cd63e880ad17e20c8c19a897d037613345de484382162f3a3e8c7d1109e45ac4214c298c1e1532608cc1106ad300e09c8c02909304e46088848984f30441ad4c1386822b52608c63d0a15303e09c850e9813026473e8163012d12ce3bc85230965300e4248bfd8c7a143a5fdc0b303692fe6854901b0b5642725fac1390a212fc605685dd05b52fbe8058f5097db04e45f2c50f17c318f41ab4bd789ea11ca5eacfd107352f468c791c9187501162ec804487ff0ffc66746cf8c5e14943674bbfa15242842e69046977b02446244bb59a1e27c25cfcea3034e3f0a5ccc2b91cf1))) (q (ReplayFast.packedGroup 6 0x14ba630c00306c604745f68b5a957f1d0c146400386c6000a556d13f1b2d289e3f38659046229c41ce884a8fdb18d427b805f0e7e104a3f3c341197e355442546bba332212a2a7d0a30fda1aea226cd331d91000e55680031c2e0cdc08083ce85ff191c17f44218c9a194c318850706ad000e5568c6100060d541ae80cb0c6e0d0c09d865d1bd611341fb8e610842177a226c00305122ab43f3800306aa18f428485230686160c1e489010483334c5c240038fce318400180cb06720a2c68a82050a9e08ec4808301157e18041a08ce0800731845568f1700be032c1208c6101962ab43f38f1700be113411d8da7144e37ac05885df07b219741328009000613141e182a4889b141c1ab80cb0c6e339c596844d0cb93c5e5568c611e2e14240658ed694eb0abc15980d301c6039c53a4f17955a1f9c2918f1584962e12778c3f709d11f9e3f38ef10a5e14541e2873f17023452778cef10fcd2e0689086dc952704ac24a83e88fcf2ab43f38a92848309041fd8dea8fcf14bc55687e717013c2689083ce9bd7339c7844be197c2143233fc27d0cfe0f3a6f1cde30b5216ac8424de3a012169c80841138226378c2d38dea920b24748ad89049e270d941e74e419fc239040af8f6e9c3b017470e4f0b80ba1052778cb171d1d044e2d481129bf7414c828843d1bf50d7e8378f5306be4032727c031003e04fa0f4c1e906b92cde1a087c7197e0174550421181a6038c1084acd9de22b3421e8e4e8b1b16342df8c5d07d12c9e25b894095b702c406987ac95072a0c5938adb166d3c161458901078d1da61e78769078d3bc671e8df90b9a3912610c67918413b6625c85849c9f431485d85cd2099385e028808302760d7261ac5e50c352cb628383f71db12a4e2748d2b144f3b5c284850b07ee04cc426ce17186920de20384e88fcf20dc3f38f048f2b1e5459648378a4604723f3c3650ca63c2c41b8967019e1f9c1b289671526328489084330c9a18c41aa83570cfe141c42647e78fce45ac1b286590682446482b86bf1c9e212c32e8a270bbd2a4e4b383651dfe10cc326863106aa0d5c1248507109a4474549458f8daa0d0482b858f1de13c2e8b58b828b1f18ec2c6858f1e1336a41ab4a498e6229246434aad955a2d6a783d1c9231e150a426c84d0bc617945c64aada2d62d624c7caad0532263a782d16b16553c0e14c89909dff039c8e9400783ce001c3ee480d85f2183a3bac401101a334c1a98774971f421480885ab211d2e065c08b8e9deb448462f4a27892a289c4374ef18a0618fa5c0d16b17013b9e32b87e29c1710047054e8780620652490cb7f0bfa36b241ec3030a8d1dd612087d087eb1dd474340ed8bae024c04780ed05ad0946128883d12420d541fa840519cd372e2e4863e96ef156c5bb423980660cbc11c85d71b953b6670b83569d2313d47b086c69d0b11f4244498183de260272dc1ed0b4137b61fd8ce69a0b44446354c4382aa2fca607c137026221c25fdc83d0bb6167431d892c90131d2c4044aff835a1502523c0a701d1251e2dc8384925f174c496ce471a091ffe8c481dd02ae03440eb8bfa84a720f43ff825291f7092c57b835490b3291c607425584960952148c40705210a5647d82e91bda0a522d0c92f03ea251a127cb0f10b2168431d824e90a720f42ed85ff047e168c206885291bb24b446e8c4315fd38be21883e10a11385e31e8ed89b270f547484d858cb2364a672c39f1b090b8e01582e28d4f349c353425599ca09522e4c6310b9109561ea82549a530f547424b0787b62c1a3a6c1090e99349e2c48e2e95df13dc577473995161ce22d7c5f10b5d0186079806094eb1b54694489d81c629d2002c4430009218e2ec886290db0c2444e42e3803a21b207bc0f705c50676177819c802732bc0094859907a2162615cd031a4d25168cc9188925b24b444281f512892aee09c8c2b07aa0d8c55d8d3f1c2d2a6e0ab8155068a0d5a3f3c3630fca04ec54d832b0fce0bec72d4ce587aa3392562c1ed158932ae3548caa9dc742dc861843d1c850b6616d82d9063e0ad2502c63d069e3b8a3f3c96904860a0c5e680830fce034c5024dd78a36120c07281451bad172631e85c922e13b9609685be9ba303946e84dcf8c8a19546e74e5b8486396c3f34ed38c7e0f7428290e295772aec5778e789c773b4c56b4601991a0ce43008e3a8ffb2dfc1d087fc949b17f43228b7f149a13846d64dcf8c16373a1d7c0d9075d3b8e5778ed89dbf0f5473c83f717d93b7627a855b22e22a342a14edb9b522b941ae4ed9868636a44078ce6945b0e9c1d28a2c939327242a14ed786c618f427c8ed589ee30d2769c40307e636a466182969bab0c941df8c989a4b082c87281170371073e2c6842b07e213ec0e74c0381a2375212ac1391806143c12a8d249da30d8c4bb4e1786c6082c91c88f91cf20cac19b8031003e177c059865d233a06e257bc63b06860d1457b8e4c930f385c165c2cb130d3b3e2008df095b30d8c55f4115822a05524a8c5211286254427a855915b20fcc2414abf8c8a22bc55f480d84aa2032624c64518913b2688483ca9d8f12e425d8b38975b17945d648b5801e18bc57a8cc2914323a4450839111693b167a581631c113b0e22e828a9d8312ec3084ebf8e6a151275dc4011a8d3ae62eb86289d6f04f401a83f30fa1) (q (ReplayFast.packedGroup 6 0x14ba1e6c507018e0d44003824b0476092408183e31bd60eac109872904be0a743af86b90a362d043b184ff1c42425421e909882071ebc6f540c7800e0eac109835d06aa04ec31e86370c620d0c6d083cd08f210a424e867f0206034c0638bcd000e194428a8e7d150e261224ec157033111e631e8e610a1110a632788e6879b0c941aa8343161e0f3476d43f181a609b21f1c3ab0426219414e88bc879b0d741aa828d0c7a141c31d839b89d22c9c23c894086e319fc5e6810301a619e2036c3570c6218f482b8bf30cfe09f413980d3150e2fbc0368e9f12c90d8e3788154864b041433f42c381c6034419f429f832e2532137c1dd25960dfa0cdc1fd0756084c0cd8a7f110905f619f85e6818f09b46b2400786c6000c003817d018e369c14f8ad9099e34cc1e3832506e1031e1b180070d6e090c125817d000619541378a39053e031c16183a10746132214fcc8d09a234ca137c363000e0a7c32286b7048608ec125817d000609bc74786550cba177c7828325066e0dc407284c886e334cc074880d0792076c2a6429f800e0d8c35b823b0492092c0be8003182e0e6c1d083a3053e00d46f58e6f0a5609bc264803d08be139425b8a6e853f001c1b1817d07360e8c1d086b7048608ec53a8c13053e28e47638bd48587001c35b8243049635da14fc29f000e0b0660b8b5a853f0d8c001800702fa1adc137839b07460e8476b83f3053e0d5c577891b0c7634341608f090ad21514747860e85830cdc5ea84291a150a7e0018031000e0d8c0be839b07460e84124824b048608ec32a83511b9e3a3c1f1426f810209f47848d33078d031e1e483c7064a09ba042c69d010a00d2003c0c7000e000c1b1824b21fa2e12063c363223244bc00180c715ee18c43268b8481972fcc473400786c6001c1ab86310c9a18f4065850b16b5032e1b180070d6e090c00183570c621934065863d0a56073e73f850e800f1adc121800306c6001c4598c8d03b2073c09c82330c023a3c22e82c2839f0d8c0038c8d116607646ac400b853217c41b840078d6e090c0e782330d6e090c065823b039e213c160800b06a209241b183f10cae0a7c58a835f0ee60f3478980070c8e1ae423b43f1839e04e41618363039e04e435b800b0496144c2958f13078e07ac1c38b5f170e1c8c34243e78bc62eb21afcb6b0a810b0600181cf1b260d8c58b8b5a839f1adc12481cf027e045c005835104860d8c35f8768839f05f435b823b06c6000c76b81331db60fcc28481cf00061494323813302fa1adc11d83631db63b5c005835104860b046e683e70a36122423b81910ec50b065138768839f04cc0be86b704760d8c76d80030016092c12187690cb20b040e7897485831adc11d82430fcd002e35b8243058208cc16080031b26002c161c96b16b50a7e27d81871d0a300a137c20107c5002e0be86b705821c6c0018d93066e0c941b1852b0c9a18bc005826f053e03a43b9847f091109be1008cf503ce3282005c3630d6e000c1608d930a5619341258a43153605f438d826f221e0b0c005857706be2952161c3630d6e000c6c9852b0c9a443c1258b1704fa039410090f71942077c2bb8be911c60fc41ef82c287e30d8c326910f0c5a18ac31780030d120fc432e81b9093a0fa2344cd3d0585163670a8fc302be3d522bbcb7919962e1a1cecb7b17190b061b186b7047609240be82c11bd6092c5ac42c18d6e486c13e817d06a209240018031027e3b5c1f982c112d60036006845e85831adc19282c10d6e0924018813f000614940be83251dae0d4413e921b001a0d8c289824b048615dc32c839d07c7197426485de801b10ac25e83e30c8e003431f4577806204fc1f9826f064a09f42c686470d12146c37a81eb126a15da37ac3091a120e1c49a8bb909e62e42344c3e702e618fa23cc47907d1198e7ef8b928aef2e4c7ef86630f021a242bb8ba48d6f000c1b183550c6219340be8af7170919fe0288083009e0d7233cc7ad05a507260e48f4a801b00241cb84c504de003214fcf13001632820e0c1c1038609844d9829e888b16140858743097213b2210c50722650d962998e3c81872a3c0b280c283c718a426f84cd060a078c35b80e8859b306c33c8445184104767e98c011c59000e0018363023a19fc1ae400386c60474001813524ba236c041411d800604744248365059a1084294820b247223e437a905706ae25dc0db46f580061fb408e8849059a0d942108529026a1c0c1a888f924720bdc4bd81b10dea193458d862b0766356c32e497b8006047442482cd06ca1084294923911f20bdc55e820b0372077c23d470386ca23e491c820b22320d5431b865d12ee1c0c0dc497783be26bc63a800a88430f545968bec859b000c4248365084225dc8b582cc92ef48e4105835d130e4392166c003026a2124210836511f248e410587ed12ee0b2c0dc81df215a0b342ef497786ca23e491c8abd041644641aa86370cba0b3c0dc81df135e002c63f897a8843000c4248365023a14a42108bec90932aec08ec11d17ea000c424836312ee14541e2875a9173397c45c8e7498c3167c40b858b0b12213a5fac00317ea2d6a424c0031da213a43f6cc6100061fb455d8ce106ca10823f6c11d18c2000c7318b5b027221243f6850a98c331840018abb06ca2fb4670cd3f0a512aee001852d1576) (ReplayFast.packedGroup 6 0x34049808f019a035c06c800f1516083c2c684e103fa1e2c19f8146810b01b4124823b006e02140578357018e1b540cd40c7806e01b404280070476092432980af06ae066c00780c68337330c0d540c78756031a0a3d04720c20aec75540af8c7a0d44285400d9b52330c5e783f319060032042c03708ba02bc036823b06821964003808504861d0c145896f04d623fa057c037000e051c1ab80af08b62f92057c63d015e073a0a3c03708ba00dc0ab806d0a4a001c12583ab04260992042c007042601b4124824b047600dc0428147010209cc0cd83570266091436a8da919862f3c1f98943091e0a7a122c00700da092411d83ab048a330c0079071153a1fea122c007075600dc03682430496084c042814704e6066c1ab827d24de08ec0d58091001e41c4122870f153a2cc4408830f0ff106ae6d483f30a11066e1a0835107562f8439c8e7e828f0214036824b006e001c0a3819b06ad068e068848e833704cc10981550345051e1a08351015e39fc5f04085806e11740cd83570266001c036824b048608ec04286590daa19746d485df11fe038c073856f0cf60a7a042c03703360d5c09980070a4a01b4124824b048608ec1d58147010a159c36d86631a2d051e1098c83028e25d20cdc037000e0d040cd8e7f08b602ba0cdc06d06a22ff2036c03706aa446403680070c6214dc1d5819b1cfe003c063419b86aa18f403685088333237c0f888b6818f1b6c83840af87562abc0cd406d86aa0d7401b85210a4a055c03680af065e175c26b8c78815f001c1099119075618dc86e86db11aa0a7483886e908aa02bc17d827705a502be3a380cf015d01b61aa8637006e117455f828d021601b2057cde3171501b60038289051a0bd419f4037864a00dc329806d006e02bc1a09057223209244b48523018d00de057834120ae44641248969006e031e09f81170d7d00de057911904760d044b48007066202bc82b86d5223208ec1a080c70492330c2848da9179e04a44b48007006e0fac8cc894d02da222c46081ab110100de057911904921b5411d8cc3018e415c6d48bcf0682001c1378199156600da063c52d015e0d0488c823b12d2001c063833191fe0c9c0bec28b1c0e25ba063c17d015e01b42be80071cca415c09983410cb2031c1c1865d03be0ec414f80e7181621ba0bec0af06820df4036857d018f415c09986d5223208ec6d4834112d21964003865d018e0a7c437847f092a2f7c27640c781c623fa057c06d000e0eac06380190052033406b80db041e02bc010813f02fa148c879417d818e001c06b80cd041e0eac0578021151602440be819903fa1e3c3c48aab0f3505f606380cd01b605f4375839882fb001c06383ab01ae033410780af003200a409f850701b200ac198824b19a6351c0be4331818e001c1d580d7019a083c19880ae818f0dc41fa83570c62193c0638b5a87eb031c1fa83f7a2d62d6a1fac0c71c9e0dc47858653165e031c727837107c71c94166437186e2160c036437187c60d741ab863d0c6e18c431d882f06e10fa62c98aa914650f8e1b8815722d6001c1d58729053a233a1e6c6db075f24d48394371818e14b214ac3cd1275031e14a8c11052a001c099813b075e14241b883e30826031c1ec865307561b6c6a7906a87c7398441443af8c7a3b521b8c3f710990a5603680070756148c14a8357068a055436d81c911a90a56036858300da148c00383ab052a1b6c198825f15bd0a5603685070a0604ec099837104960a54669887106aa339c1cd857d23320fd4363439b8256342a1b8c06d0a460cc6003815707560996394829d11a901b6003821300da033436a83af0cfe02bc010819b9516036c06b82130ada066c14e8be9153a200453d881483371e343ce87a90f1e1e24452879a815f2a2c047809117e607f453f878880db01b44b48631015e066c3278b5a833714a4057c06d12d218dc121863d068218c41b8833106861f946d480af0c7a066a063ccbb0a3502be03687e512d20d0c6d4850712d218dc121863d068218c41b883310c760e6c146406d80da02bc3298b5a815f14a4036c0070426031c03683412232415c47f824b04de034c70b80af0347194c081c19911cd02be003834111fe44640698e17064e08ec081896f051501b600382130756068c32980af06ba0d5c12582490c7a18dc1a28ce7179e239c05b81550a2a01b2057c1a30ca6001c1d58213026604ec132926f015e45940698153056206640fe8893110e22b446f88b711e20a640f88fa684cb04ec09980c70346194c00382130b4a051c1f1823b04962b946618bcf04ca239a1f1c5a5157d099657581530331068e0d183e306ad068e2148249018e068c05b84df015d068e2838429047609246f58cc3018e001c10985a5028e1d0c297873f0c9a190c575862d0ce604ac1fa83e901ce0d7c69e41478756097c0a382a504ca068c122442986aa0f8e318864d0a5d0f365538a4b169a06a457340c7800e031c1a0911920ae23fc11d824b026636a407180e7053e0f3423e85df18710f362b7886e820719641f1858e818f0c94063823b049237ac081823b0492330c0cdcef10a11040e063823b049237ac0188cc30496001c1098103079a2bbc5f980b70336246c67f869a879b031c125823b049237ac6618507079a18ac31683e30cba2a4c2ef43e38c86))))) (q (q (q (ReplayFast.packedGroup 6 0xfc448881850a5a15c44b8414d8daa10a4125824f029a0a7c006836716d9053618f800d06ce093c47a895703da2f1c11a8b43126a2f0c2e38b45136a053414785d10eae1d9c3f9424f8daa10a4125824f04d60a7e2008dee84d7093c1358429063e092c3e38341001a0d9c60f837112de101414f426b8852092c3e383410daa003400382ad0eea09ac1ba424f863e10a412587c70682001c0068367046a24d4127805d06e20fec58783af0b260e1c2bb8391148a245c2e3858e8aef199430d87830b8e1a2c2bb4387806e2f6c1c34593855205322bbc8bf148a2b1449c438791da29cc562894e86e32a841bf8383070e0a3c5b38c4d0efa1e0c3ab868b1a3629e44788ac512a5093e0068367046a24d418f842904960dc41278df10aee186c1c8858f122d15de47689a70aee253a1b8c235068210a41258c1f12de0a7e214824b183e1f1c1a080071c9a43c431c862d0bb629c4550804f06e108d6214824b0f8e0d040038b5d19a60ab402e913304d60fec587829f0a0a348c2df80d5010608d218fc007001a0d9c578414d84861f1c1a0800719560e0c069831f029a0b4c0d888348b1f163c451857712d9163e1c88c310dc21dfc0f6868f0c3a224a2bbc1ed168902ce3e3824904760d0436a800715ca34440c48e65129a02cc3e5456d84ce32aa29bc2fb1dc9133e58c8a41130a1fac54b4111936a2b845e48b2115023dd4088448f810a22c44a4437590ee32fc550807f06e30a1c678848f06f90a7e1b8837518ba288c437829e899313240b581611b1513266dd81631e410bce00383410f8e0bcc1b88ec085e709ac2df82f314b20a1a135c26b062e32aa24ec55d01d1123e732876088ff057c7ae447d8c8e0f7217fd18105fd11d61b38b5a85e7042c3b082f3067d116e21e8f68885300341fac36717090fc60738389193108d61eb80070cb21b541d785b30c16447c11a82ab1c6e0a1a1f5c269050d025e04b815b01310f8e29683e287bf19742be849508ed027e45c883f057e027a0ccc199110d0f362d287c68187030c5568d7a875f1b546d48e48872700341b38b6486ef14bc517436384963f9c31d835886a318a44c98672853b139c028426f9592411a12fc45b00d909462068dec82fb036406d835082db2ff41ac40c7820a19ca057cc730949020664a917b1ba23072006c007010202bc0068ccd11fe13841a09119064e034c11d867f02f9003604080af09b6020405784e10102003405780c70496090c1b18249000e0eac12f816d0ca619343de862f0c5618c432e835703d209bc128829d0afe2bfa14ec621063a0a7445d833111c2238c2f888e884df001c040800d018e092c121824906c6097c0b687bd0c9a18c41ab812f0c5a18bc329823b04de42bc1d7426f881e0e6a0b6c3ab0db62d6c09c8bed16e6350c6b1816d039222b447888f511260ddc476425f818e092c121800d06c6001c1d582930db62d6c09c8bed16e6358c0e488e682070e4c0dd40c7801a0d54318864d1dd22d6a057c00d015e44641258081018e43f46be8b64818f040c0578341223208ec82b800d04de001c0408e67049625a432c86bf11fe24440c280d301ce19fc32e84330ae2177c24f88cf17d2031c14e82f702f9031e1c38d35019e24743ca86611bf62edc4d0830f161902be0818081000e0eac06780af21fa0f32057c00d0102097c73c802b0032023c67c8a8b019a001c1d581030cfe031c8b581e90f46160c05740c78db60eac063425f800e020412f90fd0db60eac08180c684a30944398847684bf0f7c41983df22d6001c1d581030b4a0fac4b481e904be19742ef864d0c5e18b424f8a9287d7389c1efc103019e001c1d583cc875f160c6c04393816603448aa42c380da35941f8867e82070204006800705260b0c36a83411afa446482b8e7912d220a40ab8e6711fe034c13583710b7e10ac296805102050dc607381f719110b0e006837106ae04e416143718526003400383931cf2036c06c861106e10e4e14983af07261f045ad4393875e18f464b874706060dd45118c5d08ee0e4a1d7c293001a0e6609c8b5a86a318441a84393801a1f941a2801f0c6e45540dd814f1a8502060068081068225a4119438981ce31b21b8c00f012a024c1d588750db62efa1a8c093075621d43e2881310f621e436d897e866342a484e84431c490cbe5698ae0864b2da47818ab085eb16a42d3901285870a4c5ad4251812a0f7c73c4081800e0eac006825122d61934318896906aa0d5c11d813905660202132cac7160a0e245324251801a09445178b5a84a300342978d290a55020604081e983d211d2122c6210cb907a64158393143e2a220e7c31b0add06ae1c88a4e83371a6416a408199be263c5b1406d851a1efc1444037926a2f0c5898c2314e5003601b806d21fa0034040825116c9051e05785830539020601b806d09c20204125800d16c9031e06783ae815f3b148364081800e003401b81e900fe0064036828d05120b0c17a8cc480db01b41248243001a02041a08b28810301b4125800707561ca41098080810b07bc0f68b0280db0034036835481032374649406d8c6201b429b8b5a80db18c4326852a801b00dc036823b0492021405786d5006e01b411d8249010a02bc55780db01ae14846088243000e0034040820f21e502be6618e3a801b43f41d583510a42) (q (ReplayFast.packedGroup 6 0x45ac32a80850fc6027c1b18fe7220e04cc4288870813f45ac0428007013e04a4099813b05d621c447d88290c7a39841cd8ce6813f092c8b58655010a001c1ac903b02da18f4318848704a23684285809d013d04fe1a182c2816b21dc2ad8263027e013c03640b3927e02d45a5409f819a036419f82fe810b021404f83670731027e1b38085013e090c5fd8b84813f0d9c78a8085013e0d9c059409f813e0214005800702fa1f1c060835a82fb021404f800b0ab6062c8918acf06ce08ec125824904fe2c542ef84771a82246c0be40c18ab6062c31e863105e5027e0608367010a027c059c35b068a2d6c1b380b306ed05f627087651656103c09582cc820735dc005409f813e1f1c060c24b07e9027e0428acf06ce030411d824b049209fc6a181030062027c20b817d1b1a160c38540c1810a002c003835b0c620d1461980c1036d02160428367170a090c4298b5a84d709b4480883c82fb0f8c59541458ab645c40a2862104d505d614a8213127e02d61298d9e813f330c71d8d9c810b0d9c0428b84813b15fc4e44085801644dc23a800b1aee0dcc09d8133069e0d4c003800b0caa021436a8871103e141428384010c7e13a40be8374810b0d9c1b9813b0266055c1a78353025202d4003800b0caa02140078df11d9e21c428383fb1da6375c16c831f15e20274109851504a6327a04ec0b50caa02743348175088a1694143809f084e36420bac55f0e96294c92e832e810b2e4418f8175042602141298ca682eb05f46d5838702e905f6557817d0a0e207a1c3c31f0252195416c82eb061e21c440f8e0b0a0e3b4c04e855f0cda0e1c22283b720ce05847da43878e96294c67e4085842602121bac09d0d76206a0d4c12911ce252c5858a6b172a06a456540819236156c4a8808086e7002c1b98d76816b320c58e926f016a02dc14380d3003a09b2060c0c1139105d64c2893115ce2bec54b8175013639a21b9c00b0496205c3e38d210c6209441b8c0d90f0e363a197cab308ce04a43b9832f191e0b62197c74b0ea20ac42bf8c08810302044374325929607b45ca894b15961bb4535431f915a23cc44988a3116e0f4c47842ff81b2036c3d887a7104a1f1443a88790c1e1f6a042c08513090bce72a917085d71ec43d388130fde20940d4885a810b24c457380851b3d0b664c28979112625b448181a913390b1e0f08542853f3af47708db702b63c72147c6e518dd09be73a8e991abe3a0472f87a51d4d09ae0ef854c84cb0224777409d92e2039404e423588be0b34595403783ea00da0becd8918cd02ce1ea885902720fcc73f8ae506b501ce8cc8144806f07b447e400b801610a412580371fce18cc18580b3029a1a52005c007001a0d9c05980370852092c36d8fe70c76174c3ac830b1a8e0eac159823502fa136c5518265001626d44ab8f7516aa026c744400b84d609bc005891714f229cc0f6869280170a3c03989530016253a147c96d00e6240a137ca2b12460cbc236426b915a224c3f488f084cb1b6c4c28b1316322c840058a96846b092c4968e471d36023c13787c482fb00341b38007006e10a42e9875901660acc36d83ab042605f411a8c9304a707d40f68948846b084c4c28b19152e0214735417d915a224c47a88b711be05f414c88f08357197461c8c9d001101ce0f683bb06e61c4c0ba8705058e0c940398b7482fb221c451851f1521044613286830da102ce0598ccd006d02ce1a086d5006e0444059824b125d02ce088817d0682196401b800d06ce32f41c9813910b211f40594111806e04440d5824b1a8e3aec60f8b36835700dc088817d001a0d9c00384e1176223745d58a6b17722c2c2f88be6822305f41a086d5006e003400381ab046a092c2e98759022108d60068037035605f41a086d50cb20d9c65e823506a608ec1248b6505fe1f4211ac03702fa0d0436a8659000e044411a824f8cba189c1434235884e15b2088c96f07e204446ee41ab84fe0f320cdc4190e6221ba0c2ccbf0222212a042c8b7010a24c20bec037061610a2088c0e3055e1aa2021c1f50af500de00683671722001c214800d06ce010c1d586db02fa061406789350dfe42a4767814d006e04420a6c24b114e176c1298c4707fa08fc20286390c5a0b6456d819a806f1b6c0a68991006e0c3c5ee8c4c830b001c00683670852092c0be80430db6334c1568401030905f60038043001a0d9c0be893507561b6c0678d1c82fb10a40be8255000e00341b380430db60ab40c2c111029a06144c8830f07722a6438a417d800e00341b380430db60eac0be80cf126a34720bec0430852092c0068367000e161c66982ad02fa0bac36d83ab183e0acc1928cde830b17945b4414d9632133c2f28c36808700341b3842904960c7c0a682550086229c1298185126a2db41a08b67035619943be87830eae1a2c67989ad1316346c656828f08d20e0c0c6899c830b10a4125825305e5010e214814d04aa00341b38b6d001a0d9c0a681850852092c36a87c70682196463080430b2611f44274043800e00341b3842904961b5418f814d04aa06146308935019e00dc0d5824b103a1b543e3812f04aa0d041b386a705c6438c30d896f122233fc1eb85c700862cfc5918469166900de5398037134e0e4446241858852092c12a8341001a0d9c0038b5d19a60ab469d8233197e) (ReplayFast.packedGroup 6 0x92e00782710caa132420a850d17361904135822f003a00bc116824b0a021a9c3aa450d882a001c13884c913b6344c50a8fe70c5a162c1354415899e001c1b584c917361904135802f08ae092a132c5010829025e26781628113025c04482648117007404544cf800e0da44fd44c9800e27ca262c733011e19ba24ec5310acd11f629791510a5511e600389d688eb14548a88b5a88db33541c24467908e16245f5444580d202342549220885306f40dc811722f907be2d081ef1cb62c0220cca510a1d105e7078e130a66368a0b1c00706d505860b081631b8d0f4e1e9843b089236fa205c225000e095a202c7e30c660ff214cc3ab001103d644982991159001607a82e100090de61bc834a87ef0de44d743f598b644521f8c1d903b630ea0b3ceeb0d9a0fc453681671afd0fc636689b71acd0f8e2648da487c322c446643dda28e21cc64343d59f5a3d0c0af8dfc87a73f3c2218dbc879b302438743c98c4a03e21ddc6b917d50ee65e586dc876f20ec28643af9796317a1cdc2f7228d0e66219843101aa1eda1c9c35908610e1e3a480f886f712ec64343778976184a1bac9830e2e267a1b9c02f0036095a1b8c401029a166a060c0c1190d0dbe39884bd08620f8423b43678ba61d642058d2700690d8e15e903486bf15240c58bb483db07b449e435d84ae45b4658435b8bd62eca057c0af09d102266068089057e3bca1acc8070f810d5e4038aee80af015c371435589ea0d7a1a7ccc50a590d3602d8256868b024c04782d6804b0aa401243438c7a0bb2016c019005a1054787433381c6039430a432f812624ca192cddb1a710c7e0c4838286234a1c1d9430ba3360f22039c80300e5086e10d833285ff18ac32e42d18656082c55e85f525561a445e98bc0836f0b4486b4145a5960c440db413f828a04fc8aa42fd9d0616b475842f3a13616b480c42eb83c21d8a16cc05b0e3a04f2167c51922d90b3627a87851b950b2e08284ec82771b5c09d83ca8587142c17689890a1108e601582388497007412542c18d9e452a14ac6570caa43b40049105098a4a343594293812236c2141c4bf1571097e00385b484ab001c1bd42538ffa17a2128c0070e31092e015899884933a1c5f54243837a045c81f414b8c1e052c26084c710d1090663d854484772af42ac849c8463041451041a98d461ae20bec01f0e1505d60a6859e82db1ed42a2415b82b63c8a0a6c639181e143a09fcdd9027d05161058b32827f082c6928ff4827708146a640b9865602e209ac65d0c663f9a099c5831f8504be20085211be5040e0f080e8816b316c11740b391b211a4461409f8976354a04ec0570595021632a823105f902061d09112809b18ec54a4021821613aa006c3a30329002e07180e5074630a2003c00b182e2d6c00680070daa0d040058021027604cc6e7823b0d4214141204021800e3c543e34007801a0a4c5ad804d000e2abc04e8b84800f2d6c003804d016a01345c2800d055a2d740b6809c800f00340408b5d009a001c76f8b64800f02040068b5d16ca0034005864501022d7432a90dd000e3b74526802081030034026808104860ab40428ee916c90216026808112d2002c2e48007001a0ab40d487e48103001c006800b149a020404291230bbe09545ad4081915e19140404085800e0034005816d0c8a195402680850496161c669809d1c3a2432042ca4d01090276006824b10520944669404d96b6013412a8b84809b00340268b5d17090136003800d0016013431d809f013a0ab45c2409f8c8a2dfc2f485fd025d02760818007013a265c109804d069a00341858cd3063e2a8c0598af0813b0134006809f16ba2d94005865521ba0d341a7800d0c8a001c5028c270f621f144098875013a2b0a097c8730b79027e5c2800d001601342e4834d055a334c0b6825108e9013678a804d170902164578645004202062ad8c8f151a219a026c00d0016191432a8b5d0b0e334c31f83dd06b611d46eb8b06801b00341b38b1b00150036006800a80432bc4192831e801b2e1472c8085001a0204042809f010a003460b8021010a01341218ee90caa04bc0a68b64825f0084042804d0fca04d44b48243027d0306894860e809b020478a804d170a0084042812f06aa2bdc060412f800e3402060c021010a0d7409a813f06a901360108085000e01341258249018204e45b240c186ae350c3188345018230ca026c08500421954003835d06aa04d40978631068609ac72a804d028a0a143118a3f0a8d0516042802106aa18c41ae8135068609ac89185df1aca0dc457b404d8cba06e402682cf050502d66948376804302140068c17010a008404fcf15223100860428021001902060428b1a80e713042a24021982e2d6c0428081013e001c0398213004213d46eb8033026604ec28d8cff0a1214bc47d8b8480e7020404f80850ab62b0413180731c9e2b9405a40738ab613d44a886c700e605148914081982e027c0408b5b09ea247c3f0852e8103021404f85c906b2092c0408b6482db21d43d888130f8a20c41b7885a813f0b040b6809f010a2c6c5c2800702520bac04288fb0a5e11e446a896915e2119c0ba82d882db0b04042809f163602143f2800704262bc44cb88d5127e094c5a5809b02da320c736416d86b218f41a1850b02da097c297409f810a2c6c5c283f70496))) (q (ReplayFast.packedGroup 6 0x138c001855b09ba1e140c58657189632a431f801d06f104fe006810f19ca138c348855b021648e443783690a59043e006855b02ee039c06a80e5096a132c04f84bb027e3212006c55b02ee0924087800d08ee12d40878ac118e20652087c2490cae1f8c2ad8177076a2b0432f85730a62067c168820b09a6061c0e383a108f633140018b2b04b622a4699831d03ba03ac48a81b70c821914087819b0fea3b8c0e8821903f60b8e7ec8fd3087a371a10cc6d3043215420dbc55b036e11dc5608249030e071c1d0817704b63314001847b0f0a195c34f429d8d46120a0dbcac10ab609240c381c7074205dc12d88a9064217e4662800309a6082c0c586570c5e13d472581b7028605b4169801d0a6d096e63e8ec6832b156c0bb8249001a11dc2418031032a028c06880dd0899003631784fd001a150a124c55b22e214fc12084fb21be24920e3d2ab013e0c820d5c51f1a0903d68bf8cb6816723c429a80b301ea3a32094c4f50a82246c65a8c6882371004173852100b6046a092c0c523920f2a087c6410a5901c6296869080d30924092405183e601442d14005a13e417c70f9097202a12a400240158ba630e42708559035615fc27880150a46161200ac5d30b423f9c2c584e109b6131c0348c95002a16cc14e85590356001c2d38479088635d46b485ab0b2501a6270857f0ba616847f384f1098e13842bf858b053a136c64a84f1002a16cc23c844300d20b8c46885ab1bc901a6270858b0ab20a7426d8c95227201a40388009233a1acc00389e280e313842bf858b0ba616842bb812909b6104414e81ab02ce2fcc0038649172e45fa00ac5b30ba616842bb84db0b1632542bf829d09c215640d5857309e216a4259841107a2163c034801508f101a689c8154802b01a406182e311a2234c3cb90c91fba38f47b6841d038e00ec079810f134a01c42d7825b0029163e89c8c951e1a05542c744f189b6174c27845b38ba615fc26d84e10b6613c6232852309e116ce27085d302560a7461645a98b1613842ac84db0356001c2d3c9150b0916863198ade8b272e245b884691691056e0b2815a8b1f030c171458b8ba61bba2c0c443089242aa2bfc4db1a9e0a742e984db19020e5c32e457b888611e2059c0b311e115de83a859c853b138414e81f31a8d15b68c2893e8ab344dc26d85d31ca61f7c0f380090cb906ae2e984db1902174c32e81ab004e441431441ab8ba606aa2aac0d901b6185229ac8c3232a221a295c02f0a69089683290231ed23f6484d87a51c6903de1128c40811b023425480f68a3f175461c451583b208448b1867285d3334420382e90299103e0dc868101fe103a09fcb39027e08ee317823a81e303bc0788fb48363015408b81b102791436019801f04ad13c63218e29162111fe711847f1f95131e17283030e010d860ee918f06c1128e42a845f8ab630fc18285428873331c218d15b171d07fe0ff9070816f035c0f080b7006910562c08f5e881f128c375892a81ef1b0407b86f6879b36e42b343b78a62326a1b0c8c90a810d5629890e680e3043c2aa80708687131c07443258f321972171ccf711950a4621c847884cf2d0412cc73f15d5046e0a0813d02361422125c007028108de3208c870e82151a116c3f1042d07be321852c8383284c4878b0882fb0414278417583820a92097c49321ce1f0c2748519081e460433b8936824f09ec32940b78c7218ec09340b18a0e434201ec03d012f001c4f0403d800e27ec04b803d016e092c00784cf000e14941608427113202c40978325068625ba097c267045a32aa058c52504f2001c0588213025e0074017813d02aa059a097c52504da192c3178b4f1bc102c62138525046e12cc317863105da04f4017811712020e1204bc03d016e092c267827504f209c412c8007012e04bc29282c1084e22640ba82370966045431784e309aa0bb4058813d05a600bc148874b04d905d644c8a0b140605d44de89cf03de0e441b04175939a242439486e0825f001c4e88a0f1432132450a89c7121604bc2f589ff1401025e05b800f04e213242008174807b02dc13a827904e2001c04b84d7084e00f48bb817d0a4a0b048a5862f05da24ac3ff889918122572148c3ab079a0f8a0bec00704e202dc04b89e51a8e174c22b8926807b02dc1388007052200f422b8d4713c900f60038097052202dc26b84cf04f209c4325862d1fce00f2058c5f302fa02c201ec4e10426050401e870b0f5e0b8a01ec4e10426050401e815505c7059c44b4291812e02dc12584cf04f2001c29282c12296138431784d10522117c201850b042604f4017811704da038c1aa856f176a24246514291a1de029440383b6816f092c13a827904e2001c17189db1a26282450a80011fce162421889eb000e242c883829113be2a7c05b8961062e026404d844318490b8e138800705c6147c2868415140d143613884cf04960b8c28f8279000e27dc06782910a1a1dc4136450d884e001c0198267045a08fc2188cab07561454286451f800e27cc7f38d470b1644ec203874504d90b8e171851b800e279220ac9d90b8e280a171c271000e0b8c6a3841485c709c4171826d060609d437e80070829145628a85c713ba25644e1886512fd1456508895f034a25fc4e2450d942e26f44e78a0d08f217c41c88330882b279c4f485c713a9) (q (ReplayFast.packedGroup 6 0xf7c31f840f02c6191c56a819c81e306640788e76830319543158633030216f449a84248253101c2ec85a305d2349c094828e83a3001c3e941c78b4a07cc28741b7803224620d7c659053102be05680ae83574b3c16d419da1b2360a0ccc0f3093505ae247819882c339040b0816a804b0094119419b84020f2a0cac1db0685061e3bd82ed18d2142a051c8c9014618fa0c2c4c32215034e06992d482d7365c0b58f2a82ef127c274416d86b2447a0b4d25d0a1d057616982fb050d052e26c910c823300bc0988119030904fe17c839a825b0fc49314037806e21f444481f1111900de01b898111ed017e02f8250821f0b7c10f8a2882030bfc3bc40dd87a60b8a065c1ab1ae1031e1ed826480e3039403840a3823e0552043c109082901ee017823880e7077c1fb40298052078a038c0e71d8d018e11f8063025a2972028c10500a101a62e98371000101862c183ae807310bc72b8589108d0036321864d08ca174c5ff8a35089e0f5c30f400b8cae156c030800b001a21bc24c891a801b00e40068c490a5a1354005c00b0072001c00686450cae0b344f5400b80c200343228ac1115e128c5ec800b0ab601a403884971ad501c6006806116ee18242ad8867115e2b0464781df115101a60068ac10ab600e45bb860910ce3124437853f03be0d3a030c0690072003462486450cae018431e84f5194a0eea034c55b04c6001c0068645001621bc29f807102810186003800d16ee18242ad88670c8a002c560917103be1c3423d8cd900c100e600688af0ab62ddc3048039158211ec6478645001601a40c58071831a3952034c00d18922c6c01c8657158219145bb860908f61e1434688af0ab6323c07480ff020a042c2938c4b10ce002c2e4863f0922001c12589c104e20b4c4c6803f8112225a01cc00d1892149c2ad886716fe195c0ef919917c614fa006cac10ab600fc0068641187644a401c84e70f26077c6484039801a156c01f80c0801b002c0038069007200343488ac10ab60dac038830322de09b400e802f00e6115c22e881f06c2032a038c069001a00fc01c86910ab601c4071807309c2183a039c52d10de1e7c48d4071800e002c1b58069007e2b043dc807121c203a2038c00700160dac01c800d0d22156c22f862f08ee1e7c2878ec30a5901a601f800b1582156c6438c3f0a9a001c317847722e212f40ef836b00d2210c18080c71a9501be17e8eb4807f156c25a84bb191500e600686910cae00e426d84cb007e18bc1ef403f88be183c61f4039807201bc61f84bb007e323a037c55b0c5e11dc0038061900e2faa01fc55b0a86117c61f81df0526183a01cc00d0d220c74005855b0cae00e431788eb08ee157400384b507be0bfc241803f00de2bcc030801509d901be2ad862f08ee12d42ae8ac10cd6202c6a8814a80c3001c005855b0a9a2bcc1d482f706021bac2868286807f445c63140398ab6150c005803903be063438640398ab630fc22f84bb192205b2006cac10ab6003401c8209035a45c429f862f08be01cc2514039801a001c2ad82630b06296a006cac10ab600342c18d6c801b002c006855b000e2e2c01c81d900c230fc01f862f08ee31ac25e83a906020dac8ad8cc680c300e40ec8007001600345608603060a215c52f81011d4900fe0ec80070016156c32b8c3f0c5e11dc8b88c6b092228fc1d480e706d600fc60c8963132d00e6003800d1582156c2a1854d0c5e180c302847722e2215463580a3006244d2006c00d0016156c01c8c3b0a86153431785e108ee45c423084bd03ba0754084806f1716160c030807111ce331c2d58efd1e9e057483f40718aa6295c62c8a7c80c330ec0b14039821207640058ac10ab600e43838305098201841d4403983b200e41808c3f0c5e156c6438007001611dc25e836b00d3331c2188b8a8073156c61f862f22e2002c560803901d101865fb820e801b0054005855b001a14fc23b81d50c5e1c3422f8c3f031a361a006c55b001a321c005854d187e18bc8b88b8b097a001c1b5803900c204045de830108710186005855b001a153461f862f22e2321c003836b1716077425e80150cae160c064816906020e943f18893116e22b447888f31bc619f201fc1af101100e60738ab3031a1d42006c0150982183c20284c101a6117c31791710ab644a400584bd06060c1407185e108c2396460e800d031a083a006c00b1716001c00a81eb06d627dc0ff85cf15ba1d7434589d103f22642005c10f0ab6002c1058177040a32145608d310a8618bc8b880a30062120c32b8be28017043c006855b02ee00e400582410a9a0e8c67284dd00d1002e01c810f02ee156c00580d109ba01a4647400b8016043c0068ce50795002e2ad8ac10c4a042c3dc80dd001500e62ad80392556150c2a682f9021608ea01cc4d3033e1a44087800d0ab605dc1da8ac10ae60e8c67283a1115203ac26e84e30216041407f80032596245409f8071190e2ddc1b78483056200cc1e8890100c2021c01f803900f61a5c2fb83ef217242c40ce901c810f285468989da80c301840898b8a80c3390c71a8e051c8a35846fc8de903a212bc0438220807f00e401f80610092116c08e403f8cea3f6201cc039007e3aba038c13f021e003467284e3000613743c281770cd6061c038829d1b99061e006810f19ca03fc0dc813f0a7a) (ReplayFast.packedGroup 6 0x76625b816c83a332cc12841c58bd613ca0cacd8509d1064e00284e882f70bfc8a640af8b8e11e2046c0af168202320afc523080e0f94552851109f2022c50e415b800e27320a6c007141504d607981d0825316dc50d8033085d044e08985f10bc62eda093cba707ce2ea2089c35b175d040e082828681ef135401640bd8c8202ee00389fa816f001c32089ea816b195405a826a81630e7c68180b10016082c10680b719d2151c44e8194816f02c4105914f073e083429d80070c5e18c456a86b113d6002c0cb802f1096448c2858297017a2a142a685db180d02c68a780070caa02c411987e3141102c629d8d58815321040818b991d25027686390cd0a663e62046c207228202a45d1406399d6150a010c243037100362bc8666800b001c89b8005002a1d8c006800503ca078406b85d30eb2005416084d71032159c357801b00622c547668141016e313c592400d800a079c072800d0042349c24081ca804300542e984eb004241ea028c2190073083c5fc40058ba6001405d80510162001403185d300a2135c04e8437007202ec30b827b04fa19343168847089e3834841817b1d3901460288657039600142e980bb00a20054113852880a3001419c913700a233741d5405181ee44dc2e9800d025600e43ac8005064e09b405d833b0672018c00a8529220e020c35a812700a2055c8c4804515d501460288113073a241479b827b0b46141c061808d02b61b12089ce331ece057c7eb40f7800a0ce419d85d3017603dc13d864d0c5a044a093d09d2132083c1ce4113802a2f2c2948cd109d503de00a85d30b462f2c35e85288073174c09a85d3000a02ec13d864d0c5a211c22b85d3187200142e980bb04f6193431680150072334429440ef83b233ba01cc00504f62c6c13e85d30eb20c9c006826d0672018c00a8617013a33741d581e9007102ee09389268163115c2d1408d82260e746bc8de71b8a02ec6ca40398836023435a8331041e0e7401c408d950608a2032c0b1188501465cb81fc8073388422190a4800b174c002803908ba014201cc00500ca174c2288629097646bc5ff803880cb0194357800500ca023404a8015092614a42e98759000e018c8838cc30252143a046c4d708ae119a032c0050ba61f341a883690a2600540328525172e44dc1f48007011a2252032c5d30f9a019489e859b000a18a403180150a5244dc2aa8f63029a1f5c510408d95d2010c5ab4065800a174c22b8629097600540328745226e1852032c00508ae00542038528800b174c31484bb00c6005430b892708ca25ac3258653173609fc12685550c5e18b442386e721de03dc7ce83331ec618543cf9189042e0b74002806514420f941de4065800e25ac5cd8759086e0b0440c806507c62252032c10d00ca05840fe823303260f8427f8fe280cb172c3a786ab0e5e473437d8065011a1b0472e83ed1aad0236738841f1ce501962e586ab0df605ec0328db51b6e298c4cd40658df6071436080ef1c0211146ff40058ba61194325862d108e43bc329892704fe18a45cd83332312019400a8f6312d6085c3cf84bb1f3a018c37382710c2e09bc002854f046210dc0bd8e031b8638e40468e308463174c314846517360ccc8c480151ec625ac10b8653124e09c425d8f9d04fe153c325862d108e1e7c8778005000e18bc2aa824d0eb228841fc83e508ee08c468881e8846305040b3847909fe38fc21f83e11fad08a67548e2102f64292002c0052145018e6668062844f17fc5f5886e8327064c237421f8bb63b9c1fe863b0c5a40c43c8821f0a860e9c516885d01fe311210fc015043d08863148ebf0a8d087e18d85688433001c4fa420f85ea0bca104d0a50aea3f2a07ec79101d2215c31482f70a8d027604e80fd14ee168a102c5d30b3a005413e823084030e7c61541d183a249d20ffc1d1095907ee0e891e083f307448ba41e397e623520e0c55f0381077e3128c8683ab2c5c13a81d483b720845bf41d58c8224820cec7ad18b60ad20ccc4eb1ebe314a0c0c6410c9615f45bf40f98f7203e20a7c53b17a5052e30283230c51050e0128d10823b001c4f7411b85760afc7f54103908221b415e8ff08167124c871409b889211e203bc4b9020501be4ef890b0136258202dc05b06a60504283859704fe1c8403b84750789016e08d83530282022c0db805b19861424059827f002a09c40c0806e8237005413f80770e4102ce1a9805b0b0e05044038015023609fc66b807704e204f476586450e4a16fc25d877709d901de138818080df0d4c0a08247011606dc02d8cc30286315c7058015027a045c403827f15da0e4c748848713b62e2c03785c713622f145d08b5312aa11a404d85811ab901be1a9814315da050402d813d022e201c7488247171606dc705839304fe00544ed8583090e022c6618c570db2155c1388cbf056602cc08e865d0b2a3b2c0a581631a1219ac03b806f159a12345a8414b819e24d42b68eb482870d4c0a081b70116016c66183e506a613542d284db09ba132c13881810286052c0a0808b0a06335c3b6835c8297050c26d84d50b4a09c40c085830996053c138827b0cba0d4c02d85d90bba435c12b850d0a06089c3508d2302c607dc1e5414389b613542d28271030209ec1a9805b0b06132c0e590dd04ae052c205802f044e08a40a185030cba)))) (q (q (ReplayFast.packedGroup 6 0x78459e409f8baa038c06b875906ce0abc751407f803205d4575845308ba11641d380d101c6035c5308c05013e02c42a18077070a01fc68740b18c5e142405b409f829e038c4138254803305d4003801901b2039c3028b47074a18bc05b854d0ad2361428f8745199a1f841938307013e14ac155804f1d6d027e5a3862d016e4544666862f0c0a0e94003830705560d7414340198032377c04f8ccd0199027e1cf80b117a6027c19440cd819a00646ef81750466139444780e90792066406a8005000e05d4119803f050e0b3c286842f000a11e40ba80ed91ba0372040c19708e6048c04040e9800e44dc50440cd82ea00646ef84e5000e041442b8f5f03321514316820514110066003809300321f64320871e8127001c10f80ec8033024c048819d000e006435a80cd170a19043258c8705361f3a066c0070199006600c802b000e0a1c12b80cd800a1f6205ad11b0a1e14a2016cc7701ea02ec3208655000e00fc002802d01d203fc05a80cd050e04fc35a823681ff0fd42868373069616441ca40f5817619040ba864b01d2117429440e9817619048a5802d02ea03d461d912501d103d605d80cd0e4e19048a5817501d3195439f8198819b453c05d4081a28618fa016c0bb0c8200b4003800522962792016c0bb0c82192c05d8641005a05d40409147033245343934081807e02ec32080cd09ea03ac04086050ea62abc00280e910be19540e8817f020503ae32a822f04d503360ba8528810302ec0ba8080805b02ec00285d509ae00b426f84d7017619040ba80eb019a215a075c5d50176190411040cd8c9602066cc852880d700fc2e987590b8500fe06685e9007e17ec0cd81db010213941cf85fd0dfa062c3228b7f02ea094c25c806b11aa001c32a8e4b231214bc11a80f502cd033601f8645229900fe2fe819b0dfa3ae4003803f0056006412b800f01b6033404a808f012602440cd818b02ea195427587d50f761f14232812d064a115c01b8844807f17a45bf81db0bfa001c01f84e5060229a461e842b030a282201fc5fd0c8a2dfc6d685fd0336062c5bf81751ebe03fc07585e90356021c3a281bb097219140ed80070caa185c1388317075208cc0e08465231e075464b83bb007e026401b8db31b6e37046da82a11b9100fe3228655031617f40cd8c97077611945bf81751ebe03fc075808708f2001c30b803f006e037421081810886030c7f28fab1fba173444841819f5e3e6c7d48fdb05423f5201fc4790faa11242218181007d07560b68528839b3fac73d82bb1fe5060623286c9100e1cac0c090628383058c0ddc19b031617a40ed8b7f02ea001c58b81bb010e06ac146828b06e6088c1a692d303c506ee272830122ce29a20d5c74500d5066e0d5819b037619148a580070f9d06ee00387d9035717a439a8b7e83372dfc2f48735031605d40669100831717543d9818b000e135c0ea87d8805b2abc016418b8baa17f431441758016054600a8b84828b0d2418f4001802a042427280010429049e2a48ad10cc5044e59d811c81f73e548528533214102e60c5811c8157044c09340a789ea0472034d13700d1023648d811c80fb106431f406788ee0472010c6c702390046010865b06560b5495f8bf100220a1432b83c120790046010865b0656004400382d50cb20f2c7fe85ef005e05e468340118042196c19582d5257e0b6c0558bf1056e0ed41c58173061a0c4c03382e1043a01f40ba83cb11de49940fc86cb002101f632b83b5078203ec00482611a7a394c5dd81cd03bd008632d802104fa0d1413f83cf078e28e405c84bb0e0d00860b9865700420024195807d100a0cac0cd83cb0012195c32d8659038206ac16b815118ca039c6a08d3d0436023203ec657180a195c32c81e7015a2bf4632886b0375008632b8659056e0ed41e08021077e09c40a28175014e02b4162838b00fa49c493288ef098a108c0fb8617180a07ec255839683ef01f432a83b503ee077e25381f88383133c6fb419d873e0e0207bc02f1b39031e83c90770a663e32039cd37050e031c128400b8382077c005819d1736148c0038c63220605042be8c87097644a432085430b06149c07b8655074e2e5c55a840f08f601cc31f80c10b0e177a0e0c19d1736148c293857d190e19040038141097615f42c186550382045c207865c8383001c0a0854300162184010419d81ee19045cd857d0a86321c0ce8583000e47240e0820d044e0a7c0ef914d13f20c3c1054227800e225a106c00701ee2e6c291895a83bf2e6c2be8c870caa09120e0cb9b0afa321c25d85270a46002c003865503e62f3432e86210596218c4f2419d8976042c67286b483033fec15f8eac81ef2e6c07b82470a462d6207bc181065a2e6c0c080f701b6039407c40f78a4e148c0ce80f70afa077c27640f78bba101407b419d827e03a42b086550cba149c1bd86ea830319040c082d3044e070464384bb065e060432082d3044e07044d485232252150c0058655041a0e9c0ce41c1801615840e04227820a2e6c291822916b108360748a131a5d06065cd85270a462f34638820d001619040c082268453002c32082ad044f02d4143420f8c82001c32a8e4a841b149c2be80ff06f613b2105c0071395081e2eb865d0c56452a0f3ca3b017507961d581e900a105ae0b1816b04263f020ebc1d70369) (q (ReplayFast.packedGroup 6 0xeac044870f06be01a6710857b213100260358ced0a4a2d0400480690c7d01ae1f98ef080d300d467681231d96149403080f7094206d2033c033045e08ac1118caf03a60c6202dc001002a190c0078cc3235e2bd201cc0390002005422b84648073005400086430ef2016c25c80670a0200e400c879f079900e600a80670a02016c25c80010c861de45a0812f0ed600e40684067802a1194000405ba35e0054000864303e61de4033802100d2016c3ad8b8080d31e7c359405b80b600540008643229a005400086430ef22372033c0150002190c01c405b802a0004321805b0073453401c405b83e600841aa805b00ce15ec7ea85331eed019e6cd85331b81016e6e2857b1fad00e607080150002190c3bc803900b305dc32e4039802a000432187790032338c3cf803901a20bac0334039800246bc007803900b20a8c020918080b3000400a864301c21de412c405387aa3a547d683ad1ded00e600a80010c861de400c849d03e61e7c3598259002a00043218779003212740f9879f0d6646bc003801b001e00e46b98041893e33246ef4039802a000432187790032127432581f30f3e1acc8d78213000e141c67185f30036003c8c4804d0c7e0d2401c401b802a100c00086430ef210242748ce300322bac02e87630f3e019c8d7800700b2014c00d8967077200e444d8d8501b900e61518907004f1a942bd8040802b00542068b84802b001c5c28407004e000415686e708021dc48cc858707f6016c007800900d2042c084810500de330c01a88d5002a01ac69280930c8a3c1c1cf808502de336c0f182710071024e46a83b3172e46242cc82af012600e2035c05b080200540858407004e1dc4035406f847a0faa00ac05b02c60052035c0d5027501a60138b85080e10048cc8001055a1b9c1fd805b001e1f0c27688af097212dc25d88b50b7e1cb464b806704d20c5c01a80ff11aa07cc034837d00d634940748c4f0a0e03d413a827118122582035c8d503d2058c0a34069800212dc25d85bf062e325c02d88af0dce009c20084070ee246641c48eff0b8a2e5c08b85990a1604cc6ea8089132d002632c86550f3e0c44004405b804e05d201cc08912c1009e0038027081a2822013c151000246bc45a803900d22e1400c806f0e8a2bac1d98763004e00042c38d490d5e019c0928aeb001e244c10284bb013e235403591891ba6016c0b341258032056c0f48cc11a2d01a600c803900de2bac3b18001000e003c5c283fb0b0e35241568df5024e01a400783391226081404f8093024a2354035816680d3009c0b54039880e2e12013c00f000e01a45044011897618843cf8b9722fe01cc178802700221b9c41c4015826603d2000c039000200540bac14f1709000600380010072006450c415b8032001c50c4001807200545be8039002a00040ba8b85080e053c32f8b850e8a001c4e8815b122505d601c806e800300e4000806f88022e12000c039000e2e142038015029e398c575800f076a197c3a280010be61014485806f03e230520adc4bb0c2900e601c8005099100e600a814f00722e0a0a7c401106d05361b48e8e807300e40a780390c2e005405784e9080e299a01cc039015e086201cc01521de116422b8401007100f6053850a80732e6c30b896b03ce068c6f083b10c2e0ddc0ad8007029a280c1c88039038a00f418486f2807300e41c8814c802b005420084c8829f100452a4015800e053c00a89f2829f086400380af13f104ce3de85830a0e07cc46a8bf3170a03fe00a8407128903d60f9813301ea38442bd91af20fd03d60f9813301ea03fc8d78e0c826707cc70a8133211204648d79082826707cc70a81330f7a141c46a81651e01052e29681ef0c9904fe25c876a825b029c0334079886e01e2094c4370a2d047621b851c823710f423c4119888211e203ac07508f1040e223847881ff10fc23c40fd887611e207ac44b08f103be298857081db14c424340e98a62469a06ec53122a903662a0811c81a3122408e40cd83220472060c565023902de2b1811c8167063408e40b18cae047204fc7451155024e295811881030f64059407f801608b2035c01500d501ee00c80c080ef0f0c0774069800a01a2039c655035d00a62ea802880d7001423e4057839a015c74582b91d2d015e08d8362805b446c2874019803200b201fc0dd08f1006602b8019007e05d4213823300e62d1c13580eb003a00cc1a3806b040201dc03d83a7058e0dfa03dc03f04d600ac110879100d605d407e8ddf09ca34b4082847902521464076407782ea08cc01f86550c4202c41c185450a720202039d1370c822e1202bc019007e015c318807b12dd015e2eb814b0126006401f82210c4a109c17282d48033333400c83a701ca03440ba807f013e08cc03b8621016e30ec2b280cd0c82192c0028175000e19548a584eb00e60d5c143805718dd033605b80050a3502de00c809f00fe053c0b1828a80ef0e9c06880e301ae153403b833c813f189c00c80d70c4a08841d3854d0c6201fc06880e300ee1ac41c2882705120f240b1407f80320e9c06880e301ae00fc03f86270c4a0f24110854d0c6201dc1c28281171616e401990eb087101fe00c83a701a205d4119926f00fe1904325914718761174310856522b2020c0f9848480ff006403f809f170902c61d380e3067a) (ReplayFast.packedGroup 6 0x41cc7048ef920d23ee425882ef0076059409a401581c2027c007892901be0554017918901ca038c22a826d0c260052008cbe309d1003e070821901be001c4fe800f000a001c4fc8067001e037c00280110bd602bc06983771a89019e003809f02762782007c00713ca233c007809f002204ec0dd81a10baa0bfc08d400f813e04ec070806707320c740f9806d001e3eec07e8fc2801f038404f813b00ce0e6418e806d03e6003c7a680fd1ea9003e04f8067063a038409d8159001d01b67a78fbd02b23bf2033c007013e04ec5f986c90d8603843d580750b19019608581248023036404f814f0256001c0328067112e001c04f8113002205040058687039205d40da4067813e044c00380671376279c00589ed00ca053c0548cc7010201b42d58f548103004404f8113029e002c0408f4e81532f34003842704e609dc05482d312b502065e690691d3a05d40da8fbd02b2069c43f406d93ce225c2d6815916de03ba033c007013e044c0088141029e003a032c007013e044c00589ed13760e440994011844e027c033806d0b0615f40a780d91cae067c0898573000e2fcc032858d0102045c05c8011082d01b606c809f00ce0524089800701ce046c31680ab023a04045f98e2b069a01b208ecccf0b3e0c5486b4101813e044c46340ab813e044c60c87e3118e002c06780ab1239039e2c1809e81b3027c089814f0295019e04f814f179a044c0038583085101360ba81008067143417280a5038100ae07389bf0239009603380b2803b00cc015801d009a2e5c01284dd0bbd02ee26180a50ad613dc284400380060362031c00300c5002e00580ba839b083c05d41c5840e02ea0afc15f0175070600181e4800b001405d40f981f202ea0ddc003077106d6001873a817f000c05f41af80063142030c00300c100de0018036825f04bc05d407f8176000c03f41ab800608dc05d41a580061ab20d0c003075d01ee03d80ba833b000c1ee80ba8337000c1c44111800604420ccc00303d1065e0018caa832b292405d4193800623720c8cbd1017506360018c2e83170b0405d418980061d2a0c2c0030349060e00181fc8303000c387417f8ef202ea0bdc0030e9905de00188b082eb000c732417380062f2a0b7cb61017505ae67180ba82d3000c4a64167990e02ea0b1cb9b0175056e00186f882a317b405d414f8a4e02ea0a6c64b0175051e32480ba828b190c05d413b8a4a02ea099c00315d1049e00183aa824b000c19f41238006084a08ec00313a5046e32680ba8227148c05d410388ca02ea06ec00301b90406001876e81cf000c1c689b8803707748c7801a80f301e4338811c81ab000c1f0404d99aa0aa41be402d81ca035407384b90059012600180a70166044c068808f009212fc025804c81ff395c71740f78e7a02ea07ad0c5219e04647224095812a02ea077c0030415008e25980ba802f005c0114071817619040388cfa81bf2c6c05d401588720862001c00713c202ec1b4800301be00542f940df81be038658b80ba81bf02ec001896b03e6000428380150a4a268c1da80e11dea2d048c4800f146e38547e18f55173e037a070c0bb12ce0532063c387017500b66a5812c800702ec1b480e1079e02ec8a6862f12d6149419b802d01764534317850f01764534063862b06d2259c00a896b0a4a000c4d1808b00da0b64074c1cb0131038605d801512d614944d180e11a3e0ce45a040e1817625ac00a89a304224534317896706d214940b48672818f02ec4b38369002a268c19589730a2a208a00ac0bb06d20052042ca3d0329005605d8015163625ac29289a3010a1cfc3a18d850e8a2bac58f408581762c5c4b587ab01c21934317850f063a0bfc58d8525134613a45a08a3d092a1d8c185812d035a02140634015817603844b585250c6a143c51c801481c302ec0bd80bb06d202ec4d1896b0a4a2c5c51c84631d1e05da051c0a311ad026e04d80e11c36040c84b40e18522046c70f409ba126386408c909080eb03f404d8e0c802315ec03a801081bb06b41094085882e046c04240d991d222844728c3511c5028e2a588cc80c71c3403187090ed5027e32980ba813302ec1608192812b001441d82c2812702ec04985db0201024e05d80070ef202ec291862f0c564374161406b812201aa047c0e30e21022600389f080c71dac031849c810b42047c7853320f901ce05980d880df0d0435482a3070501ae04a80d080cf161476c80ee80b70a9c5124053811e291a026c2c90371012675083808073045c151401b9192036200ad11b02e500467de80491e9d003e780800f1df6395c77e857b1ade0414231400f81fa04ac77e40099c860d946d74001800200543218779001200140a74009802a00e400d805b0002190c0f98779001e46bc00480e701aa039425c84bb18aa4624319860b14a201343f080f712ce062424584a1099a085c44f897d067e014a004c0150072006c02d80010c861de400780090c1629443f080f7094200440208c5f0379014e8c487e1021a1de40a283a9187606840e880570e1e014c4ca861906ea3f32008c60b0306075c0264009802a00e400d805b0002190c0f98779001e16ec2e0830300ce001c4b380090c9a004400c914b0c9618941388ab7006a1e7c15a83cd0826141c19a80730942028c035888b00af02642bd805680d7))) (q (ReplayFast.packedGroup 6 0x346c2801d000a0042004c01d01fe0074015801f0a1200040218008803b007c09d850907e6142c17681630056003400e80db01ca066c0a180390276058c0a680e50c6205a4006401d803a04ec0a68031001a00d40718ccd02c618c432c81970d7e1d0c5184035801a04ec0a6863102c605a2018c13b029a18c40b181e7001a068c0b4401d803e04ec28483f30a160bb40b181e7031600ac0068091022e00d401881a309de0a8c0ba801c806304ec00f82ed0a16045c015800d1b0a0a8c071803100de31a2018c00d199a196418b8827049d00ae015812d001a00c432c802d007b2f8c01e8007100e120a021c493013232e201ec01f0f3e143a015c02d001a00f4066856f0032058c015813b15c500ae0b1813b003e02f4075800d00d619644d581cb03a200aa01ec00d0062007c068803d039e023c3ee834108e20a0a01ec01f01a200640b1813b15c6003432c8be28063001400f800d172e01cc11980b3009206e402d80c1016e014a002c00d007a0014089813b01090016002801f006100f6002801f007a00c6284850b00ee395c018403d8226048a00fc00d0c5e05fc0a6813b003e0214091401f8c5e053409d800702fe05ac00f803d03b2004201ec62f02fe053409d80850019007e317814d0276007c006865902fe099a00fc62f029a04ec5e6801f0a0618f400681bd17ae05a200fc62f02fe029c01e801f008a010c013c13f004d0116317814d027600640bf8b40808718e4317803d00ba17040bf80a70ed601ea01ec62f029a04ec31e800d0cb206540368882803f18bc0a68503027605fc0b5800d007e006c0428192801b0034005865501d2007a019c50700430004061401f801a1954010801f0032002c02c40218042007c00680190016195405e8b4100c600cc053808d033a097c2d88eca806700340058019003e00f40108007008634ac002803f0caa02f40198af900fa064a021c00d00da073201ec00d003e0064005807102f900ce31d86a319b500ae06382868043007c0068019001601c4069860f0355007e07b800c8037011404c4011802a00fa006c127006615cc0088005033205cc0d7804b013a10cc00d800d003e152c01080c9025900362b981eb001a01d200fc0692132429421680fd2129006e00389fc8023004409d80330ae6006c24e803d02ae054405d818b024e03bc0cc8219119e04ec1f181f500ba3f2c7e385ab1f45006e008813b024e006c08a819900260f8a00dc0110066049c0c1813b029a01e431780010a11004e09d845900c100460198573024e00ac00885a503e60414041808d003e1c9400981830146429484a80fd2131004e019807f0a2603bc0cc8042802300ac03f81270022141c00082270186006c0ee8355033203ea008c02b00fe013409380510306004468c801300d10046019857301460042034c0692149014603f8051010200ca028c04d000e00fc152809a8027001c04d4011800e02c4016812d0352004c008402b800e00ac0198573093a029c043807f009a001c05884b91c96048405a803f0a1e0f340d487630dbe0142040c1f501dd0146019812702ee04c409b8035045e2bd4199805080ff05343178509006615cc09380870002066403cc209214500ce019811100f2020401185a502ae044c0a6862f0a12000403f40818066044403c8113029a008c317815715ae000422c807e80f300cc088811300f200140198111022603fc0a680230c5e00c42844033800e00cc081811313e100ce0198127025602240898023010216940008e232146046484d409d827601e603b80608067049c09d814d0c5e1f8428481570066000422c847f21463d747118fcb025203cc0e1873700f247348a4409b896e392a043c4b90ec61e841e6406180c21422040c5a5013501fe0b0818280ef00cc28580618c5e0532019c00521de1164019400fa21a003a02ec279001d01360a3800e807709d40074033806604240bd818d004100ce01883f303ce03b4007803304ea041c0c6807f000a05343f88631038201dc1bf40338062079c0d9803b031605c40028163021200040bd818d013a017426884e1024606bc6c2804d0272071430a80fb030200cc1588d91030501760f3814d0c6204240c581a5000e00140b180cf031a01740c4808b036a09b44a381c080bb003c0028163019e06cc32e82030bbe05a40ae8271038100ee315814c8063017400380610076101c92e8081010e0d54018408182f60082030c1ad18d100ee01d925d0a0a0424249800102f6063400480d080774974003850519720b0c0d680d1010e00c60008009813a002408c803a800b040c05f81030b0600140dd8005020614a40b981af028a28f403080190baa012c0408109177a008401880ad179a19743e482948063001c2528461076e00c457781a902f2097423580fd071d02060b9806100320134178873e80c3040c002806080af015c3ea4005800e0014081813b13c900160028587010205bc1ff81a481030014030810280eb00f406e802080db181c261816680cf059c25d807a804f12ec0b3401581de03540bb81ec801f003c8c480e5002a03840aa8031014a00bc071826d0032086430a8438802f009c00b403ba176430c2998f96802b003c0aa811f006200bc8c481bf01ca038c06291c902ae06440ee8015023605141368613014a0dfc6638439030a) (q (ReplayFast.packedGroup 5 0x18fc014882c801f000c0a88005028a05fc5754005801a0004001814502fe00643b18151000e31ac096800b003600240a68005003e143c0ec81f30be6003c8c082a302a6005c0198884801f002400f800b0a1e17cc001814503e605340a8800703b20034000817f00321d8c635812d000a122c26685d509be01040108cc9173a005c01987888003002c001814502fe006c0048151000e001400f800d0cb20db427480d3091626ac1ab880f0a1e076402f80650dc607cc00080f11a56183401782af00ae00dc7768fb51f3e39dc7d580470142043a005c009000605140bf800d0cb2002c00880130072003c3b1803d0259003e0098005000605440a2814d0a0e0024003800b18d2013c007803f003e32cc0d881b702fe003400c80f909d20a1c4d5831700ae00da009c009000605440038145029a002c28381b1100e05fc0068aeb1682175406584a48023002400580e5007200b2007c00b000605440038009100e10d488f872b025a039401c400b800605140bf8151003e003432c800b069229c486e8ccd09d1002e0018145029a00340a880070012022c283817f000a003c09e804f00aa002c0b6803f002213a40698941135600dc15780568023003432c865d0006051400f8ccd0c42325c538400b8012000c0a28151000e201c0bf800d01ca1c9401680270976325c0b4400980060544006814502fe0212001c005001a0024005811302fe161476c86310022000c5cb840f06360092001c011001200140898ed9002a000c276810b0025000e00a80050012044c00f850903e600440038023036e024c0ab800102c2002c0af800280270014004802302ae044c00f8509000207cc0b0800b002a46bc008801301ea001c176813d021a022c76c84ed0ee205d4136854f044a04642588d971b8e38143fb81fe802b002400880070226136c04a4013800a0024089801f0022001c01181b70126022c2c28187100e0bb4006815b180e11b2008c0050012044c00f850903e613840c5802302ae00040b0800b000500260088009003e071a008c013001300740958031003a00ac5a0813f00ce007401884e909162d040068085001200ac0028021002a141c0084015803a00c40158b41027e00340428005003e006c287812f000200540214021827e00340428005003e077401c82a30a1e008408680010be6028c7598fe3075a3c42004c01d000e00ac00f800d02c60bb4285849d001202146344031803a00346c28049008a00ac00c849d000a0774018803500023f8c051803302c101260038392808b0074095802b003212740028031006a0d5400080439fc63f742998f7a806b00346c280148063) (ReplayFast.packedGroup 1 0x4b800100060544005814502fe007c287803b0e923942000c00501ae002c0048003028a001c00f800d0cb200040078357101e143c3068cd5031e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41685 : (runProg 6 (evenMask 217) (s41685,get4 s41685 0) p41685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s41685 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4396,Z7571,(R u1 Z4 1)⟩,⟨Z787,(R (R Z5401 u26 26) u60 60),Z787,Z787⟩,⟨Z1752,Z6008,Z1752,Z1752⟩,⟨Z2858,Z6833,Z2858,Z2858⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z7751 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z1013 84),(R (R Z5508 u60 60) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z6280,Z1919,Z1919⟩,⟨Z3321,Z6967,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z365 71),Z4934,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5635,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6532,Z2164,Z2164⟩,⟨Z3572,(R (R Z7135 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z625,Z5240,Z625,Z625⟩,⟨(R Z1497 u94 94),(R (R (R (R Z5803 u43 43) u50 50) u107 107) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2489 104),Z6750,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3885,Z7329,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4456 u117 117),Z7615,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z5423 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z6064 u28 28),Z1788,Z1788⟩,⟨(R u104 Z2907 104),Z6853,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z270,(R (R (R Z4807 u50 50) u76 76) u91 91),(R Z7785 u116 116),Z270⟩,⟨Z1046,Z5531,Z1046,Z1046⟩,⟨(R u104 Z1963 104),Z6336,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3372,(R Z6998 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R Z4975 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R Z5652 u60 60),Z1210,Z1210⟩,⟨Z2279,Z6604,Z2279,Z2279⟩,⟨Z3642,Z7193,Z3642,Z3642⟩⟩,⟨⟨Z653,(R Z5302 u50 50),Z653,Z653⟩,⟨Z1588,(R Z5835 u60 60),Z1588,Z1588⟩,⟨(R Z2611 u122 122),Z6768,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨(R (R Z4026 u50 50) u76 76),(R Z7413 u28 28),(R (R Z4026 u50 50) u76 76),(R (R Z4026 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4596 u43 43) u107 107),(R Z7651 u28 28),(R u1 Z40 1)⟩,⟨Z899,(R (R Z5441 u60 60) u91 91),Z899,Z899⟩,⟨Z1827,Z6136,Z1827,Z1827⟩,⟨(R u121 Z3045 121),(R Z6879 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4850 u43 43) u76 76) u107 107),(R Z7828 u116 116),(R u7 Z309 7)⟩,⟨Z1103,Z5563,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6400,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3427,Z7046,Z3427,Z3427⟩⟩,⟨⟨(R Z489 u76 76),(R Z5034 u60 60),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5704 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2344 u110 110),(R Z6704 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3750,Z7234,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z707 7),(R Z5327 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5867,Z1638,Z1638⟩,⟨(R Z2663 u116 116),Z6787,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4236,(R Z7450 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z88,(R Z4666 u60 60),(R Z7703 u116 116),Z88⟩,⟨(R Z941 u20 20),(R Z5487 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,Z6212,Z1871,Z1871⟩,⟨Z3231,Z6919,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4889 u50 50) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5586 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2073 104),Z6460,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3498,Z7071,Z3498,Z3498⟩⟩,⟨⟨Z553,(R (R Z5206 u26 26) u60 60),Z553,Z553⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5772 u42 42) u60 60),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2437,(R Z6729 u116 116),Z2437,Z2437⟩,⟨Z3824,Z7269,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5373 u26 26) u42 42) u43 43) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R u58 Z5950 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z6810,Z2825,Z2825⟩,⟨(R Z4320 u91 91),(R Z7484 u116 116),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4405 u117 117),(R Z7590 u28 28),(R u1 Z10 1)⟩,⟨Z799,(R (R (R Z5406 u26 26) u50 50) u60 60),Z799,Z799⟩,⟨Z1756,(R Z6024 u116 116),Z1756,Z1756⟩,⟨Z2869,(R Z6839 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4771 u76 76),(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5512 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1923 u117 117),Z6296,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3325,Z6973,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4946 u26 26) u50 50),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1182,(R (R Z5639 u50 50) u117 117),Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6560 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3608,Z7155,Z3608,Z3608⟩⟩,⟨⟨Z631,(R Z5256 u60 60),Z631,Z631⟩,⟨Z1554,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R Z6754 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z3976 u76 76),(R Z7351 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4467,Z7627,(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z5427 u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z6080,Z1792,Z1792⟩,⟨(R (R Z2926 u116 116) u128 128),Z6859,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z288,(R (R (R Z4817 u43 43) u76 76) u107 107),(R Z7796 u116 116),Z288⟩,⟨Z1054,(R (R (R Z5542 u42 42) u43 43) u107 107),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z6344 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z7006,Z3378,Z3378⟩⟩,⟨⟨Z440,(R (R Z4982 u43 43) u107 107),Z440,Z440⟩,⟨Z1217,(R (R Z5673 u43 43) u107 107),Z1217,Z1217⟩,⟨(R (R Z2290 u76 76) u107 107),Z6632,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3649,Z7199,Z3649,Z3649⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5306,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R Z5854 u50 50),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2620,Z6773,Z2620,Z2620⟩,⟨(R Z4048 u76 76),Z7427,(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4603 u43 43) u107 107),Z7659,(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z5459 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,Z6168,Z1834,Z1834⟩,⟨Z3107,Z6885,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4866 u42 42) u60 60) u76 76),(R Z7840 u116 116),(R u7 Z316 7)⟩,⟨Z1112,(R (R Z5573 u50 50) u117 117),Z1112,Z1112⟩,⟨(R u104 Z2057 104),(R Z6412 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3443,Z7053,Z3443,Z3443⟩⟩,⟨⟨Z514,(R Z5040 u60 60),Z514,Z514⟩,⟨(R u121 Z1280 121),(R (R Z5720 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3762,(R Z7246 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z716 7),(R Z5339 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5872 u60 60),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2688 u20 20) u50 50) u60 60),Z6792,(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R (R Z2688 u20 20) u50 50) u60 60)⟩,⟨(R Z4264 u26 26),Z7457,(R Z4264 u26 26),(R Z4264 u26 26)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4699,(R Z7734 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z5495 u50 50) u91 91) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z6232,Z1879,Z1879⟩,⟨Z3254,(R Z6930 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4893 u50 50) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5608 u42 42) u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2077 104),Z6480,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩,⟨⟨Z561,(R (R Z5216 u50 50) u91 91),Z561,Z561⟩,⟨(R u84 Z1438 84),(R (R (R Z5784 u42 42) u60 60) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2449 u107 107),Z6735,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3829,(R Z7276 u116 116),Z3829,Z3829⟩⟩,⟨⟨Z754,(R (R Z5379 u26 26) u42 42),Z754,Z754⟩,⟨Z1706,Z5968,Z1706,Z1706⟩,⟨Z2829,(R Z6816 u116 116),Z2829,Z2829⟩,⟨(R (R Z4348 u50 50) u91 91),Z7503,(R (R Z4348 u50 50) u91 91),(R (R Z4348 u50 50) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4412,(R Z7596 u28 28),(R u1 Z16 1)⟩,⟨(R Z806 u76 76),(R Z5411 u26 26),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,Z6036,Z1760,Z1760⟩,⟨(R Z2875 u117 117),(R Z6844 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4780 u76 76) u117 117),Z7769,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1024,Z5516,Z1024,Z1024⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6312 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3337,(R Z6980 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R Z4958 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,Z5644,Z1198,Z1198⟩,⟨(R (R Z2188 u110 110) u122 122),Z6576,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3614,(R Z7170 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z641,(R (R Z5275 u42 42) u60 60),Z641,Z641⟩,⟨Z1560,(R (R (R Z5814 u43 43) u60 60) u107 107),Z1560,Z1560⟩,⟨(R Z2556 u117 117),Z6758,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4000 u76 76),(R Z7359 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4548 u60 60),(R Z7633 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5432 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z6104,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),Z6865,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7801 u116 116),Z295⟩,⟨(R Z1073 u117 117),(R (R Z5549 u42 42) u60 60),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),Z6360,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,(R Z7020 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z473,(R Z4989 u60 60),Z473,Z473⟩,⟨Z1222,(R (R Z5679 u43 43) u107 107),Z1222,Z1222⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨Z3670,Z7208,Z3670,Z3670⟩⟩,⟨⟨Z683,(R Z5310 u60 60),Z683,Z683⟩,⟨(R Z1604 u91 91),(R (R (R Z5858 u50 50) u60 60) u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2652,Z6778,Z2652,Z2652⟩,⟨(R Z4116 u60 60),Z7438,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4616 u43 43) u60 60) u107 107),(R Z7689 u28 28),(R u65 Z64 65)⟩,⟨Z908,(R (R Z5472 u42 42) u91 91),Z908,Z908⟩,⟨(R u104 Z1849 104),Z6180,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6894,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z5578,Z1121,Z1121⟩,⟨(R u104 Z2062 104),Z6428,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5050,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1322,(R (R Z5748 u60 60) u117 117),Z1322,Z1322⟩,⟨(R Z2424 u43 43),Z6717,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3795,(R Z7253 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5350 u26 26) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R u58 Z5890 58),Z1659,Z1659⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6799,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨(R (R (R Z4278 u26 26) u43 43) u107 107),Z7465,(R (R (R Z4278 u26 26) u43 43) u107 107),(R (R (R Z4278 u26 26) u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4707,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R Z5500 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,(R u58 Z6245 58),Z1893,Z1893⟩,⟨(R Z3258 u128 128),Z6939,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4899 u60 60) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5623 u43 43) u60 60) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2081 104),(R Z6496 u28 28),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3521,Z7084,Z3521,Z3521⟩⟩,⟨⟨Z605,Z5222,Z605,Z605⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5791 u43 43) u107 107),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R Z2453 u107 107),Z6740,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3861,Z7294,Z3861,Z3861⟩⟩,⟨⟨Z774,(R (R (R Z5383 u26 26) u43 43) u107 107),Z774,Z774⟩,⟨Z1739,Z5980,Z1739,Z1739⟩,⟨Z2836,Z6822,Z2836,Z2836⟩,⟨(R Z4367 u91 91),(R Z7512 u28 28),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4436 u43 43) u107 107),(R Z7603 u116 116),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R Z5417 u26 26) u60 60),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1764,Z6048,Z1764,Z1764⟩,⟨Z2885,Z6848,Z2885,Z2885⟩⟩,⟨⟨Z265,(R (R (R Z4793 u26 26) u50 50) u76 76),Z7779,Z265⟩,⟨Z1032,Z5520,Z1032,Z1032⟩,⟨Z1956,(R u58 Z6321 58),Z1956,Z1956⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R Z4965 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R (R Z5648 u60 60) u117 117),Z1206,Z1206⟩,⟨(R (R Z2264 u42 42) u43 43),Z6592,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3619,Z7184,Z3619,Z3619⟩⟩,⟨⟨Z649,(R (R Z5284 u43 43) u107 107),Z649,Z649⟩,⟨Z1578,Z5829,Z1578,Z1578⟩,⟨Z2605,Z6763,Z2605,Z2605⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),(R Z7393 u116 116),(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4584 u42 42) u60 60),(R Z7641 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R Z5436 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,Z6120,Z1820,Z1820⟩,⟨(R u121 Z2961 121),Z6870,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4837 u76 76),(R Z7817 u116 116),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5558 u43 43) u107 107),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6376,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩,⟨⟨Z485,(R Z5000 u60 60),Z485,Z485⟩,⟨(R u84 Z1226 84),(R (R Z5696 u50 50) u60 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2334,(R Z6668 u116 116),Z2334,Z2334⟩,⟨Z3727,Z7224,Z3727,Z3727⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5314 u26 26) u91 91),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5862 u50 50) u60 60),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z6783 u28 28),Z2659,Z2659⟩,⟨Z4204,(R Z7444 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4636 u117 117),(R Z7696 u28 28),(R u65 Z68 65)⟩,⟨Z917,(R (R (R Z5480 u43 43) u91 91) u107 107),Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z6196 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6903,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4881 u60 60) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),(R (R Z5582 u60 60) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2069 104),Z6448,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩,⟨⟨Z547,(R Z5196 u26 26),Z547,Z547⟩,⟨(R Z1338 u122 122),(R (R (R (R Z5755 u42 42) u43 43) u50 50) u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2429,Z6722,Z2429,Z2429⟩,⟨Z3805,Z7258,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5357 u26 26) u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R u58 Z5910 58),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2815 126),Z6806,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4308 u26 26) u60 60),(R Z7472 u116 116),(R (R Z4308 u26 26) u60 60),(R (R Z4308 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z163,(R Z4724 u60 60),(R Z7745 u28 28),Z163⟩,⟨(R u84 Z1004 84),(R (R (R Z5504 u60 60) u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1898,Z6260,Z1898,Z1898⟩,⟨Z3317,(R Z6949 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),Z4925,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5629,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3546,(R Z7128 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z618,(R Z5233 u60 60),Z618,Z618⟩,⟨Z1485,(R (R (R Z5796 u43 43) u50 50) u107 107),Z1485,Z1485⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6745,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3880,Z7301,Z3880,Z3880⟩⟩,⟨⟨Z780,(R (R (R Z5387 u26 26) u43 43) u107 107),Z780,Z780⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨Z2848,(R Z6827 u116 116),Z2848,Z2848⟩,⟨Z4372,(R Z7537 u116 116),Z4372,Z4372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4400 u50 50),Z7575,(R u1 Z5 1)⟩,⟨Z788,(R (R Z5403 u26 26) u50 50),Z788,Z788⟩,⟨Z1753,Z6016,Z1753,Z1753⟩,⟨Z2859,Z6835,Z2859,Z2859⟩⟩,⟨⟨(R Z189 u76 76),(R Z4743 u76 76),(R (R Z7752 u28 28) u116 116),(R Z189 u76 76)⟩,⟨(R u84 Z1017 84),Z5509,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1920 u117 117),Z6284,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3322,(R Z6969 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R Z4935 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5636 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,(R Z6536 u28 28),Z2166,Z2166⟩,⟨Z3589,Z7145,Z3589,Z3589⟩⟩,⟨⟨Z626,(R Z5241 u50 50),Z626,Z626⟩,⟨(R Z1498 u94 94),(R (R (R Z5804 u43 43) u50 50) u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u104 Z2498 104),Z6751,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3886,Z7331,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4457,(R Z7616 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5424 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),Z6068,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2908,(R Z6854 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z271,(R (R (R Z4811 u60 60) u76 76) u91 91),(R Z7792 u116 116),Z271⟩,⟨Z1047,Z5534,Z1047,Z1047⟩,⟨(R u104 Z1966 104),(R u58 Z6337 58),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3373,(R (R Z6999 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4977 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R Z5661 u60 60),Z1212,Z1212⟩,⟨Z2280,Z6620,Z2280,Z2280⟩,⟨Z3644,Z7195,Z3644,Z3644⟩⟩,⟨⟨Z654,(R Z5303 u117 117),Z654,Z654⟩,⟨Z1589,Z5836,Z1589,Z1589⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6769 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨(R (R Z4028 u50 50) u76 76),Z7414,(R (R Z4028 u50 50) u76 76),(R (R Z4028 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4598 u43 43) u50 50) u107 107),Z7653,(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z5442 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,Z6144,Z1828,Z1828⟩,⟨(R u121 Z3046 121),(R Z6881 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4857 u60 60) u76 76),(R Z7830 u116 116),(R u7 Z310 7)⟩,⟨Z1105,Z5565,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3428,Z7049,Z3428,Z3428⟩⟩,⟨⟨(R Z490 u76 76),Z5035,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5707 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u110 110),Z6708,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3754,Z7239,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z710 7),(R Z5328 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5868 u60 60),Z1640,Z1640⟩,⟨(R Z2664 u116 116),Z6789,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4240 u117 117),(R (R Z7451 u28 28) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4668 u60 60),Z7705,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5490 u91 91) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1873,Z6220,Z1873,Z1873⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6920,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4890 u50 50) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5597,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2074 104),Z6464,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3500,(R Z7072 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z555,(R Z5208 u91 91),Z555,Z555⟩,⟨(R u84 Z1431 84),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2441,Z6731,Z2441,Z2441⟩,⟨Z3825,(R Z7270 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5374 u26 26) u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5956,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2826,Z6811,Z2826,Z2826⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7486 u116 116),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4406 u117 117),(R Z7593 u28 28),(R u1 Z11 1)⟩,⟨Z800,(R (R Z5407 u26 26) u50 50),Z800,Z800⟩,⟨Z1757,Z6028,Z1757,Z1757⟩,⟨(R Z2872 u117 117),(R Z6840 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4775 u43 43) u76 76) u107 107),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5513,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1924,Z6300,Z1924,Z1924⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4950 u26 26) u60 60),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1184,(R (R Z5641 u50 50) u60 60),Z1184,Z1184⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6564 u28 28) u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3609,(R Z7156 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z632,(R Z5266 u60 60),Z632,Z632⟩,⟨Z1555,(R (R (R Z5809 u43 43) u60 60) u107 107),Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6755,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3984 u76 76),(R Z7353 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4468,(R Z7628 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z5429 u60 60) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z6092,Z1794,Z1794⟩,⟨(R u121 Z2954 121),Z6860,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z290,(R (R Z4822 u76 76) u117 117),Z7797,Z290⟩,⟨Z1060,(R Z5543 u42 42),Z1060,Z1060⟩,⟨(R u7 Z1992 7),Z6348,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,(R Z7007 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u42 42),Z4983,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1219 84),(R (R (R Z5674 u43 43) u50 50) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6640,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3651,(R Z7200 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5307 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1601 u91 91),(R (R Z5855 u50 50) u60 60),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2623,Z6775,Z2623,Z2623⟩,⟨(R Z4060 u26 26),(R Z7432 u116 116),(R Z4060 u26 26),(R Z4060 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4604 u43 43) u107 107),(R Z7665 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R (R Z5462 u60 60) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,(R u58 Z6169 58),Z1838,Z1838⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6886,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4868 u43 43) u76 76) u107 107),(R Z7842 u116 116),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5575 u50 50) u60 60),Z1114,Z1114⟩,⟨(R u104 Z2058 104),Z6416,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5045 u50 50) u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1282 u91 91),(R (R (R Z5723 u43 43) u60 60) u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2404,Z6714,Z2404,Z2404⟩,⟨Z3763,(R Z7248 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5343 u26 26) u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R u58 Z5874 58),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),Z6793,(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,⟨(R Z4266 u26 26),(R Z7459 u116 116),(R Z4266 u26 26),(R Z4266 u26 26)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4700,(R Z7735 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R (R (R Z5497 u50 50) u60 60) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1883,Z6236,Z1883,Z1883⟩,⟨Z3255,Z6934,Z3255,Z3255⟩⟩,⟨⟨Z334,(R Z4895 u76 76),Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R Z5615 u42 42) u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2078 104),Z6484,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3506,Z7078,Z3506,Z3506⟩⟩,⟨⟨Z564,(R (R Z5218 u91 91) u117 117),Z564,Z564⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5786 u42 42) u60 60),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2450 u107 107),Z6736,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3830,Z7277,Z3830,Z3830⟩⟩,⟨⟨Z758,(R (R (R Z5380 u26 26) u42 42) u60 60),Z758,Z758⟩,⟨Z1712,Z5972,Z1712,Z1712⟩,⟨Z2830,Z6817,Z2830,Z2830⟩,⟨(R Z4352 u91 91),Z7505,(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u60 60),Z7598,(R u1 Z17 1)⟩,⟨(R Z807 u76 76),(R (R Z5414 u26 26) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1761,Z6040,Z1761,Z1761⟩,⟨Z2876,(R Z6845 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4782 u60 60) u76 76),Z7772,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,(R Z5517 u117 117),Z1025,Z1025⟩,⟨(R u104 Z1951 104),(R u58 Z6313 58),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3341,(R Z6982 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4961 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z5645 u60 60),Z1202,Z1202⟩,⟨Z2242,Z6580,Z2242,Z2242⟩,⟨Z3615,Z7173,Z3615,Z3615⟩⟩,⟨⟨Z644,(R (R (R Z5279 u43 43) u50 50) u107 107),Z644,Z644⟩,⟨Z1566,(R (R (R Z5816 u43 43) u60 60) u107 107),Z1566,Z1566⟩,⟨Z2592,Z6760,Z2592,Z2592⟩,⟨(R Z4004 u76 76),Z7363,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4554 u42 42) u43 43) u107 107),Z7634,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5433 u42 42) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),Z6108,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2958 121),Z6866,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z296,(R Z4830 u76 76),(R Z7806 u116 116),Z296⟩,⟨(R Z1074 u117 117),(R Z5550 u42 42),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6364 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,(R Z7034 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z476,Z4990,Z476,Z476⟩,⟨Z1223,Z5682,Z1223,Z1223⟩,⟨Z2310,Z6660,Z2310,Z2310⟩,⟨Z3672,Z7211,Z3672,Z3672⟩⟩,⟨⟨Z689,Z5311,Z689,Z689⟩,⟨(R Z1605 u91 91),(R (R Z5859 u50 50) u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2655,Z6779,Z2655,Z2655⟩,⟨(R Z4196 u91 91),Z7440,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4620 u43 43) u107 107),(R Z7690 u28 28),(R u65 Z65 65)⟩,⟨Z909,(R (R (R Z5473 u43 43) u91 91) u107 107),Z909,Z909⟩,⟨(R u104 Z1851 104),Z6184,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6895,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R Z5579 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2064 104),Z6436,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3469,Z7061,Z3469,Z3469⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5052 u60 60) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1328,(R Z5750 u60 60),Z1328,Z1328⟩,⟨Z2425,Z6718,Z2425,Z2425⟩,⟨Z3800,(R Z7254 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z725 7),(R Z5351 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R u58 Z5894 58),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2809 126),Z6802,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R (R Z4279 u26 26) u43 43) u107 107),(R Z7466 u116 116),(R (R (R Z4279 u26 26) u43 43) u107 107),(R (R (R Z4279 u26 26) u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z141,Z4708,(R Z7740 u28 28),Z141⟩,⟨(R u84 Z999 84),(R (R Z5501 u60 60) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,Z6248,Z1894,Z1894⟩,⟨(R Z3259 u128 128),Z6940,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4901 u60 60) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z5624 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2082 104),Z6500,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3522,Z7107,Z3522,Z3522⟩⟩,⟨⟨Z606,Z5223,Z606,Z606⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z5792 u43 43) u107 107) u117 117),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2454,Z6741,Z2454,Z2454⟩,⟨Z3866,Z7295,Z3866,Z3866⟩⟩,⟨⟨Z775,(R (R (R (R Z5384 u26 26) u43 43) u50 50) u107 107),Z775,Z775⟩,⟨Z1740,Z5984,Z1740,Z1740⟩,⟨Z2837,Z6823,Z2837,Z2837⟩,⟨(R Z4368 u91 91),Z7515,(R Z4368 u91 91),(R Z4368 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4437,Z7604,(R u65 Z21 65)⟩,⟨Z811,(R Z5418 u91 91),Z811,Z811⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6849,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z267,(R (R (R Z4797 u26 26) u60 60) u76 76),(R Z7780 u116 116),Z267⟩,⟨Z1038,(R (R Z5523 u43 43) u107 107),Z1038,Z1038⟩,⟨Z1957,Z6324,Z1957,Z1957⟩,⟨Z3355,(R Z6990 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),Z4966,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R Z5649 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2265 u42 42) u43 43) u60 60),(R Z6596 u116 116),(R (R (R Z2265 u42 42) u43 43) u60 60),(R (R (R Z2265 u42 42) u43 43) u60 60)⟩,⟨Z3620,(R Z7186 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z650,(R Z5288 u117 117),Z650,Z650⟩,⟨Z1581,Z5831,Z1581,Z1581⟩,⟨(R (R Z2607 u116 116) u122 122),Z6764,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨(R Z4020 u76 76),Z7404,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4590 u43 43) u107 107),(R Z7643 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z5437 u50 50) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,Z6124,Z1821,Z1821⟩,⟨(R u121 Z2962 121),Z6871,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4839 u42 42) u76 76),(R Z7821 u116 116),(R u7 Z303 7)⟩,⟨Z1079,(R Z5560 u50 50),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6380,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3422,Z7041,Z3422,Z3422⟩⟩,⟨⟨Z486,(R Z5010 u60 60),Z486,Z486⟩,⟨(R u84 Z1227 84),(R Z5698 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2336,Z6672,Z2336,Z2336⟩,⟨Z3732,Z7226,Z3732,Z3732⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5317 u26 26) u42 42) u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5863 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z6784,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4212,(R Z7445 u28 28),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4644 u60 60),Z7698,(R u65 Z69 65)⟩,⟨Z930,(R (R Z5482 u50 50) u91 91),Z930,Z930⟩,⟨Z1859,Z6200,Z1859,Z1859⟩,⟨(R u126 Z3197 126),Z6905,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4882 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),(R Z5583 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2070 104),Z6452,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3473,(R Z7066 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z548,(R (R Z5198 u26 26) u42 42),Z548,Z548⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R (R Z5759 u42 42) u43 43) u60 60) u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2430,Z6724,Z2430,Z2430⟩,⟨Z3806,Z7261,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5361 u26 26) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R u58 Z5918 58),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2816 126),Z6807,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4312 u26 26),Z7473,(R Z4312 u26 26),(R Z4312 u26 26)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4732 u60 60),(R Z7747 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5505 u91 91) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,Z6264,Z1899,Z1899⟩,⟨Z3318,Z6952,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),Z4929,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5630 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6524,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3547,(R Z7129 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z620,Z5234,Z620,Z620⟩,⟨Z1487,(R (R Z5797 u43 43) u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6746 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3881,(R Z7305 u116 116),Z3881,Z3881⟩⟩,⟨⟨Z782,(R (R (R (R Z5388 u26 26) u43 43) u60 60) u107 107),Z782,Z782⟩,⟨Z1746,Z6000,Z1746,Z1746⟩,⟨Z2850,(R Z6829 u28 28),Z2850,Z2850⟩,⟨(R (R Z4388 u43 43) u107 107),Z7539,(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4402,Z7577,(R u1 Z6 1)⟩,⟨Z794,(R (R (R Z5404 u26 26) u50 50) u117 117),Z794,Z794⟩,⟨Z1754,Z6020,Z1754,Z1754⟩,⟨Z2860,(R Z6837 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z194,(R (R Z4745 u50 50) u76 76),(R Z7753 u28 28),Z194⟩,⟨(R (R u84 Z1018 84) u116 116),Z5510,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1921 u117 117),(R Z6288 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3323,Z6970,Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4936,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),Z5637,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z6544 u28 28),Z2171,Z2171⟩,⟨Z3591,Z7152,Z3591,Z3591⟩⟩,⟨⟨Z628,(R Z5245 u60 60),Z628,Z628⟩,⟨Z1499,(R (R (R (R Z5805 u43 43) u50 50) u60 60) u107 107),Z1499,Z1499⟩,⟨(R (R Z2503 u110 110) u128 128),Z6752,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z3966 u60 60),(R Z7333 u28 28),(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4464 u60 60),(R Z7621 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5425 u50 50) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),(R u58 Z6073 58),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u104 Z2914 104),Z6855,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z272,(R (R Z4812 u76 76) u91 91),(R Z7794 u116 116),Z272⟩,⟨Z1049,(R Z5538 u117 117),Z1049,Z1049⟩,⟨(R Z1975 u110 110),Z6340,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3375,(R Z7000 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4978,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z5663 u42 42) u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2282,(R Z6624 u116 116),Z2282,Z2282⟩,⟨Z3645,Z7196,Z3645,Z3645⟩⟩,⟨⟨Z657,Z5304,Z657,Z657⟩,⟨Z1594,(R (R Z5841 u50 50) u60 60),Z1594,Z1594⟩,⟨Z2613,Z6770,Z2613,Z2613⟩,⟨(R (R Z4042 u60 60) u76 76),Z7423,(R (R Z4042 u60 60) u76 76),(R (R Z4042 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4600 u43 43) u50 50) u107 107),Z7654,(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R (R Z5452 u60 60) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,Z6148,Z1832,Z1832⟩,⟨(R u121 Z3055 121),(R Z6883 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R (R Z4859 u42 42) u43 43) u76 76) u107 107),(R Z7832 u116 116),(R u7 Z313 7)⟩,⟨Z1108,(R Z5568 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6408,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3430,Z7050,Z3430,Z3430⟩⟩,⟨⟨(R Z492 u76 76),(R Z5036 u50 50),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5715 u42 42) u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),(R (R u58 Z6709 58) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3756,Z7241,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),(R Z5335 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,(R (R Z5869 u60 60) u117 117),Z1649,Z1649⟩,⟨Z2665,Z6790,Z2665,Z2665⟩,⟨(R Z4248 u60 60),(R Z7452 u28 28),(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4688 u50 50) u60 60),(R Z7716 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5493 u91 91),Z943,Z943⟩,⟨Z1874,Z6224,Z1874,Z1874⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z6923,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4891 u50 50) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5602 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2075 104),Z6468,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3501,Z7073,Z3501,Z3501⟩⟩,⟨⟨Z557,(R Z5209 u91 91),Z557,Z557⟩,⟨Z1433,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1433,Z1433⟩,⟨Z2443,Z6732,Z2443,Z2443⟩,⟨Z3826,Z7274,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5960,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2827,Z6812,Z2827,Z2827⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7488 u116 116),(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4407 u117 117),(R Z7594 u28 28),(R u1 Z13 1)⟩,⟨Z804,(R Z5409 u26 26),Z804,Z804⟩,⟨Z1758,(R u58 Z6029 58),Z1758,Z1758⟩,⟨(R Z2873 u117 117),(R Z6841 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4777 u76 76),(R Z7767 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5514,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,Z6304,Z1931,Z1931⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4952 u91 91),Z387,Z387⟩,⟨Z1196,(R Z5642 u50 50),Z1196,Z1196⟩,⟨(R Z2186 u122 122),(R Z6568 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3610,(R Z7161 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z635,(R (R (R Z5268 u42 42) u43 43) u107 107),Z635,Z635⟩,⟨Z1557,(R (R Z5810 u43 43) u107 107),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z3992 u76 76) u91 91),(R Z7354 u28 28),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4478 u43 43) u107 107),Z7629,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5430 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z6096 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6861 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4824 u60 60) u76 76),Z7799,Z293⟩,⟨Z1070,(R (R Z5545 u42 42) u50 50),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6352,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z7009,Z3384,Z3384⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4985 u50 50),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u84 Z1220 84),(R (R Z5677 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6644,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩,⟨⟨Z679,(R (R Z5308 u60 60) u117 117),Z679,Z679⟩,⟨(R Z1602 u91 91),(R Z5856 u50 50),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2632,Z6776,Z2632,Z2632⟩,⟨(R (R Z4088 u43 43) u107 107),Z7435,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4608 u43 43) u107 107) u117 117),(R Z7671 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z5463 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1845 104),Z6172,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6889,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4869 u43 43) u76 76) u107 107),(R Z7849 u116 116),(R u71 Z318 71)⟩,⟨Z1115,(R Z5576 u50 50),Z1115,Z1115⟩,⟨(R u104 Z2059 104),Z6420,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3446,Z7056,Z3446,Z3446⟩⟩,⟨⟨(R Z518 u43 43),Z5048,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1316,(R Z5730 u60 60),Z1316,Z1316⟩,⟨Z2415,Z6715,Z2415,Z2415⟩,⟨Z3787,(R Z7249 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5346 u26 26) u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1657 u128 128),(R u58 Z5878 58),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2735,Z6794,Z2735,Z2735⟩,⟨(R (R Z4274 u26 26) u42 42),Z7460,(R (R Z4274 u26 26) u42 42),(R (R Z4274 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4704 u60 60),(R Z7737 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z5498 u50 50) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1885,Z6240,Z1885,Z1885⟩,⟨Z3256,(R Z6936 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4896 u60 60) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5616 u42 42),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2079 104),(R Z6488 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3517,(R Z7080 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z599,(R (R Z5220 u60 60) u91 91),Z599,Z599⟩,⟨Z1447,(R (R Z5788 u42 42) u60 60),Z1447,Z1447⟩,⟨Z2451,Z6737,Z2451,Z2451⟩,⟨Z3832,(R Z7281 u116 116),Z3832,Z3832⟩⟩,⟨⟨Z770,(R (R Z5381 u26 26) u42 42),Z770,Z770⟩,⟨(R Z1734 u42 42),Z5976,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2831,Z6818,Z2831,Z2831⟩,⟨(R (R Z4354 u91 91) u117 117),Z7508,(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4420,Z7601,(R u1 Z18 1)⟩,⟨Z808,(R (R Z5415 u26 26) u60 60),Z808,Z808⟩,⟨Z1762,(R u58 Z6041 58),Z1762,Z1762⟩,⟨(R Z2877 u117 117),(R (R Z6846 u28 28) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4789 u26 26) u42 42) u76 76),Z7773,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,Z5518,Z1027,Z1027⟩,⟨(R u104 Z1953 104),Z6316,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3351,Z6983,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4962 u91 91) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z5646,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2260,Z6588,Z2260,Z2260⟩,⟨Z3617,(R Z7178 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z646,(R (R Z5282 u43 43) u107 107),Z646,Z646⟩,⟨Z1574,(R (R Z5826 u50 50) u60 60),Z1574,Z1574⟩,⟨Z2593,Z6761,Z2593,Z2593⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7368 u116 116),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4556 u42 42) u43 43) u107 107),Z7636,(R u65 Z34 65)⟩,⟨Z859,(R (R (R Z5434 u43 43) u91 91) u107 107),Z859,Z859⟩,⟨(R Z1817 u107 107),Z6112,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2959 121),(R Z6867 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z297,(R (R Z4832 u50 50) u76 76),(R Z7813 u116 116),Z297⟩,⟨(R Z1075 u117 117),(R (R Z5551 u43 43) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6368,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3390,(R Z7036 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z483,(R (R Z4993 u43 43) u107 107),Z483,Z483⟩,⟨Z1224,(R Z5685 u60 60),Z1224,Z1224⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R u58 Z6661 58),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3675,(R Z7217 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R Z700 u110 110),(R Z5312 u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1606,(R (R Z5860 u50 50) u60 60),Z1606,Z1606⟩,⟨Z2657,Z6781,Z2657,Z2657⟩,⟨Z4197,(R Z7442 u116 116),Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4630,(R Z7693 u28 28),(R u65 Z66 65)⟩,⟨Z910,(R (R (R (R Z5475 u43 43) u50 50) u91 91) u107 107),Z910,Z910⟩,⟨Z1853,Z6188,Z1853,Z1853⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4874 u43 43) u60 60) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z5580,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2067 104),Z6440,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3470,Z7062,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5054 u60 60),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5752 u60 60),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2426 u43 43),Z6719,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3801,(R (R Z7255 u28 28) u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5353 u26 26) u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R u58 Z5902 58),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2812 126),(R Z6804 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4296 u26 26),Z7468,(R Z4296 u26 26),(R Z4296 u26 26)⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4716 u60 60) u117 117),(R Z7741 u28 28),Z156⟩,⟨(R u84 Z1001 84),(R Z5502 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1895,Z6252,Z1895,Z1895⟩,⟨(R Z3260 u128 128),Z6942,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4903 u60 60) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5626 u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6504,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3524,Z7111,Z3524,Z3524⟩⟩,⟨⟨Z609,Z5227,Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5794 u43 43) u60 60) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2461,Z6742,Z2461,Z2461⟩,⟨Z3868,Z7298,Z3868,Z3868⟩⟩,⟨⟨Z777,(R (R (R Z5385 u26 26) u43 43) u107 107),Z777,Z777⟩,⟨Z1741,Z5988,Z1741,Z1741⟩,⟨Z2839,Z6825,Z2839,Z2839⟩,⟨Z4369,Z7518,Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R Z7610 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5420 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6056,Z1771,Z1771⟩,⟨(R (R Z2900 u54 54) u64 64),Z6850,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4799 u76 76) u91 91),Z7781,Z268⟩,⟨Z1041,Z5525,Z1041,Z1041⟩,⟨Z1960,Z6328,Z1960,Z1960⟩,⟨Z3357,(R Z6994 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),Z4968,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),(R Z5650 u60 60),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2266 u42 42) u43 43) u60 60),(R u58 Z6597 58),(R (R (R Z2266 u42 42) u43 43) u60 60),(R (R (R Z2266 u42 42) u43 43) u60 60)⟩,⟨Z3632,Z7191,Z3632,Z3632⟩⟩,⟨⟨Z651,(R Z5290 u60 60),Z651,Z651⟩,⟨Z1582,(R Z5832 u117 117),Z1582,Z1582⟩,⟨(R (R Z2608 u116 116) u122 122),Z6766,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨(R Z4024 u76 76),Z7407,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4592 u43 43) u107 107),(R Z7648 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z5438 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6128,Z1822,Z1822⟩,⟨(R u121 Z2963 121),(R Z6872 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4840 u43 43) u76 76) u107 107),Z7822,(R u7 Z304 7)⟩,⟨Z1082,Z5561,Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6392,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3424,Z7042,Z3424,Z3424⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5022 u43 43) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1228,Z5701,Z1228,Z1228⟩,⟨Z2339,Z6692,Z2339,Z2339⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5324 u26 26) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5864 u60 60) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),Z6785,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7446 u28 28),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4646,Z7699,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5483 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1862 104),Z6204,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z6906,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4883 u50 50) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5584 u60 60),Z1129,Z1129⟩,⟨(R u104 Z2071 104),(R Z6456 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3488,Z7069,Z3488,Z3488⟩⟩,⟨⟨Z550,(R (R (R Z5199 u26 26) u43 43) u107 107),Z550,Z550⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5766 u42 42) u60 60),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2431,Z6725,Z2431,Z2431⟩,⟨Z3809,(R Z7263 u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u71 Z742 71),(R Z5362 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R u58 Z5930 58),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),(R Z6808 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4316 u91 91),(R Z7477 u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4734 u76 76),(R Z7748 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z5506 u60 60) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,Z6268,Z1902,Z1902⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4930,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5631,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R (R u58 Z6525 58) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3548,(R Z7130 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z621,Z5235,Z621,Z621⟩,⟨(R Z1495 u94 94),(R (R (R Z5800 u43 43) u60 60) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2485 104),Z6748,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3882,Z7323,Z3882,Z3882⟩⟩,⟨⟨Z783,(R (R (R Z5389 u26 26) u43 43) u107 107),Z783,Z783⟩,⟨Z1749,(R u58 Z6001 58),Z1749,Z1749⟩,⟨Z2856,Z6830,Z2856,Z2856⟩,⟨Z4390,Z7549,Z4390,Z4390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4404,(R Z7588 u28 28),(R u1 Z7 1)⟩,⟨Z798,(R (R Z5405 u26 26) u50 50),Z798,Z798⟩,⟨Z1755,(R (R u58 Z6021 58) u116 116),Z1755,Z1755⟩,⟨Z2868,Z6838,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4749 u60 60) u76 76),(R Z7756 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5511 u42 42),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1922 u117 117),Z6292,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3324,(R Z6972 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4943 u26 26) u43 43) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,(R Z5638 u50 50),Z1177,Z1177⟩,⟨Z2177,(R Z6548 u28 28),Z2177,Z2177⟩,⟨Z3594,Z7154,Z3594,Z3594⟩⟩,⟨⟨Z629,Z5246,Z629,Z629⟩,⟨Z1553,(R (R (R Z5806 u43 43) u50 50) u107 107),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6753,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z3974 u76 76),Z7344,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4465,Z7622,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5426 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z6076,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u104 Z2920 104),Z6856,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z287,(R Z4813 u76 76),Z7795,Z287⟩,⟨Z1051,(R Z5540 u60 60),Z1051,Z1051⟩,⟨Z1977,(R (R u58 Z6341 58) u116 116),Z1977,Z1977⟩,⟨Z3376,Z7005,Z3376,Z3376⟩⟩,⟨⟨Z436,Z4979,Z436,Z436⟩,⟨(R u84 Z1215 84),(R (R Z5672 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2285,Z6628,Z2285,Z2285⟩,⟨Z3647,Z7198,Z3647,Z3647⟩⟩,⟨⟨Z663,(R Z5305 u60 60),Z663,Z663⟩,⟨Z1595,(R (R Z5853 u50 50) u117 117),Z1595,Z1595⟩,⟨Z2619,Z6772,Z2619,Z2619⟩,⟨(R (R Z4044 u60 60) u76 76),Z7425,(R (R Z4044 u60 60) u76 76),(R (R Z4044 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4602 u43 43) u107 107),(R Z7658 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z5453 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z6160,Z1833,Z1833⟩,⟨(R (R Z3069 u91 91) u107 107),Z6884,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4862 u42 42) u50 50) u76 76),(R Z7838 u116 116),(R u7 Z314 7)⟩,⟨Z1109,Z5571,Z1109,Z1109⟩,⟨(R u71 Z2023 71),(R u58 (R Z6409 u28 28) 58),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3441,(R Z7051 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z493,Z5039,Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R (R Z5719 u43 43) u50 50) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z6712 u116 116),Z2347,Z2347⟩,⟨Z3757,Z7244,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5338 u26 26) u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5871 u60 60) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2672,(R Z6791 u116 116),Z2672,Z2672⟩,⟨Z4252,Z7454,Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4696 u117 117),(R Z7728 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5494 u50 50) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1876,(R Z6228 u116 116),Z1876,Z1876⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z6925,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5606 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2076 104),Z6472,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩,⟨⟨Z559,(R Z5214 u91 91),Z559,Z559⟩,⟨(R u84 Z1435 84),(R (R Z5781 u42 42) u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2448 u107 107),Z6733,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3827,Z7275,Z3827,Z3827⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5377 u26 26) u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2828,Z6815,Z2828,Z2828⟩,⟨(R Z4340 u91 91),(R Z7502 u28 28),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u117 117),(R (R Z7595 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R Z805 u76 76),(R (R Z5410 u26 26) u60 60),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1759,Z6032,Z1759,Z1759⟩,⟨(R Z2874 u117 117),(R Z6842 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4778 u50 50) u76 76),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5515 u50 50),Z1023,Z1023⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6308,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z389 1),(R Z4953 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z5643 u117 117),Z1197,Z1197⟩,⟨(R (R Z2187 u110 110) u122 122),Z6572,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3613,(R Z7168 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z637,(R (R Z5271 u42 42) u50 50),Z637,Z637⟩,⟨Z1558,(R (R (R (R Z5812 u43 43) u60 60) u107 107) u117 117),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3996 u76 76),(R Z7355 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4484,Z7631,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z5431 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z6100,Z1814,Z1814⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4825 u76 76),Z7800,Z294⟩,⟨(R Z1072 u117 117),(R (R Z5547 u42 42) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z6356,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,(R Z7014 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z472,Z4988,Z472,Z472⟩,⟨(R u84 Z1221 84),(R (R (R Z5678 u43 43) u60 60) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6648 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3666,Z7204,Z3666,Z3666⟩⟩,⟨⟨Z680,(R Z5309 u117 117),Z680,Z680⟩,⟨Z1603,(R (R Z5857 u50 50) u117 117),Z1603,Z1603⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z6777 u116 116),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨(R Z4100 u50 50),Z7437,(R Z4100 u50 50),(R Z4100 u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4614 u43 43) u60 60) u107 107),Z7672,(R u65 Z63 65)⟩,⟨Z907,(R (R (R Z5471 u42 42) u60 60) u91 91),Z907,Z907⟩,⟨Z1846,Z6176,Z1846,Z1846⟩,⟨(R (R Z3120 u122 122) u128 128),Z6892,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4870 u43 43) u50 50) u76 76) u107 107),(R Z7851 u116 116),(R u71 Z319 71)⟩,⟨Z1118,(R Z5577 u117 117),Z1118,Z1118⟩,⟨(R u104 Z2061 104),Z6424,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3451,(R Z7058 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z519 u43 43),(R Z5049 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1317,Z5744,Z1317,Z1317⟩,⟨(R Z2423 u43 43),Z6716,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3793,(R Z7250 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z722 7),(R Z5349 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R u58 Z5886 58),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z6795,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨(R (R Z4276 u26 26) u42 42),Z7461,(R (R Z4276 u26 26) u42 42),(R (R Z4276 u26 26) u42 42)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4706,(R Z7738 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5499 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,Z6244,Z1888,Z1888⟩,⟨Z3257,Z6937,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4898 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5619 u43 43) u50 50) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2080 104),Z6492,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3519,Z7083,Z3519,Z3519⟩⟩,⟨⟨Z602,(R Z5221 u91 91),Z602,Z602⟩,⟨Z1461,(R (R (R Z5790 u43 43) u50 50) u107 107),Z1461,Z1461⟩,⟨(R Z2452 u107 107),(R Z6738 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3854,(R Z7288 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z771,(R (R (R Z5382 u26 26) u43 43) u107 107),Z771,Z771⟩,⟨(R (R Z1736 u42 42) u50 50),(R u58 Z5977 58),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2833,Z6820,Z2833,Z2833⟩,⟨(R (R Z4364 u60 60) u91 91),(R Z7510 u116 116),(R (R Z4364 u60 60) u91 91),(R (R Z4364 u60 60) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4434 u43 43) u107 107),Z7602,(R u65 Z19 65)⟩,⟨(R Z809 u76 76),(R Z5416 u26 26),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z6044,Z1763,Z1763⟩,⟨Z2878,(R Z6847 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z247,(R (R (R (R Z4790 u26 26) u43 43) u76 76) u107 107),Z7778,Z247⟩,⟨Z1028,(R Z5519 u60 60),Z1028,Z1028⟩,⟨(R u104 Z1954 104),Z6320,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3352,Z6985,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4964 u60 60) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R Z5647 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2263 u42 42) u43 43) u60 60),(R u58 Z6589 58),(R (R (R Z2263 u42 42) u43 43) u60 60),(R (R (R Z2263 u42 42) u43 43) u60 60)⟩,⟨Z3618,Z7179,Z3618,Z3618⟩⟩,⟨⟨Z647,(R (R (R Z5283 u43 43) u60 60) u107 107),Z647,Z647⟩,⟨Z1577,(R Z5828 u117 117),Z1577,Z1577⟩,⟨Z2596,(R Z6762 u116 116),Z2596,Z2596⟩,⟨(R (R (R Z4015 u43 43) u76 76) u107 107),(R Z7381 u116 116),(R (R (R Z4015 u43 43) u76 76) u107 107),(R (R (R Z4015 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4582 u42 42) u60 60),Z7639,Z35⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5435 u91 91),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨(R u121 Z2960 121),Z6868,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z298,(R (R Z4836 u60 60) u76 76),(R Z7815 u116 116),Z298⟩,⟨Z1076,(R (R (R Z5557 u43 43) u60 60) u107 107),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6372,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3413,Z7037,Z3413,Z3413⟩⟩,⟨⟨Z484,Z4994,Z484,Z484⟩,⟨(R u84 Z1225 84),Z5692,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6664,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3725,Z7220,Z3725,Z3725⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5313 u26 26) u91 91),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1614,(R Z5861 u50 50),Z1614,Z1614⟩,⟨Z2658,Z6782,Z2658,Z2658⟩,⟨Z4200,Z7443,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4634 u117 117),(R Z7694 u28 28),(R u65 Z67 65)⟩,⟨Z915,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z915,Z915⟩,⟨(R u104 Z1855 104),Z6192,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6901,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4875 u43 43) u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R Z5581 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2068 104),(R Z6444 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5056 u60 60),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z5754 u42 42) u43 43) u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2427 u43 43),Z6720,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3803,(R Z7256 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5354 u26 26) u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R u58 Z5906 58),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2813 126),Z6805,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4300 u26 26) u117 117),Z7471,(R (R Z4300 u26 26) u117 117),(R (R Z4300 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4720 u117 117),(R Z7742 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5503 u91 91) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R Z6256 u28 28),Z1897,Z1897⟩,⟨(R Z3261 u128 128),(R Z6944 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4924,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5628 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3545,Z7119,Z3545,Z3545⟩⟩,⟨⟨Z615,(R Z5231 u117 117),Z615,Z615⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z5795 u43 43) u107 107),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6744,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3875,Z7300,Z3875,Z3875⟩⟩,⟨⟨Z779,(R (R (R (R Z5386 u26 26) u43 43) u107 107) u117 117),Z779,Z779⟩,⟨Z1743,(R Z5992 u28 28),Z1743,Z1743⟩,⟨Z2840,Z6826,Z2840,Z2840⟩,⟨Z4371,(R Z7520 u116 116),Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4453 u117 117),Z7612,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),Z6060,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6852,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4800 u76 76) u91 91),Z7783,Z269⟩,⟨Z1044,(R Z5528 u117 117),Z1044,Z1044⟩,⟨(R u104 Z1962 104),(R u58 Z6333 58),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3359,(R Z6997 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),Z4971,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5651,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6600,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3633,(R Z7192 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z652,(R Z5292 u50 50),Z652,Z652⟩,⟨Z1583,(R Z5834 u117 117),Z1583,Z1583⟩,⟨(R (R Z2610 u116 116) u122 122),Z6767,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R Z4025 u50 50) u76 76),(R Z7409 u116 116),(R (R Z4025 u50 50) u76 76),(R (R Z4025 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4594 u43 43) u107 107),(R Z7649 u28 28),(R u1 Z39 1)⟩,⟨Z897,(R (R Z5439 u91 91) u117 117),Z897,Z897⟩,⟨Z1826,(R Z6132 u28 28),Z1826,Z1826⟩,⟨(R (R u121 Z2964 121) u122 122),Z6878,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4847 u60 60) u76 76),Z7827,(R u7 Z305 7)⟩,⟨Z1088,(R Z5562 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z6396 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3425,(R Z7043 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5027 u43 43) u60 60) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1232,(R (R Z5703 u60 60) u117 117),Z1232,Z1232⟩,⟨(R Z2342 u110 110),Z6700,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3739,Z7231,Z3739,Z3739⟩⟩,⟨⟨Z705,(R (R Z5326 u26 26) u91 91),Z705,Z705⟩,⟨Z1637,(R Z5866 u60 60),Z1637,Z1637⟩,⟨(R Z2662 u116 116),Z6786,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4224,(R Z7449 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4648,Z7701,(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z5484 u91 91) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1868 u116 116),Z6208,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3211,Z6913,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4887 u60 60) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5585,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2072 104),(R u58 Z6457 58),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩,⟨⟨Z551,(R Z5203 u26 26),Z551,Z551⟩,⟨Z1358,(R (R Z5768 u42 42) u50 50),Z1358,Z1358⟩,⟨Z2435,Z6727,Z2435,Z2435⟩,⟨Z3823,Z7265,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5371 u26 26) u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R u58 Z5942 58),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2821 u117 117),Z6809,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4319 u91 91),Z7483,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4741 u42 42) u76 76),(R Z7750 u28 28),(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),(R Z5507 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1908,Z6272,Z1908,Z1908⟩,⟨Z3320,(R Z6957 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4933 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5632 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),(R Z6528 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3550,(R Z7133 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z623,Z5239,Z623,Z623⟩,⟨(R Z1496 u94 94),(R (R (R Z5802 u43 43) u50 50) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2487,Z6749,Z2487,Z2487⟩,⟨Z3884,Z7325,Z3884,Z3884⟩⟩,⟨⟨Z784,(R (R Z5397 u26 26) u50 50),Z784,Z784⟩,⟨Z1750,Z6004,Z1750,Z1750⟩,⟨Z2857,Z6832,Z2857,Z2857⟩,⟨Z4392,(R Z7550 u116 116),Z4392,Z4392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41685 ok41685)
