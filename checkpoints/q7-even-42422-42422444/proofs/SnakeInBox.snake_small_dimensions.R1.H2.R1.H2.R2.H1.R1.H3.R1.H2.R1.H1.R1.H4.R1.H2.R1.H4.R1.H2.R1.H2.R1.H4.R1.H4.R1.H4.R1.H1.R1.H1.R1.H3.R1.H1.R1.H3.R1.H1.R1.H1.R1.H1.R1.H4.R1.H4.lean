import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s41517 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 8486421107193269551156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 972878683709308936) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 7453340379872779288612) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 80999653353768227677749252) (lf 1035913683047514123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 9371972912422530613306) (lf 11879637129) (lf 11879637129)) (node (lf 5973270537) (lf 7674566187574735667212) (lf 5973270537) (lf 5973270537)) (node (lf 125909316706469) (lf 7674737344151785357360) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570256915) (lf 1053968763756265483) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 8634085149367948017748) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 8191246162823429537812) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 891820485338775620) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 4228177943) (lf 9150666053121420951658) (lf 4228177943) (lf 4228177943)) (node (lf 14295802005) (lf 7453340374375221149722) (lf 14295802005) (lf 14295802005)) (lf 974951))) (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 8634058110177997701172) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 7453376393276635529224) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 891813892429758502) (lf 17114587343) (lf 17114587343))) (node (node (lf 253969) (lf 1116991672695062580) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 9371900858127027437632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 936849886958714892) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 891820490707484740) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801122309) (lf 7822230220953321111580) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 9150666041026793046100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583965263) (lf 7453205264187376533526) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485287) (lf 972886378143219782) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 981871590655615122) (lf 8265006130714777223212) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 6124985639985762959368) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004269683425430) (lf 7305649331493499338784) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16711876792))) (node (node (node (lf 10000343173) (lf 3211583) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 9150620987438333214772) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778691653) (lf 1071931485487693832) (lf 6778691653) (lf 6778691653)) (node (lf 123710025113761) (lf 7674755353052736733222) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695879) (lf 1117004865827602439) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 8486457149184428113996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398221003) (lf 8781559983183671934988) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8121032807) (lf 111063023288394) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822230220957683957892) (lf 8486367050803601473564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 9371999951612480929882) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670284) (lf 882787997316579350) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129856716849)) (node (node (lf 10805813389) (lf 8265123224305089069100) (lf 10805813389) (lf 10805813389)) (node (lf 4362592315) (lf 5903651732698609958920) (lf 4362592315) (lf 4362592315)) (node (lf 52232909840411) (lf 936849888300892192) (lf 52232909840411) (lf 52232909840411)) (lf 1148553160883421374))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 8486457139288823463994) (lf 15369412773) (lf 15369412773)) (node (lf 6912860231) (lf 666609717644263436) (lf 6912860231) (lf 6912860231)) (node (lf 15369789635) (lf 882798992432857130) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731940489) (lf 1026943869403299936) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 9150611993433217990732) (lf 96768634470540) (lf 96768634470540)) (node (lf 112713566560397) (lf 7453223277486374420500) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 891817186803892286) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805747849) (lf 8855419025868775440412) (lf 10805747849) (lf 10805747849)) (node (lf 1482805) (lf 8634112179761805312100) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 7453205266386399789082) (lf 1728707) (lf 1728707)) (lf 811059)) (node (node (lf 12819112095) (lf 9150666019036560490540) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117039) (lf 7010510420318724866056) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843419) (lf 7969885240535582031904) (lf 1843419) (lf 1843419)) (lf 3260685)))) (node (node (node (node (lf 286731) (lf 3244315) (lf 286731) (lf 286731)) (node (lf 10805829789) (lf 9371864822732938641460) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 7231979435594699227144) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913288357382577569822) (lf 7453367401470543560740) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 95117487743109) (lf 918828891043889196) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 9150639005135377612858) (lf 12416491657) (lf 12416491657)) (node (lf 5436383241) (lf 7453223273088327909388) (lf 5436383241) (lf 5436383241)) (node (lf 125909249589412) (lf 7969903263730184568880) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14161191059) (lf 1117021358502264839) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 8486529211176512684116) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 8191264177221939052564) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 8191291225207982391364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 50031738740763) (lf 9372026939125384740892) (lf 50031738740763) (lf 50031738740763)) (node (lf 64875347197974) (lf 5460866824533992112136) (lf 64875347197974) (lf 64875347197974)) (node (lf 16577716441) (lf 7453367395972985421850) (lf 16577716441) (lf 16577716441)) (lf 17114783975))) (node (node (node (lf 873787397950718084) (lf 3309863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2885984291) (lf 8486511179185817124916) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 891787499989942280) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 1071957877524906022) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385035) (lf 1026922976333217803) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 8412724209487914467392) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 7674701295563557027852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 999906881764573252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147925139) (lf 8486313007608072929308) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 8486511200076538052698) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192781) (lf 7453232285785140805654) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 972888577166475338) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 8486421102795223040044) (lf 1286173) (lf 1286173)) (node (lf 34088820228122) (lf 7453151213295266594824) (lf 34088820228122) (lf 34088820228122)) (node (lf 6510288981) (lf 7453232291282698944544) (lf 6510288981) (lf 6510288981)) (lf 69826908110942))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 9150666023434607001652) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 6051198665889813790732) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 8781559997477323096102) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 927837191354318982) (lf 1008922873824018516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 24741897609229) (lf 9371900864724097204300) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 828747003763834900) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098345) (lf 999917876880851032) (lf 8121098345) (lf 8121098345))) (node (node (lf 1237139) (lf 8486421093999130017820) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 8634103170363527299168) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670224) (lf 8191246163922941165590) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 62129789599792)) (node (node (lf 2214846491) (lf 8486511174787770613804) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 7674539163777948139528) (lf 4362592287) (lf 4362592287)) (node (lf 51683154018330) (lf 7305766425083811184672) (lf 51683154018330) (lf 51683154018330)) (lf 3252619))) (node (node (node (lf 9731907717) (lf 3260783) (lf 9731907717) (lf 9731907717)) (node (lf 125906229436549) (lf 8634058113476532584506) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486173379) (lf 828747003226963980) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007331) (lf 7969903260431649685546) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715081) (lf 1080987063388209163) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 9150639015030982262860) (lf 3288719403) (lf 3288719403)) (node (lf 14027432077) (lf 855785094202769428) (lf 14027432077) (lf 14027432077)) (node (lf 129207784521898) (lf 8191264200311683235902) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14563844233) (lf 8486511165991677591580) (lf 14563844233) (lf 14563844233)) (node (lf 3557179412) (lf 8855491123045232099428) (lf 3557179412) (lf 3557179412)) (node (lf 1744981) (lf 7453232287984164061210) (lf 1744981) (lf 1744981)) (lf 2023635)) (node (node (lf 14966579355) (lf 8633913994989921583156) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299262110) (lf 7674593206973476683784) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843413) (lf 8191264183819008819232) (lf 1843413) (lf 1843413)) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 8486457135990288580660) (lf 10805813393) (lf 10805813393)) (node (lf 106115221553312) (lf 7969849198544423469064) (lf 106115221553312) (lf 106115221553312)) (node (lf 17114603743) (lf 7969903257133114802212) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552835717) (lf 1116987273641295883) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768164659336) (lf 8412634137495366893632) (lf 96768164659336) (lf 96768164659336)) (node (lf 7047159889) (lf 7453232280287582666764) (lf 7047159889) (lf 7047159889)) (node (lf 61029942616135) (lf 936845486496284720) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 1144050653250650123) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 9371972926716181774420) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 936830093333495828) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 999906876395864132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590957989897410068490) (lf 8264952087519248678956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 828739306377019400) (lf 12953526453) (lf 12953526453)) (node (lf 14967005383) (lf 891797395594592282) (lf 14967005383) (lf 14967005383)) (lf 66528373178456))) (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 9371954894725486215220) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8191264170624869285896) (lf 1613893) (lf 1613893)) (node (lf 53332622901328) (lf 855775195645329446) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 647215) (lf 1116994970222805003) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 9371972915721065496640) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410282221763) (lf 7453367388276404027404) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 936857586492899398) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10537312389) (lf 9371756723147742019612) (lf 10537312389) (lf 10537312389)) (node (lf 11879686289) (lf 8486529214475047567450) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298487312) (lf 891813891356016662) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9372026984762366017710)) (node (node (lf 18143888187405) (lf 8043735273822407524396) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 666607518621007880) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 765699904562872352) (lf 15101272277) (lf 15101272277)) (lf 140204310388959))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 8265006138411358617658) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839618) (lf 828743704692031500) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181475939) (lf 909828291207708714) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473613) (lf 1117009263874179079) (lf 3288473613) (lf 3288473613)) (node (lf 24741830492172) (lf 8486511192379956658252) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 7453178241490100633620) (lf 43985633099844) (lf 43985633099844)) (node (lf 60480320979018) (lf 7453367415764194721854) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 12416376981) (lf 8412670146501176623132) (lf 12416376981) (lf 12416376981)) (node (lf 417827) (lf 8855473106447699329120) (lf 417827) (lf 417827)) (node (lf 5704933443) (lf 909809595080851478) (lf 5704933443) (lf 5704933443)) (lf 16175186096)) (node (node (lf 2080595991) (lf 9371954890327439704108) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 7305631303900850290696) (lf 4228341791) (lf 4228341791)) (node (lf 14698569931) (lf 8191210140623480274976) (lf 14698569931) (lf 14698569931)) (lf 3178761))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 8486511182484352008250) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399685) (lf 7453178237092054122508) (lf 5436399685) (lf 5436399685)) (node (lf 1876069) (lf 936842187961401386) (lf 1876069) (lf 1876069))) (node (node (lf 14027071633) (lf 1144037459715145824) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8412697198885266473044) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 7231979442191768993812) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 8191291221909447508030) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14564139169) (lf 9371954881531346681884) (lf 14564139169) (lf 14564139169)) (node (lf 99517816152213) (lf 9372026978707803340900) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216547396) (lf 7453277323980437848090) (lf 48384216547396) (lf 48384216547396)) (lf 1728691)) (node (node (lf 1318945) (lf 8265006135112823734324) (lf 1318945) (lf 1318945)) (node (lf 1144019871287591070) (lf 7453250292487068925960) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1745053) (lf 972865487422292000) (lf 1745053) (lf 1745053)) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3293473) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 9371900851529957670964) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 7674728314962298044424) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 936838889426518052) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828891648401540) (lf 1026919677798285323) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400875) (lf 8486457142587358347328) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 855785093665898508) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 936853188446388286) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004465171) (lf 8412490002516081475612) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446957) (lf 9371981933915436531796) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 7010456384819777716246) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 909835983359918150) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102815008776339) (lf 8855247897879028072492) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 7674476113383164837896) (lf 16711688377) (lf 16711688377)) (node (lf 16577519767) (lf 909811794104107034) (lf 16577519767) (lf 16577519767)) (lf 16712122584))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 9150611980239078457396) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 936823496263729160) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321433) (lf 7969876236634862157862) (lf 15101321433) (lf 15101321433))) (node (node (lf 1433745) (lf 1035933474257109003) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 9150666030031676768320) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314800843) (lf 7969885229540465754124) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755045) (lf 1071965575314260038) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14295408773) (lf 9371783744745506291740) (lf 14295408773) (lf 14295408773)) (node (lf 132503030833297) (lf 9371972930014716657754) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 7453340372176197894166) (lf 132506252353741) (lf 132506252353741)) (lf 9372022478413690945710)) (node (node (lf 17594132365324) (lf 8634031084182186917932) (lf 17594132365324) (lf 17594132365324)) (node (lf 104466155389082) (lf 7453160220494521352200) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843417) (lf 855785095008075808) (lf 1843417) (lf 1843417)) (lf 140204243271902))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 7822338323837052616762) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839556) (lf 7453151215494289850380) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181459523) (lf 7674701312056231444522) (lf 7181459523) (lf 7181459523))) (node (node (lf 5435957257) (lf 1008926169741606923) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 9371954907919625748556) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7231844334202947633172) (lf 114912724082885) (lf 114912724082885)) (node (lf 495454789460115498) (lf 8781532989073698357310) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 14563942551) (lf 9371900838335818137628) (lf 14563942551) (lf 14563942551)) (node (lf 12148170899) (lf 9371999954911015813216) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 828750302701420570) (lf 1745107) (lf 1745107)) (lf 974947)) (node (node (lf 6375596055) (lf 9371972904725949218860) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608856825886) (lf 7231862342004387381256) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066907) (lf 7674728328156437577760) (lf 122610245066907) (lf 122610245066907)) (lf 3293449))) (node (node (node (lf 24740957921293) (lf 123154362793995) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879637157) (lf 8486529196882861523002) (lf 11879637157) (lf 11879637157)) (node (lf 5973352519) (lf 7010483400919983849484) (lf 5973352519) (lf 5973352519)) (node (lf 57181383442500) (lf 7305766433879904206896) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1543675923) (lf 1117018059967332359) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 882786897804951572) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574799) (lf 999903577860980798) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 972878685320429716) (lf 9150611967044938924060) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 99517749035156) (lf 9371999958209550696550) (lf 99517749035156) (lf 99517749035156)) (node (lf 117112149942421) (lf 891813891624452122) (lf 117112149942421) (lf 117112149942421)) (lf 8121147495)) (node (node (lf 35736342732817) (lf 7822338320538517733428) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362584112) (lf 882806691161735176) (lf 4362584112) (lf 4362584112)) (node (lf 53332690034767) (lf 7453277329477995986980) (lf 53332690034767) (lf 53332690034767)) (lf 3162391))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 8633995059783214399540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 999900281473581064) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 7674701308757696561188) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8855473085556978401338) (lf 12416508041) (lf 12416508041)) (node (lf 7047012361) (lf 8191075021639542636556) (lf 7047012361) (lf 7047012361)) (node (lf 15369781444) (lf 7969885249331675054128) (lf 15369781444) (lf 15369781444))) (node (node (lf 10134659219) (lf 1080990361923141643) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8855446078252865290324) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 891794097059708948) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 7969903274725300846660) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 32437673631771) (lf 9150638988642703196188) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986470951) (lf 9372026982006338224234) (lf 7986470951) (lf 7986470951)) (node (lf 972894631594852500) (lf 7674701303260138422298) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114800375))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 8855419039062914973748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 7674737322161552801800) (lf 15235326147) (lf 15235326147)) (node (lf 17114587295) (lf 909828290939273254) (lf 17114587295) (lf 17114587295))) (node (node (lf 385041) (lf 1116991671687872523) (lf 385041) (lf 385041)) (node (lf 90068884532267570048622602) (lf 8265123235300205346880) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 101164465848332) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941383) (lf 909834889216999492) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10182836931262867980292) (lf 8043591149838238384156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 9372026969911710318676) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 720658410730946582) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994831) (lf 999907975907491910) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 981886983952629915) (lf 9150449846254446313516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 828743704423596040) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568620961942) (lf 7453223284083444187168) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 8855491096656953032756) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 5534689831825006821388) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 7969903258232626429990) (lf 15101272273) (lf 15101272273))) (node (node (lf 1433759) (lf 1117004866834595916) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 8634031101774372962380) (lf 1417261) (lf 1417261)) (node (lf 1053962173263995074) (lf 936825695286984716) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642341) (lf 1071967774337515594) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 9150666044325327929434) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008921229322190992) (lf 7453376400973216923670) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 62129454063665)) (node (node (lf 10537312397) (lf 9150566939844758159404) (lf 10537312397) (lf 10537312397)) (node (lf 35738356244527) (lf 828747002958528520) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033349713947) (lf 972878685319921696) (lf 50033349713947) (lf 50033349713947)) (lf 3162371))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 8634031091878768312378) (lf 15369281669) (lf 15369281669)) (node (lf 56630151012419) (lf 8781316788803793485836) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789603) (lf 7453376411968333201450) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715085) (lf 1026943867054456843) (lf 10805715085) (lf 10805715085)) (node (lf 95119165653132) (lf 9371972922318135263308) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980237) (lf 7453232284685629177876) (lf 13758980237) (lf 13758980237)) (node (lf 130857656139978) (lf 8781541996272953114686) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12416458901) (lf 9150566931048665137180) (lf 12416458901) (lf 12416458901)) (node (lf 29140480991253) (lf 8855473108646722584676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 7674566195271317061658) (lf 1728659) (lf 1728659)) (lf 679987)) (node (node (lf 14966595743) (lf 9372062976718496792620) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117023) (lf 7231871349203642138632) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794261) (lf 891800694129475616) (lf 1794261) (lf 1794261)) (lf 3293453)))) (node (node (node (node (lf 548875) (lf 3277083) (lf 548875) (lf 548875)) (node (lf 12953329823) (lf 8043735278220454035508) (lf 12953329823) (lf 12953329823)) (node (lf 106115624272048) (lf 7305766411889671651336) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321435) (lf 7453376408669798318116) (lf 15101321435) (lf 15101321435))) (node (node (lf 95118293082253) (lf 1080958476085461003) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589961) (lf 9150666026733141884986) (lf 12416589961) (lf 12416589961)) (node (lf 7047159877) (lf 7674584201973245181964) (lf 7047159877) (lf 7047159877)) (node (lf 15369535652) (lf 8191264192615101841456) (lf 15369535652) (lf 15369535652))) (node (node (lf 10403111059) (lf 1117021358502264843) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 8634103163766457532500) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 909808495569223700) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 936856481612562500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85231410240267290920763402) (lf 9372062967922403770396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 64874541793302) (lf 5534653800828964536328) (lf 64874541793302) (lf 64874541793302)) (node (lf 14967054487) (lf 882790196339834906) (lf 14967054487) (lf 14967054487)) (lf 2089207))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 8634085131775761973300) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 8781541966586139164680) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 7231979452087373643814) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647179) (lf 1035930175722176523) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 9150593972437638709312) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 855760901994168332) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108016365720846534) (lf 107764488405060) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14295408787) (lf 8633886960198017777692) (lf 14295408787) (lf 14295408787)) (node (lf 16174686383) (lf 8855446081551400173658) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395921) (lf 747680008495218710) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 972891875701358672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143888236565) (lf 8855355984270085161004) (lf 18143888236565) (lf 18143888236565)) (node (lf 32438948806682) (lf 7674512142180183867400) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526963769429) (lf 747685506053357600) (lf 66526963769429) (lf 66526963769429)) (lf 69826908110910))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 9372026952319524274228) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 6124985642184786214924) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976446263456) (lf 972868785957175334) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187857) (lf 1008922871206674443) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 8412697194487219961932) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 7010456383720266088468) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 118759604682840) (lf 1925227) (lf 1925227))) (node (node (lf 1302679) (lf 8633995046589074866204) (lf 1302679) (lf 1302679)) (node (lf 3557187619) (lf 8855464099248444571744) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069898653840) (lf 891795196571336726) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 62129386946608)) (node (node (lf 2214846487) (lf 8634085127377715462188) (lf 2214846487) (lf 2214846487)) (node (lf 8523358271) (lf 693629116385280008) (lf 8523358271) (lf 8523358271)) (node (lf 50033282596890) (lf 7453340377673756033056) (lf 50033282596890) (lf 50033282596890)) (lf 3260675))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 8855419042361449857082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777987) (lf 7010456379322219577356) (lf 15503777987) (lf 15503777987)) (node (lf 15772442819) (lf 8191264189316566958122) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879456905) (lf 1117015860944044039) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9150666036628746534988) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 891813891221798932) (lf 13758931085) (lf 13758931085)) (node (lf 1071985919098699946) (lf 909831585313407038) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14564139157) (lf 8634085118581622439964) (lf 14564139157) (lf 14564139157)) (node (lf 29140413874196) (lf 9150639028225121796196) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972369429) (lf 828755800259641370) (lf 48933972369429) (lf 48933972369429)) (lf 2023603)) (node (node (lf 12819095703) (lf 9150422829054728552500) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287689390) (lf 7969741112153366380552) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1843405) (lf 909815092638990368) (lf 1843405) (lf 1843405)) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 8634031088580233429044) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 855758702970912776) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 8191264186018032074788) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552966797) (lf 1144008871808172043) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166211170440) (lf 9150503900445091135552) (lf 101166211170440) (lf 101166211170440)) (node (lf 5973352457) (lf 7453250294686092181516) (lf 5973352457) (lf 5973352457)) (node (lf 61029942616103) (lf 972874283515314224) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 6641602571436743295004) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 8634112170965712289876) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 972858890352525332) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 1071964470836527172) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 102815008792731) (lf 8412526040109193527340) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515701) (lf 7231754255613330292744) (lf 1515701) (lf 1515701)) (node (lf 16577716423) (lf 7674755346455666966554) (lf 16577716423) (lf 16577716423)) (lf 8121139304))) (node (node (node (lf 4630585349) (lf 3260715) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 8486529193584326639668) (lf 15235063971) (lf 15235063971)) (node (lf 5167947843) (lf 909801898499457032) (lf 5167947843) (lf 5167947843)) (node (lf 53332622901280) (lf 8781505954281794551846) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 81605370723245044590002182) (lf 1144016568389681163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361715875) (lf 9150620994035402981440) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206375243971) (lf 7969876222341210996748) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108016365720617126) (lf 972886383511928902) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12147990677) (lf 7084387479601361141788) (lf 12147990677) (lf 12147990677)) (node (lf 16174686381) (lf 8634103167064992415834) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 909828289865531414) (lf 123709085573325) (lf 123709085573325)) (lf 8855513644349823500462)) (node (node (lf 17594132414484) (lf 8265096202707324796972) (lf 17594132414484) (lf 17594132414484)) (node (lf 102816351084699) (lf 5903633718300100444168) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 7305703374689027883040) (lf 16711885013) (lf 16711885013)) (lf 140204310388927))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 15369281699) (lf 8412580091001303466042) (lf 15369281699) (lf 15369281699)) (node (lf 954875284410613892) (lf 7010429357724455305228) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 101166479114282) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 26391299260428) (lf 8634085144969901506636) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099788) (lf 7674539170375017906196) (lf 43985633099788) (lf 43985633099788)) (node (lf 60480320978986) (lf 7674728344649111994430) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14563860629) (lf 8486457122796149047324) (lf 14563860629) (lf 14563860629)) (node (lf 417811) (lf 9150621011627589025888) (lf 417811) (lf 417811)) (node (lf 5704933395) (lf 8781559988681230073878) (lf 5704933395) (lf 5704933395)) (lf 132507124760752)) (node (node (lf 4228112411) (lf 8486529189186280128556) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 7453205256490795139080) (lf 8523341883) (lf 8523341883)) (node (lf 14698569883) (lf 855771897110446112) (lf 14698569883) (lf 14698569883)) (lf 3211529))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 8634085135074296856634) (lf 15503515811) (lf 15503515811)) (node (lf 5973270597) (lf 7674539165976971395084) (lf 5973270597) (lf 5973270597)) (node (lf 57731139264549) (lf 909828291610361904) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 14027202705) (lf 1035953267681312868) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 8486484175180238897236) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 7453340371076686266388) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 936853183077679166) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14564139145) (lf 8486529180390187106332) (lf 14564139145) (lf 14564139145)) (node (lf 101167217918116) (lf 9372063007504822370404) (lf 101167217918116) (lf 101167217918116)) (node (lf 48384216547348) (lf 7674638252865355120666) (lf 48384216547348) (lf 48384216547348)) (lf 135255098540210)) (node (node (lf 35736342749213) (lf 8412580087702768582708) (lf 35736342749213) (lf 35736342749213)) (node (lf 1144019321196232862) (lf 7305703361494888349704) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1679517) (lf 999887085186564128) (lf 1679517) (lf 1679517)) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 8265123228703135580212) (lf 12953329809) (lf 12953329809)) (node (lf 3615931174303144902723) (lf 7969876220142187741192) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 17114587355) (lf 972867686445547556) (lf 17114587355) (lf 17114587355))) (node (node (lf 918828892453732493) (lf 1053941277911760948) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32438747504683) (lf 8634031095177303195712) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 882806691430170636) (lf 50033081294923) (lf 50033081294923)) (node (lf 4353927054535982596134) (lf 972881985465417790) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 46732801122323) (lf 8633850931400998748188) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446929) (lf 8855491114249139077204) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412365) (lf 7453178242589612261398) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 7969930297422576746566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073901723) (lf 9150395803058917769260) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 630578721601978376) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568621060294) (lf 8781559990880253329434) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 16712122552))) (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 9371972909123995729972) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 8191327221019652587528) (lf 5704884293) (lf 5704884293)) (node (lf 15101321425) (lf 7674737338654227218470) (lf 15101321425) (lf 15101321425))) (node (node (lf 1695889) (lf 1080969471201902603) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 9372062987713613070400) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129207314768067) (lf 891789699013197836) (lf 129207314768067) (lf 129207314768067)) (node (lf 7047274597) (lf 936859785516154954) (lf 7047274597) (lf 7047274597))) (node (node (lf 14295670933) (lf 7822284264148849655836) (lf 14295670933) (lf 14295670933)) (node (lf 12953460881) (lf 9150621008329054142554) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 7305793441184017317910) (lf 123709085556881) (lf 123709085556881)) (lf 1974385)) (node (node (lf 88521223397517) (lf 8855392013067104190508) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 7674521149379438624776) (lf 102816283967642) (lf 102816283967642)) (node (lf 2040025) (lf 882806692772347936) (lf 2040025) (lf 2040025)) (lf 140204243271870))) (node (node (node (lf 581639) (lf 3244383) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 9150503897146556252218) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (node (lf 7181459491) (lf 855777394668585002) (lf 7181459491) (lf 7181459491))) (node (node (lf 3288604689) (lf 1035947767908483083) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 8486529206778466173004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 7305631310497920057364) (lf 14027432139) (lf 14027432139)) (node (lf 131407411962059) (lf 7453376422963449479230) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12416376969) (lf 8265123215508996046876) (lf 12416376969) (lf 12416376969)) (node (lf 12550824099) (lf 9150666047623862812768) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 7010483408616565243930) (lf 14295916739) (lf 14295916739)) (lf 974931)) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 7305649318299359805448) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 882793494874718240) (lf 122610245001371) (lf 122610245001371)) (lf 3178765))) (node (node (node (lf 42334217707533) (lf 126452897726475) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416508069) (lf 8634103149472806371386) (lf 12416508069) (lf 12416508069)) (node (lf 7047094343) (lf 7231844329804901122060) (lf 7047094343) (lf 7047094343)) (node (lf 57181383442468) (lf 7453340386469849055280) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1812111379) (lf 1117018060974129252) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 9371927890719907987540) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 7453376399873705295892) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 1071961172301643838) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 972878684649324680) (lf 9371972895929856196636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101167217803412) (lf 9150666050922397696102) (lf 101167217803412) (lf 101167217803412)) (node (lf 14564368581) (lf 909828290133966874) (lf 14564368581) (lf 14564368581)) (lf 991351)) (node (node (lf 53328528777233) (lf 8043699249423435006004) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362584096) (lf 891813890416492552) (lf 4362584096) (lf 4362584096)) (node (lf 69825498701915) (lf 909828290805055524) (lf 69825498701915) (lf 69825498701915)) (lf 3211543))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 8855355988668131672116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 101164197412872) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 855774096133701668) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 9150620990736868098106) (lf 12416589989) (lf 12416589989)) (node (lf 5973352517) (lf 720652913172807692) (lf 5973352517) (lf 5973352517)) (node (lf 15369781412) (lf 891809490222497840) (lf 15369781412) (lf 15369781412))) (node (node (lf 10403094675) (lf 1117019159478976523) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 7674755343157132083220) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332567834670) (lf 909834883848290372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 50031738724379) (lf 9371999917527620468764) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088216215574) (lf 9372063010803357253738) (lf 34088216215574) (lf 34088216215574)) (node (lf 14564352199) (lf 855768598575562778) (lf 14564352199) (lf 14564352199)) (lf 16712130791))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 9150566944242804670516) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7969885227341442498568) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 972878685722574886) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 647185) (lf 1144013269854748683) (lf 647185) (lf 647185)) (node (lf 90068884532266470469812234) (lf 8412697187890150195264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829979607107) (lf 7231979437793722482700) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805726941351) (lf 936856486981271620) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10182981046450943836164) (lf 8264952078723155656732) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 9372062998708729348180) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 7453223278585886048278) (lf 6510223437) (lf 6510223437)) (node (lf 131407411994799) (lf 7969930299621600002122) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 981886983818403986) (lf 7822338316140471222316) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34088820293674) (lf 7231790284410349322248) (lf 34088820293674) (lf 34088820293674)) (node (lf 1108007568218308758) (lf 738678306798600224) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 69826975227999))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 9150639001836842729524) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311491) (lf 5682263784414951669772) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101272225) (lf 8191264187117543702566) (lf 15101272225) (lf 15101272225))) (node (node (lf 1695903) (lf 1144026464598868044) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 8855392030659290234956) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398212802) (lf 972854492306014220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161893) (lf 972891881070067792) (lf 7584161893) (lf 7584161893))) (node (node (lf 1252017190627065862) (lf 9371810766343270563868) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118928) (lf 7674737329858134196246) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129789796432)) (node (node (lf 720662262378037388) (lf 9371927868729675431980) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956091) (lf 7305604282303086018568) (lf 69823350956091) (lf 69823350956091)) (node (lf 51683154083914) (lf 101165808025632) (lf 51683154083914) (lf 51683154083914)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 9150539925943575281722) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 7305586270103599759372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772475619) (lf 7674737340853250474026) (lf 15772475619) (lf 15772475619))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 96768634421388) (lf 8855473095452583051340) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432133) (lf 7453250299084138692628) (lf 14027432133) (lf 14027432133)) (node (lf 130857656139946) (lf 7674755366246876266558) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14563942549) (lf 9371927859933582409756) (lf 14563942549) (lf 14563942549)) (node (lf 29140413874196) (lf 9150621013826612281444) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569923) (lf 720660609754202138) (lf 14698569923) (lf 14698569923)) (lf 64877763379250)) (node (node (lf 10671579287) (lf 8264979113515059462196) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866543) (lf 7305658325498614562824) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794253) (lf 7674755349754201849888) (lf 1794253) (lf 1794253)) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3293467) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 8265096207105371308084) (lf 15100813471) (lf 15100813471)) (node (lf 106115624272032) (lf 7453340364479616499720) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862875) (lf 7674737337554715590692) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 112711552868493) (lf 1116987273641295879) (lf 112711552868493) (lf 112711552868493)) (node (lf 828759099600830600) (lf 9372062984415078187066) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973254153) (lf 7969732107153134878732) (lf 5973254153) (lf 5973254153)) (node (lf 1892455) (lf 909823888732012592) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 1117024658043895920) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8855464092651374805076) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 8781559987581718446100) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 8191327254005001420868) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590831888008332066826) (lf 7822230229749414133804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 64875347099670) (lf 5682227753418909384712) (lf 64875347099670) (lf 64875347099670)) (node (lf 16577667271) (lf 7453376403172240179226) (lf 16577667271) (lf 16577667271)) (lf 2023655))) (node (node (node (lf 872488965) (lf 3162411) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 8855446060660679245876) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 7674755336560062316552) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 7305766428382346068006) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 1080966172666970123) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 8634103152771341254720) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 8781505939988143390732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846502) (lf 1071964475802632260) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 99516339626131) (lf 8855247889082935050268) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 9150593986731289870426) (lf 132504104607919) (lf 132504104607919)) (node (lf 7584096337) (lf 7453250300183650320406) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452463) (lf 999913473465630800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 9150503889449974857772) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 7969660047360073564168) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 7305676353091263610912) (lf 8120901717) (lf 8120901717)) (lf 69826907979838))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 9372062981116543303732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 6272559594774731063308) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 7305703380186586021930) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 1035944469373550603) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309604) (lf 9150566957436944203852) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 7231817312605183361044) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 130854232637544) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805764245) (lf 9150503880653881835548) (lf 10805764245) (lf 10805764245)) (node (lf 3557187603) (lf 9150612004428334268512) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 7674755344256643710998) (lf 1728595) (lf 1728595)) (lf 132507191877809)) (node (node (lf 4228128799) (lf 8855446056262632734764) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 828750301493461000) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070923) (lf 7674701306558673305632) (lf 14967070923) (lf 14967070923)) (lf 3293443))) (node (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (node (lf 1368103) (lf 9150566947541339553850) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 7231817308207136849932) (lf 15503843527) (lf 15503843527)) (node (lf 15772442787) (lf 909820590197129258) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026940553) (lf 1117015861950873696) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 9372062994310682837068) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 909828289731313684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8781560010671462629438) (lf 1957999) (lf 1957999))) (node (node (lf 12416458889) (lf 8855446047466539712540) (lf 12416458889) (lf 12416458889)) (node (lf 3557064724) (lf 9371999957110039068772) (lf 3557064724) (lf 3557064724)) (node (lf 46734814781461) (lf 7453250302382673575962) (lf 46734814781461) (lf 46734814781461)) (lf 1859795)) (node (node (lf 14966579351) (lf 7822284277342989189172) (lf 14966579351) (lf 14966579351)) (node (lf 1144019871287689374) (lf 747672311913824264) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843357) (lf 8781559994178788212768) (lf 1843357) (lf 1843357)) (lf 3293455)))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 8855392017465150701620) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 7305793433487435923464) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 909817291662245924) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 774704907479523460) (lf 837768490630152203) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101166882275464) (lf 8265096213702441074752) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047094281) (lf 7674611223571009454092) (lf 7047094281) (lf 7047094281)) (node (lf 57731273252903) (lf 882809992917844030) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 7527046286976412385308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 8855473099850629562452) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 999880488116797460) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 7674755370644922777670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102814874558611) (lf 8486313016404165951532) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 7305541231908302716936) (lf 16711622837) (lf 16711622837)) (node (lf 14966907031) (lf 7969903251635556663322) (lf 14966907031) (lf 14966907031)) (lf 8121139288))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 8634103146174271488052) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 8781559980984648679432) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332622835744) (lf 7305793449980110340134) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 9371981922920320254016) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 7453376395475658784780) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870067985174806694) (lf 999907981276201030) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295474325) (lf 8633913981795782049820) (lf 14295474325) (lf 14295474325)) (node (lf 106114751766673) (lf 8855464095949909688410) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595533) (lf 972878684648833046) (lf 132505178595533) (lf 132505178595533)) (lf 9372026984762365821102)) (node (node (lf 17594132414476) (lf 8412670155297269645356) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454634) (lf 7231799291609604079624) (lf 104466155454634) (lf 104466155454634)) (node (lf 1777877) (lf 7453277327278972731424) (lf 1777877) (lf 1777877)) (lf 140204310257855))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 8486367067296275890234) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 7231790286609372577804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913024067) (lf 7231979454286396899370) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 1117009263874179083) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 8855446073854818779212) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336164282380) (lf 828750302298767380) (lf 42336164282380) (lf 42336164282380)) (node (lf 60480320782378) (lf 7969876249829001691198) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 10805764233) (lf 8634031075386093895708) (lf 10805764233) (lf 10805764233)) (node (lf 12550840499) (lf 8855491120846208843872) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 936831192845123606) (lf 6107586627) (lf 6107586627)) (lf 132507124760752)) (node (node (lf 6375596059) (lf 8855464070661142249516) (lf 6375596059) (lf 6375596059)) (node (lf 8523341871) (lf 7674566185375712411656) (lf 8523341871) (lf 8523341871)) (node (lf 14698504347) (lf 7305793446681575456800) (lf 14698504347) (lf 14698504347)) (lf 3227913))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 9150593969139103825978) (lf 15503581351) (lf 15503581351)) (node (lf 7047012421) (lf 6493974566855176880140) (lf 7047012421) (lf 7047012421)) (node (lf 55531981545509) (lf 101166881767472) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7674638256168252833928) (lf 1080989262411497479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 8634058127770183745620) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 7305793440084505690132) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 8191327250706466537534) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 828750302433935496) (lf 8634103132980131954716) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101167217918100) (lf 8855491124144743727206) (lf 101167217918100) (lf 101167217918100)) (node (lf 46734747664404) (lf 855785094605422618) (lf 46734747664404) (lf 46734747664404)) (lf 2023543)) (node (node (lf 53328528793629) (lf 8633941016587685855284) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 7453277314084833198088) (lf 1581121) (lf 1581121)) (node (lf 1008926177527169180) (lf 7453232293481722200100) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 8412697181293080428596) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 882780300735184904) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 7453250308979743342630) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 918828892453707908) (lf 1080962874132037643) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 58827831877675) (lf 8855392024062220468288) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 891813890684928012) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526599) (lf 999903583229689918) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004465157) (lf 9150359765465805717532) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 9150639019429028773972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434573) (lf 7010483406417541988374) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735759) (lf 936857581124190278) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073868947) (lf 9150422824656682041388) (lf 120409073868947) (lf 120409073868947)) (node (lf 2039993) (lf 5682263782215928414216) (lf 2039993) (lf 2039993)) (node (lf 999917878626533526) (lf 936833391868379162) (lf 999917878626533526) (lf 999917878626533526)) (lf 136905708208312))) (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 8634112153373526245428) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 972852293282758664) (lf 6778626117) (lf 6778626117)) (node (lf 123710025179345) (lf 7969885243834116915238) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302663) (lf 1116998268757737483) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 8265096220299510841420) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981897982156300482) (lf 7969903243938975268876) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642343) (lf 972888582535184458) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339626117) (lf 8265006121918684200988) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174817457) (lf 8855491117547673960538) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579089) (lf 7453367393773962166294) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913489)) (node (node (lf 10537361557) (lf 9150539918246993887276) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 7969669054559328321544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 891813892027105312) (lf 16711950553) (lf 16711950553)) (lf 140204243140798))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 8265096210403906191418) (lf 15369347237) (lf 15369347237)) (node (lf 5302181955) (lf 7969660049559096819724) (lf 5302181955) (lf 5302181955)) (node (lf 15504023779) (lf 8781505956480817807402) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436088337) (lf 1117012562409111559) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 8634103159368411021388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 7453205263087864905748) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 7674737351848366751806) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14563860617) (lf 8412697168098940895260) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 9372026976508780085344) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 7231844337501482516506) (lf 14295916691) (lf 14295916691)) (lf 974899)) (node (node (lf 10805829787) (lf 9150620983040286703660) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 7453223270889304653832) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 7453376406470775062560) (lf 120410684874907) (lf 120410684874907)) (lf 3195149))) (node (node (node (lf 42333143932933) (lf 837755296490422283) (lf 42333143932933) (lf 42333143932933)) (node (lf 11208532105) (lf 8855464078357723643962) (lf 11208532105) (lf 11208532105)) (node (lf 5436399625) (lf 7305631306099873546252) (lf 5436399625) (lf 5436399625)) (node (lf 55531914428452) (lf 7453367408067613327408) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 5570207763) (lf 1117018059967332363) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 8412724220483030745172) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 7674737328758622568468) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 7674737355146901635140) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 972878685320429704) (lf 8634112140179386712092) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4228276263) (lf 9372026979807314968678) (lf 4228276263) (lf 4228276263)) (node (lf 14564368533) (lf 936849887898239002) (lf 14564368533) (lf 14564368533)) (lf 8523800679)) (node (node (lf 53330676293661) (lf 8265060178308352278580) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738289045536) (lf 909828288926007304) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690034719) (lf 101166076461092) (lf 53332690034719) (lf 53332690034719)) (lf 3227927))))) (node (node (node (node (node (lf 155659) (lf 3195163) (lf 155659) (lf 155659)) (node (lf 10625756967207516225552) (lf 9150503893848021368884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115288670369) (lf 1071957875511640072) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913288357932668928030) (lf 8781505953182282924068) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 81000834017453136398098442) (lf 837764092583575563) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879620745) (lf 9371981919621785370682) (lf 11879620745) (lf 11879620745)) (node (lf 7047094341) (lf 7231862344203410636812) (lf 7047094341) (lf 7047094341)) (node (lf 125909249589412) (lf 7674755358550294872112) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 12013707411) (lf 1144040757645852683) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 9371954912317672259668) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 7969903248337021779988) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 7969930296323065118788) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437673615379) (lf 9150666010240467468316) (lf 32437673615379) (lf 32437673615379)) (node (lf 64875347197990) (lf 9372063014101892137072) (lf 64875347197990) (lf 64875347197990)) (node (lf 14967054535) (lf 7305793443383040573466) (lf 14967054535) (lf 14967054535)) (lf 2040055))) (node (node (node (lf 1597603) (lf 3260711) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8412724202890844700724) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8191246156226359771144) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 101166210678822) (lf 1843297) (lf 1843297))) (node (node (lf 253963) (lf 954865381221548043) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 9150566950839874437184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 7453340366678639755276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 972885284000301124) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537312403) (lf 8412526031313100505116) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 8412724223781565628506) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965261) (lf 7305658333195195957270) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 936859780147445834) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 981886983952621714) (lf 8265060173910305767468) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293658) (lf 7305577260705321746440) (lf 34088820293658) (lf 34088820293658)) (node (lf 1777753) (lf 7305658338692754096160) (lf 1777753) (lf 1777753)) (lf 69826438225983))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 9371999930721760002100) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 5903624713299868942348) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 909818391173873702) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695919) (lf 1008922871206674439) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 7453160227091591118868) (lf 1679437) (lf 1679437)) (node (lf 8121032805) (lf 114361558171728) (lf 8121032805) (lf 8121032805))) (node (node (lf 10671546515) (lf 8412634117704157593628) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 8486529217773582450784) (lf 434227) (lf 434227)) (node (lf 8855446076609906966672) (lf 7969885235038023893014) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129789796400)) (node (node (lf 1302559) (lf 8412724198492798189612) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 7453178234893030866952) (lf 4362592303) (lf 4362592303)) (node (lf 51683154083866) (lf 7231979448788838760480) (lf 51683154083866) (lf 51683154083866)) (lf 3227907))) (node (node (node (lf 1188959098322862084) (lf 3244399) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565637) (lf 9371900854828492554298) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893165251) (lf 7453160222693544607756) (lf 13893165251) (lf 13893165251)) (node (lf 15504007363) (lf 7674755355251759988778) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940557) (lf 1035951066443415563) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 9150621000632472748108) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 7453277320681902964756) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857655943338) (lf 7969903271426765963326) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12416360585) (lf 8412724189696705167388) (lf 12416360585) (lf 12416360585)) (node (lf 3557179428) (lf 9371981942711529554020) (lf 3557179428) (lf 3557179428)) (node (lf 14698569875) (lf 7453223280784909303834) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 12819095707) (lf 8412553066105004310580) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866527) (lf 7453232278088559411208) (lf 140200551866527) (lf 140200551866527)) (node (lf 1794205) (lf 7969903254934091546656) (lf 1794205) (lf 1794205)) (lf 3211535)))) (node (node (node (node (lf 548883) (lf 3326235) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 8412670159695316156468) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 7674701293364533772296) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321423) (lf 7674755351953225105444) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293049477) (lf 1116987274648551468) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275492) (lf 7822338327135587500096) (lf 101166882275492) (lf 101166882275492)) (node (lf 7046995977) (lf 7305658327697637818380) (lf 7046995977) (lf 7046995977)) (node (lf 61029942616163) (lf 8781560002974881234992) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 14161207443) (lf 1144046255204073483) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 9150611997831264501844) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 7969930269934786052116) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 972885278631592004) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590957989897477251082) (lf 8043591158634331406380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 5903588682303826657288) (lf 12953526453) (lf 12953526453)) (node (lf 14564253847) (lf 7674737332057157451802) (lf 14564253847) (lf 14564253847)) (lf 2039929))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 9150593965840568942644) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 7969903241739952013320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7453340380972290916390) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647199) (lf 1116994970222804999) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 9150611986836148224064) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509478091) (lf 7305793435686459179020) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071983720075411622) (lf 909835988728627270) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117110136283283) (lf 9150395794262824747036) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 9371954915616207143002) (lf 12953460909) (lf 12953460909)) (node (lf 6510223377) (lf 7453277321781414592534) (lf 6510223377) (lf 6510223377)) (node (lf 9372026984762366017742) (lf 999917871512141912) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 15944730714125) (lf 9371864818334892130348) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 8191020976244990836744) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967257) (lf 7453250305681208459296) (lf 8120967257) (lf 8120967257)) (lf 69826371108926))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 7822284280641524072506) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 6493920523659648335884) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 7453277332776530870314) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731789) (lf 1080980466318344203) (lf 2214731789) (lf 2214731789)) (node (lf 26391299309580) (lf 8412724216084984234060) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 7305604288900155785236) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 7305793463174249873470) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659209) (lf 9371864809538799108124) (lf 10134659209) (lf 10134659209)) (node (lf 483379) (lf 9371972933313251541088) (lf 483379) (lf 483379)) (node (lf 6107603027) (lf 8191264178321450680342) (lf 6107603027) (lf 6107603027)) (lf 16175186128)) (node (node (lf 6375612447) (lf 9150593961442522431532) (lf 6375612447) (lf 6375612447)) (node (lf 4228341807) (lf 7231844327605877866504) (lf 4228341807) (lf 4228341807)) (node (lf 14967070875) (lf 7969849211738563002400) (lf 14967070875) (lf 14967070875)) (lf 3318163))) (node (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 3154436131) (lf 8412724206189379584058) (lf 3154436131) (lf 3154436131)) (node (lf 1035941177349128326) (lf 7305604284502109274124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8634112179769926238370) (lf 8781559999676346351658) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879587985) (lf 1117015860944044043) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 8265123246295321624660) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 936849887495585812) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 7969930293024530235454) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563942537) (lf 9150593952646429409308) (lf 14563942537) (lf 14563942537)) (node (lf 101716973740181) (lf 9150666049822886068324) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 7969759136447480545306) (lf 48933972254741) (lf 48933972254741)) (lf 1859763)) (node (node (lf 14966841503) (lf 8043645206227906461748) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 7305676339897124077576) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1745101) (lf 936836690403262496) (lf 1745101) (lf 1745101)) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 9150539922645040398388) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 7453367386077380771848) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 8781559996377811468324) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 918820095555379332) (lf 864790088797028363) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882259080) (lf 8412670166292385923136) (lf 101166882259080) (lf 101166882259080)) (node (lf 7047159817) (lf 7453277316283856453644) (lf 7047159817) (lf 7047159817)) (node (lf 61029808365607) (lf 909831590682116158) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 9150621005030519259220) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 5903651740395191353366) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 7969903275824812474438) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120409073885339) (lf 8633886968994110799916) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581241) (lf 7453115184498247565320) (lf 1581241) (lf 1581241)) (node (lf 16577716375) (lf 8191264180520473935898) (lf 16577716375) (lf 16577716375)) (lf 8121024600))) (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8855464075059188760628) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 7969930263337716285448) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332220182560) (lf 7453367402570055188518) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 1302673) (lf 1026926274868150283) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 9150639008433912496192) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509461699) (lf 7674737324360576057356) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454243941) (lf 108864000032838) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12147925125) (lf 9150422815860589019164) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 9150612001129799385178) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353743) (lf 101165136936982) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762097385646)) (node (node (lf 15944663597068) (lf 8486457131592242069548) (lf 15944663597068) (lf 15944663597068)) (node (lf 104466155454618) (lf 7305586267904576503816) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711950553) (lf 792721502327144480) (lf 16711950553) (lf 16711950553)) (lf 140203773386943))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 9150449853951027707962) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276495052932) (lf 7305577262904345001996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913024035) (lf 7453340383171314171946) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473609) (lf 1008926172358901850) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 9150593979034708475980) (lf 97318390292621) (lf 97318390292621)) (node (lf 43985633050636) (lf 7010483405318030360596) (lf 43985633050636) (lf 43985633050636)) (node (lf 58830449360938) (lf 882809987549134910) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 12416458903) (lf 9150539909450900865052) (lf 12416458903) (lf 12416458903)) (node (lf 12148170915) (lf 9150639026026098540640) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 972859989864153110) (lf 6107586579) (lf 6107586579)) (lf 16174940336)) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 8523341855) (lf 720650714149552136) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 7453367399271520305184) (lf 122610245066955) (lf 122610245066955)) (lf 3260681))) (node (node (node (lf 1155085) (lf 112159246352395) (lf 1155085) (lf 1155085)) (node (lf 1035923583015338118) (lf 9371954898024021098554) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4765294601) (lf 828750301761896460) (lf 4765294601) (lf 4765294601)) (node (lf 57731139018789) (lf 7231979457584931782704) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1204243) (lf 1080989262411497483) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8855419056655101018196) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 7453367392674450538516) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 972881980096708670) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 972865490509791368) (lf 8855464061865049227292) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 828761849185206420) (lf 9150639029324633423974) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48384216432660) (lf 882806692369694746) (lf 48384216432660) (lf 48384216432660)) (lf 8523817079)) (node (node (lf 53330676293663) (lf 9150449850652492824628) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 792708308187611144) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 7453250307880231714852) (lf 1826911) (lf 1826911)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 15101075617) (lf 8486484157588052852788) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 8781532959386884407304) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 7453277330577507614758) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 139275) (lf 1116991671687872519) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 9150539929242110165056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 909828289194442764) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526567) (lf 1071961177267748926) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 9371999948313946046548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510223439) (lf 7305631311597431685142) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735727) (lf 8191327255104513048646) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 837756402579759250) (lf 7822284272944942678060) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 5903624711100845686792) (lf 1531963) (lf 1531963)) (node (lf 1108007568621060246) (lf 972862188887408666) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 136905708208312))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 8855473082258443518004) (lf 1351717) (lf 1351717)) (node (lf 5167947781) (lf 999873891047030792) (lf 5167947781) (lf 5167947781)) (node (lf 123710025179297) (lf 891803992664358950) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433735) (lf 1035940071326973963) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 8412670172889455689804) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053955576194228418) (lf 909804097522712588) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7584161895) (lf 999910180299456586) (lf 7584161895) (lf 7584161895))) (node (node (lf 117110136283269) (lf 8412580074508629049372) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686353) (lf 9150639022727563657306) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 7674728322658879438870) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913457)) (node (node (lf 88521223348365) (lf 9371900847131911159852) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 675614717875765256) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 909828290536620064) (lf 1794139) (lf 1794139)) (lf 140203706269886))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 8412670162993851039802) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 8191020978444014092300) (lf 6912794691) (lf 6912794691)) (node (lf 15772459235) (lf 7453367404769078444074) (lf 15772459235) (lf 15772459235))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470564) (lf 8855464088253328293964) (lf 96768634470564) (lf 96768634470564)) (node (lf 13758980293) (lf 7674566191972782178324) (lf 13758980293) (lf 13758980293)) (node (lf 131407411765419) (lf 7969885257028256448574) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14564139159) (lf 8634058096983858167836) (lf 14564139159) (lf 14564139159)) (node (lf 837768498751226002) (lf 9372063005305799114848) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794259) (lf 7305631313796454940698) (lf 1794259) (lf 1794259)) (lf 811091)) (node (node (lf 10805829783) (lf 9150638997438796218412) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117051) (lf 738665112659066888) (lf 140200686117051) (lf 140200686117051)) (node (lf 999919527894007962) (lf 7674737335355692335136) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301))) (node (node (node (lf 42334217805837) (lf 1008892087498440732) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 9150611983537613340730) (lf 12416589991) (lf 12416589991)) (node (lf 7047159879) (lf 7453205258689818394636) (lf 7047159879) (lf 7047159879)) (node (lf 57181383196708) (lf 7453376415266868084784) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1812127763) (lf 1144039658134208523) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8486511196778003169364) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 7969885233938512265236) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 7969885260326791331908) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 972878685320413320) (lf 8855473069064303984668) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3422871575) (lf 9372063008604333998182) (lf 3422871575) (lf 3422871575)) (node (lf 119311307415701) (lf 7231979445490303877146) (lf 119311307415701) (lf 119311307415701)) (lf 1040503)) (node (node (lf 53330676293649) (lf 8412634130898297126964) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362469408) (lf 936849886690279432) (lf 4362469408) (lf 4362469408)) (node (lf 69825498701903) (lf 7231979450987862016036) (lf 69825498701903) (lf 69825498701903)) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p41517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f9c6b48c9105da01cc1d080d7005a0b1c151883510be1f8c04081ad035e36a487fc16319c543d61c090f51a3511767178e7b1b02395c6068d39194e016417580710456035c0e880ff005a0b1c150902f106220bc41a868d10e221d442f87c70fce20e43f1801301660c7c042843308ba43f62908ed11db63d7477250fba0f20a9a87cc55f0bbd43de38887bea0f341e440550f580e2016417b83811a5e2ee46968c6701ae0e84115802d054e20c443887d500cd43ce0788544a1e3388c877c3811a65214e4218852a1db21cc40250eb90e221d440f882510720934138906d8d6e0c7a414c01320da20a2874c1e9219d439e0ef80c8a1cb053c2d050e382961682824d049054d43863bf8764a1bf0c2439c4fe781661d047f350dd8b861d9286dc2cb01a23faa86cc05904e1435e06f84f50165435614482de8fd71fac05950d381e6434628380c8a19f03cc866c5090191429600990a50fbd4096812808492670f2c49950cb8a2a0322864c3290191431e19580c8a18b03ac06447f790d61fda861c63f0b4121168018844a18303cc85e50bf908a214643a8850a17b0bf406450bb8672032285cc04b012d42de18083f2a16b018417f80c8a167012404e50b1854e00340c550af8d9a1d92856d03f106142ae29e80c8a1530c24160506f80aa00c4114906f054d1fbe3f780b2a14f20c443887fd8ffa427a852c8710f8d428e3d38608a14318b4302509f80aa0512848c0b7212142761e08200a1370b1418e50998fca02ca7f3cfe706413fc67f88270a12f139c20e857f08a5423e02a908e8f931f244185095a07e20ea849c7d110e61fe40a2509189ce025a847c03100cd423602a8fe4a1170fdc1905089907e20227ffc01301663ffc3e2508790be20d2426c8431099409681280b2a10b1f9c059508386061d3a840d041040141fe59884a115b50a7e039829ea0fb0f141fc507b907e205283cc86b106541de0409075906a217c3f1507381ca0b6c8185071846a0c14160506f906a004c836c85f0f9941ae2d281590b351fb63f680b2a0d30d241b4506781ce1d5a7c4c82d1f120c72832c3490755418e1e583f8a0c308bc15f505f83ce0fca82ec6b90f25416e1a783d3074d4166071900ca0af139c04c505586920e9a829c54f0ec9414628580c8a09f145c312504d81c240727f1c0b71fc5412e150904981663ffc417504790e620b2822c3f50641410e4388824a083205481fc8710fa940de02c9036840b189c102503d86920d9a81dc0c507e540e64179011063d40de0178066a06b21d43ee4fe99fd20c7a819c0e72063012404a502f80e6016411590190542208c816c875105d40ae02c9018a05310f433f5027839206b40598083204b1f9443987daa047039c27390218096026280fc0d105960c7a80ec03f0129406e3f480b2908f21c44235019845609c280bc29d1505405620c8464a0271f74808c8751071403e28280c8907f21c43fe47cf8f9e20fa806c1bf1fc5402e43987f89ff3015c7fc4fe580ce02cc7f287d0a01321ac405500786160fca802c8731041400e43a8806a00302cc4038fff90ea1f9a7fec81104053fee10080b31fca20427fcc0ff1fef02cc3f487c98f921ff40a247f390ea1fca7fac7cf10513fce32886d09fe320a405987cf0fd93fbe18382bc9fdb042c0d34feb863a3fa60598fe7906e3f9643987e49fc7011c04a4fe1816e02e41f94fdf8eee1eaa7eec77d0f553f6e1308f9287db1ddc3c943eb87da030c1f54fd98e2e1eea7ebc6c90f2108e62d9879c846f08dc11c87729fab14b43184fd384363f4619d841086cb08fc1b24fcf83e210427e6c7630b8d3f2e3bc86c10f213f260c281b29f8f1ddc3d64fc586220fe27e1c0f104453f0611980289f7f153c2e34fbd8efe1eb27ddc1fd07f53ee628c874e9f6f0d5409d83749f6b14f43aa4fb38f061eea7d8c1131f5f04443b94fad876e0ee41ad82ba9f4f3e9c3b94fab881e3ea61a0832d01913e9e01180250cdd3e9611e830905753e8e18382b88a970c1415d45418a8202ec2a54fa18efe0f2c1c34f9f802e00942294f9d876e0eec1178f9b860e0aea7ccc3df076d3e5e2ca859102293d962128f649f2b143421284c49f270e3c1b94f919f223e4c35b86c315cd3e4e57586b915c93e465708adf0d7a2b6a7c7cf8f186e11ec6124f8f9f0a30e423f8c229f1b0c7c7c5c8211f1321cc41b4f87816e02ec312878b0b413e16248847918513e0e7be85a09f03018c3c6846e8fff21ac3ff4f7f86aa0dca7bec1e30f1618927bdc0c1005108ce11882330ee516763c6859d00c614342374f798a1e13127bbc7870f313dd63a7875706063dce28b80c89ee31d9c3b6859e9edf1e143cf485790e6215a7b6c5090a913dae06182229ed303bc1a14f6786061cda7b2c50d0979168e2d187690b393d8e2848549016e18927b0c2610d153d7e2cf859d0f1a3d727a8c41f1ea13d762838f5b80c610742374f598a0e15227abc1e30c823d5628486249ea70174283846e9ea313647a7c50509793d362b085630ee20dcc12bc26904ae00a27a5c4a10b893d2618482bc9e8f08d415c4f4589421b527a1c4a10b953d063538f349e7f044c0d0455d8ef61e522adc55b0aba00a279ec7951e771d741b34f3986321d2a79bc34f07820e9279ac235060a09da799c31905993cc6293852d15ad) (q (ReplayFast.packedGroup 6 0x8ac03882eb00b203ec0d5802f206e1f4443987c3100a2084009851d10591be60ad8e968a47055c74b451d831a406432a855507460f663c08764816708148068523106a0bb405983d91ad231c46b68d6100de0b1c11590fa87b3074c28e805907b22fc46498daf01ae00b41fb81ad00cf4204033451d80e20bb470e8be71b5232441d080d7035a00b416386f8816740cc6b68c93029a33940d78e1d17e2035c02c81d300e200bc07d82ed206e1f443e987d510e621d443887e5100a1f7441d80b30316020c28e83c10641147626384ef0e7614748798e66a06705341768073206633446b48bc718e208ac16382a1220720c443887d5220140ce039814d05da074c1d0903304560a9c418887102ae440a849cba9035e2e5a819c0731922338c16380fb035e0a8c83c818a8a47081429188359ae2387c727807103a60e8417b822b054e20d442f880d1ce6055c6da882d02a2339a416c07101f606ac0c54523a01a08142918d6d1c3a2fc40e988251b5e0fdc4168ce502a23942420c66b005120be2738544905b035c0d59081206d20960ab8e508fcf398c2418e6c8a4740341029093105a0f645e38d610a4633440a88d7a87b308ac02c807305da017c0e983a1220e0a9c418882f10e221d441287e7102620e4420903302a6054475e8dbf17fa03541fb82072116406405983d90c560e0c37a87a8a0670e840e9805900e60bb45d48cdd01ae0fdc103908b016640641ec83830dea17fc3d4482d85da2f9c6b48da901ae074c1d083f7220a338c0a88e228a470fdc0e680d70456016403982ed206e1f443ea887310e21f944168815107602cc15082070402422c16182c50a4606a46b390331b25441e176807304560e84153882f10ea1f9c4188871104a1f1c0e9805901f640c40d58bd301ae00bc0599019002613bc346841308be11bc6ee51058356201c100509380e60bb48068205212608ac0ab814d220621c441882a7074235ea881c7d517fa33b4880c0d7206d424e10281571c454036102900d02b639ca806c205201a424c0ad8e50a1fb0b0c80ed01d21d717cc04c50d580b220c4875882ea1270bb4039822b02aa424c86a8c711ac20b1c87dc2a1105e21d441c9076a1ab08ac176815b193e36fc06882c7035a435287ad0f5035a06ac62c50f598fe06bc66e50d78512322286ac07307420a9c41a885f0fc640c40018080a0ef0bb483b5093a126056c6bd5093845601cc17683a1054e424c81880fb02b642c60a78ceca14f17e475f509381c206a480e82c302b6424a84dcdbf035633b2849c82f10ea20e41768dbf20ef036c1fb831ca06301cc0e983a121f6062a806ce1d1ad205546d483f701b60e84176900d1c4540463168e44900f01cc40b881310d621d441988072161403603982891bea08a41628f89054d1fa6808882e8df341dc1514205840a1fa47178e7b1cae34e474b8d8101fe074403886f9058a0a2470046f984560bac02c86f89dd338041448e968fd31fa470f83811a5d1fa63f48ee9201a0bb4039822b0702346c63383a1054e20c4417887110ea207c41288391a660b1c068822b00b20a24692803720320c7c12686b71aa13ba61768e1d1ad234a4648807303a60e8407f82c7054620d442f880d031606b40d78da902c2338a3f4c7e91dd240361c08d2c9dd33ba41c08d1a9dd308ac03982ed07420a9c417883510ea217c41c880d1dd2036c1c08d3302da3482774c3a103a60bb487883811dd20a246908d2507ee426a774d10501c2435480e47e98fd235a276dc0ff1017015c3e447e99a5203fc02b81d31c3a0e8407082ed0fd206a487a47e99a5203fc0e983a100e60bb40c5880b10d620cc15390f1045211761448df4840b11741028e2f1cf6360472b8c0d1a7203fc0e880d7045601c4175805910aa33cc76d8ee90fd2372a774c0e3201a0b0c37c4edb90aa33cc02381d1045601c41758059035206fc6e587f91db6039c77284951dd51fe607f81d10fa221cc3fc909e9db7035c76d82a1105e21d43f38813107202cc101831f09de189c28f873b0a923b9276dc0d700ce00cc76882c30132131c2738ee50a6211f42498ee91db6161c773485581fe1ff60e880d700b2424c81b47e98fd240bc150868d106220bc43888750faa1f9c41c806701660c7c019846121f91fa606b82eb00b20b0c1628e010092025404e80e7098e3b942988ee90ffa21c43f480b309e63b6c2c384931dcd14c686b84f50c5a1f94439881110aa081c18c85308df31f24150420588ba081470f8e1d17ce35a469480730742074c07f86f9031606a48808da9214e035c02a807305da0a9c818800501ce39040338e470faa1d0c438883b211544060d4805505da038c87ac7c9206301cc15382a304520b0c8188df48df3035c02a83a100e60bb4404880b10e221ac3ea8833054e0014033427180aa019a102c45d00b20bdc87883811a3634bc5dc8d2d00e2074c06b83a104560a9c418882f106a21c443a885f0faa20943f3881310722104406827101661a3427790f50b7e44046a791031a420fdc84583d9063a1cec37c87a305860b146a98d250e6e012405c80c3012a18940d48204a207035c0b19102a20b01c40d481bf031603ec6635103a06e331a880c0d70166435c27f8d4d1a863d7469e848f1aa143d606b80710322000c033445d88ba43c487a8e1f1c3a) (ReplayFast.packedGroup 6 0x35c115886f0d7e40e242accf7212211746f3815702e245341638c5910aa319a8a6c22b05d221bc150868d106240fc8a64de784560ba464f8ced058e440485682a099ef33dc848845d22a236fc8a48da30092035c17481511a42074407f816b1bce4554161915701ce124c6f2515782a2348404c80ff03a2124c6f284e71bae00cc8515155845644428a9c39f20f3062c83c82a6a2a333dc84891491b46012406b845d0456016417480730166337407d9101005e1f443e990470fe60a8415382c3226e0e7c0d48183012a218c05c80b701ce0fcc6f284f709ea37b43db8de899ef424422e8cf70165452e119826aa22f14547ad4cf783c2035c67b914b20b206fc0b282c3222e0fd48a7c0e31d7a450c2498ebaa29733dc8a580492292038c11582e919da03ec880802f0fa21f4c82387f305420a9c1618095035244da67bd14b0092038c11582e902c6055c0b8914f10463fd481687d90542440467b82c31a0e124c04c84e71a09453e8a480e304560ba4815868d229a1f443e990470fe60a8415382c3012a06a48a780fb005e44da8a7d00b227e331a8a6d10119ee341c24984811a0a3d7467d514ba29237ec8a4816302ae338442a8d2499ef035c8808271006633da8a4c0d705d20b1488e510384560ba488182c519c203ec880802f0fa21f4c82387f3228f0a9c89bd03d0245440e06b822b05d24474150910319c144d61f583e90f1644ce18787b8a2633ca434a8f16a2533b0434a8eaea1234244068912918fe2e5c068816d193d44a684880a108ba44a45e9913304560ba416282a1106236fc41f816702b6337489a8d20a253032c8948291009244dc1619130a26f117489480a104560ba41508831107e44dc5fe51458e1230d28a1c647044544de0b18ba901f6055c0a28bb8a2530584894913708b945063c587b8a26f08ac17482a1106220fc050815502da33b4699913581f60512848c45d045601cc05983bf212244d4882cc7f058e441289ac22b05d244dc5cb82c7054220c4843883f0fc644d40a68bb9227f074489ec0ff028944d65cb9093226a2ea289bc3bf226e0a2464f82c7045601cc882513b861e432a89bc3bf04560fec039910d0faa0b1c6445135806a0202848d091226e2f4c89a91398386413289bc16102c62ff2848c45d212244dc5e9503985d240e4150513799ba03ec89a904d035210e4899d1331b4544d616f9133851236fa21cc22b05d20b144378439054144b601f80e100e60fd487e87d4a12311748488bfd1752038c89682c3058a2f74024913183820252897c7ff028944b607d822b05d20a84418883f02ae2ee40e88144a2571edc18783f0887308ac1748831103e1fd4843805900e600e486a8438a1234244894c2c303824132893c30f01914246059909108b910e601c8013049a049432a84390cf1424611580730faa0efc1fd47e181fe07243ed87e121da205c0c58201105f0e7c1fa83e888bb42446d480db08ba2f9c4178c91058e06b40168081220e1f7a417c82f1c45445e1748073063a1f5441d8005220f40fc1385057839206ac0178066905f445c6718151105e34a271bc41d08a920be02380db105e0b0c3fc8271006638dc8838e4101ce415a892c41d08ad20be02a80db03920ba40399125000a00cc1508e37205a20e4842831f09de148439d8e4101ce20ba892c0db224703fc890c271223f1f448058870a23b08a4018911b854244668568270a22f015406d81c905d201cc0d580fb005e09c43e887d30fae43b443187f3102e063409282030a9e44562fc85c488bb424422e5113806e08a483ac08120ea0a8222ecda91c4607240ad8d2901fe117417482c50452444640582a0a21f20fc0a2510d80e60b1411487d4a217058c71151099c82441e24a8e46a20b0fec3ea50ff8bd6088a87dc42308421dca848ce2321222f9c06b90ff02ae434c69450f387d20fac18790db8f1618443dc50d3805e03ec0e890a384e2427e3e89099a0160512848c16d1c45422e1259081903e20c2837c1af204940de0788542a067149c26850318cc200a2817c54f204f10ec2b8502581f63d62298c0df0a611f260ec87c8a03307547fc47d585d21f5280ac06f21b5403603790249fe301647f84f89819e409a7c2c07320dd16762ce859e9eb30bcc8184f4185da422a79ac503214521d627d901490e7018c86948718396427a437c2f1205d21b62498f84831701c40c5408580de0212152c07305490a8603982a0831b01c40c6419180e20642040c06f010112a603a84a888cb016c232418f80e2063a0a2c0570289129e03a84a6895701d4255408380de020a043c06f010d21ae29484d0854f01cc15344ad80ea12b2151c07305451f1e43887c6903f21c440f47f590e21fd2431c87321311f0e43987c290c321cc431484f90e6213a421c84310dd217e421886090bb217c436481d90d6217240bc86b102d1f1643a87c48f9b21d440e40138f9a004a3e5c7cb00251f1e3e380128f8b1f1400947c38f86004a033c0d500aa019a73dc0550392035c01781ab00cd20d6183871107be0b02416c1c9105920860259090900b1e1c11c47e581da3d623eec0611e8109de030827688df018c23746f98f0a1e62291c0611e6908161879050816708140598e2f1cf6148c6e58d811cae1be4606851d19e6054474b47d59f120a8228ec0db0392))) (q (ReplayFast.packedGroup 6 0xb1c0d682a120f20e7c8ae4e87858a444c01c8c589cff08ac06d82eb1cf62e5c86b822b05d60b1415090d5197d39ee06d81ad058e41d222ec43905d6019422e8d6d18e2358411582c701a20a84418903f02da39a65e387fd805a09c222ec06510aa324c6d7816d17e2034422e81571a59117601682710fa2402c89f44399ad2117470e40658166019421c8e1f1ae2393c5fa87fd1b6a39a474380d5039201c4178822b077e39ec13887d1200a411c81582a7069e1e041c48e7d81fe428a73dc0e705e208ac02c802b006639f4273809905860a84437902d0d1a42147ae84611cfd39a624a8e8c8ffb35c4727815702c634bc673802f00e207443fe8e8d01c6123c24b84831cfa3a2473f84e70c92354628385428ffb100c07181e11d0e0364178805904e21f448ab8863017e3a2a21cc065016610e470e8bf10ffa33946a88e671cda011c24784970906397c73490971cc5379e84f908e9aa3125473647fd9ada0efc07d802f0ffa36bc0d591010fa21f4c87687f3024720b40918d0986920e923fecd6d01f6055c3fe8d2c9033039c0e184e9012d10e668480e71d1e08ac174806501660efc8a380db08722f1c8968cd1008e054468d81cb06fe34f4161809909ce362401982710fa2411c1d382a68873342407391471d1e10e46a888189a7b036c073822b00b20ba403982a1207220c4816873b207e20fc842827109de000c019854509ce21c469e4d5182a2011c07391271aa1365601982709aa308ac17482a11bce20c48ad8d5090333ff402480e71032379c16184e9013134260328d09178e364c24a8d989a1336540718f291d1e019405984391e4a39ec8a48d090286124c8a64d0981c6032c174807302ee331c68484f5203139ee05b80b905d239ec88083f522cf455c3e84d099a1211f42c38cfaa2cb10742295091804e1152794c8551ac13656747806501660efc7948bc71b2644b4668816b09263652794d1471d1e10e4794804700923ff2794d0911e4b05ac792849509263ca2792cf27092e3c928b1c1c901b608ac02c82e9054241ec4188d4d22b720fc8aac0ff10e142460e480db045601648a4909120f54536683815f198d452628e8d04a28f3a3c11582e900ca21545e38d612292058c0ab81711ace334468d914d009200bc88080f905861f443e98095208e1fcc0d49146a25b08ac17491010fa2411c1539103869e0e9a83dc2e900e60a8481c902d0a4242127fed149220606ac67048198a3a342a032c81900ca387c7278e8d1ae2059c67380fb02da36d40ad8d2f02e63a240e4803f01c23ff4161809909ce122c73e4ffd85e24552032c819007e038402e80b300ca38746b6816d1b5e072406d816702e6056c6728e691a5a06ac07d82891bee089c01c8e6d1ffa39ac0f7850901920c3c737869305d63e3486c82c3104602643f984e7024a15bc72f4ffd8c56080c83d81449f1b0bac349873f1f1a4362032c2e91d1e08ac032816d1ac2059c0ad8cd1225a346c07c82a10396202a747c45d1ad12066070805d0166206470f8d711c9e3a1c02c82f100e23a2c0b6816702e636d46738e89039203747fe4e8b89ea3a3c0f78e8a9d1f13bc27b80c9061e3a3a40cc0e100ba02cc40c8e1d1ada399c02c82eb00e2037c8ad816d02ce05cc6d78ce51cd207247fec1ab0c5e218c7fe515b89ea456c0f78e6aa2b713bc27b80c9061e39ba40cc0651ad2364c1158818a25b0b141448d669033037c1448d991ace1d0c40c406580ca10e2853c30f0e6d1bd601f885501b6117411580b3225a424406d81c904560164174807310de0a8481c8833205a402440b908519da20b437a81ab01f60e7c7618203031a0fac3db90a68873215406d81c908ba08ac02c82e900e602cc21c915b017202dc07080e7185a05ac617862f22c61fb4431908710220a9c4178206a2c713d427b8c31186a1edc1cb83f0a2b702cc22e8855087207240b38151177203fc023912722a708ac1749110a24f0b0c0e1809499ef13bc27a84f309ee30c46108c3503de018c8934819858a40e221cc1c904560ba421c80e101ce2ea461681ab01f6454c40c443981b60724115805905d201cc67b8ba9035603ec83c8439073e2f74024915d22b545862fc915f828a42240c6515d839220c4419902d107e402440b9085031a080c10085f907ea30c41f587b7186a14040a28c210b2a2ee28adc2a121230b0c8484cf781b6072411582e9007e44b40ad817322b60a8415382c3058a0e7c04a809903520a246708d251c2203ec1f58cf71c1e139c704803b0ade049470bd0990fe133de1618099098e0b1406d805905d201cc2988cf71c261edc70b515b81b6072402c82e900e620c4419902d107e410c8048817210a40ac277915b035603ec101818d0bf210e48ae81ef0512384a8aec05d01920c3c0a28d530d2635428add13d198d41162778d0509ea13dc6848d0d03de449a40cc0b70172036c0e4805905d201cc1f483f307ea0804408881910c61d0427a8c350f6e30c240cc0b701720ba440c88110f9e41148ab5133a2660fa21d1c3a3071144163fb87caa12343ac04a501d807e407267bc05905d201cc27b8ff690ab1174115807301660efc84880d719ee2154882515984e200b464f51578456411c8a8c2a722370e7c1f4485599ee424406b845d04560ba442a8163193e0b1c016911a9bcf) (q (ReplayFast.packedGroup 6 0x388e03b8e23181a424c1c0814d1771388e7118d9582aa0a2c87842a3810e0bc4115807300b201941518d95198239fc6068bd307420e0440382a71772080c419902d00be4024842818f09de17e461881ed0b2a032461083030a0230d273fc08700ca388c1158f59070203ec73e828b216139f61458d329b2b0a8c043822b1b2a30347ac838101f638765dc814d175137d674b822b1eb203ec67642a380ca021c178822b00e601640d482a31bea330470e8c0d172e2f4c1d081ab054e2ea48168047210a025c1c084ef1772017c06481ed186213d42748c2c9c3b3874724c28b193d387666081a905e208ac0398059209a0b0c150902d210a3874711c28b1d2d387602e84ef019206a482682c3007e025c8398e1d09ce0bc41458dfb1d823a8c33b803d19cd387670e81ed05163afc27a8eba9c3b0a2c8774df58546021c178822b00e601646ca8c0d0742074c153902d210a0e042778bb91b53017c8734d95810e01940aa828b1ad343bc74b4ce383a6074469c42a38352021c03282a319c630345e981ab17520e045dc815117f9338e6718ca721ea0e040a78c6699c706a46b44cc183a607246e542a58352413404a8bd3008e06ac5d442a380ca0c0c06182f1045601cc02c8cc104460a8c32082a5181a30d461883a103a6140c82442a580ca05546b48ca70702319a151c065060601cc67182a51ad230341518c349ad30c8c8264ce39dca30b40aa816d21e133061928407193e41345fe42a580e6329c66082a38742074c27b9048810f01946b48e1d010e2f9c1528c9105460c046718d951b52388c6fa8e4901e64422724c2f51c920724066802d04e21f443e987d721da40d440b808104060b0c14d83430316063c3a681011c8218b42e24e73898e020a711c4011c4537d60328e1d010e0a946488d691bea2f9a734c64f0cf938be06687fc9beb338c0668e7b1bea0a147114ce3835a06bc6d4910b19c50a8e0438be7054a32440668e1d1ad238bc15188569c8f031c2a14e4581de387e3238542854735a470e808717ce0a9464880cd005a019415182709a5316fc0c842a3835a36a407781af19c606a471781d307420bcc066805500e21f44876904710c60a9c151800d058606442df8d291c3e0d0c72384951c821d3472485031c8a078c727c6410445387e203814d21e134a627783031c9213dc2818e411c8a19047ab8f7d0f750a9603280e5010e2f9c6b48e1d1b2a36a406a82a510ae38bc1808d29006200bc6fa8ce3038641ca694c0d50392015403882710fa21f5c81f900b102e080c70f91551a51390e0f783e89c3f017c0f580c909de406c17a8e49040a11748088e409b6b015488a886290af18143e88271000600147ac460587420bcc87690471b6a003415342a581aa072407281a9035641cc6718df5008e08a40188095012e09c416187d1223a411c42b82e701620bcc17a82a51c5e39241cf8185065e387c0f78e4507d61e8c302862d09d2390270fc3ef0f461edc2748e45214239026fcc1c120e536d61d081d303153656711808717ce391c24b81711c85021e0438e229ae30f740644d3d860207bc8674d2f83de1172673c229054242041264c978e6e1cd433286e890ab1c4c06440878516019603280871ce508160f5805f0409204e10180830fc740d4409408780ca021c72846f5a1f6115a298c02d035a019a091c5170245147617586930e7e1c1a22ec30f1ee510e632f86e881671994358408780ca35ec21c822b05d602cc16382a1210e1f8c419881701a201cc02c806510aa07240d682030fda1174043862709de131c28d8bfd1d7603b42a140b380ca35ec0328c9f10aa10e403280b317fa072428e86f51a6614c40738ebb09263af423e858f1d5d14c6023822b05d6016429888191d7514c602380db00e641ec1618099098e14c475f84930b163af23fcd04104051bd637a80e71d76125476046f58286147402381c901b61bd475e8c971a7a0b0c04c84e70ff236547514c978286072403982eb00b23aec8b182c30132131c2988ebf08fa161c75746f581fe147402381c901b6454c16180990ff209c401984931d46139c75d451d8a3a33b2091c7b7214d02ce03286f502461bd421c885501660b0c89c46f581c2019437a4123829e34ca059c1c905d608ac76d82a080cb01940598e1f1ae2393c64b8e691b6a07240678df917ea00b40918ce702a239f46974df9992e387c1788d711b6a06b40678e7b051237e273dc2c9222539a67278d71192e05b45fa812302c6339a22ec02d019a41d2091c1af01f600b4066822b05e209c43e887d3208e1fcc15082a7059244da059c065016610e4175845d01b6048c6b68c7104560b1c1508831207e39a406d8d6d04560bac63882c705420a246b3803721aa3662091ce7f1cf6324c01681ad0392036c1df806704e21f443e990ed0fe6048c67281511a5a03fc79b818a824703ec0914e7b85d608ac746802d1cf53a3628e8c5902d632f424b8cbe9cff036c73f8c9317e206b41448e8d006e37da746c2eb051239b46fb8227059602043ef87e3103e410c3e7824d20da4362744c15118b13a1e05c80b707d139fe06d81f11d1239fc7438b97177200d40a88ba89d1308ac06d81f105d6016473f8e891d0f059c7434e8b996a1a5465f4e8785d643d474390d7006a0a246704e8981fe072403880db172e) (ReplayFast.packedGroup 6 0x455c3e8908f04e200ac019802d005e0f447448c668387070c28d82a3077e0c4464f8dbf07f214c228dc1c305460c04178840503c211868ab87d122b10a8e11582f108c20a9c1cf83010802354c28d828504560bc423082a110ae01cc02c87fd0fa21f5c4319157102e07bc6d182a31a4a329c709485780620b24633912318fd1ff68478271005a322228dc401060207841f441c38a360bc43fe87d10456411c15082c3054e0e7c3eb881710ae36fc0e18d3919d9070e18080e5008e02540d4820107ea070c1f44cb180be07ac06448578ffa1f4480282f1205608ac82382a105860a9c1cf805900e6218c80580e5060210046a9834307d202f40e1885701f634e40a28d208387070c7f14ca7840603fc8b048579a164114349874d1a191ff68478271005600cc01783d101ca37ec83982db21d50f4614283d11c12338470a841d092e12547088e0f0afe139c229451b86020bc420281e122ce423c28d86559bf237ea28dd08f03c2101407283011c3a13bc064806307a30a1470584831c29061e080808700ca061c6c0851b0caa1ff41e887d08ffb1ff463846558202061c03280870a3631c4178822b08c2151e15082c91ace0a146bd451b9b02146c0e68d6107a21f4484782711ace00bc83981bf19a10f46178822b208e0f44153451b9b02106c6b08d7b05e208ac28d85470fa21f5c8238817213a0a9a2a3d08f050a359a28dc0e505e206a48398d67223a0b0c04a804b1b12123c6cc441b9af636041c081571a350e8e3c586110f79061e080808700ca061c07280ef0746329c6e581ad05e239ec70082851d2d0e8e66082f104560e8423082a6854732240d68da2830f040404382f1045601cc02c806519c6050c28d81d319820a8c653802d04e21f443e99005208e40d43f9902b054e060c0c3814d01061f0c6798655024a154421a841b0d2a3baa151c1d319820bc411582a320b233cc01783a304e1146e03280870202338c178822b00e6016442b8461054e0e84653802d04e21f443e987d7200a218c81a87f3102e40ac277846319e605346e581ad0106080c26386270a363b942a3874d1dda1a4c7754463a1da118a230c2f100e60164418902d207e410c8428271205613bc019802d08c21a346588f5b1969215e03280870202338c42b8e9710ae050c72482f10456423c1d1c7d1200a411c81582a70f020e8a69cc2f1045601cc02c80fb005e06ac13887d10fae43b43e18817031a080c2aa8db490af0bc4115807300b20e8442b82a7035220c48169073207e410c842908f04e240ac277803308c21a347048f5b1c15118e07d81af0f86063404181250caa118c2aa84350835338e178822b19c634e41d08857054e06a4418903f211e09c4692802d1c45338e67183811d2e03fc6f38e49850a3802711d07318cd0a8e16182db223a3802080c08700ca0404151818e9b371c9c3dc47c98a0613d46cd874d1b250a8e178822b054602dc07580e501de2e5c5e981ad03921f245dc8bfd02a2354c5d4839f01f641e23e4c1c906020bc411580ff20f20e7c3e44d4f86021f266a78bfc85470bc411582a30f9233de5dc8bfd186b05446a98ba9073e0a9c4199009105a055c5e947c997fa0bc43e48b9718622f4c0d68e7b050a2f72618cd9502c6424a3e4c40101fe074418082f1045601cc02c87c917a633dc83c839f22ba0a84161834307d207bc61890190a0613d461a874d185933de20087c901fe0744178822b054a0b0c88847c983a20c040f08d95035238740f08cf7228630b2151c2a30f920bc41458e491c4539fe32f86829c9306b46df47c9851605543e44e239cf60a1c6fd47c985e2181473d8d951c4518160d7816119d90a8e30282a30f91354e0f583011a9f10041f442a38c0a0a8c724445d8e221b9a151c05d03d60c0406484ef05e20a8c0e481d51bd2117469e85131bda37946ee8699205620ac42187070e7a37aa151c05d03d60c0406484ef007e0bc4115807300b20a8c3f6908705420b0c87547c99c920a2c73e805d06020bc4115807300b239fc3e48d211d1a07bc6a78e8f0fda1fac843885d102e0a9c150820104060e7c16183f50c5a0fac1a18ebb0f461cec3a687091aa53a3e0f78d4f018a140c27f84f51aa6350c75d874d0fca17ac2a247c9851639f402e830105e208ac03980591b7e3a3406281ef1d7e40643e4850309ea0a847618ebb05861d341a183e3192d3a36178807300b203242778e1d07ea3fea73fc28b007e39f418082f1045601cc02c81a9054a025c15182c303de0a84418902d107e421489e8d4f09ea13a475d47c981fe1f2273ec1c903a23482302c1550c093876178822b00e601643f6908722a1181630281a91cfa36560f0840506020bc411581d101fe201e88d90788c0b0784180816d1a660bc4115805903a2327c151c05d00e6413406482c309de412a080c08705e208ac039805900ca040407580e501de03cc5e38c0d17a62e5c6608c2d074206b44039079054e18141018003205a1f6c842851b010504060328101031f2f1c1458d7a8203021c178822b00e6016403282a31b2a330470e8e7f181a2f4c1d08f59100e0a9c0808203106640b48049085222a063a73fc2f11cf60a1c1458dfa9c470a1c6924e1d80ee06b487a8bd31b960e040a78d209b2b08ac7118d95181a41bc1c08e1c9b2b0bc473d8d951dd1)))) (q (q (ReplayFast.packedGroup 6 0x22aa653c2b1076922fe0388075117e329c4404c679f72134a45fc8bf175222e2481c7110e9d22fe3c58c6711560f7c3de87bb0bee1c4448188bf00e201d42e44ca78be2179c649c8cd104a236a644c3370ea9319e3c5807100ea01cc1d483bf0f7a1eec2fb87110b92240c45fc8db18ce179445f4c7f845e0aea633c07500de2ee261ac38f1efd30c603a807310653036197840a977314a42694ba980e201bc437c1fd0369215e28488418a7e0322419c6510dad20962a785ca90430c1c1d8905e903f1e2c3e0481980b2212c4238ff52036002486c480b8bd61302403c0f11c9d1ff60f180f121991f9e80587da8fc706c404047c98cca1b8a32ac5e10bd6068400b80968c0b00fc04b454786061d3428587328a630794085819e8837176479f43d18f161eea179c0810fc6080a152c11106aa067a0e1c3f7039a019a0dfc58b02fd063e1628229207102ce39b80b30e69061e336884082031a743518772813f10a42138772810f01cc17983a12091019603280870202027c0c38bf101aa03646d78e67031e0c040f088730fcd063e72b8381104a34b20c3c065030e027e080808700ca063c06a80d9013e35846c9841b060207844398d8d0906366204fc101031e033406a809f18fe327c65f849702e232f204fc101031e036406a8065013e070c0df85471bc906fe20281e1037e058c0b2914e8387027c0238101031e036406a81c3103237920e1c14d02c643c474b409f8202063c0438065013e036406a80a10146070c66e8de51b7e00bc07d822b1bd60a940d49079073e354c69090990fe2049424784830ad2375c6ee804b09ce4592152c3011bd6123c2418dd71bba208443941c381b2028405181c319da3aec18081e10146101407d822b01420a940d48806854b078420280cb2285070e18081e1050a070c07d82a510e60f440b88e110902382a230d0fb08a50f4618081e110e605c40f08405060208ac1f4839f054e3e144189043205644c422f84971e310a960ab81e1080a0c041158d4d0caa0fa20e1c1e1060234144398cfb090205c4683409f8202063c06c80d5010e08ac04f80a300b2070c6e58cdd1bca0e8407d802f054e20c482187c7082640ac22f868d06fe37720e1c101031e036404f80a3010e01940e182a519da03ec0178e97045601641d082a71062410c3e3902b0826117c346837f1d5d0a960ab80a301b2070c04f82a501f600bc1e88e491dd61184025848f1da111860e080a30196025404b82c309ce339c33b8ed087a308ac02c83a1054e20c482187c7070240ac209845f0d1a350c1bfc50708dd0a966798381198d070e77283811a9a055c75d418f80ca063c080808700ca070c1e882a506fe2e5c0678bd317fa05446188bb886ff0a2c0b08604854b0f442988bfd008e045c0a88bb902c62f4c06e8c2d01fe0c04200828517ba08ac05080a301960dfc1529079073e1ff2152c1a9054a025c16184e70542305c418803d103e1182298c0cb0a620a2c6df80dd1d76151e02388188a6306fc29843d18456028c1e8854721262e5c0678bd31b2a33da2a3c28b0a8e181664f80cf1b7d151e1458155193e18146ca8d3287a30284051854717521f241e88bfd014602843e48bd301ba30b407d822b20f20e7c1808401186a2ee43fec3eb0f46443c05280a3019620c443382a105860d0c39d874d22891f265fe81e101f6055c5dc822b1a9e19561cf880b054d151e06580a30a8e0a2c180822b0caa07ac6df80dd1d760814439901d05860a84437883320120cbc1f4839f105a343434c8cfa8cab027c05180cb1b7e037475d82871bf634cc01f822b01fe33b401c8655106243f415046558456016482187c72056104c3468f532251151e29881a91b2a0a2c0aa8d328a630784202803f044609362f580968387093404380650a622ff40a881c28a630a2c74b814f21dd09360438065049a37d4043822b00ca09341458c0d204a2ea2126c24d213609345fe81551ad10936126828b07a32ea40d58bd2849b055c14581c3981a0e045dc410180ca04040e1824d07a2394228dc71d0f71118e2a785c487a335b41e88ce502a234b407f81d1050a379c6fb446183520254161836904950f4601782710fa243b46b690d31a5a055c6a98daf073e20b2151c063019109360808e510202021c0e180651ada395c1268c93005a09c43e987f3206a074c02c807105ee1f444319005070234b41428df7044e4364231815119c9093672b8d6d01ca0bdc0e983811a5a017c0388059050a37dc73682270062423c3e887d3200a218c3e690d909de1a3434986951cde398c18180c903be07b46d78e6b09ea399c3a68f5d1cbe19dc12682c306860fd4033905703523f8c67241c3820201945f8818785163942080c08700ca04040c381c3054631c401682f1045609c43e890470a8d0a8e0e18d7b01ca0c041788401050a359c84782a30fa2071c8ab42a386020bc40398059223a423c16187d10686218c8ab87c903de365a0e1c1c303aa07240e3830105e208ac1e882a31cfa31fc6f4802d04e21f44802904720560a9c1cf83f30f6e37b434c85951bb90a8e1e882a30386071c18082f1080a11821e8c2a303860f4432a80e503aa07241808e7d1bd2017c6588d3d0a26379423e8ddc87a307240e3830105e2423c3e89157080a36fa151c1c303a2071c18082f10802) (q (ReplayFast.packedGroup 6 0x174031805f176e072c07c806117ca030405f80bd1bf60be417882f705d630ac5f78c0b17e61edc200862507de16fc1d89157178921de02e806300ea01c443b8c21178a176c5e048518a5a214423d8479208a1e5c486517f844e45c2428c47d08f6147c2928519018202f4030805d232630148cd8bed10a218943a787b717970e04609485188f611f402e8479187a05ac5d8919b232621440b8919890a3072c2df80f922ae05145e587fb0bb621448d28c32a17f1e248bf44a7a17e129a8d2c419094d3fe60e88ff8978302f400e85f303412e7e2a78570973b1e2c8c6488f911e228412388fa971f2e345cf8b89035a2e725c6cb8d171e06bc5e04b8d836206ac5c651a3848e19fa8d0d19517f5467e031805d17f611ec602519d80c601745d8847b174d466e031805f00ba2efc23d8bb6a333018c02e8bd708f62f428cbc3472175465623e84891d41464e031805d23263c8c24a8c26a32711f423d8c3ea3231e1c88a518f8b761e628c3c0c1017a018c02f91870c494636031805f0ab216828c5c77d23131bcc3d451878abe16828c2c4751831460e06080b50bca150a8c0c3cb1f7945fe03180610e2e1aca8bec4831aa945ee2f98452a2f30f7c20751778f061e6a8bac2651a7334e41b9517380c6018432e86b0a2e30bac7f8516f844e45b617c90d8a2d73dec23751698a2a11ba8b3c7230cca1aaa8b1c0bb01721edc39c516189c2457e20f84bc8bb317640d3515d8b8206428adc05703b21fb28acc561085a1dca8abc1d101fe06ac8af51558ee6454e28886db22a310b425f514f830a171a8a6c07f037145263c18798a28f1c5c8a2c7890f71450e3bc8790a27f1b0c1f6513d8ebe19f289cc441226f194433c51318eb615ca896c43d0d8e19e2894c67b0eb21e4a893c1e11c21448e87e875f0da144763bb87908adb1d7c2b6867ca22b0e643cd51138cba1a0a888c6bb2217193c33c4d4f8d0a1a0c0288d4e920f241c1b4510986b204bc1bc50fd8bf6171287ac6ef21e3194c36850ef81260b82873c3cb07f5435e025809c980f3ab460384771d71435612c837aa1a717dc31a50cd9ca6328c1638e74a1771e0432987649fb31e247ec50b1877e1eea856c34f21470f4c7c250a18a4e1d1284fc64f0ec942762948630a137087c2085099888619e284bc33d0ead424e37687aaa1031c3c3a84cd588621a1a664ccd5199206b4628507b823e0da283cc77b0f2541d61a38368a0df21743f6506d8936127c7ff505f8ca219ea82cc5ab19a1415e25086d0a093128436b50458b763dda81cc65d0ee53fde1a78f8499af0d3c81c4c798abe186c2ef4c6b98d63fdc66b81af18f131ae6358d5aa0830a1c2085039830a0e9a818c5fb0b8d40961e083faa03b16ac2ae4c73836206ac639501986221d22808c6c30f213ff638887549ff71e1c665c5bb0f3931ae66581b118d53fde0d581ad18a5170e2e1864d0ec93f8e37d8fdc9f0b0a741d2423b847608f43b94f7380e60ba43f64f5b89f2106423290bf09593d6602c82270f853d5e27e84190d3211927a9c4bf0bca1312794c07509f6218a792c2f703b6406a776c3911dd304dc1bd4ee58c52181a76dc0e505ae0262761c1e70762067a75fc0ef1c013af60778e8f83c60322746cea709123b12744c2fd05aa39f611782b89cf71de43c94e738d7a1e4a737c5610b2610a43b94e5f80be397a736c6510cf939ae29182909ccf153c2b94e6386320fe270ac7871c29397e03185a29caf14543dc438d81e2038c62d4385870a1d741c64e4f858a0a7a724c6a704ed388e0e880ff031538562db87989c27153c7a54807819a00b440386410a8606a47394e11860e0322707c6e51f291fde3fb81249c1703e407f8c449c1304440d34e0183c203226fdc0571fed37e6856829e9bef0b1c6fac22b053d20260e8910f1012062a6f6c051005137ae11482c9053d37a605d80b90f6e1cd26f3c335011a0b823f4c2e9063a1fa414f4d698a1a35a26f2c1e707620c1c1f44ddd87623e8a6ebc07f09ad372e3698dbf877e0a641da4db58eb21ea22d8c5b108a536be07280989b47145c7b34d998b7a1e826cbc64f0cf5365619784109b270e643d04d8d82660dd26c4c25906e5360609d839106e9359e082819e920b1bc43d548819ace22042dd89049adb0c1c1f84d69884a11ba6b3c881120a1e1c44087991209358612382d088b31d8433e445188a2006c22c4d5381ce02626a7c41f08a535363cc87670d09350e1a383669a731dbc34449078ec219e2473c3c5075123361c8837a910322044838777119a239c699c5af0f2934b619e87509a4b15642c14d2184c20dea68dc34707960e22466c881120e1ddc466879488431db4342868300a2108422948cd8b5a17a44664d0d85620eea685c6c30f25341e37886d499f7197c37142198432103267bc5ab19c133ce1a2836899db198c0144ce780e201d4672c5fb0b91338e0388075104933863bb879499bb0cf42084cd18ae61d6c3ca4cc78cc640c2660c327217532fe38f80c899270c6416748b9861e1cca440c8811172239a480c11f036d236e3c587bc917f09841b948b980e201d42f085e9192522ae15886e4910322fc480878b00e201d403986d50dae1bb43af87bb0b9622ac46d88b90bce220265ec65f0d0922065d48880996b186c3de48ab80e201cc1df83a907be) (ReplayFast.packedGroup 6 0x540e0809700c6017427484eb1846121460a41c180ba018c02f80a1172a169c08b81c102ed028602e806300be2edc07c80a1178a074470b88d6814300d402e806300be2edc07c806117ca02f400e81a1034e06a409287f10fea402c3ef8381028a302c05083b101022f6c5f748d38b4e018c02f85e30b46182c82288c9919216bc46948d7806a06bc0924813804200542f48bac82d706c4409402d80c6017475a802d11ae3a845d2816b174d2e9602e8bb102d62e925d8c05d08ea05ac5d84ea191ae00b4031805d1d413abe031805d217e3abc60a50bf9a0630742388c389d5f308c2438c289d4323c45fd4bdb858e0b245f9828517b535e603180610f1a1ac25dac05f00ba2ed42388bba9a0711ec8c24cff88e230725fecbb508ea2efa46bcbfd091e235c0168eb500c630ac031816b1a051fe63fc827099fb1f441384cf98596021267acefd092a3c025fec063005a235c7508eb502d633d246bc02d00c630ac75a802d08ee120c0b58cf88aff190c2a1402d9d6a030405a8021002a235c01684530afe2ff423e84830b6234425fec05d00420054229857f018202d48ce8bab0b6316c42a1402d805a3ad40b58bfd11ae33f424184e51a2133f602e84e517552ff646b805d08fa11ec5d848d780c6017446b8bfd19fa33fc5d34ceb90be180a5fec02d02d63ad25e1c29d1e6d2e8e37983cb1fb9235e75a88778c86030405a86b2805b3ad40168063004200542bd84530bd613942f284df17822e8c43b8ceb1d623abc6bc85c102ca235c3168dbc9747017401080150af6114c2f28bc109be13942f58bff17462ff45e185c102ca235c3168bcc90ef008400a8eb50af6114c272847d10ed40ae3b585a49e1b3c345fd848d1d413c36240847317f13ad601685f71cbd357e06b82eb185f218c6fd87d1000609c2613c47f09163052601c47d1d892e762498eb08c7f018c02e8c41184d18e631c8eff092e3c0231cc48d1739129e23b848309023c3a016c63f005a129c31c8c2f08fa11dc2408c031e1a18ec7834d1584563fc2680c24706d93106240848308fa3caa617c4a70c72018c5d7802d094e18e431d8c2e98770bc48154c2f80c63c7c24b8f228c73129c031805d0c723e3c614806300ba309e7c78c3d00c601747c784791871300e01080150b022eb62f5845291cb30a42398c1c91c323846124639805a129c31d8e5e894f00b431f805d094e18e431e816b180518e6253863f00ba23945d68c3f0c7200b25d6c05d08f605ac5ff48e5894e18fc031805d02d62fea43bc4831d8d129e31f802d0c72018c253816b1d69129e23e84830c863cb2016cc41208a23b401685a7094e3f2c47244a7805a310431f84a7208a21da478cc0508ea2fe243bc8ed00ba05ac5d68c04894f018c010801502d630ac2bf8c2708ad00b60168c41208a23b485f88e50d8223c2016c02d18824114476805d119216b443b84a711c3306c23a8c3c894f310482288ed119216b402e8877187600b40318021002a114c2538f8f0f2d129e263805d018202d42a484d9185e018402e8beb187a129c34a88e490ef310482288ed119216b401684830f2d00b6620904511da18fc031805d10ee238446485ad005a309477f8b9d891e3c82016c06300ba05940b58bfb232a00b2470c63f0afa21dc031805d11c2309460a848b11e1238643b80c1016a018c4708eff09123c6c2f7854291c3125c478487798824114476863f1a022e744708519208a23b4031805d119216b468a806300ba05ac43b4b9d98824114476863f00c601745ce88c90b5a357c0b58165005a2fea6afd04511da018c7908d5f0d8223925cecc410c7e41144768d0111c315fc22488e10d8e23c6620904511da2e741f688f09a03030405a806300ba008400a854308a615fc88f8d01175e308a88fc0c1016a150c010801508a615fc031805d1a2b2ebc6124d0180c601744364baf975e124c24a8f20975f3c6c24b8f1c8c7f018c02e863f174e2ebc67e8cff892a340a5d7c63f188201740318ba71a02340c24b8cff0c7a41144768bad8d822eb231fc0c1016a18fc23e8477090612046898d1119f2345431e86b29743447c847463fa08a01740308ba1175e310431f88ed17621a545d6c6c711ca309c470463f80be017431f85b902ed18fe31f8641175a11e45d54c418c4e0fbc6208630a30f212442387ff2036001c0a24c418c4e411406080bd00c6017c2d385af0b52234c2d18b9d0bc6189260fcc4108ea307a8c1c65d0d0923ce36086c711e545ce3b687670b413e260388f88a17f1e348c64d5f818202d40318f1f1e36152485f878d230d1ace2728542894f106427c80c1017a1a3485f86250b7e129c23246af8d661d9c3574c6f98de125c698c4811d6d31be75984831d9530ae615848f08ee3ada615cea109063aaa428c4771d4900b606080b500c6017c7588d311b7a150c06a88511af203fc43887ff0fae09c40168033193a139c7504851818202d42a1918317810fbe031805d10a20fbc43bcbfb092a3ada297c52f1abe06bc63e452f836206ac63743ef87de21442978877092a124c031805f1a963c846818171005e03e48908de2984f1e348b948c38eee1ea243bc3ef092a124c428806302d63c821f7c525208a0fbc2d785a9118617bc46943ef8a4a214402e8063184e21dc28f852f184a05ac0b88ba717a2))) (q (ReplayFast.packedGroup 6 0xb408b805f00ba05dc43f80a10d6600b4324811700be01740bb863f090211dc06080b50a86018429084e5080638e41c08ed48d67028431f802d0d661f7c43f80c1016a150c2f79045119216a42d688ec8fbf045c02f805d02ed1ace016811700be017435981768fb7036c6fd46b3814218fc02e806117d61924359840307023042359c0c1016a21fc29085428c93017432486b3233e2ffa359c05d0c92028447884e50d6509be01a806f01f2072c1cd80cf0fbe1f6c3e3826f10c5213e88787de8d67030405a86b29027150c403c5e908a51fce06080b509ce1ace40985428c93028406080b500c611f424186b3019a03546158c6f1d8e328c6e284e70c92150a359c02d005e09c4050848308fa00b401780c1017e02d4031806100be014c00f87d10fa6213c81a8c2b18de389c69b8ec70d66192407c8543098e13642738ec1194613e420c84a9010a1fd436582c30576394a359c02d022e017c02e81748cab072c0e0c0f9028904960ec81448143018c05081c11856195405080630382049406080b51d6e125475886490d651956050806318de070609280a100c619545d281c11d06125c74241c1974a2e54092802d0142201c03180c1016a07043f94807974e035c06080bd016a018c0308053175e2ec45e28879092e38fc78c82eb22021f443e9903507023b842018807175a3c8a43cc0d7018202f405a806300c2014c71e88791e2e0bac88084030fa21f4c81a8807175a3c7a5e2c021002a13647a88bb78bc6114a5d8ccbb092e32e25d6c1d91e512e9e031805f1a8e125c6a54ba582e204925cac1250142018c0b8863891a70c641ff487f8c82397a43cc06300c2017c6a38e3d07023b7a400ccf50912123c78e465580c6030405a865502e21fce70f8bae8fc30a143424655880e148605e80b50be643fa0e0cbaf09ce18e2092c0a1005a018c0e08dbd0a4236cc09286551bc6018c06080b5092e12546f0857f1bbd195603187e11bc50496031805f1a3e03e40308da7005e014c010801518fa01bc06688010caa1f7c04184c7050a368484782270fa61f143f98433024a37542b484528cab018c63e80cd0ca920060318c7d00be347c0308da7005e06a4297880107023722400c01d017a067c1cf80631d8636b440082c9050a3682400c06100c6369c11582f1019a446414f4521805a018c02f81c11a3e01846d380a1017a007488082eb0fa2411c1c08dc90a4206a44008c7d0a5e3b0c0cf8dad073e37da400c02d0142070403185210352017c68f80611b4e44041c087d90f9e0bac06b80b5002a025416183fb06391f8624a848f1bbe139c6ea452180c6017c68f80f900c2369c88087d30fe640d406b802f024a15a42908ddf0fc237542478de28fc3018c010801508a6131c273808318f9148603184951bc507060e083ef014212543f0802d01aa00bc290880087df189c1f7480180c6017c6a541c183820284016805f00c635143fcc0f901aa00bc89047e18382028401680d5017a02d40318061003a00540d481b103561f8471d8cb71b1e02540cf82c3073e1fe483982d71c1a3994847822705e237e23fcc01d017a067c1cf805f00c635140308e3b1d021fe488083810fa23b748238ec31bea39923f0c02d0352028424a87e10362018c4008cba902b15ec2294801816a005404b80bd003a17940d047f980c6007417582f705e239e47618e4c8fc306ac0318d908a43072c3fc424d87de21fa0e0c1c10396017c03181cf1a920284016863b00be018c06a802f018202d42a184c71a96123c69d827109ce1f4c632903507350706050802d01aa00bc06080bd016a018c00e81c10a86131c126851f0be6179427281a10a5e148424787e10fbe0e6c65d47e181aa195601791068a4302fc05e806300be32bc69d8d8707361f841c08ece8a3f030405a84e90a85093606080b50a860284031802d00c2093464784e71c6a123c71f424d80be018c0308d2701f2030405a8543098e00bc1cd87df107e21c20e0c0a1005a035401781c1220e20520e0c6270142035410180bd03520074031802d038214bc2f081a0838306a405a801504990286031805d005a2fec0508c2503822f4428f85210c86308a290c62700ba018c02f8bb7039603e40a2883f102a02f405a80dd040606a40d881ab172a19545e2451f80ba018c02f8bb7005a2fec0e08bd1039603e40a2883f102a20043e787fb174a308c06e83ef040606a40d8851f17290fbe31683ee8a3f037402e806300be2edc0e580f9028a20043e787ff00c22f9405a8053002a0254161851f17de234c16b852d0a422fcc43c82eb0fd5147e06e805d00c6017c5db81cb01f2051441f88150ff640b40308be5017a007403982f1045637ec14f851f073e080c0cf81ab17892e9602e806317a2030405a85430a921cec2f98ba5006a00ec5ca84e718292e96263903500ba018c02f8bb701f201845f2805307362e542738c1509ba234c6108bef082e1fd2469c0b5002a0254161806100c601745f282d717e60bac06d831e873706c41cd47f580e608ac3e247f1806a0e6e06780828383018c02e80a102e23092050c05d00c602f405a8021002a02842b485a90ade16b460a845303821fc42f58223073623b23f8c05d00be169c08b8176838302842b48021002a018c02e856f22f63052050c05d00c6234c0508b95016a) (q (ReplayFast.packedGroup 6 0x2d3a657c6d514761bc451b4c8f889a099c3444c858d864472641c76106d131f64c3811f164131d63798fdc98df01441724c65847e0db25acc8331696341c5a74b5596b22d245ab913f16a9310641986d715fa259c3b0907a98671bb43a84c2d8d822d1a615c11f06d9308612e86888db31bec32986d8983f07f460bc3c507f52fbe2d58bef0ae52ff612e868a97ef20cc5888d0716192fd62d5901097e711047364bf184ba1a125f7c75f0dad2fb612e82e497d7047c2bb4be98d8a44e25f3c1fd17cb14b431b41b383fa06ca5f1c3090ea12f863df87bd0f121fca5efc7830f792f760fe8ab897b707741114bd984b60b925ebc33105c92f56507883314252f4e1df840e97a315cc5e7c76306d12f2e6708984978f1b5c3b086510756279a5e2ca4d1492341c5224bc183fa18da179c0cf05e5021e0e980868fab01cc3ea4bbf8d7239ea5dec43d22212eee02c8f24976b13d4772440781de101a359c5190d65235e07d88d6976700dc67c46398906340a253c4a70c712ec63789122975f07548ae4bad86023afa404c0ff10112e9e06d8f40974b076c79a487580b621d216cc1e905b102160f48084873700d41cd4b9b8d6e365a5ccc30d1c912e5e0f7912a972b0e3c6904b9386aa0ed22ecc1e90bb1106e0f4841a971b1b747d24b8b860a3d1a479c04904d523c646488a891db1d7c2e548c980e201cc832488f8a2e220e18480c890ff194c36b487b8ed60ed243cc6ed203121de361879690db0e648bb484f8f0a4452414c3df0f75205622b87fb8bde1152203c4070445070e3b786b0805f00bc0e147f986aa0eda3fac2c520ed1fce28883090dbe1cca3f8c51703de1edc31247e38f16157c30d859a8fbf01340a047db9d823b343678e528f8b110c736473181e603bc325472f8d8a1afc3648b648d6711f4400463f8c7e3e3a16ac3bb05aa3e72324c63f187221b461e463f98822eba302cb1708862b9a2ecc1130bb116c607086048aff245448c8443122d152e3b990fb0a4319a401444e18b561e4222fc3bb07e50fbe11a854a85b3143c2ed862484df19ac25986e2849b1e3435541bb83d60fc20b5c22d04ed033639780c70e6102fe15882de8143084c2064083a1120642016c3470ec9007e34c916c802b017c050801f002a00b424084831aad00b602f805d177a11fc5df401580be017400f8649014200540168171176500b6241805f02e2348a00ac0bf003e028400a847708fa120c016805f010613946a0408380be3552016c48308fa017c06080b50a86355200ac0bf003e028406080b5004200540168543102a020a016c02d003e017c02e80cd171606c405f80a10be609345dd84e517f9033602e801f00be0284066805d00be1fcc5fe40bf8c86017c00f805d017e03368cd8bba817f028400f805f08fa45f2041c05f176a11dc23e8d3e80a706ec04b403b88021d5a00fc5210b72028401686490a42020c00f803b00a611ec0b885a70b7646641f7879711d9014e43b817101f2018402e8c2d17d22f5427c841903960514401884d08ca1a5461c403b803e14840108015102a148400f803b010619240b8802d01f2017426384e1017e03345ea81cb00a50336016803501061484324817101a646640e583ef02d502fe04180a100ba2e6423d8b9a810b176c0d0403b89b2021200fc0830a4219240b8802d01f2028406080b500ba16c400f80cd0396190c2a184c709ba00ec5c980538362213c3f8403b818202d42a184dd098e072c07c805d007611d431f903507362e6a00fc0a10a42020c2d8857f08be19240b8802d00c2017400f805309f202fc5f18381181102fe02e847517ae11d402e8bf708ea03e4030805d017e2f84176851e817f01745e5405380ba1f7a00fc0a10a42020c2d8857f08be19240b8802d01f202fc030805d00a6007c1378bd317ce305c5fa81cb082a00ec06d863f200640d43e287f5044e2fc45ee82d91bba0ae45e3839f0356388a16cc2c305b21f8c5cb451f83961f6a137c0a1083213e43248521010616c40b8802d018202d402e851f0c86150c263826f0be6179423a8bc1171a16ec29085a70f2e220a137c06100ba014c5f18bcf04de2e4a28fc6430a3d15fe359807500ba15fc26e87df982e11d4619457f818202d42bf46b380de01745c98475173518fe3fd81448b63020c757445f8106148432480a1005a3abc02e845f0e9a307c03080630d5e0e7402e80f900c2014c199828507261a2c2d88bed183a2f7c34c84150076089c43d882922dd16c602e847511e6223c5ec445f818202d42dc8548819b01745e7847517ad020e290864902e2028423b84830c7e1acc04187f31bb5020e35980a109061484324817100c236ac35980a1005a00bc290864901f2020c2418171190a117c1428da481071acc31f85210c9205c4050802d0fbe020c06680d718e9020e04284c702e203e406080b510f244043e8900b024a020c3fc8c830e7618f42a44085818202d401080150b61020e88087d3206a00bc041808490f3120c6db47f98906440417587d90f9e0c7c6428083858644041c087d3206a120c017801f01060b1c0d78d651ba637746d847df8d66028424184770a4219240b88dda8d671fe4016463f814200b4290864902e21fe423e84831bdd117e113806f019a423c3e8900b200a3d640a2845f015a4362290c0a10c7e) (ReplayFast.packedGroup 6 0x16dc14c85e509322f2a79ac505097d3c5e2af8a6897ab1d5c3a8850521bd2f2e19b8bd5179620cc5018ebf888638362688d498a321d5a5e5c337146a174661986d48b6f0a642f28ec10bce12642db85d1228e2f2c6a488331c1a2c745df8b129c1b20cc71c91470fc620cc6688bbf1c191f8e2d387e29a93451c5e58ebf1616157c3c58d491e693afe75f887f16113afe43f8cbb12e52f2e75f8bcb10663b0e5df8a3c8ba31e0c5ef87b9075a17448aa4bcb946a21fc51945b78532179476084990abe2f2c761883315862c7c7a08b1d0b6e2c0421e8f169e831ddc3ca87930b4e1ae42cd878d16253b0e585887f16121b5c36a878d0c9a1d64376859b1b66169c3ca8b0e9797157c76182a90532179476085e709323d047a38bca9e3f047c5e7cbcf0ae92f2e78f88331eb2110c2bb811f1796260a7accae91e4a252a7a0c55f1d860aa414c85e51d82179c24c8f411e8f169c2cd85a30ed606ec2ea83b69e833c7c79acf351e822dac79289749e831b5c3af90269e6b2b844a38f25823e3342761c5e51d823b0c2e88f1f8f0e3c662dd859a9e2f14942684ee583fa149431b4ec38bc212642f282991d7e2f547608ec3145633dc5234ec38daa1b5c41986ed0c9a194c1268a329d83109428684be9d7f28e44198a449d6b097416f4eaf883e308236cc6d909c63932741c87b0f793a067418e809d4317ec746c3cb1f8d3a163768ff29d07079c0f5902b07753a061da83b90ed607942d24e79877639961da81e70341397e1f883b49c9b0ccc1704e4981220b8271fc07100de2402324c5110c9137d605b8df49c7b1e2c3b9490d817202ec4864e35818a0fc26fac1a1017600942624d378b5e1572683c14b0b451b662f986d89a070d1c1b540c1804203025e2c56100512d565a385a70f1a2c6e2cd876d04992bd60c0882494f71dfc531c3cb0f55082610480c893d3352c51740c1818213124b2cd4b144d24d666087548db3179436c829909322bd449a896514c62f144f44a698f1a166a4f4c83313d22d5468388ed030a2a02531c96517de41c47ca829909322f1441989e911da1b5436b86ef0c9a2f8c69b818512e527a65868977163629f24b2c299093225945e28833166a341c59c496597de41c47ca829909322f144198b350daa1b5c377864d17c62cc249ac5e50db227a414c8a6912ca298c4c2893507a6340a531c299178a298a2dbc5b70f0e166a531cddb14c637d453d4a73888215d24b2cbef12ca0a6468183bf103d25964b28bef0532376c5318a890a9e047c2b985ab21b629ca534c5e50db229a44f44ddb830a419257acbef0ea21d3c17e8505121929a6534895f15ea351e08f906897df1444184890c91db23b436b49e98bca1b645e289e897c71e2435a4bc5978a0b0406384c517c310b45f04bc785fa2f8a5e2c23d045e1a124f4c29909322f544f48833178e279c50e8185124d27a64f48a2112562c6e0c2882492cb1e0c5ef87b9060e1444486c2c1004e131236cc2a91a8e1794822896517de0a6424c890d0db22c6c5e286d70eb22cf25e2cb1f16f31ddc59ec6c90f252c6e58e8d0716491b6659e8f950532126458d8b230db2376c58a49898b72166a486cbc50552351c2f2904512ca2fbc59e8299093224344c48b790dae19343af85ad1c692de66c88b789c771af41f64b799f2a32146ed8b78990b1de473949899b2232ec4c4490d855a0a6424c890d1c72341c36b898b0c9a1d7c3b0811f190938e665d89829bb719741264b338eda1d9c2cd490d9f2a12645c08b871686261c2a7811f0db22dec2b985a7121a197464785a302921e345998028978b17946a3896517de0a6424c8bc5142628646838a14978b126414c8d47208a17944b28bef178a376c71c86d70eb216b47eb4e399b22292a71ac5711c3f10c43414ddb89320a645f78bc5148e36462d68ce099f3079408581a099ab08fc3444caf8ec615ca599c42b166532161b5857517ef08fc66a4bef8f162fba5fac96b203a260a5f7c7b90a221fcc262865d085636425f0c41f0d052e0e80e8a1296b30f7c5f04965a08a351c2f284991c3e0a642f5896496ab20cc683897a9683399c59a4b3d8a221cd2599cd490ae525966578b3317ee2d6459e8b4112ca2ec4419897a92cb341c4b24b41823e2fbc67c4b3d9066376c5b84b3396662c6c58f8b1d227e2c2a599cb55167a2ccc4c2898317ea25d2599c11f170616ac7338b41190a2cca5c1cb851a962cfa59ecb3d170532be6578a47148a28d45218a2b14262fd63bb8bf49c473eec4a84e1f97c2450428887b3098a10ac2168d909c2f06041db4e0d823e25f26fcc1fd037137de32786b70cf12cf66a58b3c9beb11046f1c11f1bc3153c2ba4ddf865e2fb26edcd4b166937562a78dc98c9e0f661a383d89b5b36b458d4db78a460a3a6d9c7850d5536c6144828b05c936b63798b129b571bc437d8b149b4f00a41ae8da58ac61dca6d0c7830a35192619987528c7f18fc3244d879b0e2d5a6c8c7731b1f0eb43de4d878bf62cfa6b2c5fb2301352e2a790fc9a93169c2cd4d47866634fa6a2ce8d180135062a790309a7f136c3ab4d3b8a221d5269bc8330daa29f43778a789a4f0cd41724d238dde2c62461c6f1118532be4198cae9a3f0cbc1724d039a1224d267cc83316e6341c5b74cf592f232ee08f90749973047c2b94cb7a03a))))) (q (q (q (ReplayFast.packedGroup 6 0x126462089530afe25445f084bf0a0a1444679457f8932255462089531d823fcc37686af04da34b44a7893a8077409c0f9807d007626e4561807f09322c2c21e84d48077409c03e893d03e61264760857f13f224646208c671eb200ec7dcce4d1fe500ee24c8b0f157e2c2403f87850baa134c3cd83b90a3200ea7acc4991882319c7ac82471fe61bb47dc807f09a6244c1694fb99d822b045638db3202245427accec1161e2c2454b90111f71319e7608499136a26f44db8ff30f0a1bb43a790890d5527e64c689f9141e2f4603f8ff30dda319a2bfc57f12321ddc5e88f5900fe443e26a90ff8f2a122c3c94f59a23e2afa5e8cc41136a26dc7f986ed0d5e2f44696899e97a309b44a7c3471f41246656489bf162201fc1238ff309a60b4c37689138a320c443a9457f93f2283c328912c80fb179c76081f300fa244c2bf894b1236246481389749233091c2218919130619f43af864f0ae225f42d386f8923319fc35c867d12fa1d7c7ac85708aff409c0f985e700fa244c760849921fe244c24c857f1232253c845897b12f231044278972929f251c4a78bd10ca2091c2b690e1868e438248ccec109322464845897b127e25e4620901112e63ee625f8785085a1aac4a4c6ed14f524667608499129a251c4a790111fe6310425f86ed129210b46d9457f8932245448c857f1f7143fe2f3910f21fd44864a3911f848e350a887d11f211625ec620910f1eb225ca88fc947048e340488791158ade39b287fc5e7122a419c48c49139d8212644988913125643fc5f084bf0a0a14446798c41125143fe24c892b123e249c845c4431066135416487c480fb07cc03e8cbb211542fe03f843b09a9422e24c90270fc540e619e85d099e7460c35782790ea501f603e893d023e175467983ba97a3126481c8c411a022b845e88adaa11310b479a50399a022b8a03ec07d204f2f848134fc78f1a40e2620c6530df61b4203ec93d1d82126403e85d507720eec1df876b0ede3f1c620906788863ee27e3ca3b14723f8c3bf8a33212636ca7dccff30dda3ee42684bc78f3609fc3a8407d927a3b041cf84990baa0ee41dd83bf0ed61dbc5e38c4100fa20ca5e3ca3b0eee3f8c5198bc70f5539363768d2c988328248448ff3178f1bb4355407d88863fcc17a84d50f8a01fc03e8229211637aa4cbc6290aed24f60f99011097e009c43dcbc705750b4603f82d08fc7265c51a8a03088616de03f84d483f3012404b41f38bca179c2db915d03e617541dc81f90fc6368425f80211982032483382e08fc7457488f83f083f302dc06284bf0036025c72641f3927a17942f385b71d8207cc8a38e831e8e0efc2f087e3142e255c54f81f916091f8e43d914315321de43f1879490f727b44908fbb141907ce49e85e50bce16dc8ae91551d82447c0f98b1f10f62c720f9c5e50bce24f42db911f22ba455476081f312b221ec4ab41f38bca179c49e85b7223e42fc0f98a9f03f2178458241f38bce45748aa8ec103e62a8443dc77710f61e520f9c5e103e5232e37688c786221d420f9c5e70e76126489f81f283f307f488a83ff068a0c4487f836683e707cc1a28367047e0b7c18883f907fe07f41e58b0683e70b0c1da83bf07f244541fd8b07118e232c6208afd1f8e07cc0fc82e91fe6140c7f450bf93da286474085e114193a060fe90e692830ccc16f493d8bca179c7608e810bc224f44a09075023e260c3f1855ca0b30c4416f4941a0b2291249ec5e71d0217847a39147224242fc4a1893d128245ee2d58fcaa2db1bb48a050bf8b6e179c7408e830bc244841df9147227e42fc8a1c3f906220b7c891c23f1a8542fe85f892ea24316dc2f28499227e32ec890901d22453c5e35c914290f7169c43d4e818bc217942f385b7223e3c5a43dce810b360fc443d4f17a27e3c5a8aec0b9018e0c9c25f82e10036025a88fc337223d45563b885dd077544fe1998eb4a2571bec53d511583fa0eec1da8181077e21bc1fe807706220b8278bc5b70bca3b042f38499222a3c5c5a4896b15a628ac883c4431e3d3c5e78b8b4d220e2b5a78bd12b12ce249488785a7177e3c5c4b4512ba246047c1b68369047e0d1417183bb00ee06044805123944e441c4fe51158bca179c24c911522462dac5c28a4515d2260c55b811f088613442bb86292301448e2d59123221e24aa891c5ab1d7e338452351158b6e17942f38499203a44544bc91071299445688a8aaf220e2a4a88ac1fd2242047c0d981b9030201dc1dc82e1077e4452890ca39140e441e22184d5220e39b288fc2df05c21d5c12d911981ce025a88ac31107f9443e3ca875b0eee1e5c79e85710cee25ea883c23f220301dc17150ff847e0b7a85fc927177e24a2844c9ff140240c637d8ff297a31be42d38bd08b6f179481885b6a0b3407451550318666174425f842d1a9d409e25f90118a0a3e96288874e9f1f0efc1fc4ebf823e4162706c23f06cd34ee14b8bd58b620b925e5cbe1097d17462828d3a8b6f16dc19b8f4717aa12642f28ebf0ba216dc7a38bcb066e3e3c58f8b1d15861ddc70683470f2619dc1b34f8f853212644194bd5909e2f5275fc5d10b6e2f2c19b82990bca179c24c88331d7e32ec4a545d19796179c2e88b0b197625d22e8c5b7053217427acc5a71e2d174619b84990ba13d1e1ef87bd0baa3d063b58f989797) (q (ReplayFast.packedGroup 6 0x246e3639078901b198c12986849013198c12a86848fc701fc43746d98f1a1dca324c04f08a907ce6708f3d048e2742060c23f20b20fe201dc03b1f8a43c40f980c114262c2c36c85fda23e26e2060c03b1f8a19248ae86490bfa07cc01d80c10f4b1e148c740c1a022030424c90c70dda1f8c5ef871f07ce1e923f1cff316222a5c8958b088c9300ec81c803b0982031c2fe8da1018a130c1f88f95004e192415d83b50ed624822fec5fd22ba17f401d90388bfb07cc01d85fd0fc62a7c7e281f3228e2a643bd905d152d1f8e01d8fc50bfa07cc01d87e30db21f8c2f587e30932202437685110e3e131401382bb0be63a0c7f983bf1c462bf2404d011101917f601d8fc5101200ec2fe891b101207cc5888b0f0bd61ddc24c8abf1017338487f84d109220fb2404c1f300761264498865110122a8454f877718822a6436886ed00763e544a44809901612647ca880912963fca4a7c3bf0771252e376877b12931e343ca85a7163520264048bbf16323a8457f4931807607cc5788b11161e2a5c7508afc90cb0f2c3d6480b95f22c946b28b0490132bec8188af28bf310f433c41f380763f140f9803b018217e45ef8da107ca0f9c26087a5929203222fcc8090bd600ec0f991470bf2202c43287a516ee375459f47a5807607cc2fc8809228e202c7ca87a5098a10ac2f9878b0b36169c668811f17e921968a38b6b169245ec5b0480b946a3b0c52245f9901617ac01d880b0bfa17e2405c80b00763f12405c1f3228e1264404880b0f0617cc3dc86ed10ca24c24a4c33f1a7d24c63c187b90dda1e3c8a38499129d24862158f189017202c01d81f310121b643d291470932203437685f310cb3fcc65d8cf2901b131401380c10f7e1ee41f283e70ed60aec06485f31bea0eea405c1f309323d1c513901d147120260f9803b0fc713043d2c78b0a3507ce01d880b007607cc3f18499101a20243d2480d930a20262f9908888b311641b347a592d6352c4af41f383e600ec84484db1f2a1d3c3ab894b0a221ce42628785085a1e6c13f86b08bfb14148c645f99f4a13020f9c1f30bd643c20f9c03b1f8a07ca2b7c43b0ad716a45cf41f38fc600ec24c91850ad615bc0f985f9228619442fe854f0b8a3fcc3d2802c8bfb270c4b1908b0be62b322fccf95093217e424c8fb88bf31ddc1cf89e90a9e352c4128c4110122d1c3c683470eca0e2c326826d0d6107ce2b78499217e07cc24c8965143915be24c856f101a17e45b9912113c517e624c9039124217e42f989708bf31cec1cf85ab0a9e3fcc41982f51e2e15cc2e28825023617e42fe870b0316400c43249218be625ea406cfb9167115be24c89311476419c2f98a088ad746143f1803b1f2a126440689210ad625242b78d4b155515be3bb8af51a96268412389171cda15bc3ca4af59a962aa24a4c54f1292450c3288ff310660a642e288250f4a060484187649293153c3bb8d4b1292194448b8af519c125266708c4112922d522b5c4990ad6270c88f91428ad71ddc4f48651122e33842b58af58eca0d8e2b783631cd927a667b8b26924324844f4854f0eee352c51386510dae1d9414c834515e9248650d8cf71449203624c8921232620345b9911f13c520362a7873b073e32dc7f98833122e0bd408d85c5104a140c0ea818b101a21745df870aa3272cbc5a28b39138a16ac1238f3c9eb30d141da46498a0a19223f1c03b1f8a46147ac803b19761f8a8c6c5390981202e808880a8fc712645108a470fc6352c2f58a2aa30b00ec36c9088a2fb06bc26a516d888615d28aec33d1a7d45560c083b8a2a3008c15d5143969a352c59b5121848e2fca887c24720bd3d6665d8f58a1e300ec8444f59807642247ac84991fe61bb4863c4db0e9d3d6601d908909323d6285fca2f149a352c5125089a022130257acaf50775420e1a283baa07340e426050278ed61dbc3554f599eb23f165f0901109893d6650e8a3b1a9617ac5134f47a2da3fca734c3df1d0500ee2f2803a99e743c44b94ced8b4e45224a7cff3129d32be35d8a4098cf1a2c342844d19d92f461df8fc493f31ddc699493b8a3224ea4bec33d081525d6188895983fa0ffa4a5d0830ead24864908a4c927b08fc34245dd8bba1dca48dc499123524ee1ff83110ead248680e8a309237194449d874e923332bc1b5491786da0da43b1875d0aea19dc3c949158b5a1572463c33f218d07ce363913880fb14e43a7403b83e6179c813807d0076245c4a8911f124115fe3c187b8807707cc01d902700fa15fc46389b9223e2c2a463cf470932231c54b899f17a22a3a463c499118e24547f986ed0f721e0c88f89bc922b451c24c8b09127a2c3a463d147122a3fcc37687bf077e231c1fc4915957e26d4584807f0f02443a2bfc03b204e01f48a384991426283c5088bbf0afe285a03ec1f30076179c8a3807d123224544a5891b12fa25d42218955848e39a248ac4990bce451c4aa914712b2419c88f891492b325cc49e897892ab25548339121122925564b986530f020d1c0168795123f15ac1b449198bce126448f892b20ce249a03ec1f3007632ec24c87e3228e126403e91471232419c4a7ca33147224f632987830f7224ee37686d09233281c4ff857f8f063a143dc407d80fa42fc5008bbf13fd01f64c98bbf132900ee2f3807d0076256449089551d82) (ReplayFast.packedGroup 6 0x44e44508247088219f2450c8a123da32ba8f7d11f149147b638b91470ea234f43a751eb92d628928f3d1e72117422c8f4d11f1489422e84585f3223e281a8f3ce63154d46163639184a3cb1bb48dc51e38c421ee28f0d05f0e8e0b148dc51df9a6e476a8eec5f70dda1f028edd045137a3bc488f8a16a3b30a6437686d2a3af2d5c59689cf21162b5a8ead11f1435474e1e58b2ea3a3447c4d951cf8a9e43828e6c2471735472e2fb87ac9b6b36d436947998f0e16cc3cc508b8942422a8e4c75b0b8d471e2948636a38717ec6da91c2a38b08fc1b951c38bf61ebc6a086d31e2f0efc78b51c18bf644aa8dfd11f143146f637891b8900b0e6440251bb894612947ff51b98ca21b4a865c063219546de2508ff2a36b091c1b351a78d76365a4dcc5f11371465e2d48441173d464e1ca9176a31b110c89b4f038b3e16842898624996710ec7838f03099632ca01ac5e7006946162d58796a20b03142a1494f877e2e4a01ac0351de2253a86ec30907a140e613083931efd3e6e3c487ba9de30d546bc4e1f8ac238f26bcc3931b192b4e1c88d8c918b143c260426984c21a1a12bc2571a8100d62f9803484af06041df87f8806b411401a835504d217c44628ad316022c1c6e5919315fe065412b4ad3918a411470f8ef11af22d5c0c58ad29de336445964e1fa34e2d7a6bcc5f1208a00d41aa88c5232606048d98d9115ad23162f89045006a0d541349193032a231470f8ef11af217ec5618b1d0a4a16bc3184ef19a6e2be270fcd37164935e61aa8d7913f22b1a6bcc5fb0942149462086310b5e095c58b48c5a08a00d446285a91af2157459f4d798a9e0d54134857108621a0c00a8ef0918b41144628d791a6e2d126bcd045006a17c446285a906aa09a48c9819504ae00d41aa8dcb0aba2cea462c5f1208a00d41aa8269232606046a085a90ade23147788e1f173d095e32e878d1af21dcc2b0845304ae1a1a134c13d04d20de27a3c3950f353d063788a7a9a9b08fc2dd8d4c9ba31dac3cd4d6d877635b41db4cd186321d1a4a7c94f17ef0e748bb4aef868a383249ec93d1e65253e2f38034923f143c25f48eb85321b4a300c6011f7d237637687b891af3d0481c485b923e42ea139c2730d61202e11487c710620a7a32dc5c70bee1ef2219c39702fd00d62f980350be245ec2198a07142e40bc51246018bee15463c58fc4887f17147a385ca886700d42f8917b0ab900d62f9803480f70e5c05040358be200d403d84330f46407421f8b3f11ba237c4e18acd0b5210ec29285710aee18dc31884d10aa2154c09081cf093a1824300885a887f15bc21f46018f8e09046a1443f8a9e2ba42d48347173e42ec2188ae70cba3342219c91515ae46345968b57232e10ec7a58dd10bee451a03dc5f100f634dc57c8b1d11a226f446a8ac7068e149425084d109a610fc219836906ce090416488ed01f6441446b407b957a2c145778b010ef612843ca894f0f2500d62f8880b006a407432d8b3f11ba237c4e18acd168a16a421d8525068e15c42bb84d70c6213443af85510aa6048403d84fb0c020d9c12082c90f8e1b4c37f901a8cb746d42b78ae915da1b5c3bf85fb068e437436687a88cb319345fb40358be2202c0d48034831716b48174035873e245456b8b5f11de23ac8c68b2d16ae46dc1a3843b0efe3d2c3b284a109aa46140ea865b0cb200d408d818b20121f2a405c80b1f362bec4fc8af89f3734dc58e8ac71f362c92405cabd160a2c1c5778b0109421dec405494f8916253a8dbcad7231a2cb47a18b56a327464c7ce89650032009c2298686a36b35044128aed09422e128d9c54f1e8546c600c802708a546be25088eca35b1e543ad8570a357128426851a7965e469c2d68b9ea353098c34551a788762b62778c6630cc23bc28d2c4450d11467e2d78afea33b1dfc3d5519796a646348cb8b56a33716bc5835199868e1dec1c351938ede198c4b24a958b5e2a528c6cb2d0a9e2c128c2c575160945ee8bd8a2f0b52285a8bdc5af0b5a2832797cf2b1be218b4797515da1120ed28aac07709ad3d1e0c08f46a293194c37786d2a2871b2435f8a40a2571bc4890c77f0f5143fe3648a2ca1e316cc8a450bfa1120eda7a3c5f721053bd62ac8e3c9de34224014819512c937467a38b2c9b9b3734778862f1ba1373631586291b99373e6e78eef0c5a3bd2844c35b06ba00a2841cf411f89419e1ef840ca0730f7c818cfad0772404618487ba9f8b0f7c3de4fb9883e12fa7cdc4a10dad3e3e1ad86630ee53d1e5ad8ad7094240ca78cc6c90f2d372e32986fb1b963f7278bc29922a93b0e10b840e9c2f385c2e34e69894231024a7c49109a11b5e2fd8ce521fa06043af875b0dae1eb414c894e9c4738343444df58ec20d9a6eac6f10da21d643d549cba23e272a6d0c6ed0e9134fe5cf8b3e99e70c644ac4cd199aa350a65bc52900fe134a5fac3190e912d667c7881e96ab19743434b398a522f0258dc2cb06d92c6636486c716d12bd65ac8e6895e717ec3d64a4793f2291a51ac5251bad28262828bca93d31124341454b8f1a152a4d0c5b30df1261614086ae92e32a9c1e58b4492d7447c4e14095808e039404a496587763e6c1db495f8ec643f2498c3b905321b5a01dc931211217bc01d494b8922122c23f8efc92931dbc1da49318bc600ea490c52509a5))) (q (ReplayFast.packedGroup 6 0x485c55d525b82ae168a92cc5430ea5495e2c6809ea4ab00a40ca90bea4a7158421752518292045250dca0d173e286a927c2e305ca0c9c1605225858a0fe2910c70f0dc947861628d089b4b1e346d251d19716385a8ddd21319793ab68dd91e1244248941e291d09d533a5475487a71d5949360f783b6a4970f141d3524985fa0af2923c2fd06061b9291cd2391979491617e82b8a47748ec65e523fa3be48fa882c0b72209490e8f791f10ea1478653291e1173e29b2920c0510d05470e00b8131238548fe5928b9f16893be66e98ef30c5a3be291dd213247648aa91ec35506e948ee38985d119f548e632f8d4f242548de0f381a6a46b0a748325233883e00a2918c5af0b5a2972913cb25244e2d7a917c5f30bce1a14345874f0ea219847cf80f30a86114c062804f238548b632f86e50dd21c4c915cbe10979477e8ef8aeca44f2bb42b78b44a3a3489c2fd91d10f5a1d743be8f8516ed48a629a8754a44f26b44e1856f137947fe8ff899aa44b28bc81e8a74a44710ac25e5221944a40f4536521f879646ea90ec1ed02ed486e1878738a433144c23751fda3fa278a68dc77f1a35485e1e08a8ca42b169c2d152138cbe33ec374822f23ed48461bf91690ea5483e2b18114a41b05240bb520b8ba21302904c70f19f547be3ab91ef0ea1481e532903d142d47a61e591e8a40b15dc5925203883a47d2900c3491f0947fe4f5829d148947f65c2829d151947ee23d849517f547e6342876f06e547de3748715057104b60968028a3eb0d5c1ac8028a3e7273c2d489bca3e302e405d8738a3df142c2a151eb8a12150a6afc0591abd47a61e98a56a3af2a2437d8a84a37746ec555519ba3ae16b48cd51e1a3c229928f3c7af1fba2cec2fd8b52a3c310ec52d51df88762c928edc13306f52a5654a8a9f0b522aaa54ac5ad1529475e59285a916bd47561e98a4ea3a329945368a5b0ade29d28e7c3c50749084608381090ee508261088208a387069c0e251bf8cbe2fc28ddca93154e15bc54f40878456021a8c2c3c518e9422e292908aa22b16b450c508b887616a4783503181160b82808c7b30ee53abe2f385f30562197c37486e50a223abc25e4d7187b635c2750c08b066a0b82746c3991b31385e3c686ac947f1ae43618a3e99ef17b401a4caf829a1682583c0b9016e0fc24e5c9dd048e2902420c5371081271635d8b7a93831dec3c849bf871e33724d7cce1135d26ee18083f09373292c1b949b18c22451a4cfc3df0745263674290da918727841238a4890ef0f9c0c983b68c030f9438f87ba8a772e6c55945338d6e1bbc8f0425787ca40441da41f38a7614cc06440358be226340f9803504ae41145a685ad15f917f632986d284af17c4300903103e600d44fc901d162107ce2fe81f306aa095c4e58a2a84af17c443b82570bfa179c88f91e7136521de12b86510bfa07cc1aa8345141a1dec2f39053143517f62f8887703e60d5412b88c30b5617f450948c38aba095a43bc5f110ee179c46190310c0226342d5911f137e26c410985fb225626ea4c6c55d206121de2f888c3206207cc1aa860110ee16ac4c68a192116084c8dd48778c02230c81881f306aa084c67088fb10ed245e7d48410918717c42f390310c02230c48b89b9138217ec67085ab1d1a267a4e0d1df137d26e667b89c4922f230c0f983452369230e0f985e706aa180481888c30aba16ac50c8ea113d9230e80e8a0a90cb084c47d46cd88d61aaa0f9c5f103e519a63c687730a43199c2904363877e385a0f9ccaf0d9a272c3668caf0c02095c2f381f310ca1ddc32886691186153c3b28363122d230e1b091d5138119a636691d1195d09ce334827290cb2c1c88a89d083e7180412b8caf03e61b368189185195e46fc2d588650d9a17ec8e189b890cb40c48df85ab195e461436687770bf6470c43285f10426230c4dd48658bf617c4432899ea3871ddc12387ad077e0edc1b38fcd83023f328dfd03119c21b324ddc8fb137546ee47d8a14a1171bc48454caf8be232bc6bc904522f532be6579030a30b40c436691850bce17c467bd11f19ee26c28c2d0311af2179c80e85f114151b362f886cc91bb17dc46e50318be2095a525c25104be00a2366c2570c021b3243bc87714951b368c286cc995f1b1c3cb46d787e20c3c18586ae8d9b26fc6bc91be84af00d48228caf161e2dac5a6860116e6179c59b854f04ae28e436b91c30d9a4382657d04523ae3bc482291db0c0232bc4f1899b13be19442f391cf1385135603b84d491f70e5c66e42578bf6095c7de48f98ac2199c36c48a18efe2bca300c8a1006a23e4300891515f923e669b86019142411401a8b0f11f2235c0c081970c022cda47cc035208a3bc451c8b4d13ae2dac2f38b370a9e23ec55788fd11f20d1c6a190bb06d209141208b6502361e247ec8b6f0632398c1ff83c7079207fc81881812376209247dcaaf11f60efc731834716de42ec8f68b64a3cf2704328854f0ef600b288ac2471a02445479e48a19236228482291d7960a179c82285f323ad477e2d58f3d173e19dc3cb508b8d864782450d1df203a477c77885e7208a2284657899b13be270c328854f005a1e044ee8fd917d22782657d04523be3bc484590450bce3bc48f548a1a08a179c8ef88a1232e270a450d04523be3bc48f485e7077e0f7c8f391ef0ca2) (q (ReplayFast.packedGroup 6 0xc041dd81e701914cb632f802505620d744558439077614440ce84bca6570ac405f932985c64c9e0728096a64b096416f53238d8a4282990c61b22810d361a6811906d1019e0e78066a63f1444853531da63a285a51fca3f14661af451b531d8886281a98dd10b14814c6604682e489cf139c85c531784ee0a3298ac21f11f54c4e310851aa62325bc08f8b04a61f2c3c2d48b4ca61b16b42d78afca6171dfc1e987aca6132c3c59086b7162d4c1e38f8750a60b08fc81e53038d7a1b0c5845301961a1ae458a4bdb97b60eda97fcebd0e9d4bf638d923ea5f711b42d14fe781be3f9a97cd1690b494bde3bf83d30f554bd633286e4a5e70e3c4be508383c6077484152f18cca4bbe39086e4a5db0f0479b83f920b30a6482c52eb81160b92974c3c107f14b9e24c87c8a4df0c4493752e587be102a971c23b057542c637690b0a5c3091c89452df8e421aaa848c01921214b76123903ca5b700543c152d98862135a75ec5171d794b5e3c586230f7949360f4924ca5ab1e2439086aca5a7157c91152d186960da218ec31d211d3ece36189728aff15fc69e8fb281c317842f681a0807f00fc07052cf8b562e7a966c3d3069e0e92963c6f10da517762ee83baa4430ac41dc83b50ede044404286e89ab3145c9634c698cca488255acab51ab231a2965c70f0f912ad60d88c6884e71e3413992ad0051295655a83d314a94b2636f82ba9abb033439985170f79333e2fd91c90f5131ee91d87bc98db31b40d781ab18f531b663681b11ab931de62b8cdb035a333a634cc77035631a26acc1af1ab14b1e1878734a58b205c41e52c386920daa960c1ef07e54afe11d82b8a57b143c8af52bb8b7e068284ac23b1f450c7684a831c9a33073468c52b9816e03142a24fb98a0a3ee295ac01725694ade0288029088e37427f3c2ef1fcd1fa611482c50fd14ad601284549eab009c012835f21f5373e0f68f549b9b37346e751ed801626be0088ff0838320fc0e049ab872e25f24d4c21f0c2247b432549a782760dea4d2c30d02d5222682289ad111216b42d789a50bd2269a444d045135a1b244d588890d8226a43c189ae9ba301441354395872a09846e88372a5570e4c95552b384ea0322958d1f5005204a41ba52af84c2460a956c66708d61ac2955c261101a3d8434283770846013c0948028a5531e2c3dc861b254f143c25e52a58ee21dac2cf418d8c0606348018858a5470efc63a52a18cca1ab294fc2991a1117462e887130dc54a7619780bea5370cf48c187570ea21a14285865f0e720c341cb828ea533158c2d052978772103c0ee923ea52b213c1cc8db6848b091481e4feb81be13d47f5526f8ca249bc33d5293866e103a948c051246542fe02f90bf021600a2947c6990d263ada15ac2b5055200d2946c1dd01e2403a945c417007a1f2a944c30501914a1e15e82b9047a1b8a942c0ed0c7a47aa26ec0e70a0a137404b801b09794a0e32f86e4a5031c443a8527f8a5218d293ec7110dc9389671283811d3549ee33288aaa4f308fc148527789321b8a93ac4771e1549ce2028294a4e30e5c0be526fa37249b611f926b85320b7a934c71119f5499e19b8750a4cb0ac45c952638622102a930c8ab056225225f7c6df17dd2ece0688bb2a0db01d4836518780ae461a92fc8270fae09c400290d88a7301c47fc44bf8a721c3c25f525d80863f0258dcb1b07fd0c9619a83250191496e12e9182a4a31e2439687baa3db0e8c86d83e307c2142c06480f308211e0e8f68fd88b7b1e0c2de879ca487013c229523f81e2414212bc7bb0612095c1dc811103410ff618c83fc997f1c7465f4ebd86063af291dc3e307c2032291cc60b160316b42d78b009a4f022c693522f817202ec39a522d8186031439a52278dca2e2c35a40218042487e130839323f100862f9802091c3129c470520988da1c6412652058ed21dac08a51a9889a46a28efc32b0e2a1d4a8e1d0890052049c0ca856324a10086010825d06661a2c34282e50ede1d9c02585f108c103860708098a377198422386829db71a2c342866108a53ab622791a8804317c476d92390042444c75685ed2485408680187d29d5b0084345833d047e3b6c91c91130bda487c2f39021240a1dec756502b8d4a1dca010c5ed004140862ae923e8a9714142a140219db6179c7cf8421004248ec8f79243016a460c131825306be152a010cedb2056179c7cf84212042114c013866117c20d7c34291bb08c208fc3ba921f23be3e7c229802706be00842a591c2a40b470c8efc795244d470e6708eaca0430cfc810832b1db6179c00c801b04c6011415c9183245a09dc92e829323be45a439c80c5238605c492d51df9db61a143b384210e9e48bc6a881710b3540ae19e91ef017202dc10b83f3081d3b6e2f885ed006a197c34282630d06353c374902b20463b6c3ab502b8bda00d432f8d4f0dd233ec18487130dda1a0c3428263241210842f680350dd248142298021041240ac29191df23de01b414a51df8bce0cfc14390bd0326071408b91df0b4e479e0a5817ca3bf479c2ae91dea057179c2f6920508a6107411f828523de02dc583862524be07141db81512055497e1d984610eea497c8cd8795247d497e8f3921f9a8645ea8f3cce1243e479a902c33d23de085c47d51dfa336477c902525da3d61d3c28b8738a42f) (ReplayFast.packedGroup 6 0x382c2e0862703223cdc10353c9a7924f4e2478c54a7a308ec16053cf8cca1b7c35653c99ad213648828ec10bd2199495e44bf818a02dc9e48c632592317c27f84fb18ae3164212848f1ad2315426c9105097e1512964c2352592312a9e4c2351896140c9e2cc5f259307b40f79077a716314a694c2c1098a0e7c6944235a79608d406bc0db01ae383e623816d171108d69e481c701863144141827b1712318462480551c1e4f3c3ec8c5f0f9e4f4462982ed1e5231649e28c4303be311c1fb87f520ee4e5462682c318c608d496453c598a20a0c9e88c61279e317c9e4900b278a311c0ee8e0b02494f469e4900b038e07ac0f38c431c1605129e4c7d11c1e4f229cac2ef2729383e63093cb0186035c84784970906312462e8c5702d61a9c631858f1c1e310a9e7c1ef03c64f146234849903a21229e6c5010a06315c893c58718bd383e89381e11c1e311a9e4d3bf1711449e9df912700e231140ee93c9188d449e5c48c5305f64f2462381dd03c6311462f8503279a00c46248279224e035c62753cd83c6317c28182fb00ae071c7f280d727974f0c62753c9a78a3182707d3bf03de317c28181e7188a2e2406a8e0f0a714f169e193c518c6313c18ecb8918a60fdc17680d5270e312418e82c5189a1f749e3c48318ad4f165c480d518a64f0c627873f174e20ec9c3903f211e31229e1c27f18a14e5639f8320a24f01c40e3908da7864232707c0c5016e02f45c480a305ea0bec1778c4d18a6313c89381eb03ce311c6218e0b04f22e846244cfd80aa0be43498ff110c6001467e451d80c6032470882e706160c046268c4b189e08ac70790d901ae20ac42184950a3a316c367939518b14f0e01885d8a78303bc6d453bf850631429dec48b18b94e4e04f846ea277123c237841d18a9383e34a869318ae44ec63148698742064206fcc630e8213dc06f868d05ce031c4348c4300ae075c1c08c4b060a1a846268f7310ba1c1c38586cf0f4e316462f85cd1c1d3e2e3a080df05ce0c2c1838c4b189a4e4c6248c3b1f164e7a434c46b10d14eee039822b22e148e617f830122df312c37cc38118a5182e63185010a0613f462b8c5f18b2161c62e92f50b0e3b047ca85ef0c16186c37c919b0dfa48e45ab85a9163920be03986a718ae016c63080cb017602dc05c882f171203b407490c518b6311c62784f30e860ba41628fe9039e317c9cd847918b920be3538fae853f0ba4162831d105e0a7a7d7cc57121b120c630459380c6164a2eccc5104f631222c9c3b10bb2144c0f78e1122de31642ed890d0b26069c3708faea2df144c0f78e1122de4ee62c38c5ca76f1b2c160516f8196015c27880750fd6205c317820707ea3792409c2f901da204c62b850726ee45bc9dac69318c14dde02e8823104e40b43e687ff028a0e0400180ff1c163144629828903ce384462480c9189a0c049bb8c4ea2df45bc9d9d3911891204e07682f90d3214044258f57082a119462c8c550826141426c80451025212e424884b0ffe3fd40a2800d801a4362862c05d21894ec60ab8c50a1830bac1788c4f218231326f6d0fb1bd94e6e0e5939aa75f162c62e53ad82ba31729d5c69518c14ea69d0838c82db05b462853a7989e4e961458c50a74711ec63053a188fa11e45c4816f18b94e7e162831e9a2b01cc68a539d989a3794622539b8b16310a9c9c47d27253ee626c8fb8a73301740768d2e857b1cfc34982eb272e01cc0388009189a31147c690d907620c1c161882b057a210c3658706a72f0bac02c8ff10fda3fa4112822b10ba0b0c62687071bba3e8c36583ad12c94e5628680630e7e1a4c1758e11189a08ac61d8f8d10560b144218c490e0e1b2c76084d918aa123c9c9cb8927230a24628538f98864e362ca8c5ea7170e04621538982be31429c3c27b18a14e162c5938398ba4e0623f8c60a6ff120462e537d861e1edc9aa921a82bf057c0ab8c4682bf073c62f815b02be16545c48c5d0902315a9bdc01f18ad21a617d84f708de16542c7868d18be31743d381db0e162ed440e8868a6f31cf439f8c5b189e0c0443944158d3210542808464a6ef08a4162824b20aa0a7a861d0c30b494dd60648cbf0a3614243aa52f9a5f2306c23e8f06a5f311c423b8c369993156497c4ab586664c92558cab51991295652a83c1150d2a0655883c11501294e1e583d314a54dce1e58a54a6e316342c28772a6df16442c98236a42f05ac14b51e9a3d2485a9b6d1e914a30f2c8ea85ab07a629429b5c0d504014da654f8943023e27da9b3c5990ee534169b38d05099a316a9b3c4cf099231629b2c60516c94d8e30a851aa6c3013c0a04147828e0452950c7850e1e4a829afc3bb03ce0ed29aec20d0c954d6e3239036a6b307a42e781a2a6af039c27491eaa6ab1dbc36e845ea6a71dcc1d686e8a6a304440cf4a6794ce0f0455042f3835a0bca9a7c7150ea133fe23e8cfea69b121c78d52bd9a9e114226fc4df0b9a4af29a5c65320ad4d262ac86d8a3f309848fc5347a30609dc14853459c1a460a9a1c76f07754d061e08f84a67f01fc14e8c92a67b0a748dc533b86661d4299cc23f05b92006241880098ef190c3ab452f8a5e31da99bc2890d09070e3b581c2908b21d44228baea5bf1e2433292de8f3f1e1c3cf5335804e00941af533384b2476a998c12b029216d40bd532f85ae)))) (q (q (ReplayFast.packedGroup 6 0x214c2e08baf08320e845d284ac810f209c80488491bd2042c62283bf024a312c087810d0046021c346810118ae0e0c1be8c4c8707074c05180f7004a08ac1d08d151876064427c88230b7e316481684c50d960a9a1becceb0dba1b62043c01d000a03244139009109237a40858c4503a60efc0928c4b021e043407b80250046383c810808718b23e546758f79189a16fc4344087804a21248108de9021631140e9812518960434087801d000a0324707882720120efc07b8023010e33ac39c8c4d0f620e843b9819107060df42e1408780b21b2c2cb87730dba021a810c8491bd2042c62280710146074c0928c4b00b20094086810f003a00140648e0f0fde214c4139009077e03dc0118c5f204231642e08baf0742313467586dd0d961dcc25684190b32315a810cc451ea63e5602c86cb0dbe021e0438c4c9c1f383c62f84ff09f6315c62c84d989b24d9a707c59518ae13cc62d8e0f09f23162707d0210a7a454c2cb8772904f21246f4810b188a074c0928c4b00b201c4087810d014600943f58f9518be209c279883d8b2a315a413c025021a043c424810b188a074c03880a3024a312c02c8de90fd6007400284ef01923e5462f883d104e0efc0118c5b071a433c6238c4f07ee0c8439d8e0f18ae13e462c90210d1a30ec62686df19d5408639987370db61ec43b94f9589fe315c707c10122d137a600e800501960364064850b18b521260858c45024a312c00e800518c637a406580d90192316c28385090a0a315c62f8c590b8221225d2c6cb19d63132424cf5710922e926f4cc63021631140e981251896016403880a31bd233f43f5901b103a211c7078c570d3226be4d784649c1f042c62281d3004a16542c78c5f18ba1e9c5da837f18b537a63c6868d18c6042c62281d3077e0494625810f021a028c01187730cca33ac6268d1519fb043408585030a02317c7cb8c5699d70edc1604125821e04340118277024a315c486c6a10d521dca40ac4ad101f0e7c9db4125a77e24345c440a385ce00740028125101e318c01180a304ee1c8c0648c61102a315c23d8c5b01da20be2418b88902b028c40a880f18c520560118b98901f203c0514813803a03b4868412581460494631880f85de4f2a34fcbaf18b10496092851505f3315c16ac50b02e5049605182e7003a008c00280c9024a0b0462682e9189e0b5441785d885ab0cfc399412585ce00740518025002e008c844856304ee02b634f902a8147028c17380f7004a005c00e8023000a312c17c82f705d60bc46318c53189e31342c98c5b102603248628b89102a0e7c84483b1188a02b415d82d5198231246f4873318be04942b384c518b2423c8108bae824b040409240ad98960bc462682f718a620541d88025003a005c84482f918c6008c36e80ad18be158c6d38597022902b662582f1189a0be463186df18b20bdc6298815076231141cf82eb189e204c00e8bad188e164c62d80b1015a03dc31685c1175e33ac407481598960bac627800505ce204c17b8c53003a03241788c4d00463e8c19a83e89027312c17c8c630a2a315c00e81730b270be463180050a1643022c5c7b30dba1dca29cc7b90ece1b8a26cc511046b1b6c7a9412588fa315a06ec16d188e1454007868d08de107406e400f85d6036c0e5822721b2209c7fa881d0b0e317c27a915b0c5a345403a8c4d18b21b7c7ca85bf0c05002e625822718ae007c413882b1fea1ffc426850105f21a6402c816d188e1194005800f024a317c11a8c5b01b211e43f6939b18b904960928c4302ba4e0a25fc30320a108d69d38c61038e315c25f8c630d22140402e850901da001406482e7046a3174942816d188e4e6c06d847518aa13642c58c59188610648c38464897f017428480ed000a0324173823518ba05b4623939b038e315c18683091896313434a8c3b0b1612fa11ac1c72702315a0e3cc61038e107462a85872779071e289805d000a48642c38c5d038e312c630849118b603b495941c7846a071c62d851302da311c002853905ce0bac8628c4e8a73486434685951886072c1c08c5301b2345429c8c4d0b26311211ac1c718b6165462185912432017400284f718c604041c08c531a5e1edc18783f300d242220e3c5951886071c63193990df1071e0b68c471886072c4094005846a312c00293c481bb31542438c60800b001462d8815171205b4623862d09ea036411a8c4b00b2071c67e8c4303d607946298c4505ee01c43f5881701ba081a67ec235189633f40f386f899fb20545c48235189633f417593a699fb31140028c5b09ea036429c4815800a316c24a8c6081bb0fdc9d340d981b203747074173a746316a002c173189e00149d28b88897f4ddc6214173800a2e249c8831118c200145c48235051e12fc40a8173230631747ae847f18ad2056022817318ba11fc62b841d102912fe11a8311051e00145c48c6118aa122c0b98c5c83bf1ffc438400598c208d4625800501aa311c0ef81e120ed02f63a68548800b4f1c9e48c5900ea08d462592c918be12fc0e380bd19fa318c24b8c5d207e123c847827118aa31240158005083a3d743c685850d1a1a743b98ff122e242241788c4f1d12313281fc075046a312c02c81c7018a02dc3e887d7207e43b4794881717760bc41758c53189e07840f581e70e9a311c6218c450a92) (q (ReplayFast.packedGroup 6 0x44c4864125846a2e2400f8c430832076462f858702491066012801d002e007c621838118a6028c0b9868d038e0ef40028c510832313c20083e9211221cc62d80d91a2a31346f2920e8833007c6218235171205cc34680a301ee035c897925e877b0c041838c4f189a035c68a4235803e310c1de8383000a05cc0e3801f188605b462381cb046a204c62d80d90d1a31441458289189e3124630917f057a01c46318c450d461a747d842358d1a0c0413a8307189e312c62680d72775071e11a8b89003e310c0e383bd98a60e041c1d3bf1895071e11a8b8909de05cc00e8005038e0324708830f0c15071e07681c718b613d462f4235814a02bc0b9868d003e310c05180f7028a1ffc92f8c4b0d4e318c63093cd046905ce012817308dd06461c08c4a82e7007c62180a301ee13bc289850d0a0e317c62c8c5b03b201d406c8dfa824b317424b8c60821f317c2c3810b89263172043d3c31895007e05180f7004a042c086810f188a01c40438173003e318c181830f06120c346278c53189a312c06b83a100b2049462b859518be136462c8baf09f64002092c087003e318c1868c4b0612313411580a3024a4eac86c4125810e007c631830d189601640858c45061e314c1848c4d074208ac1818c4f01ae05cc0638071014603dc0128823208640b4801901b054e064427c86cb0249007e043801f189e0bf417f8c4d18960e0c41183bd0d1a30ea1dec3831046021c00f8c4f05fe312c17e8c4d04564dec043801f189e0bfc625810b188a0c0462982fd189a0e8408683bd0dda3e5c40f8c5f18c21e9c3498a868707042c6228087003e313c1808c5305fa31341d082ff189608ac0b980c7014603dc012902d20060a9c0c886cb0d9e04962df84c518b1007e0928c57003e312c04380c7004a09d42374125803e312c0928b8900aa042c62280870616314c06b817300e2028c28087ed0f9e0e0c1fb93b1188d0e0e06b939518c104960858c45010e007c625830b18a60c1462683a118a605b462383f701ae1fa413e8c48803f035c0b9810b188a01c40928c5f0a06007c5c493b501ae45fc9d9401f82e601640858c4500e2028c80d88470fda3fd41be8c570d320046008801e86fb31842c78235892e3172092ccfd00b2035c0b980870216311403880a30fda1f3c7fa823518a604945c4816d188e2e9c39f8c60846b0c1c626822b003e20f20b9c10b188a07540e48c5f188e05b45c481258b2a315c24093ae810f042c622838318ae021c0ea938c810f0074002817301920df4623838d046a318c9e08c4f0e8213dc065808718a60494625810b188a01c4254939686fb08d46318cfd021631140e484a906fa316411a8c63003a00140b980c901960494625805900e2028c07b802500461fac3f6900910ba106468a870d189a1b2c69444a9846a318c09293b5189510660858c4503920494625823518c61e8c9da8125189601640858c4500e2028c00e800502e6032406587eb20120e0c62b837d18b2021c629810f021a03dc0128d15189a0fcc1cf81910b7e13143709366870708d4631801d000a05cc06480cb024a312c0858c4500e2028c34c85012752311c0e48819135d0046008846486fb08d4631801d000a05cc06480cb024a312c02c810b188a01c405180f7004613f41be87a30706315c34c93a9188e07243f587ed270a3454804885d18be31345d7880f0e190e0e1be87a3046a318c27e801d000a05cc06480cb024a312c02c810b188a01c408680a31f2e317c0ea838286fb08d463184fd003a00140b980c90196021c6298125189601640858c4500e2043405180f70832315c7cb83f318be0e7c0ea9001175d08d6002808718a6042c087810d046a12a41be93550ee50df611a817309561cdc39d800502160434087808718a612a41be8c59003a03240658c45014603dc1f983f1073e0fd47d48c4f064220e48018baf0b2e317a255c00502160434087808718a612a41be8c59046a040420c8c5686fb1b6c36f837d0ee512a611a8173010e314c087810d004a486c0808c5708323d4c62c4419803a00140b980c90196021c62981251896042c62280a301ee13e420c938518bd106602c807103aa1fac80483f3073e2eba11ac01d000a05cc06480cb010e314c0928c4b00b2042c6228071021e043405180250f461ecc3db877318be075411a8c5909f60e0e2e087eb103a18221bec7b308bd05ce0928c4b07060df4626822b09de042c6228071014605cc62b85130a2a317c63181d5276a3fc20b9c17307060df462684ef0176021c62981251896042c62280a30a0e08142848c5718c6317c34c81d51a290e0e09280d91bd2316c2838c5707062e2406a8c4702b24dfa1c1cc6302da311c06d8c4f01b2316c2838287001631221bed38906fa14342828c5718b611f423c93ad17110df60858c4500e2028c2778125189601643f590090fde214c1be80f7004631641c182c1073e2ebc62f8513270a315a1c1cc5918c613bc03880a300b21fbc42987ed10ba1b2c67d83830b82317c289850918ae316c34c84190e0e149c254438389de009400b84ad0956105c263845518a90df627780f70046145428b851118ae317c62c85c1175e106440a4087824a312c02c810b188a01c408680a301ee008c1df81d3109237a44139009010e13bc28a85170a221fbc62b8c5f18b2) (ReplayFast.packedGroup 6 0x161c9e68bbb18bd02be052800b1712001485a846d278d02960058b89001e4f1c005913b1711003e0058b89000a031c2418c5710e6003a00fc00b1712001400f800f892a316a005d3a727220294631805d001e316c07680050016141c0648c490706318439f82e701ae05b46238693044e43647c69043058a20ec6268ba7060e314a052c05d001e316c07680050016141c0648311061a0c3c6258c5327220a3c1c0815b1885002e0078c5b01da05b4623805d000a315c052800b18c6142c064830d06120c3c6258c4d18a630ec821883b0fea4eca005d39118924efc00540a581da318402e80050d2a1a446258c63061a4142007c38318c2003c621847b18ae163c052400f98c2003c23d8c56801f05b462381cb05d60164630874301ae003c0578c5d01621fb43e78ba718a6314415e828918c6037462440b189ea449a057c49118c1003e630800f014b124462e400f80ea3164286842500e231140398c4d02da311c02e80110b0e35a47c085850d1a49741c08c4918a6003c14540a38cbe1a22041cb8901aa311c9d88c4301ae48e4627401f81e612fa00ec015000a007418190ce803b311c5c48c4f003a312c00f831d18c1007e6238b89003a312c06c87b70106007c16c8c5909f2315c353936f04ed007e00287b701b2382c622801f073e0fca041c14309de001431e81f310ae048c35386a518ae13e462c92d30b41007606c80a5015e02c4002838118a61edc5cb83f307ea0e7c00e8e0b188a007c3138857040e048c40b868d24bd007e05787f10b7e020c438401d8f6e001400883af003a316427c8c57003e173c3f8401f90ae17b4091841b0201007616c85ed01090046002801d004a007c621812518ae004462281110226028c277850109fe13e42798c6318be316462d85db098a12f436d87730f620b640f980d9861a0c3c8b740a38022311400f8c43014603dc00e800502e6317c14182d518c60be428b80c901b2316c1c690e9188e147c62740d9850605cc62f80d9038e312c0928c57003e310c05182ff188e072c20c42ff824a4e8462b42d5824a315c0e38c4b0d3205cc62f828301b2007c62180a3003a0b540e58c4702da1ff45c4847d18b50a0e0e38c4b024a315c00f8c4305060bfc63186990702314c1808307189e31347c58c3b18b620ac4268f57082a31647a88c5485ff071c1de4283838e312c00f8c4305fe0a0c63142ff802231140b98c5f0bb631642df81c71896049462b801f18861a641c08f5b18a61b3c1838c4c838f071c17f8c4f01ae007c621830b18a6075c1828c4d00e6028c07b8dfa838f071c0b98c5f01b2007c621801d000a316c3fe8509188e03240e580ed171205cc62f8011188a049462b801f1886028c07b8dfb00ea11dc62c8c550bb63d4206cc01d000a032c06c80c90a12316a145d145104105ce145817318950a2e22f8c4708ca313c0928c570952318c34c801f1886028c62884ab01aa0a2a255c1d905a9117e2328c4f003e310c22f83010df1117e0928c570952318c34c801f188607640088c450146007422f80d918b64a3462c884b10e912a62328c4f003e310c0ec80a301ee0c0c6f48dfb05f300446228025004601cc03a8c4d05f23162145c28b1711119606b845f803e310c0ec812518ae028c20cd3ab05a90be628886df0582067426242d5903247b42324011824a315c00f8c4300ae028c03881d102e6312c17c8c4f05aa035c346801118be13fc3f7884d135d00460088c630952314c3db8419003a001400f8181004a005c1f99089241d0be60088c63003e310c038812518ae028c00e8005060637a417c80c901e6316c2798ff885f30044631812505f10b560088c63024a315c16a8c4f01ae007c62181d1014601c402b84ab0fde217c842902d02e6312c628838118a610640088c63030248140128017003a00142568c5f09b2313422f8173189608ac00f8c4303a2028c01280050f46182430385bf0b82316426284bd0d960a9c1cf83e90806311c31684db18b5136600f8c43000a0604902801118c6313c20c817318960e0462984ad18be007406480d703a2028c038805709561fbc42f9085200603dc01284d90f4618242df85c118b21b7c26244d9800a47c41f986df073e1a7a256c01d004a005c01187b726fa369c1f944ab803e310c0b98c4b0702314c20c801118c606040928c57004a005c00e800509de13fc27c80c918be31643db91630dbe117e1f9908908bd12a60b98c4b003e4e2a20cc01118c605cc1decc4b003e310c141c30f0df100460b98c4b003e310c0e8812518ae028c34c850100220e041de8c528023049462b817318961a6400f8c4301ee007400280110196036406b80c918b6313c1c085090a0a314c6288c5f18b2100488d88448023049462b850102e6312c34c801f18860744038805701461fb43f78ff5109a004211ac2ff04ed071e09293a318ad05ce630812518ae3144141882e824b007c6218057014605cc34681c7024a312c3538c6318c208d4622807103a212a43f687cf10ba106462993c3189e1cfc9ca83cb0e15106600f8c4300ae071c0b98125189608d462281d1014601c463086a718c609d435486a10d1a009400b801d004600149bc8da7083112a60b98125189609d400e800501960364064850718b510661f987a30f721c2c28988430192032c3f742358222))) (q (ReplayFast.packedGroup 6 0x1f021dec62b07f50e366fa867a870719343ac90930dc90e06220857686fb061c37440ad8d4a02b411b835e8643110421e8ac481671e34059431da4764b5c65f43058f121854180c72b0f710bfe206840b1d7a1eea031c06324050be61858e4285df008c01391b118ce115a175c04f0de90b9e3c487bc85ab44cc3de42bd853a4522084c10917890a9e307864b0a0e168a14fc2b1265a3abc73c428ba1be486c1da4283820a0682138c0472231081e023809683e747d43b941df8e220f420e3c6e905c614448b041918e5e063c36386c116c5063e3978b6f0ce21cbc4e24173804e0ae415f830904dd05c61c991da82db331c343415f85620b8a092c5290e89043e38887ba82170cac98341018e1e49ea07bc3370ead037e38a885481bb47d41bc40d98ac211ac2d040d78cce1b3205ac5ad0f2d02c64f089cf0a5226b2057c50f1d1d029697c84891849021e0798f6c80671bbc018c6bf0e89007e3769282803b0d1c7068cbc802343ac0e2400f8d8e19fa006c2b10dd1002e25a86e8800b0c3c7004003819a1cdc28886e88003000462593c300162e2462780031f5d0006000800f016a164c058400380020ba462682ef18c60bac3ee8c4a8003003c000800300620e32001c0010016021c00780f500223164623801f18ae03646218b89000a312c00187d1201640146b4868d001a21c2008c0d91886002c27e84fb0039000e623800518960364621800b1712021c00780f50002007c62b80cb04e200cc0018c551eba1a340ef925e800b17640058b89010e313c00780cb0172001484787d10fb2411c3e780a5189a1fd40088c52814b1f643e787d110c2021c6278001003e315c00780cb0a461f743468c6318c21cfc9ca831f174e0fd41618c53160e0fbc3d186cb0e09021e000800f01e6316c018c01f18ae002c5c484f5021d007e06c8c43001e002c279850109fe316c1c6801d98c6007462f4001814a0002008c229053d000600f80011896004400780cb001642345c4401180220014039807500e2313462c8c45076217540d34001803e0364621800f0196002c5c48055010e0fd400087d10fae02bc40b8c4703964dac4318071036d000600780cb00162e2413880a5000200c2057c40318a1021e00f80870062029600780d91886072c623838d03b2317c0058b892742124c9dc8c56806300c462780d91886002c6af8b888063007c62884010062021e0398071273900c606c8c43001e03bc62381cb0196002c5c48055185d007e06c8c4318a6064406c8c4318a6075c0058b8900aa003c065801f10c61f440198c55010e00ac0188c49045a003c05a800b17120044014841d1f5d021e06c8c4318a6075c0058b8900aa003c065801f1fc900ce0058b890066021a00fcc5301b2310c00f8c4907024e1c6254087801e032c00582711711007e007801f188e021c1c6401f80162e2400380d91886003c0658ba0801f029462b800f015e144c00f8c5e815f02bc629800f01ba029462b806300162e2400280d71886076462f8d2f01ee318a06bc10118b6029462b800b1712163c08540af801e02940928c56801f040462d800b1712003c2448c54801f029462b841d02be31340808c5b014a315c031800f000a02bc2378e110192314c18480de815f002c5c48055001e035c0578c4b05d6029462b850d18b2144c62f8f29106e040462d851518c61d0419083f5018e00140b68c5302e21e8c1f84171801e02bc62582eb01ae002c5c4805501ba029462b850d18b201d43f7884310be040462d851518c61d047f482c30a26317c063815f189a2ed43848c5d0d9616142c692e282db003c0578c4b05d6035c0058b8900aa03740528c570a1a316403a87ef10be144c62f8f29106e040462d851518c61d043d38ba7176a3144623817118b9057e0808c5b01ba029462b800f015e312c175800b1712035c02a800500e608ac68a8f730d1a421c42e848918aa10746b4916908de316463180c70d9e1d047f382a70e120fd41e28e1d18a5040606e80a518ae018c00780af18960bac0058b8901ae0014283810118c203241848c4d02be3454346848f1eba31520afc101014a315c0318507000a03241878c53024b075c0ed938e820302bc0528c5718c604046298c4b00162e241c0837d188504060528c570a0e03740058b89000a03de28e8c6081bb029462b8063001e02bc625800b1712035c00284ef01b24e2c6298e11189a037462d80f70202318c7ae8c55006609c43e88c61200a1a4c61d40dd81ba317c0578c4b01b24e2c62980a518ae018c27b8d2f18c5040600280a518ae018c07b84ef015e312c06c938b18a6384430540f781ba317c0578c4b01b24e2c62980a518ae018c69740dd815e312c06c938b18a6029462b8063000a13d428184fb18b6318c62c830f201d03660528c5700160df45c440d58b9e0682057c0af0163021c62d40af815e0c14626830d18c6003c06b800b1712318439f93871892063c36586cf18b23ee49e940af815e029462b40af810e316c030800521a10296630800b105d007e00f8c50810f318400584951711020e174939e803f057c0ec8c42801f313c6308087001e0014349869518c6315c18190ca801f002c5c4800f00c64f1a007c01f18c6002c00280a5015e312c357800f217a03246268083060201cc61d8c532086002c5c4849718ba) (q (ReplayFast.packedGroup 6 0xa5c0b084108ed34b7c7b284f68baf1da491185d71b3537ce0f582d49bd3169c5cf4de58cca1c843754d8b888637da6c0cf111e0a17046c54d5f8ede2e5c3724949856225240064d5b813a435c02480a29ab3491c0728342830f00540c34d35825226e2697c72124f5183630687b8937300544dc4d2b802a0944525866b0acd185630a8d9a9a5319ac953401f8532007a68ec7111a59346639091449a2f0c4468ac397081133fe30d859e85cf1e2417387b9077e1bb41d287610da504b600a813d025933f61c88ceb843e103266fc26505c932062df84bc98e3098465e4c639df638cc34a8ee298c30f049128f3698bf1bbc0c54c5d8b6a05da62dc09305c931667128d3498ab1dc41ba4ba18dde1d1251ac2b7077501762da805c919b1b145ad47b1887a28d23a1d23b05fd1ace1cb8fd28d631acc61c92751e39017e28e8efa80bb04ec1c886b100ba017c0bd46b1827623346c087710b06014403185ef07223edc1ac85e90ed631543d8854125221dbc86a8c290d621d0c35584a917420a1c20881550b412e86939817e8e87102c143863e8d631dbc3b58c590e860a1c13c817f0d622e846ae47438ed61dc420587430b3531660638303000930a637186e906124afa4bec3070fd11ec647d897d0436166c8f58d2f0e9d1ace35987b11851315e218867e98ab0d5c6c04c538a6a42aa628cefb1dd61b3c72d4c4f9f1e369a37ac2110af21bd2626c78b0c020f443a787510f720f9c867431d863a48ec1e84b4996920a745374c4b8b724d72624cc49035e06b466f4c49800206ac6404c478d8a2a2a58ccb1916d61b145c04c45966e17ec5a64c439be618bc7964b0396b616b45814c2f80fe0002612c1c5006a069a5eec7b907e52f1623a934c97773c3c79084711e552ed6037807518e1175e2eb850f24452ece22184d697632d345b98b6f16d62ec459b4ba78f9e160a2b3c7730acb159c2b28028974b2ae41e08a8a904f1db44134ba181de10141a14843908613625c4c7df26c21a220ebc00d0a2222aa0e9c53f0ea9074633682af0dc9072e0e981d10396075c6ad41d3971207240e98d1c9713346468b4b8385620b82562cf711c2d2a1e0f383af26a124e6560844115b520f605b80c50a9120de41e883712710016205841104360012540c4c90da1294e1ef83b4948f3c4c73086cf1e0921164228f70948b29145238dee80af015c02c8d2a948f18a47974a458c563cba521c127038928f60c88eca94573b349478e26944303448864a139ce2330c1638e9094072dfc5c386b716e527d64ee89e10d6e275a0f2c1e5038927160e285e7246d26be2f287d083cb179c0f2494581e61522370cec50dc23aca499d36d233514762c2851c92570ac4941490d8efa2bca46ec1a5034633e40898025018a11bc2d2489b83d2068a441c54f030a3efc2b9862b1f9121d63c5841d0fb211ba438c077267121a65d99013203d2186285854890bb126427b46078d8e181a278c0d309e1215628884bc90a7061482d484d84ba0ccc345875709ce0b92425c4990dcd21261e08cd6908f0a6497a4141804a006c0a04845a43245ca421c7250f9120f641b89329073093c12d8028906f0f041e98944905f3e7c9b044f1899613c4806482b877e4152413c1150a41208e1e09102903b10ec29285a90aee18dc0d884d6833f4d447d3819e903311045f54817944e249c0fe89f28a6314c42cf481596b62f744c348138a4609dc1869282901f16a45ab47ff8356305a3faca5315011fbe38893208fdb0f1482a47e98ed61dc49e847d98c42395a3ebc76f0ed61dc411d907121521ab23e8c11103491f3e09581390051182e078860a8f6311ec67f40bd81e602f206bc78d01ad1e5e31d93568f070e4c99947438f6e35623a0c66525a91cd63c692ac80c30184944472f8f164c4a0f2c1e51fd9139e07384e684af0f9412b470d87c24372385c6e30dd214544414705a42e0a5237cc0e32171014e07180528deb01347e046e188f63b2a0dec5f108a103560f48105037a0352052c0a525f2120423c84731831029605286e1091a121461146e19dfa124c60a40a5814a3bfa34ed1a11d61181e3c887592259062e30386e10316290c822869d14891b86822907914891a7e18b86f70e8d062e0c58a2b208a29145c1818b14561a7c4fa85f1125607f48228a45031628ac36cc5af17c91aa635f861c8d4b14b43a288dd0c611a7e35286a914863c6434f46cd8766392484446a98d4a0cf41cb8fcf067a062c3548a2a89e7499c27980f68d53352431b46a5831628ac2d7869fa322291234ec89b0d821e0c51e4607831628ac8228a471489062e0c586068b7b0e742de463d8a2e1cd230ec6f30e89182e28580048c0f3854522418b8bd217ac2f08a131406062c51045db8862375a2ecc449222502960528f1a8b870cbc75a45978952148c1da45938bd611422c2c58516f61bec5c045858de21bcc5bb451d96fe2e1c3778b84817b142c05e45018f1a168227fc4ff0192187c63d44ff8c3a366a27cc07f05a513de39087c889eb09748c18cbd21be44fa279c50b12fa3374078800489b31ba437183090e6d131697f8756897f01cc82544ada66a027a255c28d09530c2c13b446583ce0fc222fc2790ea1106e327909885ff0bfc3de441987be0bfc7e24415877e440a201c5290e951006376874121a6) (ReplayFast.packedGroup 6 0x496c127471981ce0b8231cc8010c7230542438c22849f050c0568f71049e096c38c90c108d61cd424b847f04f609f45fd4eb1a3f62ffc2418eb0a18316d438c846b0e6a09ec13e8eb30906300238cc5b50e313dc619982e50bde432c3ab47198f9e43020ccc5b514d1050e05685e90286460c1308143015a157424884970b4e444c22791bb0cba27a48c192db0f1a156462785e3269208cc1af810d1e0602dc88291ef050e0a145ff41478332051a0a1c1430e3133762f480ac8e3302b42f486c70ef6337438c8795091616bc4b38a19159d337669b89c68e3317bc05641438be202b60a192af19ba02b43648a1522461c6250ccdd70922157238cd18302850bfe91683f282830efc17f40ad8286460c1308a190286460c38c911300a21e3c96d80211ee217ac2298f9f0842035c39a814101593dc62d3878f152a466c8bd834722e128660a1918304c2050c96d918319ba08fc50c4cdd8b5a33720a0d1830e6a09ec40691832226014432e878d0b72369c2b08141083a035c39a859b0b4209e413e8613037e3dc43ab4cdd8286444c21891ac8e33050c8c1911300a234b484b871909ca4d6c2298cdd04f61cd28d0c2df05c217b40fc414382861b1c364855d0b5a16bc58689b115f9467e7fa86b306023d5a8c3c6c916e1408621d8ade9d2b0ccc81041438d8e050c48a8b108287050c84286c90d8e0e4c2ae848b0b5e16b45868a5f15fa461c2f583d308a23a528c3c3eb137e082c1f9871b1a5942ae8568a7ca10b0e4c1aa8f7f210a48f20a1c143122a06920a1d0ab19c21b1c2d383bf0b5a283c1a38142a15733842d386c70d9216b45078b0d068e26ac8b890aa922f0e441ee8d710436245a8b8c3cb028545be2358eea97ab2f5414849b78d8226da8b3c3030529458e198806d052d4586941843922bb1c9c25e515b98a61d5a8a9c3091cf944ee406826300512c0e2d78b0290c348bc4305133998e1a0a50ccce11e7a2862897c5ad233d44b648f803a9f8744147e1512783f20b8288dc4e70ea544663458685089e331a886c029198e43b6222868298cf1a2c2228c66a1d7198442250e9817603141114c2d8d8e30b283fd07f16c1437e2b285dea1bb182c20850d1a50e1b9a867c0b701761892865c0e723dd4326387874ea18f1f3c0bb50c5855a0b7a09fcd3d0e9d04be09f812ea18315643fdc7fb0b051cc639890bd8a7e1d5a855c6c7152d06963638b10820b04140d25099877e3fd2097c12f00511cb6396872b0191423e11f8f3ca11b1b245a55089863241f27c9c38f247a0d547c9908584a2097c83bc109025219a27e8c5610cd108861108fd0a0b710c4828c5291bad412e6b88f5aa08f0e5c84d503f8cca4d22816c3d3114140ae3878d2ca04330cc53d501f8dda385a2cec5a30b3a11ac6b44ac58de238020a1c77f0f5a17dc1c383890f5609b40a186ed1589406e39187250191404e39191670a1a1f22807c23b057d175e38885d7021d4036183845c9f6b0d047da500b8bc6402a3fec7fd0989402e388878b0ab2077c3dc909508b9400e1cb84f2a00310c408b8d24996b1e2c65a45d78bae11727fcc7d90b353fd61cb8c0c9abb35743dd4ff1872e3fb63c483011fcf1acc3a14fe5830a3d0a7e9c323066203227b5c0b91ed53f3e3c487210f813f260c983249f8318840644fb9865e45e2267c1870dd513267dc84cf0996132464d44cf9d46133c64f4fb999423aec2668ea486031e2c31083009f6348dc96b81a69f5f3d5422a4fab83d616927bac28f218a0a4a18ec72f06391bd619d8f748137039404d4015802a1bd2447c015111d314e00a8c528e8700543a14567802a159a2b2c0150ac9313600a8c4c904f00544134ba7802a2e9a002c0150009313e00a8c4e9073005441c47cf802a1f3a385c0150e15182e00a860a89ff005427f42ff802a0bfa20cc0150831131600a84c48d9b005436644f3802a13ca463c015118d0df600a837c82db00540b640dd802a0372057c015015d0bbe00a82ee821300540844521802a1482334c0150cd107ce00a81f29f5300547d540df802a037a18ec01506393e5e00a900e9bdb00546f64f95802a4a427c6c01526e93e2e00a932e998f00546634da7802a369a7bac015219131ee00a8c7a8aff00542bf4f73802a4ada139c01504e53dc600a92fc9eb700548ae4325802a0c927abc015247526a600a89a89e9b005491f4f2d802a4aaa794c015256132fe00a8cbe9e43005494b4f1b802a4952782c0152385082600a82089dfb00549194d71802a35c2775c01523e9210600a8840922f005448b4a4b802a292a771c0152111319e00a8c669d8b005485e4e11802a38425d6c0151759330600a8cc08ffb00543fe4d3d802a34f275ec01521d13a4600a90ce9d1f00547d44e79802a3dd2738c0151e99032600a80c880530054014455b802a156a730c711056211743dc4e5b802a1e2c3978611074616e430083e71082032410e864a9caf19ac70f4e4986aa0e4c6c44e33830e22aa713cec10bbd16462c892be9c4b0b0485483070f75387638890c70a71383e33292269c17091c1c64d9b865e09646cd409381260b8a700d26f0e8d34a62fb914e926b17142fb914490af00549b188571269175e18392870bae425222ec45d1a5249f229cc0150e221d3c94085390dc634f43b3810e9beb0ccc9404d9ba1aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123624a8c1d091a121461c4c1d983a124c7854457804a115a0f9c78d0e6a14840f94c379efe0fca24ac495186e121c2448c3c986f30dc2478f2aa47717c4462c5f308a1146e26088c50a352b461aa896515a20a0a91ccc0b08e2303a5ffcbff1d9548de73e86e8a45f442420f8f0c980315045fc4b9d973a300280bcb8513062a244298b3e9e1b3bac80b4c5598aa160a75cc4b3137115262a4850b04de26e2753cd711f461ba2714cf0d1d4d388671086930d2a3ae2710ce210d2238a2845cefd0dd1133e2a2850b1f2e133a759c541017a09ba601cf3115d62c848458b5a98033acc6018c008007000c3724c1b86120ae22a5c1870dc912567878f07092a306a1c8c391050e4374208840b00da48f4105854b0ea60c3c65f83f28a97182c69644db89b6152a255c37306ae12aa79ac4db1e69465658e843b15d13d1e4c18a8919ae2cfa758c57716393aae20e863e9a73111469c4d3186aa159a66fc507128930164de913913ad29e61bd81371efe099466f82df012e02e49e842ff861e0bfa358c2950952102a31cc6390d6112ae255840a93a71afc36289d316ce42b453c48e5894e23925ffcd3118092fe67a38bff092a121c5fc4bff980a122475548519d6248ba34ec69d232a21445ff4b9d973a2ffc23c8bfa973b12045ce523388921502917cc051d8e11f475b522d8ede10ba80bc12f06e93de680b89da9d4f3de475349b594be0a744da5227853a26f2912c97914fe335c59b52178a4a2baa8cad19508e22fe281dc0c72075483e11f8b9aa34b149c21d8dd6a1bb05848204f79980211dc7594f479d8e2ffc2478ea49d6b110472dc5710ebe19e23ffc7851e8d1fa63f687ff20d10c363f48097249d0a9618687ba84cb0a94132917506e604dc7bc4cff89424372618c3d318e920b62af878b19fd0de6804882c854b09941bc82a50ede4692152c26506f203743b78c8e827b0a9409e4ad58f164d8c4d883a30c2216e472d91351e224e4c56a483386223ad2405ccc125d6032217acc311fe620cc17a880aa4071dac85482570f7547ee09a87cf06b60ab48fac3bb26be0a0a862c027066620e48624f79888a3baa6dbc4471dd500ee7bc803a8fd302e419c87e905bd2db692d825d1b6e0b7a589cb6916c22e8c5b64ac396262ef45614fc18c463f02876c4490d1534d61aa8d34828f0d740a350eb8cba43aa625c61318951f663c587d8976b1984876497d80e22ed212bc3ad12f9071e0e386e483ab030c12b418d83aa0632177c01905dd47ce03a928a935316e44d44f23a3e616b42d789b29e2316e41d1861121e607ac9524bd7811a2f5a72fd35f1cbd30fe7888f2308ee30fa8f6cee1182611dc76b46b58f1a1dbc35a8eea98b70b948e182e28127024c62d91c386460b023a1c72b0e8515e63b990fb0af2490a774c25f1dd12966220843d14b146b6924828e96071e3c581517d8c423f9a8b8c6671c3d1ad623586b4a25f157c3345127815a0fb2884c25f009e0dea86fc3e707ca03224dcc3931dd626e280ec0ad20f13d5e1e886211ead26e6794802313713f9e3c58fe69b5f2dc435c8b7c85b70b6c6d74d35872634d491e4fb392ce40744a84eed84be3bb24bfc97f0d7a3eca86ed17d1e85432e507901d144d39ae2d88e6a92ff25fc35c8976a1830efc9004433843e10ca83fc32f208d22e61d188b921b53e763788b669ee334f43dc4f2d809a0712792c1eb0f79359e311914099bb066c86f4a55a6e6295263fc78b019232c4311859e98470a0c7ce4c15a5ae32fc1e84b9387ce4b5a57fc33d052e0a540b5830d0ea12b6e54381e7027b359c1ba412d827a097c128812c827b0dcc1bd813d1dd504b60968eeb06e92b560f781eb0b4511961aa8f7f15aa11947ce4ad586aa3dfc63f83b495a3030c15d83dd172527263a8840b21ba1d5a4a9c3bf212502b605689530f1e2b440c84973a20a3d324a9c0ad12a62b044b98143015a254c56089730bda2722560cab504b20ccc2918393051d25ce56085e912e52b064b98953139228661309109223125ce4a9921f1582286436086c7015a2c244b989d315b610ec56d85b70bc241fa560c0ad14322b04568d21f12a52b0636086c7161225cc56d881d185928662f589c912a646a4406910d06b23cb24e4c0ad139125a61de8ce092a702b436086c912d21dec4a98d330bd22d424b4c9530be2254c4b485e9015a21344e4cd37185925a64a985e90d8202b450c855d091612442d789691392375c5684a198bde254a508c14921d525b689382de92a702b436486c112a6245458a495392a602b44b685ed0d821b1c50c8a11109a2c2250cc6c10d8e21345194a11909a16b436086c71e4a25ca4b6c953015a25b448a86c10d8e2c24199825d136f316c172808f1db525b64a980ad109a25b24a9ca11015a1b042ae85ad091616bc4db8aff0bd633dc5608a1912a5298621d893894232b5405686c90d8215742d6848b092228444db8a61162a2c4c2f58ac11bae254c60a8865153130561a3934095ab02b4360912f0ab92736085827692db1b043638973161230b475f8a3290031c648f7447f889e111c01443bda3020f2c1de40ad99ba11fc92d80ac828709840b840ad82861b2423f80ad0cba27a42ae848b092216bc4e68ad50be2375c4b6447f82861b1c69b908c828702b42f48142849f11fc60541438286) (q (ReplayFast.packedGroup 6 0x1b48f74a0386ea1dbc3b5877118aa48bc61446b18d62278a375c6eb140530de2ef8f351f4a3d4a430cc370c4a433c0638860986f030c05b88609803063c628447188e23b5a5ffc47b08ea3b4a5cacb1d1f0a2992547ced51822123c77b4a598c9e19e45de844114b20f045474b699dde304423e8ede968311dc6de44cfa572151406382b9099d2c2e33d86c5064219f2580d21925492b76212846708d61362569ca550d761fd2568cc690cca1c3c8e84abd86fe129a523c41d0915284e8fb86e2937f19ac2178489096e150a48bc0c3016e0d0a439c1a11ad921861a19316907b1e2c39391e28fcb186c990856521f212ec36d8eeb1c791f6e3b783911dd51bae6d786bd0d862d9a358caed05a2262a350c9871686335c54546878ed61dc40f78faa872312cc37442a7854e2d6a1c7c66b0dd50bae3778f9c854f2c1456b8b4d1b162d4a107cb411619082e2218b20810f082c5b9405d93c22e0454590ad170d01060208087071e426c2dc821f050e0a04194837b06e6053c95282a70c263dd2020c38f00ba010404382132082476a02ec9bf010e05841c8837a808301040438fdb04c22e54738876b0ede05a40a785a118461a1a020cd9b010e010413e8287008641341288ffb041e48f41ba8771068a1dac3b78eeb0e6a064402e806d08160efc7d186a10fca308c2338d6909da3a9c208816f1d963c8c1758c0314251a86208815502de1682107c08721ba0102075c09f0b4101068c8808706f605842088f7f06e6021c1bd80411dd60d5c3b7876b0ee241340758281248a1cd402e8169029e064495285a11d9645f46d18f6d184635a427686eb1d8e300c2428a471601021e1078087071e18f6109841088671dac3b885a50bce1892107c20f15a6021a107c433041d02f605e89d48b27408458644ab95fa10ec567443386e20d54043838f04be084c0ba81e50be60b6a110cb0b08762b72107c38f23b6021a0a6c43d08822af205ecb7121562da2043c087071e426c05e80870b7210ca05ec0bd010e09842f48593017a05342028329010e0e3c1108251009a16e479492711962119c253414d99fa021a05ec087071e083c1b9876b0ee20dec20884ab029a02f4861420f810e0e3c194820f080a16e44d49271029630da185c9d70d8a2782107c329071e0dec1b9808704421dac3b8840d029a083c86180c908da459217fc29d126d021e1c78ffb010d02562598438810f0e3c043809513910bae5808f85246109d65b28fe316e5082e4bc8b3710a629fa04ac33d010f0254043838f1fa241aa043c087071e11ac105837b06ea0d64525420b810e02541c780bd852e01341b8825119b61a8414a4095810e082c1c78cdf012a0dec1ba907306b2308c276842514950256105830b010e02f46b48329065e025448b826104be4494276883d10e502f6043846d128a021c3c6830b071e4abc05e837305d6094412f9249091502f6043846b1dda3baa043c20b04ea021c2f2838f137e0cf497981e10956094412f82ff247a33348be80bc85ff0594636814d02121fc49148f82817b40ec3124087861609d4105838f05fe0dcc1288087017a0a5438284a9018e17942048f7d199902f61c782ff06e60dd40268fdb137209440848d89017a18f475988508c7b179456840bd86760ca43b38191009a0e3c7448851107a02f42a48f97085e10c45ff81170b4e27043ed8eb0810f0e3c105830b04ea0bfc1b98375009a3f6c128810905d6054c35880870c710bfe1c783570d621dac3b88eed122e09840c8838f06760bfc04380bd0a92166c3dc85a71382147476642ff871e214213ac38f04ea26fc19e92f31f264b6c0f09007052909d6105838f1f2618f412c825104be2fe41ba876f06b23bac0b98fed0386409c13c827505fe218475c923685ff0e3c31c908b05fe102a5fcc37120ed18f67c9878d071e0dec1b987710ede0d641ab8caf026e054c2f2917d1ec62fe4194832f248a18e4813908b0c792fe6146840904ea4b0248bc38f06e60d5c358832922c90c2e2f7820b922e15041c7830b06520cec5fc9239180248fc128825f04161234924d37108523ca2105c38f06e23bac233848d0192163c1058174a48720745ad4c01a4720e3c921825104be3c3420e89171801490e5fc830b065248fe1c7916482a7054c2d25239871e245c2a08850a2cb0dcc149835704ed2fe61c78bf908d64594128825f1e5145961c7837b06e6442609b8eea97f3245c2a0805d255e1a7622886388617245c2a0838f00ba1a741858b9508a22fe2185c541071e41ac13084510e0a0a54185840902ca122a34ec05d122e15041c7910906f60dd45ca825f08a23bac235869ca21341ac026837104a241da835c38f052d32be0b28cae82a7054c2cd4fd184a21ac248bc33d122d333663683750ee21dac8354c6d829a05942d14c23a212018a48bc38f0822086c20581e1122e0c741f9903b061e40dc3aa49178822086c20581e106aa245c91e8f7f026e05940a68c271846119c4dc4c238b4645cc28b86190ba232246114c279aa223968f585a291c316243b94495883a3e02246c63f22ca122e2468495092e122c2488c18894f23842538c2711c91226636923908ee122476e4c6d9da6302423e8ece983b14bc5c7847718da000460e81ad1999336e6d28fd1005133666b4916919f5307666c847719b5) (ReplayFast.packedGroup 6 0x6ce02e85e9008206cc11c820f0f4204f2302d05f0cfe1104561413da03a14748f4813d1fba2e1459286eb231a2bb2267d30116410c2e33f8d9720f21812107c05d1b3201742f482390322083c11f8a50852747a42d682a6841f010411c819100ba17a422881b31dd20fac1bd8373022e04a43b78357052608d4107806d04ea133c76b84851d8d08e60d98ee9013a01742f4804104723dbc80e91e907d611445648ca506161f4611f858f8cfe39b458c430b86f60dcc6ff81170ee20d143b5900f137e39542ba82c90ebe0c2c33c42a794ce0f2c8ea423980ba06cc2f48f6f0cca3ba4228893304720a4c1ba8129225d0a4e3b8876b054d08e611f80411dd2027402e83eb0472163c14983750ee21f4452c876b12b929662d684410cfe32946788d7f0d8a32c2149c23f16161d7c08b8a730526294633f9079159124ce02081b31ede01742f486651dd20dec1b981170ee21dac153820f0b1e25742d684410aea153c4998b4492bb01042c7895d05271b1c149495d926625724dac82313132be40c2895692bb41e459249338efe1eb42fb89890f3f11ac4dc458f923647a2107c45107d6083c8f48ac91da908e611c8b0b15921d7c33f857105271b1459041b38b72017602e81b30f3d08d614b8235052509d63fa8a5515a629620d9c5bb00b904f680e851d16fe29ec559406394fe2dac1a78adc80bb06cc130823f0082018c2c791e900ba04f42f28f47010e2fcc5828b2515f240b4532413d8082018c0d9823f04c2163c8f4805d04ea097c128813d0cce3ca209ec04100c606cc11f82610b1e47a402e827504be094409e8f2884eb0e3c13a8b6a871f2b2413ed1a71cda2dda09ec5610b1e010403181b304c242cc228805d23d2097c128823f07d61e3439a846b04fa10bc244915917f23f0c8828345027a26fc60e8ca912f239b44c1405d80ba06cc12f8251126606cc12f8251180a018c0d9838f00b9163e02e81b304be094480e858f12673ae46028a128b1f017480e81b304be09440318c05071f097c1288a131372063e25d85f480bb01040d9826100c6094411f83eb0b1e47a40c7805d057e0e3c2f28f47010e1b1482f438f88a215047988ed31cb246545648ca91369063e020858f23d206cc130806307d629442288541031e300c7778ed315924c3a0c7c06303660944130825f0b1e2944602854108a201048f483eb12ba06cc130804123d2018c12f83eb0ee21dac1b882a7010e0e3c4dc8ac904fa1cd40c78ed68b1f01040d9826100c60fac80e893314a2163c2a0845116063b5477782390b2614b42554a5184be094475c8a51180b19ac7944a518dd2306c371458f80c6169c02081b304c2407449984510a82163c33281911381163e02083eb0b1e25761ba937102d212222c7c1b304c242cc2d380630082407412f83eb0ee21dac1b882a70fa208e41c7816f18d625744b388a112f50e3e12f8251008212242c78f6502ea43a47b589b905720e3c235873692671fd436389c114a2466a0d9c1b306e60d5c3b7876b068a1dc41bd81370252045c020806307d63014342893323d230b415f89bf195e17947a38add07023c8c8cd85a9215a29d2657c451013a32a46ff8ca51daa333472a4ca9887611045704c2d808247a409b812907d6284c30382a71eca3bf40438ac91d9e3b5424090e518112b2621e8441158d24ce020868507d640745098ad10c0e0a9c7b28efd0ef624cc56485af185a41e2564cedf0f2211d476a493392662b22602c1b306e60d5c3b7876b068a1dc41bd81370252045c031804107d630148f48caf1802017415f8ca91a723ca2657c04123d20fac657805d057e26fc65485e51e8e2fa40434ca98a8202747988e031dde32a472c8ccd85923c8a657c04123d20fac30382a708a2150404e80871806380c7778ca91da619dc79182cb0e960c82602d01d0c0e3004153820f16072c0c5cac6c920f121868568b6a854f30a425d89b88367169c1b983570ede1dac1a2877106f604dc08b804100c60a9c342886123d206cc2f286071e8e26fc1c08add94fe3e144eb49bf972a26f20d9c06300820dec1b987710ed61dbc1ab82a70d0a21848f48169068a04dc08b83eb08a226fc56e81b3030231546028f2898ab161c71341b3874e29d449b81b314ad30160a985cd085d2b7603185f4937f04dc5098ad11ad226e40a989bf0976433a430c1690b4e04dc094804107d640745098ad10c0e35a477e89b902a612ec8678ac9137d0a9e031837b02d20dcc1ab876f0ed61dc409b812900820fac56e91e9054e300402e8c050bca4abc69c886122d6054a602c5411e623a62153c06306f604a409b83730ee21dac3b7835702d22b7402091e9068a0fac15385e50c0e017480b80870d8a301489c8b94854f0dec0b2816906e60d5c09b84510a8212242c382a708d63ca2153c541031e3be41534adda03a181c56e8c0181463bf46144add8a82010480e85a707d61144564848915ba26e2564c2390fe9181e75c8c28841f08e410786c91fae44748988b1084731b1c3038eb5223a2b22031c13b134e0dd412f87710ed608e42f185b518aa018c2d0859b0296373c827874f195e04ec1ba876b0ee2269c12f826104a201041f591e90bc616d462a8a03245e018c15f90170b42166c0a5904f204e3002658c1af130d32be09d89a704a240742da8a0298db))) (q (ReplayFast.packedGroup 6 0x1b40bf400f808201748ed823f1b1a1dac0998783028604b420f85f10856006c28883eb001e017c2448d53220a40dc0f2843280bf00fc0b7815d038a0b642d2400f8fea47a41538441001d017602f85eb00ba0d5469a805f004a3924020808504de11940618206810b021402e8d3506aa39bc02f85e50082017469a808506aa48f404f86ed01aa1dd408b90391f6e3ddc185818e834b4c34987418f9d9215740c781a5088231145b940d586aa495a042c05d1a6a00941aa804101aa02120e5cb231a462c7a06ac5b90bc2035443940858082017469a805f004a0d54042820701ab4934683408581aa017469a80411dd2017c042876724a610c43c38775247a009c084802506aa19a42d385890396081e2f288728397010402e8d35004e035491e811720723edc7748cdd034a1e442bb82c0834b15dc0c7cb0503962be42fd8b2481ab017c02e8d35004a39241aa8ee900823ae42588465018621ca042d23d004e04241aa8153249a03546b6405f831e01747248ee91a6a0094013903906aa01040428429084a027c164824b1f6e1dd491e81171efe08fc1aa878d0b3217842cb887301860834232817d06fa0a1c37182990dda1e840d282f303e61ac4103805f1bc225c2179c5ad0f260b0636086c7161106963d084510aba07cc2bb81a4849701740c783551a6a009402085e110e6038695c8c4a810b017481c8fb708a234d491e835500820b24070814f0109081e61987aa810b00948b985a324a649340428d6c81c3017469a802706aa3924103818f0496165c16480e10a6e0a5472291e7118d092e7bf80410582117c35740e180ba34d401283550082092c07042c98b72063a125d24d26b9081e02e90391f6e11440c7923d1a6a00941aa8041040e083c95c80e181c235b2107c24b1296083c78584791e01081e0b486430c71063e7fd804100ba40e47db82071c923ba404e923d022e3dfc69a802706aa42142cb818f1ad2027c3ba858d0b32119c179828705921d4c376830d06161144659857719523f2c49c430d88a20694185ca9514c6466a0d2c30b034a1eac1df8c58834b0694592430b9e1e27040f942f3852a05f419f8bad17b5063e02e820720723edc2288041247a3dfc0c78169050e053c164875304962a548cd894b041e48541e58b971dad0b2602e923d029e01b40b48c268497092c5dd418f80ba34d40138355040e42142cb90391f6e01047248295065611943358451031e494a160c70f0e361192103cffb040d092e5e28f0708f63bfa107c48508e63c72103c54100ba34d40138355040e3edc7748f7f047e48f481c84510322083c51e8a5120f24c3a107c169249218e2103d08500b9072e54f9181164906ce5828b210a522b1a02fc6b107962a7a02ec05d1b121dbc5f8805e82cb3ba412c8265010e36241ab876b0ee2470c53c405f80ba36243b58ccb00bd041659086f11649017e02f85eb00ba09640d9805d21aa045c12c89a700820fac2288165020a40740f981cb032214740668f12839736241ab82591dd20d843468d3b1bfe0b0c19193270582329472a80370452092c40d87cd200a1f4c61d8e2f1c560a0460441058082017412c89a721aa045c0b2845100be189c6c4835707d63ba44dc85e1020a083c161819122c608d47028d851dae081c0b0814f007a32ac6e981cb05e5083e69d820f0f920a4e2129026841f0cc4391901b0a8a312a043d32905bd017e02e90d504b236241ab876b0ee2021c2f2805f06662ad4107907105820a340618169029e3c0a107cee91d724b2c560405f80ba362404380411dd226e41ab8259134e435408b83eb02ca083c80e805f09d6316a02fc3570ede1dc412c829301ae064402f4293819a42a416f82e30646138c64b8469085d083e020805d04b2269c86a8ee9010e36244dc85e517ae1dbc3b587711d720e441378549041e449427582e50526368c0a9429386221bb408b81650ed61dc480d82390aba489435086c50e8d08e62d390e2841f10bc27687dd05ae0a3a0b2c7f5054e0a4c1c0408780ba09644d38d8906ae435402083eb1dd2021c80e830d23d211442a0816503e72b246548b0e82cb3b4c6018f3102ca20546e3408780ba096404381b3866634ea043cee900ba26e412c89a71b121dbc2fa84bb0dd21b8c1ac877108a210bc28a87dd03e6136202ec05d1b3247e402e85eb00823ba402e85e90366114404e83eb010e407411c91e91592083c65282c9047e1812164cac906e637fc3b883450ed6403c4df8e55059244e44ef408780ba021c020805d0bd211440d98ee9013a0fac13a8553047e0c2c107c6c70d762b2410745538bd20dcc3b8876b0ede30a424c85530d8e1aec5648ae713ba16dc4c0455384ea11441f590791592442c107cca515ce277403f89808367010402e85e903662b4411c8451041d08e680e91e900c5083e020901d23d23ba404e805d0bd20fac5648ed7194a26e40138413057e3954107823f1cda277c574807f1305083e80e91fd00de47a41f5836106e637fc1a28673006e0b2411489bf111a092c3bf881b0eca154c3e141b3836617ac02e41b380820fac774809d03660e54130837b06e604a43b8876b0ede0d5c600901d057e47a48c180cd0a3a32b472e8e0723fa0b247ee89dc836701746cc81b300ba021e2f485e1041e2454043420f94be2544588885315e1) (q (ReplayFast.packedGroup 6 0x5bc5b544cb96d629fc5e189d68963011477e448980ee0c4417244858f16186c2af842b05aa1ef42d281e718a911c60c8867a88cb06440424413963a26f45e18a64854b09dc25482a487033d3c3a743738a720df41c0836f8ece49f216dc9810d6e25e216bc3c1133907460e88aae8583185c1f44085810a17e45de865116ed09fe55c8aaf05822aca11ccf491fde1eea0e8cb3712f2212453f418f91720e8c30880c5226903fe5538a9f11062aaa06ec7110eaa137437140d3a12a2fbc3dd4061974a1a8202bc6e50dce19ac25e40478346079c0f487bc806f0b6c12c824b203a00dc390804706e6435402b826f2211015e16d8259008e4074125803709ee1e24390874125be404c3b4818f1a760cc402b90b4808f0b6c80e824b006e1c840e886650f120964023826f0e8209fc172809101ba0844014404785b64074125803709ee1e2412c874125be404c3b48425008e09fc17240478e420744332878900c20dbc023856680c31c8497a80dd0112018402bc61f228900de16d901d04960964161878f08ca11c45eb85eb09120e4c7bf837321aa1dc43b5876f06ae1e0c09b89b91d721f6c4d7841308f6148c15580c9090a0b5c4be823502c2053c0b481910a92015c2768c230472386c6f88e4b1b3e33146ab8f2b044e00dc06981ad010203fc852448587261212244d01d1c3a092a238c2db04b20e4c8ed8470890b0b6c12c828f0a464c92238c47105b609641c9837306ae1dbc86a901d049604dc4dc847b1fa6188c0a592a502d208d2234c4bb08d111ee25b87270dc511d604386e90dca006c8ae44739c861ee2238c2db04b20b94735932488d3187c3de8adb0bbd0b6e16d846584c2117e65e901c825f111c09744298852054a16dc2db0642092a219c30d049510b628b84d885b710b41258789203a1c8433282db0d5a10be5c592f0885b1e3c103c77b040d10ae30d878b105a3c9416a442787260e5609d85b506f6094450143818e224a043a79245004e3d3a195c7110f161fbc195437d8e220cae2eb87b886434074186c7110e5e359c463928086171c4486d43038e42436a179c28525010bae33587890e42027c35542db86aa092c72b8d3485b3232c3d542c9a3a62a8a11ed1f5047a0a0e4b2828301860aec9af42c785324522160cab70a66268a15fcb1d137a29945e18a9e854f01fc16742939ad2445c37142758bd21142134c27f279d092e1c9800e840f06443c941cb839647b20f2c28718d9072e0e58c0909063b3a0e5c48f08ea302a0dec1f305821b045304173889e36da0b7ca7f053a275a02ec80f1d69003e02e85ed001d02160428a5a81332f345a08dba80c70b6c04c803f00c5003e00783551b1a017205ec0c71c69003e02e800f0259021654989ad00bf2f0c574400f80be003c04280bd1b122ad43eb8ac0817b010402e805f037a00840078085203a47a41f581730862035c0b781cb017a44440f241cb9df61aec0f28a8482e7009c15f8041203a0fac2f88f61037a47a40b7817301ae02f40e5844103ca1aec76b41bd837a1e6a042c66b010a1b8c6c48293158107964ee8b77215a2dfa0e5cb1d162e1bec59241739db239742208220817b475c5464093a21644dc5bb408580360094013826f010a152c25b82b9248a02e492c405f804e003c020805d00be09bc0f28093176a05cc21881cb054e02f412586c50d762dd44ed8a83215a2df20e5ca5504d21fd205ec207017905ce007805f00ba09d40f2804107d62ed4013826f012605cc05e82071d3d05ce2f8802704de024c0b9804107d60b1c0e584411dae395435d86c51ef22dd2163c041054f0fac74f427580ba17c402f8bb503ca01043fa82a714aa1104134cad32215092e33f823f23b5088658e922714c9081e1758b131559072e0e58dab1b59024e12c809283cb003c06b41bd8ed6363202fc1bd00be10a420e826900ba17c4020818f004e003c0f282070f060fac15f8221049602f435f89d316c1092e2a086c50d762b941908b510a4a3b4a110ced71df6314411084411b5a072a103c04104e9079602f842900ba063c00786e2837b11ac02f413d8d261a44716405f80ba050c02e923b00bd018e05c870480bf017c007805d008217c409e837304c2018c333824c827b1dc491640cd8d6e380202fc00f085a017c6d9839500ba107c2f8804100c71504066405f80ba107c2f8842d0932010402f901d001e0fac8f48269027a14740318ed91df609649b286eb1c0e310433b8b6a827b10b41264063a03a47a409e806280bf003c335805f0dc503361f58275019a2ffc76784871db9033677084711de5017e20f81e5085601742f885410d3a083c0b48d8d0f061dac02f400f80ba17cc02e812d00ba003c0c78515004e10a45cc85f1019a06f410387a10f361dac3c283750e7205a48b34207804e42a455a8041203a47a401390a9083a006c28a83eb004207cc7688e5508d647c439c8d5101320c0c7698ca51cee132c16389ac837b284c12c8333051d033600781bd08d603320f2c261014506f602e8783001e063c21484271b1a1dac614418f884a04b2007c05d0be6003a0b7ca7f16e621844eb415d8aee15b42b840d5817202ec39b400f80ba050c6c6800f037a1dbc3b8842f025902163358a12801f01746c6876b001e1e742dd800f80ba04cc096841f0a22003c1078543206e) (ReplayFast.packedGroup 6 0x2d2a1cac2b124423a0a1c9c0bf02be349c047836f1ae2075c3b78187032a34321c7c29910950dee158932b002e006c2f183770ede39946864377801a075c25e437592ee3afc586436f856225241dc92610a223f221abc6f321410c1607691ee829b053425542f9a66a4562175c6211fa50b6e01f81c48583428481982bf8dda49da145c5590b6a2e9a141c211171109fe66d80290ee211ac2d2427d865e2db2132c61b0aa1098618287210f1213dc306915e84bf483401442598e224a0a128c3df03bd092e1df8d08847b0e5c4d442358a4e2b6210ec3df0cbe419c3f0840e838f0ac40e3420da656012c0af41d183d203220d9c78d1b4d063e106821d01bd05c61458cc10ea505be65e80ac818f4a0c67d82b9018e457a0b6c2af038d0596663856682bb1c8494141538b6a34920a1cf3f19f2167a09bc50b0a121efa099cae1166e12845b5412f8f6a1edc42b412d85620dbc73041298e521c9c0644109853a3e1485886d281ff1c443c581df08e640343dc40dd84763892069c3e124a1021614c84990871018e05c8327060e25b417084e90ea901865a6897903fa2aba02ece7f0159003e007824a806f2c142218ad6801f003c3c4803706aa0e4c7248d351af23ba491e80270cce0bac6988282806f003c3ff800f0f1a092c02e855f0c3600dc09b812902a645bc3344037806e092c007805d0726435469085e30082157c3c6842b0b4e0dec29984cb047e0afc220815c80bb0e4c125800f006e01040308d8d026617c43c18143068a1dbc7888109010a132c15f805d00c5018601b824b001e010406e813b01fe4b6c096925b03a204bc030805d01a504be007824b026e1c8406b89b8825b00dc020800f049603fc96d80dd025e04ec030921f025a0742097c1370496003c3328721085e1e7c5f140ff81ba04dc125800f00823c448b889b881bb010401b83930496003c86a8d2101ba4b6c07f80610212132c096c2bf00bb2fa4362805c82130e4c86a824b001e1994390842f17c611ac977810906ae0d6435a9245149601ac14b4109801e0ddc6d28a4a81ff00dc1c990d51a420104007824b25b60e542ac85b50996160c1bd84310fa1037686a824b001e01044d890db074643cc0f5891703ce03741ac868708d61a9c525828e81bb003c1bb825104be0372070c6c51d6903764138cda81a7042453240938e424bd468c8f9b05560b02042c789228e3f6438b82f90d59013e2178740801f092c8c9800f0be6013c724824b009e0d5400783931a6a0dd472b8e1f0bca08f2031ca8b13c22e947c28b80809f003c2f9824b001e0e4c031804f04b2362455a83330bca1dac3b783571c4a0374172404f801e018c01b8041009e1794219921f09960afc22080850d76024a042cab322221372031c393001e00dc02080631b1243541a281170bd6021413285e503a2018406980ff09ba37dc22089b481a72a145328a6d0c9e1e048294063801e17940708137001e17bc01b80410f160e4c031806101a61dc43b7860704fe132c20984dd088237da069c041006e003c1c98063238a034a07fc0ff1285018e13088bf1a72018a084c9b5153d0386007803700820e4c690837b047e1794069c06101a614ec55740d389ba03845cd80d305b5038626e80e11b2e25e2070c4dd1b2e034e53f8849166d018e3b78eeb089a1a22027c5ef001f013c7788393001e013c3c1839322ee010401b806301a608fc13080e1071e132a069c171009d018e1c9800f009e1e0c02781330726013c1ba835906f6097c2f3878b0ee21dbc61480d30a961ca47d8812d08f6082403181c481c317c4027c393001e0e4c0278f7f04be0944070856504c248f41aa8e3d0f16186c08484290cdd04263c5825f04a20d54695819d0fc903861c9800f0726013c7bf8251247a097c08483551b120a0c8fa8e571c7a3c345c690db0be9013e1c9804f001d017e5b98aed177a2dfa027c393006e01043c5804f1b120d5c02f861b0bc61784070812f02da480c55a81b2825f186c3b8878b107a1ef416a846908de1a1a070cd890ede1dc486a917502ca0a4c0a9405f8726013c6c4835700be03849018ab481c3464c02f8393009e02140b28041031e00dc0d9408584b2269a02fc393009e36243b7825908ea148c1558393009e36241ab90d504b22f5411a8331029e05a47e092a4809f1e2c1c9804101c20cac027861b0abe1ef456d90f91d8237cc2d2404f80be04bc07080370656464c027804102de021435d8b1716762b9c2b78b52825f03840208ad480bf04ec07080370656464c0278393008217a40b7805f047e0dea02fc05f1346250c54987b11555017e13e843d135a017c52d404f8f160e4c1308d211ec21a14027880d0ede04bc23040e1872645dc070416d8f16186c2428df317bd038623280e1006e06cc2a28261084e11941c98137025213b44dc816d004e15843c5841d0b42053c11a44ed826e04a4663811704c200dc2d384ed0d1115161c98d2088cb178c01b842700822864232816e8a670dd41bd876f06b230a425d8a4a884f0e4c2138c7101c200dc8bb81b388a215040c881f31e163cc40d9898724862baa070c3a30082038487944ed886215dc58e8b170442452459044738e2211cc08744dd950a26044248b3a8417082c575416f95c22dac53f8979166e05bc26cc185235d132e2658aae82df)))) (q (q (ReplayFast.packedGroup 6 0x1d4202fca090cbe39fc282915f0bc64af202dc0e303f101562f682b90dbe41142f980550042197c29c85f11a9d015636f82b50be6003c822822f0c3e374430388f30036010c2f385f107024b2c29c88650e86169c1bf86390a32441402a8f4d038a37740e5805b0aba017a02dc14d00b618c20a6c14d059233845cf8b0480b717ec670897080ab18e4882853925961b2c39d87510dc60a144638e910eda1d9c27780bd02b2072c02a81cb180e3aa43d381bd187d0156603805b00aa026417d870900de033c0e6906e86ff45a41bf874e8e872af4245415982b2169236fc03520c10e0636f8380857308bc15c8e89269e418230fc22f001e09aa17ec7110a724a0448180f30a0a1d0c17e927d0ece3dc408742fd85fa3b1430f90f70bce0f9c73e80fe8e8714e44818505250203cc3888f4f00ae009c17e8ec505720f9c0ef436f87be0dbc1ca47419a1a1dbc00647238de237543d785c10fd91c6e1cb8d94819b1bbc06647178ab2111c2278c4e8aff179432f892b0562323c1c88f5b1dc60c3c686935f07923cfc80843af875e3822297cc0b08f2303a25fc74d0afd115e00b845688fb02e47234477971e1c5c23e852e80b732745c884771935015602a805b17f508ae83091ac80b3016411542f182662ec2115c22b05e212fa38bcc491ac631246398cd2847708cc11d46b596d604cc87a409ba09a026c859829686af1afc1ab46b1970a47f42fe8b7e8d5f20348d4910c8d5b197c00146ab8a5a1aa2216c42d0b451a9e2fd86308d431434385469d9306047c58e4699962e047c4c04691937a047c48e46778cd606540c38839011e057a33ac185144919ce0c290548c1b0644306466994921adc52046678cd62112321caed08862c9231ecf31242e2d6a11dc23b010d183631e860d0c7a365c321843d135918f631e910b13b9190e12386750bf2281a31ed1a32635183621e8ae68c0f013413546058a2e1d4a2ebc7111ffa043c3dc81ef18a516ee06f874e82db19b40b6458d832a0eea216c42d0dc512ce25980288b1308cc014436f86de2e0a2b6cea11ae1159e1978565872e18f22a9c2b11d41152608f836a8a773b8434c8e308a670ac424f831307220d7441c44af8562057c048808d07223b8c7ad935f21be04a425786e68a570a64978449f856202fc0af839101223b8c7ad80bd06e511ee1a28475847e14ca232c71103be359c03183e887930ac472f43c787be0e521dec7111f6a0c721bac2b1194e075c6f38d7086270ac493d87251cbd090601281a0840f09e470b40ff801e090422f891b13fe081c22f891b04822a444a38313159e0dd483c8ae3203a03fc3648ade86eb3afc55f91810bf6178c5654313801e0dd216cc49905321ba2120c00f203a0b641ba83bd0a76246c22f820704820dec189847b20f24bb43648a7c86270dec48d845f040e15943fa8fbb08ea2d3a120c53b1236117c1898465078e090483c85490d9227521e3c4651236117c0fe90790a924232120c07f0372045c08e81190a92234c03f8b4b11ea23dc2f18153166a10c42db84d71f76127c24d852b07920f1c6a182411ffd119683c845f123615242a943138aca0c4c4e38e8113b10c4e03f8313169e07f42da81b9022e11944698b7088cb3494218893b09ad0c4e3bb8d33069a238c87390631a36460453d831308c915964b3896912f511d61bd891b08be29bc2f18853164d0ef61ba853b05b2246c103845f102e0ef48738a3b20f211d42a4c711189a0caa1dec45f12360dec4f38927104606142f18a1c86eb17a416cd01d05b2117c103891b0a76152483c90cb077a159436483748acb0d1c83d8b1101ff1fbc3888c4d01fd0ef61a38ce120f60ef457e454985b2117c48d8fb285b3117c48d853b20f215242b282d919761b2458642d986160d1c83d82d91621159623a830b05b228ea2a4c9510a92154e36489768a930c2c6c8897a8a8b006c1bb453b88be246c103853b1a6e2aa229dc5e9001e117c103891b127e2a5c65d89f28a67329c27fcbd1017d13762df8f64812734bc04942d98ef60f2c16c906288f71fbc07f446992ea4a02232c5030a3d08e61e58fde846b0efc5794207846a081c83c8789072e034c056846509fe1da2103c45f0f1e11a42ae8207072e137411a847b08be1e3c19e92e5034a16bc2f18967138e29bc593878b2016061411c8047169235aa26ec2351fe211a411a800f08be41e405686c30d720cb426e44ed822e054a274c83d08c1132e3278532895739ec51444198f16106211ac47b08be08d483c84cb0956461a265cce10b5e11ec11a90790996117c84642358d8e08d226eca3f223e276a11ac55d08f60fb427684dd09d20fb423d855d0b5e2d7411a843d22aa347a26ec47b0aba0fb400784dd0b5e274412390288a67091c33d44e9a00613a2276c5af15b113a61f6847b0aba13a42d792e113a113a600784dd8b5e28c2265c47b09570e5c19e846523dd1216123807f190d11ee00785e9262a117c83c891b08ea1b245868cbb12ed11d63648a3688e7375c4cc4469865e347c73582de88cb01b419d8296800b0e5c00243918cd60e42230c3971fcd10ce3c48742885f02dc8d0442b801e452a214c65d1421109e1d68d5e882717dc522437381ca3e2a196c53925021c4419b832d06821d3c7cb83e30f7643dc3b58ebd0c3e3e641b9437586ea) (q (ReplayFast.packedGroup 6 0x2ca2ddc08f05c113ae822800f141a16ec4d985cf09d6183457e91230015183648d8b0489d729740078a0d160a246c57e907909d640f22e7d01d160916ee822800f141a2c1480e911f003a2bf2209c41318863cba0c6cf57228103ee07d81af0319161e32091ea84eb139413a85428b0b107c5db8f648aa716fc7a8452f8eae0a1c34245159eca166a282c51701910dc61b887de89e716fc8af44ef9d0e3842275c23f02dd130e2f184bc8927097434584eb05c60a6465e8bf10ece43b42f9884d24b6003c22f918f0006124c8a4818b1c722c72249cb21149232ec4c3448d878a1c8a244c15502290bbe63e8a4885b7198434142bfa03a2adc1e08a8883a707f41ff84891bf1000e0078a4100060bbc15f40038bd22d4c0018ab305de26040fe81d321ce2dfa140d24712d9074e2f4800315660bbc4c081d316f62d4c246828083a7000c5a982ef1302178c59d82db1566074c54285ef15ce04b45bb84a11f760efc3c583d10f7a1bb42fb86d10ebe1712140c2810e76000c55982ef13022d4c0fe85e303a62a1416d84c70a523eec31a83bf0bee1e2c2ac881f0b36167c28a8f6519f225241dc82a90e6512362d38be685b70bbc16d800f057e290216dc9dd00062acc17789810bde2b9c2f4807f16a614940fe8dd708620b6a219c4a11ba9074e0e980031566003c52083dda07a0f6e11f92ec87330efc3de87bb0bee1bb431a83f70e910ca681e823f07f2416468441d393ba003c5208003156605f6630903c80f71d6c579400380f60ca45428003066e0e642468c8902fa2d4c0e985371ae105f60018329150a0e641ed83dd00f612346448c5315ce10cc4c083df16fe1dfc1df8af3103a05f459d448d86522a141cc83df16fe1dfc4a9447187be0cdc07b92670a1635c490d80e7170510ce1948a8507320f7c03d800301ee499c2858d710aa6486a1ccc9ab0005086665382b124c2252491083910ed60ee46f3851118f63d9c366400380f6000c7fa41ef856249844a4922115ea144406a8f6712d9000e1948a8500f60efc1ed83df16fe000c5b281ef0b0a46720f7c2b10d59000e1948a8507be0f6c03d8219056207bc001864d0ce211c210cc329150a0f7c5bf877f077e0862194c07b2132003c52082ef13020d3c82a81851676178c83d8b1685df17c458b85ed16a6179c59d85f30ade2b9a0bec5e3162d01ee0be807b050317bc573407b898e01ec1408397067a1d5c8f780ed15fd0b6e27681b880f70b6c007807b0c1a2d9203dc07b05022d4c0be8b7b05b62b9c294800f14820d1c4ee898115ce01fc26b843102a6045c09c812b06d6331c66a42db8bde05f60be807b057f1a6483a4281801e0a045b289cb14820d1c03d85e90d320daa140c5e1167617ac5738281150a267c5bf807b001e29042f48b170d32153c1a390e106d619646f0428193ba01ec4c0807f001e29040c285e912022c5a10cc5850f5501ee2f689dd001e29041a3821916ee00d45428f85077e01ea10cc5f1162e2d4c1408b650cbe13a45bf877f04320a8e2fd8d4b057e1ea2140c9dd001e447c52042198bce2cea0f7c23f034f0cbc16f418f99061b4a0bec00f1481015602a8c68826b2da4151852e824f003c2f685eb024e03fc0be85e9026a014424641358bd617b409380ff02fa122a093c127026a1d5c14287a082fb0a1c3ab41358bc217b42f485eb026a19c40f9817d031e25345668de3158d063e0be85e90bd604d433881f3024e08fc2f6864b03de069c3e2818f0d3907be0d3913d22d9069e7368bbd163a1c3c58b417d826a17842f485eb144a281c50b817d0a9e45b209ac1270bda17ac32581f1026a28e44978a0702fa453412e899a82fb17ac50385e9142e10ec2f08a250a9e17b4497864b031e33fc0c54135a246049e093868b0d0a460c88b8b32824f17ac3ab85e908a2083c28a935d118d048e007818a822728b435b8a26816719a451c4011867a0ca419d839702fa0a040f780110a2e048c21980b280230cf419d8397043205f403581ef050e0cbc1cc80c50022044c2f6820f026a17c47cf8451197a00d40934135872e044c0be87a1067a07bc4c28287026a0644342842918cd04d619e83970432044c763839703de3adc23c833d072e08640f786e08227044c0be41278bce069a089c329065e0e5c261806b050e07bc4c28399018a0cf419d8219002217cc0b48213007e17c42f685cf1db610341d78127004600940ca811321a219bc4704127938a30941d886e680230a1c10982db024e05a40084127842605e41078127026a0bbc7bd84230be61a142284399872e084c1cc86f483df0ca419d839703dd05f60be8397067a086442842a38926120476e42198a1234f410c894483df144c05081ef0545048e09180a082fb084c1cb85130dea07b42c3817c8987084c28786f5072e0e660f7840c85b717cc0a782da831b17040c6438195ce2bac8c58aec86eb1a444cd42179f52085c064420d8f1e17c48bd41c79e761e4a04ac65f191e0ac4455800d012a3d6c771931f06ea0c4a005c65f1d5e0ac405181c70016083217dceaf07290b261ef833d1a5a1d5c406810b25020aec79042b984ba117a0e6c23f1979072e1cc84f2837b0cf44e4414d8efe0e1a02fc05f17c2053426184bd02b302ec06285ba829b17540a68be10eda197c48f8c36829b178c6a740e39d12) (ReplayFast.packedGroup 6 0x42dc85c8e1105c11cc635d8730835b06b4102479b8dca2154374479186ce072a3c3c66124a51e1619d8ec28f071b843c58c7b031a1ca47e0450583c614123bcd07514991da683a81ca8eab04346d2421182062114108445788ae4ad23a9c91b0fe91d3e007858e8d5b01dc96c44cf87f61e9c1ff89130c6910ae267930326110a06028842a81ab197c37286ad01aa0a023a1c52907320fe2399d10b0e632b8459b8b6b1cd22dca22bc5ef08ad1c8e2f785b08dc302ec393818c85fb0ba41148e4e812b025417dc2fb05f91b7e89180be8ccf08fc94f82de863717ec3d742198796418c1fd831b0431161e11f880a84df1c3c137403b807644b21b8c6650ccd03c60788586820f041c1b846cd804643122c7c47314910ebe0f383ae84ff1e3413f45618ce2163a031c30f00c504be30b812e81d71584075469791362372165c2cb1bf11a3634b83868cd34a0c14c8f328cb31dec2bfcd43047e15fa0e9c23f03a517e611f845e8aff05bc3c94471901a09745fe913f0666316c854911a87e74c1465e4219868e29ec8c08d431f42140c0e7917e81c7038c65e420d8cbe00347578f950afe4cb207bd25b1012124c93380f70a1611f488290370cd24a4c41a847107e5072e0e58a2f041a0ae437041cb8d9a044c51681cb0419044e0898659031628bc48d8a27237e08320f7c21903dd044e08985f90d9a17cc36f873b146219640c586cd041a1a3439192a304311c8e61883588bf321b436642fb87be0bea089c6590316083408991bf144d044e4fe86590316044c160c5f9087a19341604659841a19645138723145e496c6428a288e47083432c8a270d9a1c2619785c304ba4a52089c6710e761b3408986df909e28a232cc91b145e19c439d86c50cb227f42938541087a1b7c2288f0a8dbf201436646598d8a1962367d2f105323cda366c6cd144e411448d8a2e85e70bcc51486cf0e1e4cec10646cfa08a407451746cd85e628a492d820c85e70bcc10686cd208a28bc35e80ad1bea28b2366c2f313e21b3435d8a268d9b28c410691bf03161bec36646b9841a1af405686b9145a0ac489f8a2685e70bcc51889f10d9e2e8c51646cf93e20bcc5188e95041919662f7913909d50bce5fb82f28957483c25742fd8be615fa179ce7b145d09be3c28bc7254108361069045145d083636784ab041a1b7c514877905fa1c2432f8a290e220964137852319b21a14179865885fb12ac36f8a290ef21e4c10686df14521af417e8a2c8e1339cc51644ab815a1b7c25546cf8dbe28a43bc86ce841b1b7c5148779041a1b3e82e8a26841b083473f86ce8dbf1b7c370c91b144d1b7e36f90ff20f1057639087891052057236fd2db2226083610686cfa24e28c2106c4311322197c10689250d9e27f422f823f05b11b3e218878f089245ec2f28a1a841b28c43c78021145a1ddc1068fd685b30b4416c85b68d9b29ec51842d3848e0c64169836d0362234a35bc78b19921a6699a8e56815f02bc27b466fa67a42c47c2425584aa002a323c81507fe2ae223fcd131d2630f46628ef70c8e37c21acc35908fe411453a9231001e3cf44f242db88de21d416d447f847e0d64337918314e211fc53a92311f9511fe6a6866e86b31e6453a855d046308c43cc8a748463169c337845f047e156423f8fc7046205cc1ac8d4313c911fe337845f14e21b0408a825308fd04562f185f10ab20094214812b029204543b58b012531045601281150ee64d640d185a3018a3e0223fc55902e611fc14586611c3e0fb453b417386be04ec0b985828cdf29bc822891b14e919a619b880101ed191e0d8802e85af0b5c4d146458a9e4c84512464198be2922309c1291c6500ee2f2803a818f306c06345d1815a44722dcc5e7109914fe438886e8a6f1b3c0c544c58b5e3c62241c68b0d06198489d44539822120c76f40df8bc2037a102c98312c612844a640df8b72037c09384c5003614fa093d2410d09037e2e886830bd6131409385e908a610748d88edb0e6217b404b80df0c96282429b800f04ba3ddc98a882f10f605dc0bf8cf90fc21d4480e82050772183c1d191e88c1f31ac0ac898312c625342508ee68ba31314330853f8cba0dfc59945378bd614dc14387570a7e203406f825d10f617ac01f82891b321d4490581270bda1744307817919f22ac480e8cf91306258c4a6820509420ee46bd8e511d2e0e8449b460f801e17442f485ed0bd61f7c41784290d0517461438c768a6f1a143458661008a201a262c4c50c761d5a262c60f0c26231a210c18b0df62932093c645024e190426241278c8e049c3a7424f8cc21a2206fc5eb01bd05660ac849709023b820acc24f1825037e32f80df02b24b2c67d874d197a1a0c14387e1052621420acc5e1245614dc0ac40df8cbe174406f85e12455037e32f8cfb217a037c2f487570d06108430985b902963d7a071c0e3250519667108a2a845f08bc43d460da03649ea0aec72101a634643c4815c8b9f0974005447388e6245450a42558cbe003412a8267265a12ec014459188620172239c5ef0be203fc11f84730b2244a451b45918bde17c407f825d0be224b42f78a05133201fc07f90b308e617a451685250a82330a239c5ef0be203fc49685e9145a281448d8a3700ba10c4292825d08e509861308e7e82bb05742c88e0e8a2b4b4c28a40b3947e))) (q (ReplayFast.packedGroup 6 0x2661f7822a80a301442c080510132058408b809f0be200642ac85e91f8616d409d81630bc6043448d80a51a8a13242d78ace8133014408b80190132059c0a885b5027603742f485e3021a03d47b284a6821b1de43b4810d0bf641d4512410da30241d44fb40f58bd2006480e891b06e200341f587f5151e16bc1189069039503762c08050813301442c0809900a2027c2f885590bd216d409585e3014a037403080fb0992150488281a101e903ee4a68a9303fa2b5a07acbbd087a000c7518c9b1aee4b2c0d640dd827617a408b85f1123603fc6328816814b3d94714814f0b463e1c8f5820e8133014404c8dc1014a36f423c85b51b8502966e080a51b76121c6e240a5883a192204cc09f00a202646de85e91aa203cc07682e5179a013471b8dbb091e371204cc0510bd2116c04c8169029e03b4472409988b6160404c40518b6a17a404f85f10032156469285e3256a037407a81a1014a168c02880ea814b349495a85f10bc6156404f85e901ba03d40d090910032029487480511666166c3b58d6d021a03ec258817e821b02f487480bb02b6043426d850b0dc640748f4860e80a302f48748431083a11b47b2850708aa014407f8003022a47a44a487310e6504566358dcd12dd029669292b50ab217c404f85e301ba03d40d09091003202940ad8157022a107422a8fd30f6d04562cd876b1ada0fac086827501e61d4c0ac845308fd04361f58477106e04d2052cd250bc6457c2ac85f1013e17a406e80f5212203ec7e18f6b02aa4f043db80a50ff503ee69292b50be2178c0d080190ab22ac40bf80450ff610742cd876b1ada1e7441b8d751d3636e474e8e9719d2326431584fb01f503d6062814b01d7168c24a859e81bb027c06e81ed03c605e46d8817681bb17a400c85e3219e47ac2ac8d2509be424495a809f0be206841118625209e02f428980eb1e0645cc3b586e31ada407462d91e901ba0a2430740eb8bc600642f486250a26413c86785f10446349495a81a123d6137c04f80eb08aa011431f40eb88461b8c80e80dd02b618fa06ecab1040a25344b785251d75029620e8b9c813f027c2f882710b6216d42c0848a813f17c42d885b502a6115c84884e700963aac01440198be2029400c87210bc64b7c3e485ef1ec9006605280eb01ea1e2c2ac85e3013e00643e7823302d900662da8019014a03ac07a878b0ab217bc3fd823b01b9027e05280eb01ea027c77a80190f16003c2ac85b50bde054c11d821106bd027e336828a803317bc87880a501d6003c00c801706be40fc07784650ab238f432f81910bd20434188809f0c7a1e9a086c0190df22f62077c0a50f060cd4077808917b103be05280eb01ea1b842f185ef097a13dc237800f0f060cd42f4878b01de1c6417091610b623ebc31c40f5801e1a62077c0ef014a17bc2f182af0dc203ac25e802909ee03d467d84ac81eb17a400785590fe2162c08686b681df02943c186e125ae0c9410d840e81d7029407585f1078d03ae2f785f10b6a178c05282b10f1620f41ca805707ce2e5c0a185150e81037608a8172814b43c4013d01d004d027e12d80fe804f17c406e85e3004e0cc42da878b0ab2027c0a581d51f823fe4064409f8b6a1e2c2ac859f0c460baa013c5b501ba009c2f1825f0f1615643db809f01d6167c31180a51f8103ae3c5814b029200a40528fc10192119c2cd40a587ca0aa4120409f8f1615642da825f01ba009c3db80eb029200a40f2841d0b3617dc87d85ef0bc602ec26080ef013e1c8c2f482e505c20a641d6858100da1eec0df80f50dda09ec2a080a504e6000a0f2c5ef04be03ac05c809f0bd2054c0a8814f01ea150496d870481df009c3db814900521e2c66384470f0e0b8477a85951b1d03ae12f80dd004e1edc2da85ef0f1615642d080eb083a3b8c6d384551f8e2112075c5590b6a1e2c2cf85f70b42037401385ef017602e412f809f0e4617a45d382e101d611ac1728299075a000c6ae87bb0dda0b6c052c7b103ca03d428c8bbd169a018431a409f81ba1c8c2da85e90ab243a47b580a501de027a052c78b1f8236a42cf409f84be037401387b70b6a17bc39185e91f861e2c0748bed095a00a417082e50f6a095c6f6809f01491ede00d8c6f05151ed63c587bb0dda1ef407480b70b6a037401385ef0bc61c8c2f490e909823f0c12f855904820a645f684ad00521ec43da841d1f06055c5ce47b582a6058c26447b195c246e457447238f16154430d86230c4207541928fc1043645e212fc5b501ba009c37c878b04be1c8c01284291b4d1c8e01386f90052331c2238c2084bf037401386f9095a097a37cc01b00960a2a256c02508ae0a2a12fc5b501ba009c2f7809701ce1c8c0148a470b6a1c8c2f7809701ce18fa013c5b50f16156400c80271f1e1fec2f191fa81bb1e2c2ac80dd003217bc11d40dd8b6a03743d8878b001e156439185ef04be054c5d38271095a029212fc5b50bde1c8c3c5800f1eaa012c37c87cf04bd03763c5855901b91ec63c5800f05c60b843d881530bde014412e8fae8f6304e42da85e90f16003c14385ef04ba0ccc2a08faf091505ce2da8559005205cc6638e1e8e33150419b8719063909067ad8241077119d633a89ea8ea71d4c8f447a78e96191a157c0270cda0abc3cd47a1969a2cdc5b9879fa05a29fa3cecfe12076) (q (ReplayFast.packedGroup 6 0x27ac01dc03b00d103261a38653217604242a78a6c80d31e2c2af8cb50bce4c8463c871f03ce2a1c1f48f8f033a05940648263118e01a4139410b8f164b6c138827b101a042c13a833f0eae03b49a3427b888e093a138c5ef0f164b6c06f810b237644ec13a833f0ea21d5c4b980ed0b6a09c490642758e5e30547e080c903d633243dc42738d0a198c9a34271a3761f3c3318683002a1a1212fc68501be0a1c182852e84b34b6c18e83410eae03b41cb8afe83bf197c3418d1d24d22f8438882590cbe1e2c0ef8d6725520c1c1f4844d056e369a12ac5af09d508ce11982810c0e160a10bc271042e095454f800f142e0b0c12f803502fa2992138c957042e2a7c12a84eb03fa1e2c67983fb16420efc1ff87bd062217dc6a4863484ab0e8c1df8217153e003c50b8e6304aa2c8210bc23d042d095606f830b13622c3c58e80030d76443a10bc78b0586095418e80b90682085c12885d70655085e12a82c3163a03d4532800f142e0d2418e80b701721cbc7c29235077e32d410b898884ab003c1618b2104be03d412a827081eb1e2c2a888d707be099401a81d50c4606848a880f484e32c743c5800f142e29941a4866f057a02a4587425f8432003c50b911f197a2c3a12ac23f240d08660079123142d001e00382188483001c7ff423b800e3faa118c00722fd08ae003851e8423001c6fd4205800e1f2a0f7c0070fd507b600388628027001c00941e5800e1f1a0e8c0071fd106b62a084510c7a07cc75241a38a522fd465e86ed047e19a20bfd2f5000505ce5b9879f169905b62208bce82d30e748bb815082cf2cb44ac8aa682130d2408441638e3e0c9c3a841618c6a07c43a4831122f102d61ef80b51a5e07ba0acccbb15f105460ac855d02a205668228b4482a316b42d78afb0bd22cba0a2c1cb068e1e42086c50903a103d60d181a1002e0902071c4311bc102d61ef836f05623a0c930808b077207a409440ab86da21a46fc40a9a306000a053d2c71b7e2412039c71101c501c683d847b185501be92d8002808f10f433e4009940e24bc03f899a800f011c5ca8151008e01bc00380ab014e1dec2ae87930b4e01cc1e58a7b23021bb42fb80090d2602d48cc838500ba33ec0a2880310be439c0f8862b0c0601c42df8f510c9501c60388047001e1ae2004c1510d96002400380ab014e02a43838867107e410c86c8145070902d6023877b0f262efc349919902cd01ce023877b0f2601cc360888080e7011c038815100e6243c0078d2f08e6222c88f865911ed01ce0a8804700e2040496d889301ea447c32c88fe80e3011c037807100e61dec3c988b302a202d41fc83bf021a22b43888fd901c622045df88a8821b011c03880730ef61e4c45981510d861af4454888124b6013a05ac15100de011c1889281115a0c643618887237e22a2039c0731e6e01ba038c0b500e201cc473806e816b011c03783ed14f60fd40ac810d02c221f4740906306b21cfc06f80b482c3011c2f88915114d0566023806f07da29ec376815107ea2efc3618881016a4cec5684155895e127a08ac255053d0436007815880df05540b1804700de246c47b406f808e17e4007816300de350c44e406f80de045402390971a5a0ae40b48161015a01748158f511eba408c44089a5021905a622f804682cf003c44c4163808e2cf43bd804680df011c48d815502c601bc47b877b0bc2059c4748881230619743ca825304c61a0c2d581b3088e233a0b3c047013b1dec03ac6c10f2501be023806f190a2202037c04702c6045448d82650abe1e340b3925b230619741318c4f176a1cd413d804700ea01bc3bd8793015a179c25d809d193d059e0238b7911fd058e007807100e6058c44a834f0755058e023891b11e2003c0aa80471236058c15c877b02ce23244564167822a011c3c980ad0d7a05744404163808e058c3bb81590afe011a0b1c07100e641944594161a0f2011a0aac047022a1dec0aa80ad0d8240ac44041558f26011a01dcbe1007503de06f80f681ab0ac404a80d4822b055402381150cb222da08ac0470ef6045468588ba82a340740234115808e045445a80df123622da08ac0470b5e1574023d045008d03d600788a481bb0ac46868ca70baa0efc84986e6816b01c403988ad11ce22ea023c0dd016a221402388bd11be2ea407a88ee816b17b405a40f580e201d44128150816b411407a904511de02d4448904500e201d40398161022a242a0b0d045119222c41a38eaf0bce23f446f8ce7122234bc4408781213e153c2f888d4816b41140388073016a0b0c01a90451a86447c11f8cbd11f9056e2f884ea82b322a4464889882af3434158835d07720f9c3094155801e225a096c1870019011e0238e8d025905462f488d4825b011c03880750bc217a409688de8287075c09ac2b10ad904562f388ed11bd011e03a8071022a464446f8047025b209446a4047a32201c403785f1110a06d409681152322237c09a89110be201c403a80730b9617242a685f70c5616d43c580ef0aa21ef402390951add04d608a812d2322339c46f412d822a23bc46c8d930b66338c2754115a3220372086c07500de3a2c64840dd81ba179c44240dd81ba03d600788a281bb38fc2f188d4816b419445840a59a6e13ac36380b480af1c4439787ef03be359c02b812d09dd027e3a291dd0c61) (ReplayFast.packedGroup 6 0x27404c8acd00fa05644e1800f144a258c5da85ef0d5e2be408f801714da06440a8878b068e0dac11f9183197a000c064c0c9167d06461a390a3167e05be0e6836a802f005c77185eb165a10640a886ab0ac63f1c0014099813a46440ac89c312c601f439d84c700fe05bc5968529072e064410d85411bae10c453689c31cfe026c04c8b3f053a32520c8c52902a2375c21883572226000a0b7d191013a258c03e8159138617a48d28af882b30e5c13e409d85e605445bc807da322027403e814d9686246c59a40ad82b2258a03ec09d00fa246c07b80ad20561b0459840f785e60fb40a8407d813a01f48c88b37200646444b5409d80fa464404e8b43029a17bc0a6919101ee270c0b781510d5e46a494d909704b60094117853d0a6a2cfc856904b14d905be4b18af9023e03dc164906914d905368c880df165a258c566814d103a2be20a6c0df165a03dc4e18acd021614946eb929b04a610c48dd828a813b01f417981510eee15fa03ec00f2322288c512877b1236287406f81cb00fa282c04e84e104b602b204ec0df0be901f600780df039603dc4c782f302a2248c2f789fb0b5e14946eb8591223901d648d807d01fe08fc03a800f1a8627ca03ec0751236003c4f9893f0bd62aa475f85ef02c901d63bd8075013a246c80e9079029a05bc0c891870ef61c3c03e8d33169d064648d809d02de03fc11f800f1a8628ea0b7d079203a02740a687210f12017433292f100323bd402783ad0f75053648d8b67061a1e3c0c8409d8ef61e4c80e814d20c60c4404e87510e1e350c11f816e813b407448d809d001e05348318311210228ca0a6d06307960a5448d800f013a0f2c80e878f16c6163c3328347029a09b480f823882df03fc0b7891b0d8234dc2f58b4680030a0c00042ab8d7e1b2400142978caa1f9c1cd42958e7e3f7a082c10516390a3e2668f9084d70aac92382e084c30f142fd85c515e60c6c24c875d0dda0e943e4853684570f1419441d383a60db206aceaf01a903f63be864f005a29ec83a83cb1a360fec83180fd0e061c04115425b8cbe1a0c2729096800f2e8c00340a9a07a08fc15e80a884ab496c2e182c7000504d609a866503ad08b607b880904f60836005820d1cfd017602e8195821e1572097c35b146902962f9805d0642003c052823f021e3c6409740a588be179c02e832120f202943648b3516962c342c992ce82af0ac40ca82e317060cc412d8156832b022c047815782ae06540c98612838f072c6848358825f3cf4239410f8b5a0952049c33320623e3202ec5ed0bd6024c087901d025e41e400780df0f1e163c32f80ff047e017435e82610862265450082d9125104be48d901d01fe08fc00782f3132627cc49389ff09f20c4418c928108e5043e07f901d047e0c0c185810f045a071a087c5ad211e03fa049c5e10f164074049810f26c61c443dc8617025e17ac22e80b91c21024e15c800f05e61e3c80e809320f210ac4bf8cbb147d08b636086c916290896068917881a71d9c3b580d28437034483341d5a07a2a22069cca70f6622aa068c3df196a0f7c10d8213210602bc068876b14a63e6438681a100463fd415d40d187be3f143dd81d50a0902be068821b1a32034c05740d1872e0342074ca7f048e27aa068c0e901a22034409830705290346068832f181a0f8438280e981d21e0a068c2f322ee000c19686cb001e0fd4182830725ca39d4147822d052a00fc0218ca304d6187c06882251ca643343ea422d847e08b45c588f3219a275c5cd89e0851f39d414b828f1bfa00fc5c58ca31442394a183c33b0f050c16196917703210bce274901c85d71ef428b87ba85b717bc07f42cb864a0cd430b8c7a802300442b242afa24603fa154c78502510a7e165836c85131c0c115413d827a318a0f0c1e113750a0602f921284f705c4139c33304ba11c42f889b682e309d41338273249a496c5fe913f0666097415482e504f618140b8427b8a12202c27342758ede2fc20ecc1d9042109ce133880901ee496c5fe833317e209743b687670cc20b7c17292110552012c2d281bb217d099e2dc8bf10ede1d9c3309313027e099c3de83e721be33043ab80e717d9099e0b1880901be49343f88cc10eae456c00c87970bea0b941338f1a821b04340f48e78827f1d443dd813f0f7109c619c931884df16bc2d48af8846317c442641e78cbe0ac46a78438833b29ec8c0850307960d1c1fc83fb1a863e8406d81cf046104f609e853a82cb01a454e9045172a2a7a034c19d152e01a454c8165177e2a7a0b2cbf702c906760b2819d17ee2a7a0cec1df203905968228165152a411454f806915322a843be879482cb385454f80df152e01a45df8a9880d3003c96d8069153631a4965866504de2a7c0b282b712362a5c5f081270365059652789ed153e246c54b9305230501a63658aa10f4a449c54f403b83be407400181df203a037c034803b08621a0c3b3931302ca10c4891868a82cb003c179818b133627dc5e189eb172600d449788c71a922f02034c10b03be407410b89bc807701a43c5931317d6077c2bb901d0076179c0b28b9f138505960ef901d01be01a43c5857717d64c4c01d80350bce032469f403b8216003c0ef901d0d3a1a443298109173e24dc01d896280d3003c0ef901d0316266c4fb8b9f0ae228943228bc30e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x566557815912f233cc4eb8979001e28e400c816799762c3a0acc00f14722d342f483a3161e0efc73189d70bda25e483d8d4718560d1423a8a7e828f05640a38cbb164905660078a4c828f17cc4c5410f95120f4c5c240fd8bc2005a037ca4d06922a32021c0fd021e0a1c021800f00e6056480e865f0ab609742f793371cfe46ec7b987cf028e0bcc32f80430bc601bc3cd840b08223b8c4108488828f0564039901d021e03f48dd87cf04ba003c32f8e7f1ee617c403693370bde010c2ad85e90aba169c2f1806f028e088c0a4817882b303f4129807280df197c037410f8bde043a0a6c1490b321622087c5b500e6407405285e90a8203f40a684470d02043c31f829302a2404c2c284f70872210c38b82b91cf905467c086a30a1a33ea0a6c5e9014a15042da848a821f03f4131807281fb117c03940f78bca005a052c07301be065403982b900e6407432f8cbd13d20a0403980f7203a1e3c07e91df021632f473f80a50cbe0a4c40691bb22763ab42ad80df021b3b8c3b987cf0b6a05242f192050b46433c08640fd997a197c4f491bb22762034085802101be3f0c12f85b50292431a07bc5ef00e603be06f8d2d212e142c81b88fa814b094c12e82630cbe4b2c5688be1036501d683e82c5239d01ce03980750be201cc0528074818f0e5c6754073818e06542f58072818f17bc039c0730be202962ae85ed021d01ce157804100e6246c3bd8a371fae16bc2d681cb0bd2283a039c041067a01cc020891b05e628ec2e8902b1f9628ca039c5af208e072a023c53303ae22ac135873680671bc40c54017a08a005c01980a502a100ce00b80730f46008406385ed164e005c03987a30066011c01080c712d22a92056ceaf02e101ce05680730299031e48d803280e700cc03983ed018d02960528032818f00cc0638016815b003c0238033015a19644f740ad8066005c05680c782a202962f880a4815b00cc00780ad0cb2288a056c3cb00660ae400786591cc6263a037c79b018e0acc73e4047815a01bc019891b16621b0402340ad80660bcc0a89127006641e4019806f123640ac3648b3480df01bc02380738d9200ca037c03305e6005c01085ed165615742d585f115ed011e07b803381de011c0198b3716861b140398acd087a44dc1608b3e808f01cc5668033166e10f411f804706660b9403b8d4909ad011e0078a2500e62b340198b371386091c1b38761008d015612384588067015400b80ad1d5e05c45a18b3f00e62b34293803300dd02b602a825d015a015436580fd04e62d0a07ec05524b6000c12e86ef013b17f414c82df06221afc3a34055801e28944e1809d14da01545a180a907e62cfa04ec073002e03f40ac80d1013a087401a4159802e056404e803482b3270c02a8b43154e01cc56680170bda068c59640fd80aa2d0c0a88073159a149c07e80030556187207ec00f144a0326891918280ab005c02a8cf703be008202ac9c3002e29b4064800325b6460c0a8805501fa2cfa064c0170042005c2f88af91386003c0ef878b0192289207ec00f144a0d2485140ef9a86003c51240ab8dda1bcc0bf409d8bda005a039c5f3002f01cc00b80ab12c602741a3907b0bd22be204ec00f00e6005c70a8a24802f027432c80ef00ba0544039800f002e27bc48d8a1d01be288c1e58e3b1cc6287c92d898e81df246c00780730ef603bc50e80df167a288a077c5ef055d02ae70a807280fb03f40ce4073a08a005c0398aa31a6e2a9a039c00f00e62cb40e58659013901ce03e80ab00e6077c0778963002e25c47dd407380fa02ac077896303fa01cc536800f144a005c0b889c307f6059c14f811f15f2042c4b840ab81de003c5128963002e01f439d8b3702ce3eec176815915f2047c88380aa82b303bc59b807d12c6005c7dd83bf12e23f642f78003177a2b3207fc5ef00a103be04e807d203a077c0774073801e01f407f8923144a07f480e809d073e01cc60b815081ff4c1481e80ff12c6056459b824713861fa40a8801915f209bc40c415992c601f48c180030fd205440ef8b3f0ca61e2c084827b138503fe07f85ef00ba03be4fc8150813b005c03a407d801e01f404e80ef14462584535904516863afc57b903d047e0b6a077c09d01de005c2629045154d03be04e80ef208a13144b140ef83fa3a040a8852d0db203bc676863681df14b40fe8cf30c6e270c00c826e815b32f459f409d801e072c00b807d06b20d244ad8b2b013a2c9c551907b09d6246c5968169230a2684594409d801e072c32c9045165901f6822807c81330ed41dc8345030214fc1b3407d8132005c007809d203a2a9c5128b2d168601f41a381fd1386439c83d8151004e2be204cc017001e02740568b43013211ca056c017001e02b44f78099154d02b605683cb01de3eec59640ef802e003c03a8e810cb2072a056c151002e03bc0568075166e2cb4362852d0e960c4418c89c31a5e02fc907800281df003c5ca8a24815b196459681fd0b9e234c4e1409d802e003c491904512c6026632c807480fb2a9c6798b2c802f01f404e9191002e2cdc36280ad02a203bc04c8ac5167d026603e9191013a005c59b86c501320b042f78acc81df01f48c8809d002e2cdc362800f144a382c4e140ad813a464400b8b37001e28944b580ef013302748c8800f015a289200bc3972322) (q (ReplayFast.packedGroup 6 0x1a740d586350a3217bc6448ae924fe2e0208ec00f03160d1c08e8368836b003c83a818a823b038483f8043001e062c4c180f5021e038408c811d170a005c161890916ae361c0fa877f036a2bcc672863507ae0f5427841f580860d1c07a8b850efe005c4848b571b0e07d40fd8af30f520f546a185c719ca155427e82410422089c1c541a586c63ef2087c043040a179c4c181a500c2043c2f18b1d0bca2ba461a9107031508162f185e7047e048c0eac043163a30ac4c141a58bce04ac070832f1bbe09742e1925b0b62148c1cb828c825701040c59075008617cc2f7869c821f010c2f185e7001e06940c540e18086003c0c589df01c20184123812b03a90386021812b1512003c0c580e101be2e0407a810f170a1dfc1a4838718ea4bdc13680030dda197470b40e1808603d4070812b021e010c07a8b850efe1eb42f38d8681c3010c095800f031603840d2c69d20d22a22070c04302562a2407a85e90bc60382095c04302562d5c02180f5170a067c2f48073208d067e3bf87ab077e031a095c1230086189c01a89830436010c1a380f5170a1dfc31380351306277c0cf8b81034a045c095813906d608fc12380610bde331c574905b0d11069602181530bde10c48288ae8833f010c07a8b8513560efc3d685e31b0d03d60218205156e08e40d28a8901ea010c1028ab7034a2a240cf8722834b010c0cf8205156e003c0c5898306921e2c0d285e3002e06141cb8141074d08e62f48043040a2adc0d2899f15110816021800f0316067c4c18205043732ec58e4205808617a45ab80270086003c0c589df040e010c10289de840f010c1a391b500c10816021819f130607f4007818b036e33cc34e810b17010696021800f0316067c4c18d471639067e02181a50bda081c5ab8205057e067c13d85f125b62c742d4803a833f010c1038ab7001e062c1028a89069201848da819e834b010c1038ab7001e062c10282bf0349081e02185ed16ae17cc574878b10ca2e04294856500220c446d087b8840b17b402182070f1617cc5748b57170214a41028ab702c30f7c7e287bb0bee1bb40b042058086081c007818b0bce005c5ab8035040a17c458e854f0f1617cc5748b810a5224241cc90751a860fec3a1811b024208fc0fb81ff06220c5c172925b00ee000c5dc83d90cae41b2103c0430be62ba42f3801716ae00d413385f100c22c74221856a840b010c03085ed006a009c0218b8116ae029458e41a580862a245c08e63033f0ca44ef40e180862d5c00b902d170902962d480e080e7010c007833d00660cbc052807300c2091c08284410ac1029602189e113be1bc44f1407380860cf428e86ed0cba081c8c1403380862934019858e80bb186c00b4043808601cc32c805d001e029488a855c814b02940078b7908e5064619a83251ae2066c1dc41738ee6075c0069223001a0ac42ee4169a1f2005a0b3c5e3002d05663fb820481b30dd411091ff023e0bfc34e406184ca018406c815902e6005c4bc85e3043503660b4800f04e203620acc5f304b5036600b806112f2056406c8b0f0a9e2c3c51c81a51971056651c85e902cd04ce2e290af0f51018611c85f1033e09940308979047206445708b4d155e003c51c815904fa00642f189d7026606dc80085b684fb169c7724159833e09944bc8b4d155e05642348b6e82b3067c0ac4239801e28e45878cf5161e06445708265169a179c11c426b87320ca2132c5ed12f217a410dc00f02ce28e20dbcb1b1bf1067e0c8821b14fe06dc4eb819f16de003c51c8ae109d22dac135897900fe09945dc9235093204cc0c08c7884cb08f45a6421b83220e5c10d41b7836e09942f2826f81a23ee2132c1b7002e067c05a800f14720064587854f087e04cc2f98cf4836f06dc83f8b4c836f003c51c8a7f0692067c13285e70bca25e40db827c84cb29fc1328979001e28e400c8d47161d099600b819f16de29fc2f9826516d61ad409980030f120064180826f0bee0b9c63d82991d4109962f98251815e1c6a0cfc265033e1e2c3f783bd04a20df2132c3372502067e5b5826514fe067c138c5f304d5099618e8341017215443fe9178833f003c51c89790d96067c00b831d069206141328611246a275c00c8b0f0bea152411f827084cb003c51c882b11b5067e18e80b70e5e1e2c00785e70abe186c1329147033e31e417c8f5282d3003c51c90750bce05a213ed07b161d04a68f0903c81430e5c05080110d661e2c1f183e102522f72137c463161d09ae2f6825b969a2b842f885e7161e08e62b78016845f179c00b421d8bf6472457941b78bc62dbc57085290c4e0e7c00b8185036e375c4eb80190f4106de21881b700fe13344eb8ce500322dca0dbc4ed036d077e18c8742832b220c07b40d98bde2d3457085250be22dcc3bf8c45043a18d400180610f1a065417885f112f216d42ac8b4d045e199481f835b0bde2b8429281df08d60364534814b219e189430684b713ae176c929422f96e6311400185ef043b2d3457085250be218d48c48061032a2dba0efc5ef15c217c44bc83770516176c4eb4195808228e44d5819510ca25e20cac3df16e61dfc1df8195161e1eb42f485e3188906561ef8b730efe0efc2b487ad262a31140d285e503e62faa0c8c00f147217cc4bc85ef02cd05fe4cf80f482d325e408f85e3161d) (ReplayFast.packedGroup 6 0xffc1df831101320a6415880e12292000c92d8061237a46e413d878b080104465d9810b97fa018207dc32d06420c1c19580fb036d03ce103833681cf003c10d40dd84560812068c05724c901a617f81fd0565018e19684cb066d00ee034878b00761d5c300833f1f821ee43de83e7197d00ee06e803b25b6018c2918199006a1e2c152812906b6055406883bb0ba6042a06ec03b25b603743b586cd0b2d03760b1803b25b604fc3a6852302d60b7a01dcb93007503461f380c31f5a07a4741403b80761e2c300403ba5b6018c62980d101e600ec133811123de039c172823f208a000c07080dd00c1044696d8e910a8e12fc02b87be81e74a0429c80f31f2d03461ef80d122f204dc747403ba08a00ea085c1a11e7e04447d3403b801e018c0f3803525b6000c07081c101e607e4085803b052245ec10c85a9041b32ec18241f980c21aec93c905e8383314c03181c083cf018c62980ed038332fc8f5914080774b6c822803a825308dc1524069a08a01a418680e081072ef4196406984b2079c106800f00d24b6c00180630e7607e416b82b305721e041a48129207a4ba481281ff03ee0e2479b8083038220ea106c00f00d205b20fcc78b0ca604220f3c069001e4b6c00182f104ca0d1c88f8061021600ec42d823880d31b2c139806120064b6c00186530d76006489c867b04720f6c0344199a5b6148c93e87670cda0a920b6c2f103ea2f0c1794155a5b620344e64129a0ea07d2031c30b0b7a038406f80611362018c00180dd8d76417a031c0e1001e178486d80170dda018c2f591b701270cb4123833680c726c400186bb0bc2005c2f4878b0c220e8c33885ed00ae17ac34b851b03e611446c0405780ae17bc02b8063200605c4028406380ae0664801806300a22024106408f83f20dea031d00318d2000c0aa823f045a469c0304057833225040b6819900c60efc801823f011e0f9c1f2878b00ae03840b880930581023e0b6819900c60efc04781e718d2000c030864f047e03741d5867c81bb018463480030efa193c11f867d0f5600dc376890d1156005c3b780dc811f018c801823f001e05b40cc83bf01c205c4160808f00060abc0c08197002e04a48d9832105161bec66742af81c20eec1a28fe304e30d9c10d408fa0060efc031816d047e03840b882c10bce066480183bf00c605b411f80e102e20b041638017011e06041d782710b760c4409491b307f20caa094c4eb043a09ea047d003077e018c0b6823f01c205c4160819902520eec157808f1e590b1e1ae858c858301840da87c503a90abe8018ee308d61a1c36b42718a421b3466d416d801e17cc0cc816d227e01820b6c5e5002e0664031900302da03846348003077e1aec32786710cf2110413884ea82db018c1df86cb02d90666199819883ab075427541998562038414c8171033201820b6c5e5002e400c0b885ef00c209c40e584eb07da05b2138c061232e07560b28fbb025506d607d83fb0655018e19981b50bda018c4208756836b0ccc06f80610bd610bc14c82b101c206668f2875082530ccc3ab860b0ea1048e2ac819881eb0a2c816826c81c303842f1812281c3048c2f480e105b603d40da83632301048e16c812307de0be2091c2c1055e048c094827082470b0401a80e105b603d40da83cb05820754091412981ea038416d81b5078a0fe4007812903150b0616180f501c20b6c0da82c1001e062c1e5877f0bda0b1c1fc83fb0f5a1eac003819d01b607dc2ff870303a1075607082db055e398c16480df00c2091c81e81d519ee09c2016c3cb0efe00b40ce83470d1a1eaa1f7ccbb0245036692d80028087010c06c43ed80864c42082c043020901860218060828f010c0a3406f808601ba055c04301550866021821881d3010c07443eb808627d210bc043042d02a602180a884ab010c12a4009808600220d6c043035903ee02180fa87d3010c33a42d780860b5a1f1c0430c810f5e021864687ab010c210437580860dd2177c04305dd000e02180028703010c1c043c780861ac21dec04323fd0eae0218642874f010c461439d80861a421cdc04318f90e2e021931c806f010c01b4385808618f2105c04304150886021822083e7010c0f9437d808623321bbc043188d0dc6021851c8163010c058436f808647a21b5c04326d10d8e0218d8686bf010c44f43578086295a1a0c04315550cee0218ab88673010c5634337808626b2196c043140d0cae0218a92864f010c575432180862b5a18ec04311810c1e021894c860b010c4b743018086261a17fc04312390be6021898285e7010c4fb42f1808627aa176c043142d0b6e0218ab685b3010c58e42c980862e02163c04316ad0b060218908857f010c4de42bb8086278215cc043139d0ace02189a2855f010c4ef429f8086278a14ac04316b50a4e0218aba851b010c5c3428b80862bb2140c043151909f60218b5e84f7010c592427180862a22136c04314b50996021899c84b7010c545423980862992113c043115d086e0218a4c8423010c4a14205808624da0fdc043131507d6021899a836b010c5c241ab808624ba095c04312ad04760218b20821f010c46840e18086043c00b80e10bda2d5c0958ae90ade17c458e40e18086038408e907f16ad0476021800f0316260c07a810f01c204745c2877f002e17ec3d486ed036a))) (q (ReplayFast.packedGroup 6 0x4da0c1c21b0b1e1bb401986f3000609543e44137839604dc0c1823b0e9e00ec10d80f71a8217bc176423b839606ac0418cf303e9060e0d581cb010607d43f1832c826f060c07b808303ea06ac0e581fd026e234c2c7418ba216000a0c1c08303ea072c0c0818305e20cb4004823b03160a64649874f026f00ec09b423b8396079c00b84991241062e0e5808300120cb40c08921093212840c593430dd1060e0d581cb03fa020c0fa8183182e086a0c1c39f039607f401d81990b1e0cb41fe8319054e0e843f140838356009c00682f10076163c139832d03060bcc13a8291054a072c59c85a704ce079c1578181002e08ec3c587bd01063a1c63f42af83060bcc013882305e10a9642480fc8523003401d858f04e60cb40d5818305e617dc0e88611039509d60d5800d03060bcc13a82a500ba0a42152c02710920bc2148c00d0f12009c0d5803b0b1e060c1798273065a03f40e58b3924b601840f38291093221ac0b3838a8523169c298801684eb062c006803b0b1e09cc196800322920f8c14c934b01fa072c29481250e9220cc059418384e609d40b3832d001a00ec2c780fd039614a41fa802705e206ac1af82ed0f1601743dc87bd0dda0efc0928749069e440c1d282e90302060c148818b054a1cac157806117661f147f9849d20290abe5e58168854b003401d858f03c202ca148c00d1a32003401d858f0f721bb409291bf016509d60068273065a009c17881ab030a09d42f482ed0f1646cc0c58615001a009c17880af0f160b2c20a840e84ff46fc0304275801a09cc00c826084e7009c178800d035617bc07b82ed0f1606147df85f7082a1ef2133c2f3004e0bc442481aa84c316fc2fa42598b7e189200bc5df002d095625a8016847712e400b419b8336005a11bc4bb002d08662e6801683f3186400b4197832e005a0f3c55f002d0786384825483b711f44b941639a5e0c4a0a8c15119b102d601d80b482c300ec27a4111880a0782061c52104fd020e06182d4804f009c2f5808322f6003401385eb039600ec2c781110a5a06ac006878b004e17ac0e5803b0b1e2f040b082f2822317cc013c07b001a00ec088806102c6072c0ed8027065a038400b858f0a520e2c8d541db801a058c0e5832d0032179c176881d035507460fe927e82c70cb403d80e10bc2005c250811100c23a1486d800c82230364196800d0076163c03d80e10dde020c176825d02c6072c294934b002e452414c85e7010e0b8c02580770221058e006803b0b1e01ec070813f8dde17849a5801681070034013807b801a020c03d86ed1a5e173c06ac32d000600ec2c78061016637dc09282370715020e006803b0b1e34bc0018095095e483c030407b801a00ec2c78d2f000624ac03084ab01050036006858f01aa1bb403d813f00ae498203dc21b001a163c80182f305e201ec0e58163002e0f142f38fbb0355058e1e28af30eb607e203dc07b001a163c80182f304360bc41e280d50dda17b40d585e90bc20bb400b83e90a9e0ea41c785ca80f70bc406a80e107aa000c03d80170bc2086c006858f2006035437f86fd05e60f14161835f0396305c1fc81ff03ee074203dc21b001a163c80182f3078a058c0e5807b04c1058e2f482ed0a9e17b42f581ab1fca0cb206ac00d0b1e400c10c82f2801b0354030873b001a038401986c51c0100360ed821b001a058c178823b001a076c0b181e6801b1794006423b81560a6496641e785e24bdc10d400d8436079c070800d01560a6415892cd05e100360f3800d01c1086653d821a83cf086c06a80610d8a2b12006c1e7039617a400b821b05da153c00692f705e1079e00b821b238217ec070918b0006079c376912083cf086c93d902d05e1076e10d80d500c20b0c1af80030d8a1df432786f30c3a1a6c63a918b0e8e0bdc0ed8a7b0475058e196873b01aa018499186ed24f600ca06ac1630b1e496c06a4163845a058a06ac16304361cec06a80e1000609d46e5416382c61784178821b0396079c0d582190b1e496c61880028433400c60f82f283cf179c0b1c01703ce08642c7821b02c608de2f481ca84330bc410d900301be008417981cb183e06aa0f3c01705e2086c176854f03ce400c06f82f303960f1457981f984c207a63be800283cf163c10d801702c6072c178907f05e6461406c41c1983e0bc20dbc5fb01ed06660cc858f0396450c2f7878b036d06660cc82c3009d06de8bd86a483430bc42f2902d002d06662c782f101c2066437686ef0066000c3c487bb077e3fda0ccc2c3077a03842c782f10322072c0cc85fd00060b9c2fb917b1fa906668dc80610a5a1d142ec91428323086c07090ad05e105c6294832c82d700ec010400d856202ac00684990b9606041dc83bf2339003600689490cca0efc63a800282c747040aad1bf01c104fe070803b200605c410d82f300c2194409f81550532058c00b9049065a17ac6b281ca82c7400c09f803b02e201840708155053246e437681ab05e6086c2f081cb03fa133a0aac03b200601840d5865105e6086c02b83b9076a06041a2877f07961d940aa80170bc617942f082c1039608fc880886e82ab00ec10d8af30a9e072c2f482ec827f179c00b803b20060bcc2f681cb026f359410d4129856202fc0eb83930322151404341138ed20fb40894099823e0d841b581fd1f76) (q (ReplayFast.packedGroup 6 0xec3f987b8811717b42f8878b007200d497884f7093208bc06085c50bee022c7e783ad22b1022e01c822f0bda00d427b878b0be6022a060c54f00a5022e8098c8080f7000c3c0803b001e163c18c835f00c202cc84f8df7173617141ff8cd106a60d4420b803d09fa07fc0fb86f70481015e030800309963584147895480a7085c15f40398be617b4029807b07be0efc02b803b007217c4117806101160c8419c81f30ad5022e250808b06760d040b280ad888621aa045c4a11fe6022c14a803707f21cfc89b408b8942022c16c820b023a0fec3158b9e811710f4435407b80a601ec2f9826e80f7014c1e8803900c2015c32891d90072018402b865100a60ee41da8181032e1dac03d90ef0f7a1eec2fb86ed20ae030203dc05300760c441da876b0772065c0c9803900c2015c19183311f821f0439680030be60b5c066832680af014c0ab80e080a717b4117808b00a601ec05682b11a1a0ee43b783bf00ae22ac14a86ed063502b62f98053011600e403080e1015a400c02b87f9004e0344250807d065503463288930815b03842f9807b01160a5419384a100720184328877f12be040203dc5f3011600e4030807b01c21bc405691b7064102b68e080e080f7022c01c806100a60ac468683b901561dbc1aa83bf0286009c18d819e80a7060403d80d1065e17cc19080ad01c20ac433b8b830b76050c0298d1481a304d403d8039033e018203dc03900c2022c03d800f004e0344070865101c217ec3bf8347225604063b2854f0be20472068c08b0302034493086ed199d03460458181077e087203dc181011617cc03d83210bf603062f88fbf067101ee01c80612006015c04580c101c20344930807b0dda333c0cf40c189423394056d1b302b5022e01c8061015a17cc145808b00ae04040708651045e1284498818101c217c4165408b845e17cc146827d0116038414584a1007203040304135801e009a060c28b10d617c41d5408b811602b41588d0d07720d141aa83bf026a09c40608292811702b40c982db0562199430681d701163f4c17042db832e06042f980e10be20a2c165d1b304f502b611780ad01c20ac416580d100ae329c93083b9068a1c4c38a81930b0e09c2165c0390be60a2c13e828d04521bac15882c70e8a100c37683110b7638ca056c0ad0be60a2a056c03900c2131c25080ad20060144001864f04f6153c00783d9004d02b636580610006193c1b886d080733abc2f980ad01c200e411782db0be20b2c146827d05161284435843121ea0be688980028597038492d800306e2194c73488eb05950bde2fd829485b7496c1178039015a3abc07085f300060dc49a582da85970a2c3be82ca85b7194c145877d0da60a642f482cb86720b2c2a783bf1eb21d92165cfdd051508a6146852904f90276193832123820a2a01cc039045e1e2c04e8fc482b3460c00140399d5e003c05680e1004e08bc12e809d0be606a492d80030ca60b2c25284a1064e0c7437783471a8642ec83a86d30452153c2ab803902b10b2e92d80030be60b2c87a83268597496c001887f05324d2c16f8311059502762f880d9015a17dc75780e1013a128487a82d99c26047204eceaf01c202b42f983270dde027216bcfc126960b2e37686ef16b20cea04ec5f3015a0c9c92d825d013a000a0cfc27d00fa0d0205dc0c501761a820b0c5eb00c201cc007907f033e41fc007800305aa07d403980610596106c2f4816085ab01cc83a42cb866e340419642c989420382160cb9b00050abe2f68082846308c413242a5835600240dc427788820182118c07f04d9076e83a858e833f0fac68080b280e73a3411e85ed001e067c03980c78436047c0fd4073801e17a42f690470622031c1df931505de067c3bf87ad0f5617dc3768073043e047c2f583070a4e10ec3a584d10d8a126467d8060833f17a42f6800f20fe0dd4095904706220cf4177823d04f6067c37680730bd60ce429382a71bae0a6494181f282c30bb48e6811c81db0c9c378828a80bf194433e91370d8a0e9a00ac5e9002a17bc2a04015801e005422780610896006c02f8519086203b4091816102cd048e801805081db14242838122802b003c02f85ef0f1a076c00a865d1f5d00562f781db00be1e340078faf00be48242f7878d01be111c8c190370a8644ec07680150eaa31720edc05f0f1a15640ed84470cba313a0edc03b00be4ad471b8521241217a4882816704b2048a0b0cc8125960384328867d2356024a09ece6d01c1017e3cc85e900be48cc148405f8be2017c3cc8291007607ec28c8431089208c41458dd7053d03be6eb82b880bf1e642f4805f052211249198231052210c40b0813d01de0aca0b0c29101de0caa09ec16b00061df428c8dd7042234b419e86ed03b62f4c3d5410d86220ccc19783d680bf15641e583f50f461e6400185e91eba0a442278447089248cc23e910507e2203402f802904ee04f428581610e72197c0868a128523000c35d806084eb0cb4705833684cf4b2c001423b865a037c21e8060843f17ac041821f00120cb428c823b09ad087e09b82f30bd617a419682ed0876087c133423b8bd20cb421d82ec826f020c0fa81370b1e398c1df88db0796086a09bc03b0436439c041813701be018411d8009065a07c42f4843d05da135c28c82678c9637a407e423b8bd6) (ReplayFast.packedGroup 6 0xbc411383590472096c7df84630e8649fc18b849b01b607240f7837920e90196035822f00a600840378065050101be117800f00a601ac0648e1301c20084080829300de086c138823f197a0dbc0308329223e0a7a080c22f00a601ac010806586de0192064c06b0be2014c010822f0472059413d83c500c902ee01481ca811713ac294811c80d7003c01085f3065a09b4195903d047e4bb42f985ed001e0cb4010826d065601ac145803b064e1e2c1908053066e398c46983990c5e3f52035d03d0692473c83e822b058a0cda032c7ad03d21eb43ad806480cf12640334053801e17b4117805300d617ec010835906820f140e581c707f20ca481e82c50571014e2fb80210be6003c01d878b0f7a0efc029832d04da0cac1938e6306520cda029c5f70f161ef41df800f0076022c2f685f1045e014c2b780210be208e4176832902c9014e0a1902f00a5022e2f6802106820d640e582951cc60ca415c406b8bda17c411785f3051609ec8cd902e80cf4b2c07040659e9617143d786ed25ce038201ac037221500862f98020805b16a43534021804200b42f68385005e008c01a865f045e17c406480bb030220947df8499087233ec15b83b30dda019417b828c80cb1d1435f812719b6000a016c023006a197c11785f101920194016877f054617b41a0402d845e17c406480650042153c033802d0e9d019e01180350cbe056c18c8cbd047e098c12982cd05320b1c3748efd1cfd019601a802f0046003c00e821a80af42ec0ac4035807233da010c02f0042008a015c0e106e217f2011c5f10072003c117802f0bda00d40ad8061019200ac01180570cfa091c03240578ec2039402b40238192003c2f9802300c20e2c22181010655015e10d824704e100ae2f6806102b6022c0e5402982e2163a011c5ed07ea06a41cb85f110ca084c2f98023005604c40358175118a0e142a081f3037e376478480671831008e2f685f10be600e401a822f10ca056c011866b019202ec0328181104a12643748299076623e402b40238bda17cc01c8035045e3c14011866d005108761e582f284131b141c641ff8de6000a014c029056e152c37485111901065e00782f2830f32f4030415b8bda061c432815a830f061c01c85f30161061e01c802f053e08bc15c86a70be200e4791415b807200bc14f82b3057235941174157800604d621e8df6820300e4017808b00fa0a7a072c64d0eb20a8a064c039057e003c17680c9040d035673182be81930354001800f01920bb206ac0d5023a00bc13d877d0bda039206ac039057e003c176802f04f608bc2f6802109d601842fd80d51f9a46d2072c4eb045e00bc13d85fb231102ee01c80350be608bc01780bb01ca09ec08e83390bf61dfc3d4927f15e61bb437980ab03e20efc00183b7081a103c3e4876b04d1039605d85f300ca08bc2a78039005e00d41cb82130aca1acc2068311077e35c4450828d0516100c114874901ca000c34783d881cb1e3480940bb807200bc01a8065045e09f414a84eb0a9e1dfc870864d072e084c359840d077e35c43d58c7501761bb4126800281ab00e4117802f057e09ec8da83450eba08d41db408b848e110422c4065845e17cc00781cb005e086c2fd80650b1e0cb484e800f22f501ee2d482ec80cb00bc007821b039608bc2fd8865001e4604179403f8f560a32017c22f007217c4060808b0bda00d4032849900f61dbc37186ed032e00e401d85ed0be200d4032849900f61dbc374829901aa1b8c072808b0766040439487270f161dc49a983450be6050c060803b035215041c28209026a00fc31b86310b8235cc5e48d83005e0fdc2b98164828716a410b8f22826b003c3c581c5022e1ef42fb863106d245ea080c5ed00761b8c39486ed01820c446ac8f690be6071409a81171cfe10c41c285750e92047206ac0390bda00d424c876f0dc61c9c3c58fc50be60894068c6230de901ee06a80d100f617cc112407b807217b401a80d50532019424c85f10182022c007803b02020edc1df807b0dda1b742f9813502ae050c00e82f282af00742c74143927a00740fa407b800600ec0078cfb0dc601843268157025e056c6e4807b03e904be159833b239a0bca080c5f10bda00e401a812f01a9039614a82b9127a0d0206ac065093200e42f880c10116000c2f6800f006a10e437380610dda17cc08040d180ca126401c85f10182022c2f6878b006a00ec15a80d106863da407285f30286071406a86e3148604c40c340d58dda1b7406a4143807217b42f88035025f0adc060878b0302377432d40d5826a15e473f40d190ee1e2c01c85ed006a0f7c154882880cb034401c85f10182022c2f6800f0f1600d4365803b0b8a17dc7e285cb030204bc1dc83bb09520d143b780650dca1bb439385f31902050c0fa858f03960bcc19681a301a9050e001814303ef37240304143883e388a068c08b0a4600e42f880c10bda00d401d85c50bee03440a180250cd61b8c0fb84830006111488b8541070a3c9c78a86951c8107de37680390be2030404581978be604d20a1c5f30285056e03080030326056c1ec81f48327163c1d38d4282b71b141fe862d1e71055e14a82b9239a072a0a1c5ed0be200e406085c50bee1e2c01a82b701161ee437686dd026a049c6d341358006003c03081019b920352068c78b0116)))) (q (q (ReplayFast.packedGroup 6 0x15040258799003a048c030806d087a09d2036c061226e0384885902b0005012e3cc801d004a17a42a08123007601842f88275087a012c08b890700d7086c3bf815680971e6400e8061226e03840a981670aa6442c13340258bde0092022d075001900960b3801d004a13742da8f1d1e56083c240841f08aa011461c4025801e3c9c025801b004a38643cc801d00c201ac0498019024617a404e832101c204b407a406b8b6a3cac2f8804b004a38643cc801d00c210f4785841d1e3a120461c85b100d6347c028406b8be216d47958f1d090230e42d88cc30f32007403085590012091c17f806b1a22053c280818a809716d42f8801d0bd238643cc806100963494785813b027210f404983210032021c3e782ad01e9012e2f88f2b003a17a43cc8581256a11546888045009630e466184811e3a01ac182807903e201b203cc1770b2a104a036cdef009a36742e0863480d706c40d78def1b3a01360ee92ba803b01342da8153089e00743428429198d00760268153088e16d42ac806b003a137c2ce401d8f3201342f785e901e215041c2815302ce113c223801d101a17c40a6825d21ae330c0358d550d0216d42ac8f2700da038467d8439061239f47718c4f03663bd40a8842c80db03e425184a1060e0c9c1908337052e1d2c18a807903b218d2035c1492275007600e8287009a054c2f8879901e21a0422385b50bd215640369337227605240bc806b018a43a420583bf01d6168c2ce859f25f61c2c3ec877500060dc435f803e81d701340a984310f3216d42f485ef01e20e14310816c80d701340b381530b6a17c42f4855901d6078c111846104b1007602681530be217bc12e879901e2059c22384310b6a17a41c28559001e44ec0a4933102ee0e5c0f890e9003a03ac869806a829b01340a987990b6a17a42f780f1070a15040a6816b0d024cdc677416b8b6a1a142149118829b2eac68784971a2100760d5830706020c1400e82c910d5052e6508d7d035e33ba078c04d02a615ec22791bb007601342f785e902ce052c340825f01e21e34904814d04b2078c90e414d8bd246ec0b3814b0ab2167c0a6859a81e301342f785e92376113c0b3879902961a0412f816b06fe05c40bb817b0b4603c40f184070ead05c62f491bb089e059c0a58149237644ea0a5c03b23061a141bf8663085243ac5998f7b029609620b6c7990ab217dc28b81f90a26143c2808cfb01c246ac1c04159a4b6040e14c802a809b16040268689049e198c3e7404d82b2040c2c0804d226505662be858121d61a0a0abc21b05e608748e58136828b1ee43958c7a805700ac0014131821e02bc188839f197a39f41f0840e809f0464196858f02ae0e7c1fa804f02da038208cc10f023104be3c4800282330e7c10d85eb0342072a087c1f5073e17ac0cc4101a59a4bdc14c80aa81df17b410f40e38436131c218838b047601842c7918b05f1034e17981ab026e17dc0e84057801e00a407e805703560cb41798083026e07d406085f70632171c8a78f4b054e060417880e105320ee421383ba80af03f4069805700c1034e1a3802901a6038c83d830681c7034c22180fd0c4e350c123805301c212848c691ab0e7a3fca069c34701fa189c007802902560594087833905a6350c1b4805306ea08fc124811901c24bb432884a120920bd414c843709aa0b8a02bc0d51a8608fc06980e100ae0ce425090f502b1015e1a3854f00ad0356007802905de003c0ed405381aa034c030802900a60e6c08e820b179d014e0148053060e0ce419b8d4700e209b2029c02901de014c07182c081df0bfc88382be81c7090c124823f00521b2c02980030d8a37dc20d869f086e00dc095810f01fa0d340f288310542376c11c84ff0729014e27b8d191a5e12642fb821900a6118c11c40d5865600a4108800f01a6018406a82b3048e04bc168852b0005035619580290422034c0308019220e0592069c029001e0164069821106560bcc1a0833b197a02141598065260a0d5a042ccbd047e32dc04282d081a701640078029003a163c19681cb01a6068c0fa40d3801e020a035c0ef06410196069800a80b317a407e878b00b20194071806b01aa0302071c00f0cbe00a43c5828304220dac19583570b9e356c61782b280d7019402c85e90f1603f403580d58052022c00580c9840a047c11c400b8cbe05cc577800a8117197c1b4836d068a08fc0b980a301c608e2035c065001e197c01485e90f160a0c6ad806b064e0c041cd8c2f057501ae014800f0bd2197c3c5828300d61ef41df8e63005201be17f8cbb057d01ae0148d5b01fa17a432f85f70c76171424c8439053224f419b82ff057e0e746828f1e80cb03f400785e90052020c2c782f3026e03040fa80090bee0c6416780850b89016600785e901fa00a41f9808303560bcc09b80c11a51014e23185c9030a04aa014c06b0bda17c4007806500761e2c037802905da0594275811d01160e6413580d4805308bc2f68053001e01ac032803b08c6384c24c80e109ee000c0148145052a08fc6c5818680530194117800f00a6118c24c806b1c26038427b8003093601bc7df81890a9e17cc3c580c905e6038401d80c90b1e00a40ef874324fe0e641a78f370f02036c02c8386819340f411f8cbd03ed01be11785ed0be20084029800f00d601943c5803b06ae) (q (ReplayFast.packedGroup 6 0x146028803904c101be01d800f02260a52033c4a11319019602f907480a3038402884a121b61bb47f9934b00cd014601d8051064d00be161803b001e01e401380b5002a00bc3138052805f00bc007802700ca018403886c500dd01c6017800f004e02d401d8301067601c408e4079802a09b400782f100f21e2c11c854f010e0d642f680c9011645b40304087847200ec136825b04fe110c6c5886b10ba000a03cd1bf00f101fe1028cbb047101e6030807904da021c03f80030836022600a8238810f018403c826d01fa0d6401d825b09ee126400a80ad047101fe01d837680f3018407e800f045e009c03786c5021a1b7a037c00f004e01841c6823f017e0dec188810d20ea0fb4201805e80cf0364030404985de340a015c00b00560124823402b801600ac197876f001603dc09482df04ae3fd2024c32f001500ae007802b0072002c801801505de0112015c00b00564a74070804923060184328877f014d0126005900300061afc07086f10e8e0c4408182de8057002c94e800b04fa00ac024918300c101260059003051a038432886c50a5a19e43a2843d01ee03b2015d00300560a640d3400b801e002c0308039004e005483a836b00fa0102023c079056200e403f8047077e02f4583808700921e0400181630cca4bd4392860d06aa0d741ad84270dd206ec34380c3084a0244640806f01fa0752024c087008e2c1c01c80790562019c05f896d00920e4477183c9061e138c3734067810e011c05e83bf007201e403f82b1001e0dcc013876f0dca1bb403387ab197609ea043c047007201e403f82b102be2e0c08889bb26be07ac1438285020e05d2023c03900f20ac44a49261076a0ee436d8511008e006e15883b506b60d7493089490a220ee404380890336006c04884b28037025c00d8c8081130ac41da835d24c2252428883b90c1a4aec7b3825512d9021e15883b506ba0ee4044894880ff0ac403f876f06ba1ba404983b9011e021c044c0b701124aec11b8ee2811f0ac43b786e503ae011e0af8b8304f23d9c19880470ede0ac4374860d011e066a049c2b100fe1dbc37281d70dd22c1c8538167010e057c5c18279008e023e26e81c2810f17bc047407f85620f24653935f017226ec2f7896c80f30054070800f00f101ee007800c801708b4005407980de01e2005c00f00de009c03d8095022a1dac005407b81c2005403cc11d02ca3d0413d406f8072020c65d806780ce0c02025d07f000b0084002402596aa000a002c04b004a425c696850b067a0012012c04b007600741b08015068e00941ce836b00820f2c8da8061224632f48c180e11fc6000a02bc54f01ca1d92025c04b002a00741cd90748097015c00e8361002a012c0209074809700740258361002a001c035c36b20e9019e0fd80070421015e00e801500de00741a3804b00ae00540338211060a0c641a3878b07f2350c8da83bf047e01840a1852d23060aac04f4067802a41ec10b40578e760054028c5eb00ad012e0258024809b08fc12381868097007400a839d009a038400a807307da0d841cb841900821dfc028804a80bf0ce408f830680a3005437686f30006014403086c500c2091c8d1867b03e61d7c3e4849921fa0952028c66519f6049c5f0880d0365013600e801500e60fb41b086cb02fe0104378877f00970e5c3d583bf0a5a498c3a44041818e09ea012c01d068e0da400ec00f004a007472680250076086c3bf87ab077e00944d5801c804b007401281f100821e2c2a883df22f20bac0684041804a007400a82ed035607d410d804103961dfc02685a9009618c2026c21b03e2163c31685fb00a2060c0268dd7065901463d58749077e345a026c58f0066060c1c5832d010a0182020c015003a03f402085f7043d010603982ed1bc217ac071832c804b007401280730bd60a92012c1cb0b1e2f9400a807a803b06ac0fa82f3026e01ac01d86110b1e33cc0e54019a302086a00ac5b50f32007403080250d8a010400c800f002a10c421e85e90bde17c469283271112045c0de80fa802b1e6402680e10bde003c2ac801d00321e6401282910f1a08cc02080610d8a17c404d80510b1e0c9c1d382bb0602121403f8015191612446464051803a1e6401282910cca1c3c965920901ae130a026c00f003201043cc801d00c20094362804d057607d401d829f00fa06f4159404d8f3200740308019001e017c2f88041007606f43cc801d00c21944007867d048e01aa00cc5f100821e6400e8061004a1b1400c81170bd203fc69285ef20060cbc00a92b502ce10441c283011a76013402d814a80331e6400c800f008901062f7800f003a1e64020839700a101063cc801d00c2009436281930f32007401282910be2059c2f4803b072e010410d81cb05e63a040d54041807601840cf80f3087a14948d5806709a100963cc8079003a03fc0128079010e045c3cc80190082319400640878f32009411f801d00c2315c0a94079804a08fc3cc801d00c2156400785b504661e346cb800280db0aec29682b88097072c296858e804b012c01287990bd217bc1c2404b8f320074030800f009601b421e85ef04e901b60128519001e012c0368799003a19fc030404b8f32012c00e80fe80db1e6400e80610bde024c21e91372216038486480028097009428c9096804b003c2f780250bd2) (ReplayFast.packedGroup 6 0x40b4881930b03ce06042fb8017093203dc11781b506d6265c26840598076002c0024035801e0164179803b00ca0acc0058357006a016403282b302ca17cc02e832a80cb00a4007805905e60b0c0b282111a8e00141ab405980520162031c03b045609ea02ec4310886042a02cc06300ca01742188067001e01a402c84410b520184345823f1232001408f807080b300ec002805880e300ec0fd820500a60d2403a4069835604dc0fe85f70b5218ca02ec05d00c9019e00781cb07da41a4002835880cb018c007803b04f604ac17687e9000a08e2031c00f0076002c041806304f608e43f4812a80c700ec005800f0106018c03280c903a60812032c00f010641a401d800f00ca020a031c03b0016003c041806320d20196115804080c70d6402ec0df04ed016613282b305720a7c0348c1680a740f4064836c80a3014401d8053001e044c01d8053152a1e2c0a1852d0b5204ac0ea81fd077e0ffc200925b05561d12028c03b00a62a54007917b022616a4028812b1a8608fc1a392ed047202641b44053852a16a408e405180c200ec00781430226064a017c0f70001009e2f58000802317cc000c001005e159c01d801500220474007858f004e00de6a38300802300040178027002200dc0578783066a103c1df8667207900de01b8061005e0384027c0cd233e000a01bc02f00a607840174011801e020c2b3802e8003003c00a80010c4e00bc013803b0022163c19680bb05da07d401b80e10dc2013c8a08d190dda04943a480b3026239fc0428439035613cc117404f805e003c01d858f065a00541768027000200dc070878301960d7c1fa85f700ba3efc93f846303120614100849b102207b41a7829b079e0e9201bc027057a0a7400182e70bee384c02e4011804e004401b805101c2013c15e829d0006376c02e82e6809f01440708001006e009c00a862700761e8c19b82bf0162013a028c027002a00441a4805120f60afa028c027002a0d2410b811f2586091c0b78060806f00ec008801503520e6c8348026802300bc013839f002200dc183833704260e5c050805108190046013839f0f1600bc01d83010576004405087bd00a343040704037805e00dc17f805100a713a40704051804e1e2c3659201077e016402e87bc806f00bc00085290022159443c9140805f00540174025a3561284218844321ea0094030403586d641a2017c001005e00a4032402f804e000431387a3005e00ec1c2803501c200dc027903d047e059402892ed028501460b28b39005204aa027c56f0b5210ec8e3909d0aee2fac43584d70ae2073c06785f70242126424e86090a9a216400b9035030248d4040403786560ce42d48037009e1afc001925b01520cda027cf391742036419b403780c207cc3628e5a806b009c1f980010c4e00ec1c28541005e018422881f30d8a3c2a017c03b067600ec01782bb004e003c1ee858e805f009c007803b02fa163a000c03b00020a541d183bf01fa003c2c780270bda19cc1804001806a00042b380350002003c027802720fe00bc8344001806a0004070803701fa014403080670052003c1968053004d0146013800f0bda01441968053a0d2005402f405181c204fc06c4037801e009c0e5903d047e00dc028806123060aaa028c03700760df201bc00f0396009c81e800101c200ec0289137002a00da028c23f00c2460c00186ef00c500d600080e1004e003c029805103960ae401a80a900c1014601380e100f201c419b9069002a045c07e84a101820e747a182150302071403b805080e301e407e80e1004e0a748329201077e01c47a286d5063a0cac25183c31926234c1228f8880f3003c1798027073e0ef479b405380f200040298027001e072c834822f02ce0fb203cc00100a60ae402c832080e31bb4377812f0f75016607084a1004e0a7415e90491e8a000c3af86ed1269014e013800f01c203f4029829d00b20cb42f684d903550166004802680a701cc013800f20d207d201ac1cb25ba0ae2017c01507d90006000802f00a6016400191bf00c21b1400a803480c70e140184059804e1b3c1a04053800217b40078083000200bc161803b002a014a027c2af039500be1288001805e000411e82b9004e0e7c00a82171a8e0284182400980e641a2000c00f0076072c000830302c10006039800f0bda002400a8000805f003c02c81cb004e003c01d82f3009e00bc030405980b20ae4031820680b30164031c3f3004d016600780610606000c362813500c500be01d8058804f009c002802e80df473403040658076003c2c780d30659014629384d280031e2c007865f1ab60002017c26d00a20d64017856f01110146017826d004e099401d825b0bda081411885271bae134c218843d0932128403080e10872028c8a98cfa805f08bc00782f120ea059c0644027805e009c136803b01c201441ac825b0a52019400191490dde2e8414c87490d8a0c44030825d17fa1ab416e40658076096c070925b00c210f4362913680a300ec12d80fd094243d4001925b131a0182013c26f002a00e4007802701c2014407e806500de01c424c90750072003c013803b05de026443590f50256350c2188443000608fc5aa806080e300e407e806f001e009c3c5803b00e20bbc1b5805d1a8608fc0f380170e861ef418883b105bd01c60079075004d))) (q (q (ReplayFast.packedGroup 6 0xe005839f000e000400680030c4618841928053047e0b9416f808d111e0632001c00101ee00342fb80070f16002c00480c10b8a453c24c82ff072e05041a48d091f0a0a640708de5087201bc001400d800e1e2c000800b00120d243dc87bd0dda0efc82a800d00c2004407b818505fe3e14070815d000614b4018401189260002006c78b000e1ef41df8d09053200341978001000e379c3c5800905be051411f82c0801b1e2c3de83bf1a120a64000800d01c24bc407b800301823722006c00b0f161ef41df8d0900020e7c1b086cb0ca204240218221032a0bfa005c0110012002c2f68039002617cc00580090e76001c2f6801900c20cbc16183f50d8a00340f98451070a15043a583970426090c89b8dd901b61f5412584088033001c00481e102a9002e2f68019003a0384005801f04f642b415f400b803a038400c80090e76002c054806c803f006400e80e1003e09f485682b8803f002c010801d003e19742d4868308622e7c117401f80121cec00183710d520f1a00ec00b039a40f400cc0090042004e11c8359050214b4016822e8017002c006c00904120182005c5ed00c2091c00482bf014a0ae2004c009072e001a004c009037a001a004c00700160084004828d0e460012004c11d00120a5400580050efe00342fd854f1a9635040d2849903020d143a0813301c100363d1800b000a0084015823f001e01242c7400b8e9e096c08e80370be6002a004c0070096096c00780090b1d002e003800f023a163c0058397001a41fc14a832f0586000414683470efe015c009825b02b600ac11f804880274b3414c82df05c21044117805a801b003c2c7800504b60d240068061074e0d9a006c0010016001412d828d0efe0f4c966801f007d002e193811d01c2002c03087c5001a003c1d3400d8016001c83f83970359002e0708001000e002c0ac85c280170aec000828d215a002a003c00d000e0352005c00504b5001e00c8361005201ac0058023003a00640148007185607ea003c0070031002e011801d00520064009823f0016001411f8361004e351c78f82650862028c074402783f6081484482fe8017008c00c80290016009c06e81fa804f006400e811f00262f3c21880a304ed008e01480230032004c01382ff009a350a013c0010026009c2578d2f05f608fc0018b9b00c1009e011802900320f741024023803232ec00ec013003a008c11f8027000212bc0024027804608fc00e8019005204ac009800d008e0afc16981868047350c00c401d80320d84014812b0472015481e827b047e00741888319057e00bc9358dda803b0fe44ac83bf074613aa00cc197001e00a409b85f7003200a4041800d003a0002009c029001a004c00780010046020c00ec035003a0bc2011c0e100461944030865300061d849a240238052004c07080230f1600cc0959075004e13ac0ea81fd19e60efc1ff82bf0622100404c86d30472014c14c83a10a7d009e01380128067004c019854f005d00ce009802901c200cc08f803b000a009c1828347217600f6001925b014a018201dc0130052047c0118205078205f419482fe8067004c0148573004e0142011c00f00520bcc108816500461d8c83d4023801e00a41798027042205940288cb8802700a4009800f05e60dac031906906ad004e00680290076016403180130046003c019402381ce008c01483c50f5e17dc00781368027038402e803d0de2004a01ecd470501004e08f836d00ca0f141e6822720f63c7c1a692d1031e1d8401e86d1082e47cc0099009210e37ac3ae8901175e1ea2032c7ab0eba41ea02ec0e103f60814183848d01ed016613d800d00b100ee006803b04f6016602c8239001e01560b2802902561fa4176403b801a0384014803b0de201540318227040a003c178907b019230ac78f834d0ec60d2c02e818f007a10d40f2874910620bf2031c00d00b101762ba83690ec22a0202cc047000901560068029007601541088d47032d015607086f1078a24146ea84330f5e1d7424c85f7249606040b4403b81c20a4c0fd803b05024cfc14f8d4700f500ee1498047053e0c6415382991976398c4a7821a806b003c08740178efe005c0ff87aa8047003c17840178efe1eac37686f1259a211c070400d8076003c00b8023006a00a40e5800d043606ac00281c0806b00d481e8035073e00ec1b78055002e008c82a8d0920d20fec1fc82c5053e0ae481691571a3500d60148055000a00d4031823880ab005c011803b0016015402c805d06b1018e78f820480bb0a041b7918114f641d468d819d20c60fec2ff811b0511016600b803b00160dbc19440558076002c02c80168047005c007803b00460bb402a82bf00160166031823880ab008c00782ed01be018401a80548047005c007803b0046086c02c82f1078a00ec10d80ef0bee3ef202cc03b001a0012011c0350076008c78f85ed03f5008e00b8023073e189c01a873b00ba019408f807100b101966f080fc80bb037c03086270e7606a481e824700b30d2460b907d0fda473c06d81c905d20c7c96282028047005c06f80350076008c06f807d00c1008e1408f1f004607ea00bc01701be018400782f300b20d5c01d8293006a0dbc684829900ba19f41c1813c80bb037c030823f048e25041594017801e059401d829300b20d5c1a0803507a6) (ReplayFast.packedGroup 3 0x3840f0804f00c1005e006800b002e08342754017801600141b080090e76005c00c82b1003a0104055877f0f521eac0db83bf00be006c29490191705007600b800506c2011200cc019000a005c1a38e0d0055006600580e1002e0d1c1b080190bf6007c020836480330384004873b00321bc400e8104803f002c1b080090bf6010413d81471cce0a2c31480248033006413d801d828e384c14540198636333c78b8db4802f00140058723000d004616180050021004e0018239001630ac10240118006002c03f400d85aa001a001c34900060da4005800700e60fb2001c00b06c2000c006804120d1003600483d3002d)) (q (ReplayFast.packedGroup 2 0x240c881010435001e001807b0006003c00085f304e5000e00c800709d20044001801704ca001c197800d06b2002411c800b040a03241408013047e347c03b81b903e20e5c20483bf18ea00f200cc0070022000c00b82650012038419781e100c20064140801324da46f200cc0070012005c001801104ca) (ReplayFast.packedGroup 1 0x411400a80070006002439d800f0016000408c800505e1002e0038005000e003c00182f103ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41517 : (runProg 6 (evenMask 217) (s41517,get4 s41517 0) p41517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h76 h84 h91 h94 h100 h107 h110 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41517 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z5368,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,(R Z6844 u28 28),Z1637,Z1637⟩,⟨Z2411,Z7533,Z2411,Z2411⟩⟩,⟨⟨Z268,Z4103,Z268,Z268⟩,⟨(R u84 Z1002 84),Z5576,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1827 36),Z6941,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2596,Z7713,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z405 1),Z4695,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),Z5770,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z7155,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R Z7801 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨(R u27 Z1358 27),Z5869,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u110 Z2180 110),Z7364,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,Z5393,Z804,Z804⟩,⟨(R u65 Z1694 65),Z6863,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2444 107),(R Z7590 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 Z304 7),Z4306,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,Z5616,Z1046,Z1046⟩,⟨Z1879,(R Z6996 u28 28),Z1879,Z1879⟩,⟨Z2655,(R Z7741 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z460,Z4942,Z460,Z460⟩,⟨(R Z1207 u20 20),Z5786,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2036 36),Z7196,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2862,(R Z7828 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R Z647 u69 69),Z5240,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1461,Z6735,Z1461,Z1461⟩,⟨(R u107 Z2239 107),Z7404,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3608,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,Z5410,Z869,Z869⟩,⟨(R u36 Z1726 36),(R Z6883 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2489,Z7618,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z329 71),Z4545,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1075 u69 69),Z5712,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1921 u69 69),Z7026,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u36 Z2674 36),(R (R Z7757 u28 28) u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z491,Z4986,Z491,Z491⟩,⟨Z1228,Z5834,Z1228,Z1228⟩,⟨(R Z2077 u100 100),(R Z7270 u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2888⟩,⟨⟨(R u110 Z693 110),Z5285,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u27 Z1554 27),Z6764,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2310,(R Z7448 u28 28),Z2310,Z2310⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),Z5546,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1771 36),(R Z6899 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2541 121),(R Z7665 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4650,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5741,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1957,Z7089,Z1957,Z1957⟩,⟨Z2764,(R Z7780 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z583 76),Z5033,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1288,Z5853,Z1288,Z1288⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7301,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z739 71),Z5310,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1588,Z6809,Z1588,Z1588⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7470,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z785 76),Z5372,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),Z6848,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2427 u43 43),Z7540,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z285,Z4210,Z285,Z285⟩,⟨(R u84 Z1010 84),Z5582,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1831 36),Z6953,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7719,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4713,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5774,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z7160,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2849,Z7809,Z2849,Z2849⟩⟩,⟨⟨Z615,Z5055,Z615,Z615⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z6713,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u107 Z2221 107),Z7371,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z3055 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),Z5398,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z6867 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,(R Z7596 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z309 7),Z4399,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,Z5632,Z1051,Z1051⟩,⟨Z1894,Z7004,Z1894,Z1894⟩,⟨Z2659,(R Z7745 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u76 Z469 76),Z4947,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1213 84),Z5818,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2044,Z7221,Z2044,Z2044⟩,⟨Z2866,(R Z7838 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z652,Z5263,Z652,Z652⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6742,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u36 Z2253 36),Z7417,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,Z5415,Z884,Z884⟩,⟨Z1755,Z6887,Z1755,Z1755⟩,⟨Z2498,Z7622,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4562,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1082,Z5716,Z1082,Z1082⟩,⟨Z1925,(R Z7058 u28 28),Z1925,Z1925⟩,⟨(R u36 Z2683 36),(R Z7763 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5007,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u57 Z1242 57),Z5839,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u100 100),Z7275,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z707 7),Z5293,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u27 Z1559 27),Z6774,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7454,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3322⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3822,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z910,Z5562,Z910,Z910⟩,⟨Z1803,(R Z6922 u28 28),Z1803,Z1803⟩,⟨(R u121 Z2548 121),Z7674,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4663,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5748,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1965 110),(R Z7128 u28 28),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7784,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z587 76),Z5037,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5857,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z7326,Z2136,Z2136⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z746 71),Z5336,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u91 91),Z6813,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7476,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z795 76),Z5377,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6852,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u107 Z2433 107),Z7553,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z292,Z4247,Z292,Z292⟩,⟨(R (R u84 Z1019 84) u116 116),Z5602,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u36 Z1835 36),Z6965,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2619,(R Z7725 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),Z4731,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5778,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z7165 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2853,(R Z7815 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z625,Z5201,Z625,Z625⟩,⟨(R u76 Z1432 76),(R Z6721 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u107 Z2226 107),(R Z7381 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5402,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z6871,Z1712,Z1712⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7603 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z316 7),Z4415,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1058,Z5642,Z1058,Z1058⟩,⟨Z1902,Z7010,Z1902,Z1902⟩,⟨(R Z2663 u116 116),(R Z7749 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z477 76),Z4951,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1220 84),Z5823,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2054,(R Z7250 u28 28),Z2054,Z2054⟩,Z2873⟩,⟨⟨Z663,Z5269,Z663,Z663⟩,⟨Z1487,(R Z6746 u116 116),Z1487,Z1487⟩,⟨(R u107 Z2269 107),(R Z7432 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z5514,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1759 u100 100),(R Z6891 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2512 57),(R Z7646 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4581,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5733,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7062,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7770,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z575 76),Z5015,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5844,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 Z2091 57),(R Z7281 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z716 7),Z5297,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1565 27),Z6786,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u110 Z2326 110),Z7458,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z5567,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1819 36),Z6926,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2560,(R Z7680 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z369 71),Z4670,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5762,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z7137,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,Z7788,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z591 76),Z5041,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1322,Z5861,Z1322,Z1322⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7347,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u121 Z2963 121)⟩,⟨⟨Z758,Z5345,Z758,Z758⟩,⟨(R Z1604 u91 91),Z6823,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7484 u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3473,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,Z5381,Z800,Z800⟩,⟨(R u1 Z1672 1),Z6858,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),(R Z7559 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R Z296 u69 69),Z4291,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1023,Z5612,Z1023,Z1023⟩,⟨Z1871,(R Z6992 u28 28),Z1871,Z1871⟩,⟨Z2632,(R Z7736 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z446,Z4931,Z446,Z446⟩,⟨Z1197,Z5782,Z1197,Z1197⟩,⟨Z2030,Z7179,Z2030,Z2030⟩,⟨Z2857,(R Z7821 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z637,Z5205,Z637,Z637⟩,⟨(R u84 Z1438 84),Z6726,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2235 107),(R Z7386 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z5406,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,(R Z6876 u116 116),Z1720,Z1720⟩,⟨(R u110 Z2481 110),Z7608,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u71 Z321 71),Z4451,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),Z5650,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1911,Z7018,Z1911,Z1911⟩,⟨Z2668,(R Z7753 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z481 76),Z4978,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1224,Z5827,Z1224,Z1224⟩,⟨Z2070,Z7259,Z2070,Z2070⟩,Z2877⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5273,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6758,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7444 u28 28),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5532,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u100 100),Z6895,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2524 57),Z7655,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4623,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5737,Z1108,Z1108⟩,⟨Z1951,Z7074,Z1951,Z1951⟩,⟨(R (R Z2745 u61 61) u181 181),Z7775,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z579 76),Z5020,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1271 121),Z5849,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z723 7),Z5302,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1577,Z6798,Z1577,Z1577⟩,⟨Z2334,Z7463,Z2334,Z2334⟩,Z3357⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,⟨(R u84 Z997 84),Z5572,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1823 36),Z6937,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7698,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z389 1),Z4685,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z7150 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2833,(R Z7794 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u76 Z595 76),Z5045,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5865,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2171,(R Z7355 u28 28),Z2171,Z2171⟩,(R u57 Z3020 57)⟩,⟨⟨Z772,Z5363,Z772,Z772⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6840 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2403,Z7516,Z2403,Z2403⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z5369,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,(R Z6845 u28 28),Z1638,Z1638⟩,⟨(R Z2423 u43 43),Z7534,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z269,Z4114,Z269,Z269⟩,⟨(R u84 Z1004 84),Z5578,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1828 36),Z6943,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7714,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4699,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5771,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z7156 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,Z7804,Z2843,Z2843⟩⟩,⟨⟨Z602,Z5052,Z602,Z602⟩,⟨(R u27 Z1359 27),Z5870,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R Z2186 u122 122),Z7365,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3045 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z5394,Z808,Z808⟩,⟨(R u65 Z1695 65),Z6864,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2446 107),(R Z7591 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u7 Z305 7),Z4307,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1047,Z5625,Z1047,Z1047⟩,⟨Z1885,(R (R Z6999 u28 28) u116 116),Z1885,Z1885⟩,⟨Z2656,(R Z7742 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z461 u12 12),Z4944,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1209 84),Z5787,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2038,(R Z7200 u116 116),Z2038,Z2038⟩,⟨Z2863,(R Z7830 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R Z649 u69 69),Z5245,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1464,(R Z6738 u28 28),Z1464,Z1464⟩,⟨(R u107 Z2240 107),Z7405,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,Z5412,Z873,Z873⟩,⟨Z1729,Z6884,Z1729,Z1729⟩,⟨(R u110 Z2491 110),Z7619,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u71 Z330 71),Z4546,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,Z5713,Z1076,Z1076⟩,⟨(R Z1922 u69 69),(R Z7029 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2677,(R Z7758 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z493,Z4989,Z493,Z493⟩,⟨Z1232,Z5835,Z1232,Z1232⟩,⟨(R Z2078 u100 100),Z7272,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2897⟩,⟨⟨(R u110 Z696 110),Z5290,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1555,(R Z6769 u28 28),Z1555,Z1555⟩,⟨Z2313,(R Z7449 u28 28),Z2313,Z2313⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),Z5547,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1777,Z6900,Z1777,Z1777⟩,⟨(R u121 Z2542 121),Z7667,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4651,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5742,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1959 110),Z7101,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7781,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z584 76),Z5034,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1296,Z5854,Z1296,Z1296⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7302,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z740 71),Z5312,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1589,Z6810,Z1589,Z1589⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7472 u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3446,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z790 76),Z5374,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6849,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u107 Z2428 107),Z7546,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z287,Z4243,Z287,Z287⟩,⟨(R u84 Z1013 84),Z5584,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1832 36),Z6954,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7720,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4715,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5775,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z7161 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2850,(R Z7810 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z620,Z5056,Z620,Z620⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),Z6714,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R u107 Z2222 107),(R Z7375 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨(R u1 Z823 1),Z5399,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6868,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z7597,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z310 7),Z4403,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,Z5636,Z1053,Z1053⟩,⟨Z1895,(R Z7007 u116 116),Z1895,Z1895⟩,⟨(R Z2660 u116 116),(R (R Z7746 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4948,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1215 84),Z5820,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2045,(R Z7225 u116 116),Z2045,Z2045⟩,⟨Z2868,(R Z7844 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z653,Z5265,Z653,Z653⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6743,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2254,(R Z7421 u116 116),Z2254,Z2254⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),Z5416,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,⟨(R Z2505 u128 128),(R Z7628 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z334,Z4563,Z334,Z334⟩,⟨Z1088,Z5726,Z1088,Z1088⟩,⟨Z1928,Z7059,Z1928,Z1928⟩,⟨Z2719,(R (R Z7764 u28 28) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5008,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u57 Z1244 57),Z5840,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u100 100),(R Z7276 u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z710 7),Z5294,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u27 Z1560 27),(R Z6777 u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7455,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3323⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3823,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z915,Z5563,Z915,Z915⟩,⟨(R u107 Z1805 107),Z6923,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2550 121),Z7675,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4665,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z1968 110),(R Z7130 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2771 u125 125),(R Z7785 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z588 76),Z5038,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5858,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2140,(R Z7333 u28 28),Z2140,Z2140⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z748 71),Z5338,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u91 91),Z6814,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7477 u116 116),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z796 76),Z5378,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,(R Z6854 u116 116),Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z7554,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z293,Z4251,Z293,Z293⟩,⟨(R (R u84 Z1020 84) u116 116),Z5606,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u36 Z1836 36),Z6976,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2620,(R Z7728 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),Z4921,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,Z5779,Z1184,Z1184⟩,⟨(R u71 Z2021 71),(R Z7168 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,(R Z7817 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6723,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u107 Z2232 107),Z7383,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z5403,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1713 36),(R Z6872 u116 116),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7604,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z317 7),Z4419,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1062,Z5645,Z1062,Z1062⟩,⟨Z1903,Z7012,Z1903,Z1903⟩,⟨(R Z2664 u116 116),(R Z7750 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z478 76),Z4966,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1221 84),Z5824,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2058,(R Z7251 u28 28),Z2058,Z2058⟩,Z2874⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5270,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1490,Z6749,Z1490,Z1490⟩,⟨(R u107 Z2271 107),Z7437,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3255⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R u84 Z894 84),Z5515,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1760 u100 100),Z6892,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5734,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7063,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7771,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z576 76),Z5016,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5845,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u57 Z2093 57),Z7282,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u7 Z719 7),Z5298,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u27 Z1566 27),Z6787,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u110 Z2328 110),(R Z7459 u116 116),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),Z5568,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1820 36),Z6927,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2564,(R Z7691 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z370 71),Z4674,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5763,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z7139,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,(R Z7789 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z592 76),Z5042,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5862,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7348,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z761,Z5346,Z761,Z761⟩,⟨(R Z1605 u91 91),Z6832,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7486 u116 116),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z801 76),Z5390,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1680 u161 161),Z6859,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u107 Z2439 107),(R Z7562 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R Z297 u69 69),Z4298,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1025,Z5613,Z1025,Z1025⟩,⟨Z1873,(R Z6993 u28 28),Z1873,Z1873⟩,⟨(R Z2635 u179 179),(R Z7737 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z450,Z4933,Z450,Z450⟩,⟨Z1202,Z5783,Z1202,Z1202⟩,⟨Z2032,Z7182,Z2032,Z2032⟩,⟨Z2858,Z7823,Z2858,Z2858⟩⟩,⟨⟨Z641,Z5206,Z641,Z641⟩,⟨(R u76 Z1439 76),(R Z6729 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2236 107),Z7387,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5407,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1723 36),Z6878,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u110 Z2482 110),Z7613,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u71 Z322 71),Z4459,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u69 69),Z5652,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1914,(R Z7020 u116 116),Z1914,Z1914⟩,⟨(R u36 Z2669 36),(R Z7754 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u76 Z482 76),Z4981,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1225 84),Z5830,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,Z7265,Z2071,Z2071⟩,Z2878⟩,⟨⟨Z680,Z5274,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z6759,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7445 u28 28),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),Z5540,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,⟨(R u57 Z2525 57),(R Z7658 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4631,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,Z5738,Z1114,Z1114⟩,⟨(R u110 Z1952 110),Z7075,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2757,Z7776,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z580 76),Z5029,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1279 121),Z5850,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z7298,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,Z6799,Z1581,Z1581⟩,⟨Z2336,(R Z7466 u116 116),Z2336,Z2336⟩,Z3372⟩⟩,⟨⟨⟨Z263,Z3955,Z263,Z263⟩,⟨(R u84 Z998 84),Z5573,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1824 36),Z6938,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7699,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z392 1),Z4686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5767,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z7152,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,(R Z7796 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u76 Z596 76),Z5046,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5866,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u110 Z2173 110),(R Z7356 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨Z773,Z5365,Z773,Z773⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6841 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2404,(R Z7525 u28 28),Z2404,Z2404⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,Z5370,Z782,Z782⟩,⟨Z1640,(R (R Z6846 u28 28) u116 116),Z1640,Z1640⟩,⟨Z2425,(R Z7537 u116 116),Z2425,Z2425⟩⟩,⟨⟨Z270,Z4115,Z270,Z270⟩,⟨(R u84 Z1007 84),Z5579,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1829 36),(R Z6944 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7716 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z7158,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2847,(R Z7806 u116 116),Z2847,Z2847⟩⟩,⟨⟨Z609,Z5053,Z609,Z609⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),Z5871,(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨(R u107 Z2217 107),(R Z7368 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5395,Z811,Z811⟩,⟨(R u65 Z1698 65),Z6865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,(R Z7593 u28 28),Z2451,Z2451⟩⟩,⟨⟨(R u7 Z306 7),Z4311,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1048,Z5626,Z1048,Z1048⟩,⟨Z1888,Z7001,Z1888,Z1888⟩,⟨Z2657,(R Z7743 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z462 u12 12),Z4945,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1210,Z5788,Z1210,Z1210⟩,⟨(R u36 Z2041 36),Z7209,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2864,Z7833,Z2864,Z2864⟩⟩,⟨⟨(R Z650 u69 69),Z5258,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6740,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2241 107),(R Z7409 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z881,Z5413,Z881,Z881⟩,⟨Z1744,Z6885,Z1744,Z1744⟩,⟨(R u110 Z2493 110),Z7620,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u71 Z331 71),Z4550,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z5714,Z1077,Z1077⟩,⟨(R Z1923 u69 69),(R Z7032 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u36 Z2678 36),(R Z7759 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4990,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1235,Z5837,Z1235,Z1235⟩,⟨(R Z2079 u100 100),Z7273,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z699 u94 94),Z5291,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1557,Z6772,Z1557,Z1557⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7451 u28 28) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨Z908,Z5549,Z908,Z908⟩,⟨(R Z1791 u43 43),Z6910,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2544 121),Z7668,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4654,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5744,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 Z1961 110),Z7112,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7782,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z585 76),Z5035,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5855,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u121 Z2126 121),(R Z7305 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z742 71),Z5333,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1594,Z6811,Z1594,Z1594⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7474,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z791 76),Z5375,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6850,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2430,Z7547,Z2430,Z2430⟩⟩,⟨⟨Z289,Z4245,Z289,Z289⟩,⟨(R u84 Z1017 84),Z5586,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1833 36),Z6955,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2613,(R Z7721 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z4722,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5776,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z7162,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,Z7812,Z2851,Z2851⟩⟩,⟨⟨Z621,Z5198,Z621,Z621⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),Z6715,(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R u107 Z2223 107),Z7377,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5400,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z6869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z7598,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z4411,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,Z5639,Z1054,Z1054⟩,⟨Z1897,Z7008,Z1897,Z1897⟩,⟨(R Z2661 u116 116),(R Z7747 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z472,Z4949,Z472,Z472⟩,⟨Z1217,Z5821,Z1217,Z1217⟩,⟨(R u36 Z2047 36),Z7232,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2869,(R Z7846 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z654,Z5266,Z654,Z654⟩,⟨Z1484,Z6744,Z1484,Z1484⟩,⟨(R u36 Z2256 36),Z7427,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z5417,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,Z6889,Z1757,Z1757⟩,⟨Z2507,Z7636,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z4571,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5730,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z7060,Z1931,Z1931⟩,⟨Z2731,(R (R Z7768 u28 28) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z573 76),Z5010,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1245 57),Z5841,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z7278,Z2083,Z2083⟩,Z2914⟩,⟨⟨(R u7 Z713 7),Z5295,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,(R Z6783 u28 28),Z1562,Z1562⟩,⟨(R u110 Z2323 110),Z7456,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3325⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3824,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z917,Z5564,Z917,Z917⟩,⟨(R u107 Z1808 107),Z6924,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2551 121),(R Z7676 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4666,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5752,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),(R Z7131 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2825,Z7786,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z589 76),Z5039,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5859,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,Z7337,Z2145,Z2145⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z749 71),Z5342,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u91 91),(R Z6816 u116 116),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7478,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z797 76),Z5379,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),Z6856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,(R Z7555 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u69 69),Z4259,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5610,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u36 Z1837 36),Z6977,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2623,(R Z7733 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z436,Z4926,Z436,Z436⟩,⟨Z1186,Z5780,Z1186,Z1186⟩,⟨(R u71 Z2022 71),(R Z7170 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,Z7818,Z2855,Z2855⟩⟩,⟨⟨Z631,Z5203,Z631,Z631⟩,⟨(R u84 Z1435 84),Z6724,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2233 107),Z7384,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z5404,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z6873,Z1717,Z1717⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7605,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z319 71),Z4443,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,Z5646,Z1064,Z1064⟩,⟨Z1905,Z7016,Z1905,Z1905⟩,⟨Z2665,(R Z7751 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z479 76),Z4975,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1222,Z5825,Z1222,Z1222⟩,⟨Z2059,(R Z7253 u28 28),Z2059,Z2059⟩,Z2875⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5271,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6756,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7438,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3256⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5516,Z897,Z897⟩,⟨(R Z1761 u100 100),Z6893,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2521 57),Z7652,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,Z5735,Z1103,Z1103⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7072 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7772,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z577 76),Z5017,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1268 121),Z5847,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z7285 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z720 7),Z5300,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u27 Z1571 27),Z6788,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u110 Z2330 110),Z7461,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z5570,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1821 36),Z6935,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2570,(R (R Z7695 u28 28) u116 116),Z2570,Z2570⟩⟩,⟨⟨Z386,Z4681,Z386,Z386⟩,⟨(R u7 Z1145 7),Z5764,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z7145,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,Z7791,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z593 76),Z5043,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5863,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7353 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3018⟩,⟨⟨Z762,Z5348,Z762,Z762⟩,⟨Z1606,Z6833,Z1606,Z1606⟩,⟨(R u110 Z2396 110),Z7495,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z802 76),Z5391,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1689 65),(R Z6861 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z7572,Z2441,Z2441⟩⟩,⟨⟨(R Z298 u69 69),Z4303,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1032,Z5614,Z1032,Z1032⟩,⟨Z1874,(R Z6994 u28 28),Z1874,Z1874⟩,⟨Z2651,(R Z7738 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z457,Z4935,Z457,Z457⟩,⟨(R Z1203 u20 20),Z5784,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2033,Z7193,Z2033,Z2033⟩,⟨Z2859,(R Z7825 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z644,Z5233,Z644,Z644⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6732,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u107 Z2237 107),(R Z7390 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z5408,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1724 36),(R Z6879 u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2485,Z7614,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z327 71),Z4463,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1073 u69 69),Z5710,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1919 u69 69),Z7023,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2671,(R Z7755 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z483,Z4984,Z483,Z483⟩,⟨(R u84 Z1226 84),Z5832,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2072,Z7266,Z2072,Z2072⟩,Z2884⟩,⟨⟨(R u110 Z685 110),Z5275,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1499 u125 125),Z6760,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2287 76),(R Z7446 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5544,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1766 36),Z6897,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u121 Z2535 121),Z7659,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4641,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z5739,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1954,Z7076,Z1954,Z1954⟩,⟨Z2758,Z7777,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z581 76),Z5030,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),Z5851,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z7299,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z733 71),Z5305,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,Z6800,Z1582,Z1582⟩,⟨Z2339,Z7468,Z2339,Z2339⟩,Z3373⟩⟩,⟨⟨⟨Z265,Z4067,Z265,Z265⟩,⟨(R u84 Z999 84),Z5574,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1825 36),Z6939,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7706,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z396 1),Z4687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),Z5768,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z7153,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z7798,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z597 76),Z5047,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u27 Z1352 27),Z5867,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u110 Z2175 110),(R Z7357 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u57 Z3029 57)⟩,⟨⟨Z774,Z5366,Z774,Z774⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6842 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2405,(R (R Z7529 u28 28) u116 116),Z2405,Z2405⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z5371,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1649,(R Z6847 u28 28),Z1649,Z1649⟩,⟨(R Z2426 u43 43),Z7538,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨Z271,Z4199,Z271,Z271⟩,⟨(R u84 Z1008 84),Z5580,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1830 36),Z6951,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7718,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4707,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5773,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z7159,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2848,Z7808,Z2848,Z2848⟩⟩,⟨⟨Z611,Z5054,Z611,Z611⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5872,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u107 Z2220 107),Z7370,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5397,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R (R Z7595 u28 28) u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z308 7),Z4383,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,Z5630,Z1049,Z1049⟩,⟨Z1893,Z7003,Z1893,Z1893⟩,⟨Z2658,(R Z7744 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z467 76),Z4946,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1212,Z5817,Z1212,Z1212⟩,⟨(R u36 Z2042 36),Z7220,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2865,(R Z7835 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R Z651 u69 69),Z5261,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6741,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2242,Z7416,Z2242,Z2242⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,Z5414,Z882,Z882⟩,⟨Z1746,Z6886,Z1746,Z1746⟩,⟨(R u110 Z2495 110),(R Z7621 u116 116),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u71 Z332 71),Z4561,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z5715,Z1079,Z1079⟩,⟨Z1924,Z7047,Z1924,Z1924⟩,⟨(R u36 Z2680 36),(R (R Z7761 u28 28) u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u76 Z520 76),Z5006,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5838,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2080,Z7274,Z2080,Z2080⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z705,Z5292,Z705,Z705⟩,⟨(R u27 Z1558 27),Z6773,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7453,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3821,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z909,Z5550,Z909,Z909⟩,⟨(R u107 Z1802 107),Z6911,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2547 121),Z7673,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4655,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,⟨Z1963,Z7122,Z1963,Z1963⟩,⟨(R (R Z2769 u118 118) u125 125),Z7783,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z586 76),Z5036,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5856,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z7314,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z745 71),Z5334,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1595,Z6812,Z1595,Z1595⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7475,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,Z5376,Z794,Z794⟩,⟨(R (R Z1656 u94 94) u128 128),Z6851,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u107 Z2432 107),Z7552,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z290,Z4246,Z290,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),Z5598,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u36 Z1834 36),Z6964,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2614,Z7722,Z2614,Z2614⟩⟩,⟨⟨(R u65 Z428 65),Z4727,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z7163,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R Z7813 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z623,Z5200,Z623,Z623⟩,⟨(R u84 Z1431 84),Z6716,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2224 107),Z7378,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3071⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5401,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6870,Z1706,Z1706⟩,⟨Z2472,Z7599,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z315 7),Z4413,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,Z5641,Z1056,Z1056⟩,⟨Z1900,Z7009,Z1900,Z1900⟩,⟨(R Z2662 u116 116),(R Z7748 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z476,Z4950,Z476,Z476⟩,⟨(R u84 Z1219 84),Z5822,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u36 Z2048 36),Z7242,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2872,(R Z7849 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z657,Z5267,Z657,Z657⟩,⟨Z1485,Z6745,Z1485,Z1485⟩,⟨(R u36 Z2259 36),Z7428,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z5511,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z6890,Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z7637,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4579,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5732,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z7061,Z1937,Z1937⟩,⟨Z2735,Z7769,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z574 76),Z5011,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5842,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2089 57),Z7280,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z714 7),Z5296,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u27 Z1564 27),Z6785,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u110 Z2325 110),Z7457,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u27 Z928 27),Z5566,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R Z1814 u100 100),Z6925,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2556,Z7677,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z368 71),Z4667,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5761,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z7132 u28 28),Z1977,Z1977⟩,⟨Z2826,Z7787,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z590 76),Z5040,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1317,Z5860,Z1317,Z1317⟩,⟨Z2151,Z7339,Z2151,Z2151⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z751 71),Z5344,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1603,Z6822,Z1603,Z1603⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7481 u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z5380,Z798,Z798⟩,⟨(R u1 Z1666 1),Z6857,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z7556,Z2437,Z2437⟩⟩,⟨⟨(R Z295 u69 69),Z4263,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5611,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u36 Z1838 36),Z6986,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2626,(R Z7735 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z440,Z4927,Z440,Z440⟩,⟨Z1191,Z5781,Z1191,Z1191⟩,⟨(R u71 Z2023 71),Z7173,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2856,Z7819,Z2856,Z2856⟩⟩,⟨⟨Z635,Z5204,Z635,Z635⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6725,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u107 Z2234 107),Z7385,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5405,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z6874,Z1718,Z1718⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7606,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z320 71),Z4447,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,Z5648,Z1067,Z1067⟩,⟨Z1909,Z7017,Z1909,Z1909⟩,⟨Z2667,(R (R Z7752 u28 28) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z480 76),Z4977,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1223,Z5826,Z1223,Z1223⟩,⟨Z2064,(R (R Z7255 u28 28) u116 116),Z2064,Z2064⟩,Z2876⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5272,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6757,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2274 107),(R Z7442 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5519,Z899,Z899⟩,⟨(R Z1762 u100 100),Z6894,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2522 57),Z7654,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4622,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5736,Z1105,Z1105⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7073,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7774 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z578 76),Z5019,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1270 121),Z5848,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R Z7288 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u27 Z1572 27),(R Z6791 u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2332,Z7462,Z2332,Z2332⟩,Z3355⟩⟩,⟨⟨⟨Z247,Z3931,Z247,Z247⟩,⟨(R Z969 u91 91),Z5571,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u36 Z1822 36),(R Z6936 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2576,Z7697,Z2576,Z2576⟩⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨(R u7 Z1146 7),Z5765,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z7146,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,(R Z7792 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z594 76),Z5044,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1338 u122 122),Z5864,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7354 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u57 Z3019 57)⟩,⟨⟨Z768,Z5350,Z768,Z768⟩,⟨Z1614,(R Z6837 u116 116),Z1614,Z1614⟩,⟨Z2401,Z7506,Z2401,Z2401⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z803 76),Z5392,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1692 65),Z6862,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z7582,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z302 7),Z4305,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,Z5615,Z1044,Z1044⟩,⟨Z1876,(R Z6995 u28 28),Z1876,Z1876⟩,⟨Z2652,(R Z7740 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R Z1205 u20 20),Z5785,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2035 36),Z7195,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2860,Z7827,Z2860,Z2860⟩⟩,⟨⟨(R Z646 u69 69),Z5237,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,Z6733,Z1447,Z1447⟩,⟨(R u107 Z2238 107),(R Z7393 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z5409,Z864,Z864⟩,⟨(R u36 Z1725 36),(R Z6881 u116 116),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2487,(R Z7616 u116 116),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z328 71),Z4535,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1074 u69 69),Z5711,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1920 u69 69),(R Z7025 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u36 Z2672 36),(R Z7756 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z486,Z4985,Z486,Z486⟩,⟨(R u84 Z1227 84),Z5833,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2076,Z7267,Z2076,Z2076⟩,Z2885⟩,⟨⟨Z689,Z5276,Z689,Z689⟩,⟨Z1553,(R Z6762 u116 116),Z1553,Z1553⟩,⟨Z2295,(R Z7447 u28 28),Z2295,Z2295⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),Z5545,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1768 36),Z6898,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 Z2538 121),Z7661,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5740,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 Z1955 110),Z7077,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2761,Z7778,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z582 76),Z5032,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1282 u91 91),Z5852,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7300,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z736 71),Z5308,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1583,(R Z6804 u116 116),Z1583,Z1583⟩,⟨(R Z2347 u125 125),Z7469,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩⟩,⟨⟨⟨Z267,Z4094,Z267,Z267⟩,⟨(R u84 Z1001 84),Z5575,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1826 36),Z6940,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7712,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u1 Z398 1),Z4691,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5769,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z7154,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2840,Z7799,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z598 76),Z5048,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u27 Z1355 27),Z5868,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2177,Z7362,Z2177,Z2177⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z778,Z5367,Z778,Z778⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6843 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2409,Z7531,Z2409,Z2409⟩,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41517 ok41517)
