import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s20555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119852807929908) (lf 155653) (lf 155653)) (node (lf 35737416605713) (lf 134704671227936) (lf 35737416605713) (lf 35737416605713)) (lf 1876069) (lf 3391851)) (node (node (lf 1140957193) (lf 9150539933640156676168) (lf 1140957193) (lf 1140957193)) (node (lf 869298094524989600) (lf 7305793433487435923464) (lf 869298094524989600) (lf 869298094524989600)) (lf 16040943847) (lf 1144037459110920203)) (node (node (lf 120407060603027) (lf 1117009263874195540) (lf 120407060603027) (lf 120407060603027)) (node (lf 1486237360089219082) (lf 999917875538673700) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 1007709) (lf 125351036878888)) (node (node (lf 55528894341157) (lf 1103458883646619656) (lf 55528894341157) (lf 55528894341157)) (lf 122610379350171) (lf 3326247) (lf 109962706092076))) (node (node (node (lf 1409359877) (lf 1144042956669141044) (lf 1409359877) (lf 1409359877)) (node (lf 12819161239) (lf 1103490771497566246) (lf 12819161239) (lf 12819161239)) (lf 61029942616103) (lf 3219847)) (node (node (lf 10403111059) (lf 9371954905720602493000) (lf 10403111059) (lf 10403111059)) (node (lf 55531042021381) (lf 6051225687487578062860) (lf 55531042021381) (lf 55531042021381)) (lf 974931) (lf 774704903586414620)) (node (node (lf 86322065875085) (lf 9372062998708729348180) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712209) (lf 999892582744703018) (lf 1712209) (lf 1712209)) (lf 140204243271902) (lf 14227767336)) (node (node (lf 15503515811) (lf 134699302060040) (lf 15503515811) (lf 15503515811)) (lf 14832853205) (lf 3522869) (lf 8043735273822407524396))) (node (node (node (lf 13221798021) (lf 8265096213702441074752) (lf 13221798021) (lf 13221798021)) (node (lf 104466222497946) (lf 134706147819630) (lf 104466222497946) (lf 104466222497946)) (lf 57731273498697) (lf 10469212171)) (node (node (lf 10256777031044682629126) (lf 139652204838996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027736542807803314182) (lf 6125012668180596998164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 991349) (lf 10469687324)) (node (node (lf 6375596059) (lf 1144040757645852758) (lf 6375596059) (lf 6375596059)) (node (lf 1744981) (lf 936856481612562500) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 1144030862041055272)) (node (node (lf 15772000427) (lf 1103475377126588436) (lf 15772000427) (lf 15772000427)) (lf 1843297) (lf 3490121) (lf 9150566939844758159404))) (node (node (node (lf 352267) (lf 9371972915721065496640) (lf 352267) (lf 352267)) (node (lf 17114341567) (lf 134706147213416) (lf 17114341567) (lf 17114341567)) (lf 109412288176132714901618730) (lf 704523)) (node (node (lf 14563844233) (lf 136354475212896) (lf 14563844233) (lf 14563844233)) (node (lf 12101532530700077023300) (lf 8191093047033168429088) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 17114783975) (lf 8634103132980131954716)) (node (node (lf 123158188531868) (lf 9372063002007264231514) (lf 123158188531868) (lf 123158188531868)) (node (lf 12618104419007622332438) (lf 1071978764487688286) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227927) (lf 1117019159478976552)) (node (node (lf 95119232770189) (lf 134700241584150) (lf 95119232770189) (lf 95119232770189)) (lf 1013431976714764448) (lf 3391835) (lf 1026930672914726964)))) (node (node (node (node (lf 548875) (lf 139646433148980) (lf 548875) (lf 548875)) (node (lf 3557187619) (lf 134702523777060) (lf 3557187619) (lf 3557187619)) (lf 107598678076773038304280644) (lf 3285391)) (node (node (lf 2214731785) (lf 1035937872303800392) (lf 2214731785) (lf 2214731785)) (node (lf 13356277955) (lf 7674737322161552801800) (lf 13356277955) (lf 13356277955)) (lf 1958119) (lf 900805692213231644)) (node (node (lf 1286173) (lf 9371927890719907987540) (lf 1286173) (lf 1286173)) (node (lf 128657491845314) (lf 891813892429758502) (lf 128657491845314) (lf 128657491845314)) (lf 2007229) (lf 12885426216)) (node (node (lf 125905692565667) (lf 1103469878763061256) (lf 125905692565667) (lf 125905692565667)) (lf 999920078253867162) (lf 3244331) (lf 8633977040986658373676))) (node (node (node (lf 4630618117) (lf 8633977051981774651456) (lf 4630618117) (lf 4630618117)) (node (lf 135252682408086) (lf 134702523826218) (lf 135252682408086) (lf 135252682408086)) (lf 108203214755541699262988326) (lf 3441021)) (node (node (lf 1220629) (lf 9371972920119112007752) (lf 1220629) (lf 1220629)) (node (lf 117111478853765) (lf 6125039685380314759180) (lf 117111478853765) (lf 117111478853765)) (lf 1007667) (lf 981870486713958428)) (node (node (lf 6936696433977169445004) (lf 1117012562409111638) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1712329) (lf 108864000032838) (lf 1712329) (lf 1712329)) (lf 1148553160883421374) (lf 15301640232)) (node (node (lf 57727112241189) (lf 1103469879031496716) (lf 57727112241189) (lf 57727112241189)) (lf 14832803997) (lf 3408193) (lf 9150539918246993887276))) (node (node (node (lf 581639) (lf 9371900858127027437632) (lf 581639) (lf 581639)) (node (lf 1548461) (lf 1103496271069052996) (lf 1548461) (lf 1548461)) (lf 57731273269289) (lf 327687)) (node (node (lf 12416376981) (lf 15435874390) (lf 12416376981) (lf 12416376981)) (node (lf 126457260597442) (lf 7305631310497920057364) (lf 126457260597442) (lf 126457260597442)) (lf 2040053) (lf 126454307012636)) (node (node (lf 1318945) (lf 8486511200076538052698) (lf 1318945) (lf 1318945)) (node (lf 102762974726246480931749908) (lf 1071964470836527172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195149) (lf 139646433148968)) (node (node (lf 24741897609229) (lf 1103496267847827476) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457348640) (lf 3244369) (lf 9371954890327439704108))) (node (node (node (lf 9887580933094851559428) (lf 13422477384) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 175926223028272) (lf 972854494452875272) (lf 175926223028272) (lf 175926223028272)) (lf 130857656139978) (lf 15435874315)) (node (node (lf 14564139169) (lf 136354743648356) (lf 14564139169) (lf 14564139169)) (node (lf 119311039013063) (lf 8191102056431446442020) (lf 119311039013063) (lf 119311039013063)) (lf 1693419988264583272) (lf 9372062967922403770396)) (node (node (lf 2886000675) (lf 9150621011627589025888) (lf 2886000675) (lf 2886000675)) (lf 14564368585) (lf 3195163) (lf 1144050653250650152)) (node (node (lf 846773498580123788) (lf 1103475377529241626) (lf 846773498580123788) (lf 846773498580123788)) (lf 6913040483) (lf 3408225) (lf 14227767348)))) (node (node (node (node (lf 1335429) (lf 1117012562409111604) (lf 1335429) (lf 1335429)) (node (lf 11363716796102272647188) (lf 1103492970386636836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 107598678076773038304034852) (lf 3375481)) (node (node (lf 5436219409) (lf 8412697192288196706376) (lf 5436219409) (lf 5436219409)) (node (lf 14161600707) (lf 972891877848776712) (lf 14161600707) (lf 14161600707)) (lf 16040730801) (lf 1008892084880736284)) (node (node (lf 18143888187405) (lf 9371954912317672259668) (lf 18143888187405) (lf 18143888187405)) (node (lf 1958097) (lf 8191246172719034187814) (lf 1958097) (lf 1958097)) (lf 69826975227999) (lf 1053947873035026472)) (node (node (lf 1026915284114751620) (lf 134702523547656) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1810525) (lf 3457325) (lf 119858310889516))) (node (node (node (lf 9463472261) (lf 119859653066816) (lf 9463472261) (lf 9463472261)) (node (lf 16711688377) (lf 134701583761450) (lf 16711688377) (lf 16711688377)) (lf 131407143297191) (lf 3359103)) (node (node (lf 14295408787) (lf 9372062992111659581512) (lf 14295408787) (lf 14295408787)) (node (lf 954873085387358340) (lf 118759604977676) (lf 954873085387358340) (lf 954873085387358340)) (lf 2023669) (lf 105563585773596)) (node (node (lf 8117414155484147122316) (lf 1053965465221333078) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839167571) (lf 122060287705182) (lf 5839167571) (lf 5839167571)) (lf 3285391) (lf 17046683688)) (node (node (lf 57727112224777) (lf 1103492968776024076) (lf 57727112224777) (lf 57727112224777)) (lf 69825498701915) (lf 3547567) (lf 1026915279752052780))) (node (node (node (lf 9740061023700435124228) (lf 8265123235300205346880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12684992669) (lf 134704671539270) (lf 12684992669) (lf 12684992669)) (lf 66527500509225) (lf 123151745089547)) (node (node (lf 14563942551) (lf 123159932829786) (lf 14563942551) (lf 14563942551)) (node (lf 40136939708425) (lf 118759605059606) (lf 40136939708425) (lf 40136939708425)) (lf 8523817079) (lf 9150539909450900865052)) (node (node (lf 53330676293661) (lf 8634103167064992415834) (lf 53330676293661) (lf 53330676293661)) (node (lf 9003002018649834406084) (lf 999917877820375110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383) (lf 1026943867054456872)) (node (node (lf 59926403915789) (lf 1103469879702585366) (lf 59926403915789) (lf 59926403915789)) (lf 123710025212065) (lf 3424597) (lf 9371999926323713490988))) (node (node (node (lf 94568470126724) (lf 126457259802696) (lf 94568470126724) (lf 94568470126724)) (node (lf 175926222913568) (lf 5903651732698609958920) (lf 175926222913568) (lf 175926222913568)) (lf 7315742821) (lf 17046683655)) (node (node (lf 972878685320429716) (lf 139653412798566) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 119311039013001) (lf 118759605174308) (lf 119311039013001) (lf 119311039013001)) (lf 136905708437720) (lf 981879282806915112)) (node (node (lf 11476983971) (lf 9372063005305799114848) (lf 11476983971) (lf 11476983971)) (lf 16711950553) (lf 3440925) (lf 981879282806980652)) (node (node (lf 3154468903) (lf 134704671178778) (lf 3154468903) (lf 3154468903)) (lf 15772459235) (lf 3539297) (lf 15301640244)))) (node (node (node (node (lf 1597603) (lf 1117018059967332404) (lf 1597603) (lf 1597603)) (node (lf 16577454265) (lf 1103503965503078436) (lf 16577454265) (lf 16577454265)) (lf 1099004218327990436) (lf 3473785)) (node (node (lf 1812127763) (lf 8412724213885960978504) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 1071931485487693832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15973613744) (lf 1116978477548240924)) (node (node (lf 10478164980977407000588) (lf 9150621005030519259220) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1827015) (lf 8781650069469870669862) (lf 1827015) (lf 1827015)) (lf 14093884496544902398014) (lf 1026930672914726952)) (node (node (lf 10846892702916925472774) (lf 1103492968507588616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6510321749) (lf 3391797) (lf 128654404042796))) (node (node (node (lf 11074117765) (lf 128655746220096) (lf 11074117765) (lf 11074117765)) (node (lf 12684976283) (lf 134704134553680) (lf 12684976283) (lf 12684976283)) (lf 1071983720075411622) (lf 3473791)) (node (node (lf 14295408773) (lf 125358553464916) (lf 14295408773) (lf 14295408773)) (node (lf 1026937276696404100) (lf 999917873928060940) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2023635) (lf 8486403079600620503068)) (node (node (lf 4228128799) (lf 1053967664244621398) (lf 4228128799) (lf 4228128799)) (node (lf 14295916739) (lf 972886384317087812) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 1026937269984591912)) (node (node (lf 10994466657705893576714) (lf 1103466581033435156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 140202833862875) (lf 3260743) (lf 8265123224305089069100))) (node (node (node (lf 13490004101) (lf 8634085138372831739968) (lf 13490004101) (lf 13490004101)) (node (lf 1432179870104141854) (lf 134704671621200) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 61030211084363) (lf 139646432870411)) (node (node (lf 10805747849) (lf 136354072559706) (lf 10805747849) (lf 10805747849)) (node (lf 57729796874309) (lf 7305631313796454940698) (lf 57729796874309) (lf 57729796874309)) (lf 8523800663) (lf 1116978477548617756)) (node (node (lf 12953329821) (lf 9150621008329054142554) (lf 12953329821) (lf 12953329821)) (node (lf 9003002018649834291348) (lf 8781650087062056714310) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293455) (lf 1144037459110920232)) (node (node (lf 11068532857727317475340) (lf 134702523662358) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 123709890961569) (lf 3408215) (lf 13422362676))) (node (node (node (lf 253969) (lf 8265096218100487585864) (lf 253969) (lf 253969)) (node (lf 106115288670369) (lf 828759097586614280) (lf 106115288670369) (lf 106115288670369)) (lf 69826438324327) (lf 139646433148939)) (node (node (lf 1269787) (lf 981901273039814740) (lf 1269787) (lf 1269787)) (node (lf 972888033719779464) (lf 8191210142822503530532) (lf 972888033719779464) (lf 972888033719779464)) (lf 1040507) (lf 109955995041832)) (node (node (lf 29139809902627) (lf 9372063007504822370404) (lf 29139809902627) (lf 29139809902627)) (lf 104576584825608357357961290) (lf 3244321) (lf 7379562415175108132908)) (node (node (lf 7449600047) (lf 134702523744288) (lf 7449600047) (lf 7449600047)) (lf 15504007363) (lf 3539301) (lf 17046683700))))) (node (node (node (node (node (lf 286725) (lf 123151745466420) (lf 286725) (lf 286725)) (node (lf 11215841098488869093392) (lf 134700912672800) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 59930430971941) (lf 3441003)) (node (node (lf 2214731789) (lf 981894675970048072) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 7674728314962298044424) (lf 4765294659) (lf 4765294659)) (lf 17114718443) (lf 1053967664244621323)) (node (node (lf 14698127515) (lf 8265123246295321624660) (lf 14698127515) (lf 14698127515)) (node (lf 1486246156182241290) (lf 118758262505508) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 893021) (lf 136347495333928)) (node (node (lf 55528894275589) (lf 1103463281693196296) (lf 55528894275589) (lf 55528894275589)) (lf 121510733373595) (lf 3457321) (lf 8265042159511796252716))) (node (node (node (lf 2483101701) (lf 1144050653250650164) (lf 2483101701) (lf 2483101701)) (node (lf 16577454231) (lf 134704671277094) (lf 16577454231) (lf 16577454231)) (lf 57731273252903) (lf 3375485)) (node (node (lf 14161207443) (lf 8486529204579442917448) (lf 14161207443) (lf 14161207443)) (node (lf 125907571876035) (lf 6125012663782550487052) (lf 125907571876035) (lf 125907571876035)) (lf 974899) (lf 9150359765465805717532)) (node (node (lf 121506572230805) (lf 1026940568519524438) (lf 121506572230805) (lf 121506572230805)) (node (lf 1513262256791027728) (lf 118760410644548) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 140204243271870) (lf 704552)) (node (node (lf 15436406946) (lf 1103512759717183496) (lf 15436406946) (lf 15436406946)) (lf 14832853149) (lf 3277119) (lf 8265096202707324796972))) (node (node (node (lf 73735) (lf 8486457142587358347328) (lf 73735) (lf 73735)) (node (lf 12617859226) (lf 134704671473726) (lf 12617859226) (lf 12617859226)) (lf 57731273498665) (lf 1053928081825431563)) (node (node (lf 1252047977422446598) (lf 14630469718) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12027736550504451858438) (lf 7305604288900155785236) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 958565) (lf 119857237147676)) (node (node (lf 4228112407) (lf 1144042956669141078) (lf 4228112407) (lf 4228112407)) (node (lf 51132995510293) (lf 999917877686157380) (lf 51132995510293) (lf 51132995510293)) (lf 3260681) (lf 125351037157416)) (node (node (lf 15771984035) (lf 134702523645972) (lf 15771984035) (lf 15771984035)) (lf 53332690051105) (lf 3162443) (lf 9371927868729675431980))) (node (node (node (lf 614411) (lf 9150620994035402981440) (lf 614411) (lf 614411)) (node (lf 2089151) (lf 5460866824533992112136) (lf 2089151) (lf 2089151)) (lf 131407411962027) (lf 14630469643)) (node (node (lf 14564139157) (lf 139653010145376) (lf 14564139157) (lf 14564139157)) (node (lf 12101532526851584983048) (lf 8781388857392947822624) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 2089207) (lf 9150611967044938924060)) (node (node (lf 1335331) (lf 8634103170363527299168) (lf 1335331) (lf 1335331)) (lf 103367511432038389123694614) (lf 3277079) (lf 1144040757645852712)) (node (node (lf 103915728511141) (lf 1103469879971020826) (lf 103915728511141) (lf 103915728511141)) (lf 1013431976714698912) (lf 3440987) (lf 1035937872303685684)))) (node (node (node (node (lf 548899) (lf 1008926169741606964) (lf 548899) (lf 548899)) (node (lf 3557187603) (lf 101166076616740) (lf 3557187603) (lf 3557187603)) (lf 107598678076773038304280612) (lf 3309935)) (node (node (lf 5435957257) (lf 1053952271081717832) (lf 5435957257) (lf 5435957257)) (node (lf 13624713411) (lf 972886380290555912) (lf 13624713411) (lf 13624713411)) (lf 2089199) (lf 10469310492)) (node (node (lf 18143888236565) (lf 8486511196778003169364) (lf 18143888236565) (lf 18143888236565)) (node (lf 1712331) (lf 118759605190694) (lf 1712331) (lf 1712331)) (lf 1810621) (lf 954868679756480552)) (node (node (lf 125905692565637) (lf 1103472077786349576) (lf 125905692565637) (lf 125905692565637)) (lf 999920078253801626) (lf 3309867) (lf 9371846803936382615596))) (node (node (node (lf 2483200005) (lf 9150485886046581620800) (lf 2483200005) (lf 2483200005)) (node (lf 135252279607446) (lf 1103489672254357546) (lf 135252279607446) (lf 135252279607446)) (lf 131407143526567) (lf 3473789)) (node (node (lf 46732801122323) (lf 9150620998433449492552) (lf 46732801122323) (lf 46732801122323)) (node (lf 125907571875973) (lf 7305631306099873546252) (lf 125907571875973) (lf 125907571875973)) (lf 811091) (lf 1008892084880834588)) (node (node (lf 8117288054694580748428) (lf 1144034160575987798) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1843409) (lf 118760813297738) (lf 1843409) (lf 1843409)) (lf 3187075) (lf 15435874344)) (node (node (lf 26940786663433) (lf 1103472078054785036) (lf 26940786663433) (lf 26940786663433)) (lf 1008927827197329564) (lf 3440961) (lf 9371900847131911159852))) (node (node (node (lf 1122313) (lf 981890277923536960) (lf 1122313) (lf 1122313)) (node (lf 1548445) (lf 134704671522884) (lf 1548445) (lf 1548445)) (lf 66527500738633) (lf 327691)) (node (node (lf 14563860629) (lf 15704342614) (lf 14563860629) (lf 14563860629)) (node (lf 1646665) (lf 101165002719252) (lf 1646665) (lf 1646665)) (lf 2007269) (lf 128653330300956)) (node (node (lf 35736342749213) (lf 8634085152666482901082) (lf 35736342749213) (lf 35736342749213)) (node (lf 12544308438262509764628) (lf 909835983359918150) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3244301) (lf 1008926169741606952)) (node (node (lf 26941055082509) (lf 134704671129620) (lf 26941055082509) (lf 26941055082509)) (lf 1585320401457250336) (lf 3342673) (lf 9150611975841031946284))) (node (node (node (lf 9887652990688889487364) (lf 119860189937736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 175926223028256) (lf 5682263782215928414216) (lf 175926223028256) (lf 175926223028256)) (lf 130857656139946) (lf 15704342539)) (node (node (lf 14564139145) (lf 139653278580836) (lf 14564139145) (lf 14564139145)) (node (lf 119310502125705) (lf 828759099465662500) (lf 119310502125705) (lf 119310502125705)) (lf 1693419988264583272) (lf 11543085096)) (node (node (lf 11208532131) (lf 9371981940512506298464) (lf 11208532131) (lf 11208532131)) (lf 16711885013) (lf 3277083) (lf 11543150636)) (node (node (lf 846771849111306380) (lf 134702523695130) (lf 846771849111306380) (lf 846771849111306380)) (lf 7181475939) (lf 3440993) (lf 704564)))) (node (node (node (node (lf 1597573) (lf 1144034160575987764) (lf 1597573) (lf 1597573)) (node (lf 1387172460461588500) (lf 1103496268921569316) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 125909316706469) (lf 3408249)) (node (node (lf 1204243) (lf 8634058121173113978952) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 936823496263729160) (lf 15235342531) (lf 15235342531)) (lf 1949904) (lf 1026906483658653724)) (node (node (lf 51129505521677) (lf 8634103163766457532500) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663175) (lf 999917875672891430) (lf 1663175) (lf 1663175)) (lf 69826438225983) (lf 13422362664)) (node (node (lf 125355399856260) (lf 1103486371437723656) (lf 125355399856260) (lf 125355399856260)) (lf 6510321755) (lf 3522861) (lf 123156845821996))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (node (lf 2039993) (lf 1103512761998884906) (lf 2039993) (lf 2039993)) (lf 135805189808295) (lf 3383707)) (node (node (lf 117108525670547) (lf 14227783764) (lf 117108525670547) (lf 117108525670547)) (node (lf 1026930679425286276) (lf 999900281742016524) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007267) (lf 9150449837458353291292)) (node (node (lf 8117414157133615890572) (lf 1117015860944044118) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6107603027) (lf 14497022056) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 116554004594728)) (node (node (lf 10920940892388331929636) (lf 1103496267310956556) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 69825498701911) (lf 3162439) (lf 1053936877918928940))) (node (node (node (lf 9740205138888510980100) (lf 8412697187890150195264) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564735) (lf 134703462809670) (lf 1564735) (lf 1564735)) (lf 13282128667113555558440) (lf 139646432772107)) (node (node (lf 12416376969) (lf 125358956118106) (lf 12416376969) (lf 12416376969)) (node (lf 57729796874311) (lf 118757322981398) (lf 57729796874311) (lf 57729796874311)) (lf 8121147495) (lf 9371900838335818137628)) (node (node (lf 53330676293649) (lf 9150612001129799385178) (lf 53330676293649) (lf 53330676293649)) (node (lf 9003002018649834406036) (lf 118760544206918) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211535) (lf 1035951066443415592)) (node (node (lf 11068262641749675245580) (lf 1103472078725873686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 123710025179297) (lf 3490133) (lf 9372062976718496792620))) (node (node (node (lf 10470137988) (lf 128656283091016) (lf 10470137988) (lf 10470137988)) (node (lf 106115691421857) (lf 828752500516749320) (lf 106115691421857) (lf 106115691421857)) (lf 7315742765) (lf 17046683659)) (node (node (lf 972878684649324680) (lf 136355146301546) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 972891882211819716) (lf 999900283352629284) (lf 972891882211819716) (lf 972891882211819716)) (lf 136905708437688) (lf 1008900880973791272)) (node (node (lf 15235080355) (lf 9150621013826612281444) (lf 15235080355) (lf 15235080355)) (lf 1117015867454554312) (lf 3490077) (lf 1053936877918650412)) (node (node (lf 4228243499) (lf 1103472079396962336) (lf 4228243499) (lf 4228243499)) (lf 15369789635) (lf 3391845) (lf 15435874356)))) (node (node (node (node (lf 106663500726404) (lf 1144039658134208564) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416508055) (lf 134701181108260) (lf 12416508055) (lf 12416508055)) (lf 134155788124324) (lf 3506553)) (node (node (lf 3422773267) (lf 8486511190180933402696) (lf 3422773267) (lf 3422773267)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 1704112) (lf 1144000075715117084)) (node (node (lf 10478164982626875768844) (lf 9371981933915436531796) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1958087) (lf 882798992432857130) (lf 1958087) (lf 1958087)) (lf 14093884496544365527102) (lf 1035937872303685672)) (node (node (lf 88859811084653856798556166) (lf 1103496267042521096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510321693) (lf 3424565) (lf 136350985551916))) (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (node (lf 12819194011) (lf 16443441336) (lf 12819194011) (lf 12819194011)) (lf 1108012517094375590) (lf 3506559)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630279) (lf 118756651892748) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 8633977032190565351452)) (node (node (lf 6375612447) (lf 1117018059967332438) (lf 6375612447) (lf 6375612447)) (node (lf 14295916691) (lf 891820485338775620) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 1035944469373550632)) (node (node (lf 90068884478223274941366282) (lf 1103469879568367636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 17114603743) (lf 3293511) (lf 8412697176895033917484))) (node (node (node (lf 13422895236) (lf 9150593972437638709312) (lf 13422895236) (lf 13422895236)) (node (lf 11732696719620923834398) (lf 1103503968455868496) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 61030076604459) (lf 12885426187)) (node (node (lf 12416458901) (lf 139652607492186) (lf 12416458901) (lf 12416458901)) (node (lf 44535120437257) (lf 118759605092378) (lf 44535120437257) (lf 44535120437257)) (lf 7986798679) (lf 8412697168098940895260)) (node (node (lf 15100813469) (lf 9371981937213971415130) (lf 15100813469) (lf 15100813469)) (node (lf 52232641372183) (lf 1071965570348154950) (lf 52232641372183) (lf 52232641372183)) (lf 3326223) (lf 1035953265466703912)) (node (node (lf 11068532859376786243596) (lf 1103486372377247766) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 123709890896033) (lf 3424599) (lf 109956934729780))) (node (node (node (lf 385041) (lf 8412670170690432434248) (lf 385041) (lf 385041)) (node (lf 869299194305118384) (lf 118759604944904) (lf 869299194305118384) (lf 869299194305118384)) (lf 69826438324271) (lf 1053962166686400523)) (node (node (lf 10404098780955983101962) (lf 1008922871206690900) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 972891882211819656) (lf 882795693897973796) (lf 972891882211819656) (lf 972891882211819656)) (lf 1007723) (lf 426024)) (node (node (lf 29140078370853) (lf 9372063008604333998182) (lf 29140078370853) (lf 29140078370853)) (lf 104576584825608357357961242) (lf 3195173) (lf 105564659515436)) (node (node (lf 1450033) (lf 1103486373048336416) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 3457383) (lf 981901273039798324))))) (node (node (node (node (node (lf 548869) (lf 128649974693940) (lf 548869) (lf 548869)) (node (lf 12953460909) (lf 1103473179177041956) (lf 12953460909) (lf 12953460909)) (lf 57731139018789) (lf 3457387)) (node (node (lf 3288473613) (lf 1008916274136924232) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 972885280778911752) (lf 5033730115) (lf 5033730115)) (lf 1958123) (lf 1144039658134208523)) (node (node (lf 14698111123) (lf 8634058127770183745620) (lf 14698111123) (lf 14698111123)) (node (lf 15772377291) (lf 8781650068370359042084) (lf 15772377291) (lf 15772377291)) (lf 1711434936395595868) (lf 139646432870440)) (node (node (lf 88253503491431971867082756) (lf 1103464381204840456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122610245066907) (lf 3162411) (lf 8412616112101741101100))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (node (lf 104465954029718) (lf 134701315325990) (lf 104465954029718) (lf 104465954029718)) (lf 61029808136231) (lf 3391869)) (node (node (lf 14161240211) (lf 8634103157169387765832) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182403) (lf 7305604284502109274124) (lf 125908377182403) (lf 125908377182403)) (lf 1007715) (lf 900805692213329948)) (node (node (lf 121506572230797) (lf 1035947767908483158) (lf 121506572230797) (lf 121506572230797)) (node (lf 184723389874192) (lf 118760544862278) (lf 184723389874192) (lf 184723389874192)) (lf 140204243140798) (lf 14630469672)) (node (node (lf 26940786663461) (lf 1103463281961631756) (lf 26940786663461) (lf 26940786663461)) (lf 15101305045) (lf 3350935) (lf 8412670155297269645356))) (node (node (node (lf 188423) (lf 8634031095177303195712) (lf 188423) (lf 188423)) (node (lf 12752076954) (lf 134702925938750) (lf 12752076954) (lf 12752076954)) (lf 66527500755017) (lf 94560953106443)) (node (node (lf 1237139) (lf 15033172054) (lf 1237139) (lf 1237139)) (node (lf 12027736550504384708614) (lf 6051252713483388846100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 958549) (lf 123155772080156)) (node (node (lf 6375596055) (lf 1144050653250650198) (lf 6375596055) (lf 6375596055)) (node (lf 12544308438262509879364) (lf 118760409989188) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326217) (lf 126450683002920)) (node (node (lf 128654404575394) (lf 1103486372243030036) (lf 128654404575394) (lf 128654404575394)) (lf 53332689952801) (lf 3293515) (lf 8634085127377715462188))) (node (node (node (lf 1155085) (lf 9372062987713613070400) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 5682227753418909384712) (lf 1581121) (lf 1581121)) (lf 131407411765419) (lf 15033171979)) (node (node (lf 12416458889) (lf 126459138850916) (lf 12416458889) (lf 12416458889)) (node (lf 114912455614661) (lf 118759605141536) (lf 114912455614661) (lf 114912455614661)) (lf 2023655) (lf 9371972895929856196636)) (node (node (lf 2617548835) (lf 9150612004428334268512) (lf 2617548835) (lf 2617548835)) (lf 123709622493385) (lf 3293463) (lf 1117021358502264872)) (node (node (lf 97318390243469) (lf 1103472078994309146) (lf 97318390243469) (lf 97318390243469)) (lf 1013431976446263456) (lf 3490139) (lf 1117002666804314164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387172460461703204) (lf 1103489671851704356) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 107598678058756990325784612) (lf 3482023)) (node (node (lf 3288604689) (lf 1144024264971305032) (lf 3288604689) (lf 3288604689)) (node (lf 14161584323) (lf 891787499989942280) (lf 14161584323) (lf 14161584323)) (lf 140203773485287) (lf 85767678656540)) (node (node (lf 18143888236557) (lf 8634085149367948017748) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712327) (lf 101166210678822) (lf 1712327) (lf 1712327)) (lf 16376365244) (lf 1026926274868150312)) (node (node (lf 94569074278532) (lf 1103473177297993736) (lf 94569074278532) (lf 94569074278532)) (lf 990912328639266970) (lf 3391789) (lf 116559775957036))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (node (lf 135252682260630) (lf 1103490771766001706) (lf 135252682260630) (lf 135252682260630)) (lf 127008828350631) (lf 3506557)) (node (node (lf 46732801187861) (lf 9371981927318366765128) (lf 46732801187861) (lf 46732801187861)) (node (lf 125908377182341) (lf 972867688861040652) (lf 125908377182341) (lf 125908377182341)) (lf 811059) (lf 1116978477548339228)) (node (node (lf 8117414157133615939732) (lf 1026943867054456918) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15101206729) (lf 999910180299456586) (lf 15101206729) (lf 15101206729)) (lf 3195139) (lf 15704342568)) (node (node (lf 57727112241161) (lf 134702523580428) (lf 57727112241161) (lf 57727112241161)) (lf 1826911) (lf 3506497) (lf 981879282807259180))) (node (node (node (lf 40134925950981) (lf 1026926274868330560) (lf 40134925950981) (lf 40134925950981)) (node (lf 12953559213) (lf 134703328591940) (lf 12953559213) (lf 12953559213)) (lf 66527500738601) (lf 5771689995)) (node (node (lf 10805764233) (lf 16643981398) (lf 10805764233) (lf 10805764233)) (node (lf 44535120453701) (lf 8191237155624174780436) (lf 44535120453701) (lf 44535120453701)) (lf 2007253) (lf 136349911810076)) (node (node (lf 53330676293663) (lf 9150593986731289870426) (lf 53330676293663) (lf 53330676293663)) (node (lf 121510599237829) (lf 972891882009526342) (lf 121510599237829) (lf 121510599237829)) (lf 3293453) (lf 1117012562409111592)) (node (node (lf 59926672416805) (lf 134700107366420) (lf 59926672416805) (lf 59926672416805)) (lf 1585320401323032608) (lf 3375445) (lf 9371972904725949218860))) (node (node (node (lf 9887652997285959254020) (lf 123158724870216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1441187619047604256) (lf 5903624711100845686792) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 130857655943338) (lf 16643981319)) (node (node (lf 828750302433935496) (lf 128658296356966) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 119311039013061) (lf 882806693040783396) (lf 119311039013061) (lf 119311039013061)) (lf 206716307161204) (lf 954857684640038952)) (node (node (lf 11476967587) (lf 9150639026026098540640) (lf 11476967587) (lf 11476967587)) (lf 136904298930377) (lf 3326235) (lf 954857684640104492)) (node (node (lf 846773498580074636) (lf 1103486372645683226) (lf 846773498580074636) (lf 846773498580074636)) (lf 7181492323) (lf 3490145) (lf 14630469684)))) (node (node (node (node (lf 1335443) (lf 1117015860944044084) (lf 1335443) (lf 1335443)) (node (lf 12819308711) (lf 134704671260708) (lf 12819308711) (lf 12819308711)) (lf 134155788370116) (lf 3424633)) (node (node (lf 1543675923) (lf 9150566955237920948296) (lf 1543675923) (lf 1543675923)) (node (lf 14161633475) (lf 999917873659625480) (lf 14161633475) (lf 14161633475)) (lf 1949872) (lf 1035913683047612444)) (node (node (lf 10478164982626875818004) (lf 9150611997831264501844) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1827019) (lf 118758396723238) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118) (lf 954873077803057192)) (node (node (lf 1026915284114751620) (lf 1103489669972656136) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6241869909) (lf 3178801) (lf 125355869110316))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (node (lf 16711688377) (lf 134703329247300) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846534) (lf 3408255)) (node (node (lf 10537312389) (lf 119860995244116) (lf 10537312389) (lf 10537312389)) (node (lf 8412670170696942895236) (lf 101164465848332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007251) (lf 109961632350236)) (node (node (lf 2214846491) (lf 1144037459110920278) (lf 2214846491) (lf 2214846491)) (node (lf 6107619411) (lf 972885284402790462) (lf 6107619411) (lf 6107619411)) (lf 3416479) (lf 981901273039798312)) (node (node (lf 10920940892388331913224) (lf 134704671064076) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 69825364451415) (lf 3211591) (lf 1116987273641639980))) (node (node (node (lf 79791760605864921497911300) (lf 8634058116775067467840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 69823350956079) (lf 1103512763877933126) (lf 69823350956079) (lf 69823350956079)) (lf 13282196222757233557544) (lf 11543085067)) (node (node (lf 14563860617) (lf 126458467762266) (lf 14563860617) (lf 14563860617)) (node (lf 44535120453641) (lf 6051252716781923729434) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 981870486714236956)) (node (node (lf 10625612834976808796176) (lf 9371972930014716657754) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9002984002601856041108) (lf 1071975471858434118) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303) (lf 1053965465221333032)) (node (node (lf 11068532859376786292772) (lf 1103473178237517846) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 123710025113761) (lf 3539285) (lf 12885426228))) (node (node (node (lf 11543879812) (lf 136352864600136) (lf 11543879812) (lf 11543879812)) (node (lf 106115691389105) (lf 828753600028393480) (lf 106115691389105) (lf 106115691389105)) (lf 7315693613) (lf 1053958868151468043)) (node (node (lf 972878685320429704) (lf 139653681234026) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 7969930299079227113608) (lf 101166076461092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1121531563521802424) (lf 1116987273641295912)) (node (node (lf 15235113123) (lf 9150639028225121796196) (lf 15235113123) (lf 15235113123)) (lf 1794139) (lf 3522845) (lf 1116987273641361452)) (node (node (lf 7449468971) (lf 1103473178908606496) (lf 7449468971) (lf 7449468971)) (lf 15369789603) (lf 3424613) (lf 15704342580)))) (node (node (node (node (lf 1089541) (lf 1144040757645852724) (lf 1089541) (lf 1089541)) (node (lf 16577405095) (lf 1103512761596231716) (lf 16577405095) (lf 16577405095)) (lf 1892455) (lf 3539321)) (node (node (lf 10134659219) (lf 8634085142770878251080) (lf 10134659219) (lf 10134659219)) (node (lf 55531042021443) (lf 6124985642184786214924) (lf 55531042021443) (lf 55531042021443)) (lf 1007735) (lf 7379472334386467536924)) (node (node (lf 88521223397517) (lf 9150639019429028773972) (lf 88521223397517) (lf 88521223397517)) (node (lf 1958111) (lf 891806191687614506) (lf 1958111) (lf 1958111)) (lf 140204310388959) (lf 1117002666804314152)) (node (node (lf 10847144904496058220550) (lf 134704671031304) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6241820701) (lf 3473717) (lf 139649520484396))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (node (lf 12752224426) (lf 134705074077790) (lf 12752224426) (lf 12752224426)) (lf 1108016365720617126) (lf 3539327)) (node (node (lf 954848892909928580) (lf 128657088397396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 47833655337027) (lf 999876090070286348) (lf 47833655337027) (lf 47833655337027)) (lf 135256306630866) (lf 9150485866255372320796)) (node (node (lf 2080595991) (lf 1144039658134208598) (lf 2080595991) (lf 2080595991)) (node (lf 14698569923) (lf 909834883848290372) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 1053958868151468072)) (node (node (lf 11611234467) (lf 1103472078591655956) (lf 11611234467) (lf 11611234467)) (lf 17114587355) (lf 3342663) (lf 8486484153190006341676))) (node (node (node (lf 106507) (lf 9371954901322555981888) (lf 106507) (lf 106507)) (node (lf 1581247) (lf 134704133898320) (lf 1581247) (lf 1581247)) (lf 109412288176133265261609002) (lf 1026930672914726923)) (node (node (lf 14563942549) (lf 125359358771296) (lf 14563942549) (lf 14563942549)) (node (lf 57729259970569) (lf 101165405372442) (lf 57729259970569) (lf 57729259970569)) (lf 17114800375) (lf 8634058096983858167836)) (node (node (lf 123708011454621) (lf 9150639022727563657306) (lf 123708011454621) (lf 123708011454621)) (node (lf 12618104422856248672326) (lf 118761215295568) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162391) (lf 1117018059967332392)) (node (node (lf 97318390292645) (lf 1103496267982045206) (lf 97318390292645) (lf 97318390292645)) (lf 123709622460577) (lf 3490135) (lf 981894675969933364))) (node (node (node (lf 385055) (lf 8486457146985404858440) (lf 385055) (lf 385055)) (node (lf 869299194305118368) (lf 999900281473581064) (lf 869299194305118368) (lf 869299194305118368)) (lf 1648378493627318318) (lf 1144034160575987723)) (node (node (lf 85232590831888008332066826) (lf 1026937269984608340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 972891882211803272) (lf 8191246171619522560036) (lf 972891882211803272) (lf 972891882211803272)) (lf 1007707) (lf 5771788328)) (node (node (lf 55528357437477) (lf 9372063010803357253738) (lf 55528357437477) (lf 55528357437477)) (lf 104576584825608357357895706) (lf 3162407) (lf 8633941012189639344172)) (node (node (lf 35737416622125) (lf 1103489671583268896) (lf 35737416622125) (lf 35737416622125)) (lf 15772442819) (lf 3342697) (lf 1117009263874179124))))) (node (node (node (node (node (lf 286731) (lf 136347495612468) (lf 286731) (lf 286731)) (node (lf 12886352044) (lf 1103475378200330276) (lf 12886352044) (lf 12886352044)) (lf 59930162274341) (lf 3260783)) (node (node (lf 5435957261) (lf 1026930672914841672) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 882780300735184904) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 1144042956669141003)) (node (node (lf 119857237680274) (lf 9150566961834990714964) (lf 119857237680274) (lf 119857237680274)) (node (lf 129207314768067) (lf 828759099599880230) (lf 129207314768067) (lf 129207314768067)) (lf 2007261) (lf 900825483422728232)) (node (node (lf 88255274378863047984037892) (lf 1103466580228128776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 999920078253867210) (lf 3195179) (lf 8486403088396713525292))) (node (node (node (lf 1409392645) (lf 8412616123096857378880) (lf 1409392645) (lf 1409392645)) (node (lf 135252682408102) (lf 1103512761730449446) (lf 135252682408102) (lf 135252682408102)) (lf 108203214782563847118798918) (lf 3416479)) (node (node (lf 945840594210685075) (lf 9150611991234194735176) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 125908377215173) (lf 6051252709085342334988) (lf 125908377215173) (lf 125908377215173)) (lf 1007699) (lf 10469408796)) (node (node (lf 88521223348365) (lf 1053962166686400598) (lf 88521223348365) (lf 88521223348365)) (node (lf 1513262256791027728) (lf 999907981276201030) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 140203706269886) (lf 15033172008)) (node (node (lf 22542605918217) (lf 1103464381473275916) (lf 22542605918217) (lf 22542605918217)) (lf 15101304989) (lf 3375425) (lf 8634031084182186917932))) (node (node (node (lf 319495) (lf 9150539929242110165056) (lf 319495) (lf 319495)) (node (lf 1581245) (lf 1103490773510832196) (lf 1581245) (lf 1581245)) (lf 66527500754985) (lf 3489988619)) (node (node (lf 10805764245) (lf 15301640278) (lf 10805764245) (lf 10805764245)) (node (lf 15503794375) (lf 6125039689778361270292) (lf 15503794375) (lf 15503794375)) (lf 958517) (lf 125354795368476)) (node (node (lf 6375858207) (lf 8412724223781565628506) (lf 6375858207) (lf 6375858207)) (node (lf 12544308438262509879316) (lf 1071975471724216388) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178765) (lf 136347495612456)) (node (node (lf 1417261) (lf 1103489670777962516) (lf 1417261) (lf 1417261)) (lf 1585320401457348688) (lf 3178833) (lf 9150593961442522431532))) (node (node (node (lf 80999653353768227677749252) (lf 116561655005256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356162593) (lf 5903588682303826657288) (lf 35738356162593) (lf 35738356162593)) (lf 129207851638955) (lf 15301640203)) (node (node (lf 14563942537) (lf 128658162139236) (lf 14563942537) (lf 14563942537)) (node (lf 110514274869385) (lf 828753601907441700) (lf 110514274869385) (lf 110514274869385)) (lf 2039929) (lf 9150620974244193681436)) (node (node (lf 2885984291) (lf 9371972933313251541088) (lf 2885984291) (lf 2885984291)) (lf 15101272277) (lf 3162395) (lf 1144042956669141032)) (node (node (lf 846773498580123812) (lf 1103473178505953306) (lf 846773498580123812) (lf 846773498580123812)) (lf 1013430876934635680) (lf 3318163) (lf 1144024264971190324)))) (node (node (node (node (lf 1204357) (lf 1053962166686400564) (lf 1204357) (lf 1204357)) (node (lf 1387172460461703188) (lf 1103490771363348516) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 5436088337) (lf 8265123239698251857992) (lf 5436088337) (lf 5436088337)) (node (lf 15235326147) (lf 909801898499457032) (lf 15235326147) (lf 15235326147)) (lf 17114718439) (lf 981870486713860124)) (node (node (lf 15944730714125) (lf 9150593983432754987092) (lf 15944730714125) (lf 15944730714125)) (node (lf 1827025) (lf 972886382303821862) (lf 1827025) (lf 1827025)) (lf 2089087) (lf 1035933474257109032)) (node (node (lf 125355869642914) (lf 1103475376321282056) (lf 125355869642914) (lf 125355869642914)) (lf 999919527894007962) (lf 3440941) (lf 11543429164))) (node (node (node (lf 4630814725) (lf 12885606464) (lf 4630814725) (lf 4630814725)) (node (lf 1581241) (lf 134704671309866) (lf 1581241) (lf 1581241)) (lf 135805726941351) (lf 3539325)) (node (node (lf 10537312403) (lf 9150639012831959007304) (lf 10537312403) (lf 10537312403)) (node (lf 1026937276696404162) (lf 972868788372684812) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 679987) (lf 1144000075715215388)) (node (node (lf 8117414157133615939724) (lf 1035951066443415638) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728595) (lf 114361558171728) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 16643981352)) (node (node (lf 26940786647049) (lf 1103489670241091596) (lf 26940786647049) (lf 26940786647049)) (lf 53332690034775) (lf 3522881) (lf 1008900880974135340))) (node (node (node (lf 40134926016521) (lf 1116998268757917760) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953559197) (lf 1103496271203270726) (lf 12953559197) (lf 12953559197)) (lf 57731139051561) (lf 119852807553035)) (node (node (lf 12416458903) (lf 17046683734) (lf 12416458903) (lf 12416458903)) (node (lf 57729259987013) (lf 118757188763668) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 139648446742556)) (node (node (lf 35736342732817) (lf 9371954915616207143002) (lf 35736342732817) (lf 35736342732817)) (node (lf 121510599237781) (lf 936857581124190278) (lf 121510599237781) (lf 121510599237781)) (lf 3326221) (lf 1144034160575987752)) (node (node (lf 59926672416781) (lf 1103512760522489876) (lf 59926672416781) (lf 59926672416781)) (lf 123710025212113) (lf 3391829) (lf 9150638997438796218412))) (node (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (node (lf 1441187619047604256) (lf 7305586267904576503816) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 129207784521898) (lf 16643981323)) (node (node (lf 972865490509791368) (lf 136354877866086) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 119310502109321) (lf 891813892295540772) (lf 119310502109321) (lf 119310502109321)) (lf 206716307144808) (lf 94563771711528)) (node (node (lf 15235063971) (lf 9371999954911015813216) (lf 15235063971) (lf 15235063971)) (lf 15101272265) (lf 3391773) (lf 94563771777068)) (node (node (lf 7449485359) (lf 1103496268250480666) (lf 7449485359) (lf 7449485359)) (lf 15504023779) (lf 3514795) (lf 15033172020)))) (node (node (node (node (lf 1597587) (lf 1053967664244621364) (lf 1597587) (lf 1597587)) (node (lf 12819308695) (lf 118758262661156) (lf 12819308695) (lf 12819308695)) (lf 134155788370084) (lf 3449251)) (node (node (lf 1812111379) (lf 9371927884122838220872) (lf 1812111379) (lf 1812111379)) (node (lf 15235375299) (lf 118756383457288) (lf 15235375299) (lf 15235375299)) (lf 15973613744) (lf 1053928081825529884)) (node (node (lf 10478164982626875817996) (lf 9371972926716181774420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1958091) (lf 999890383721447462) (lf 1958091) (lf 1958091)) (lf 14093884496544902529086) (lf 109956934729768)) (node (node (lf 125355869642884) (lf 1103490769484300296) (lf 125355869642884) (lf 125355869642884)) (lf 6241869853) (lf 3211569) (lf 126455380754476))) (node (node (node (lf 10000375941) (lf 126456722931776) (lf 10000375941) (lf 10000375941)) (node (lf 12819341467) (lf 134703463465030) (lf 12819341467) (lf 12819341467)) (lf 1108016365720846502) (lf 3441023)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (node (lf 1026937276495052932) (lf 909804097522712588) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023651) (lf 8412616103305648078876)) (node (node (lf 2214846487) (lf 1035953265466703958) (lf 2214846487) (lf 2214846487)) (node (lf 14698586323) (lf 7674737355146901635140) (lf 14698586323) (lf 14698586323)) (lf 3449251) (lf 1008922871206674472)) (node (node (lf 1400875) (lf 134699570495500) (lf 1400875) (lf 1400875)) (lf 15101321435) (lf 3227975) (lf 1144008871808516140))) (node (node (node (lf 9740205152082650513412) (lf 9150566950839874437184) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 69823350956063) (lf 134703731245130) (lf 69823350956063) (lf 69823350956063)) (lf 1925227) (lf 425995)) (node (node (lf 14564139159) (lf 128657491050586) (lf 14564139159) (lf 14564139159)) (node (lf 57729259986953) (lf 6125039693076896153626) (lf 57729259986953) (lf 57729259986953)) (lf 8523800679) (lf 1053928081825906716)) (node (node (lf 10625756950164884652048) (lf 8634112174264247173210) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9003002017000365523092) (lf 999907975907491910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687) (lf 1117015860944044072)) (node (node (lf 11068532859376786292748) (lf 1103475377260806166) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 123709890961617) (lf 3359063) (lf 1116998268757737524))) (node (node (node (lf 11544002701) (lf 139651399532616) (lf 11544002701) (lf 11544002701)) (node (lf 106115557105825) (lf 765686710423339016) (lf 106115557105825) (lf 106115557105825)) (lf 1957999) (lf 136347495612423)) (node (node (lf 972878685320413320) (lf 139654620758136) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 936859236700815496) (lf 7674701308757696561188) (lf 936859236700815496) (lf 936859236700815496)) (lf 136905573990584) (lf 1144008871808172072)) (node (node (lf 1351717) (lf 9371999957110039068772) (lf 1351717) (lf 1351717)) (lf 52232909840411) (lf 3211553) (lf 1144008871808237612)) (node (node (lf 7449468967) (lf 1103475377931894816) (lf 7449468967) (lf 7449468967)) (lf 15772475619) (lf 3457381) (lf 16643981364)))) (node (node (node (node (lf 872488965) (lf 1117021358502264884) (lf 872488965) (lf 872488965)) (node (lf 16577405079) (lf 134702523793446) (lf 16577405079) (lf 16577405079)) (lf 61029942616135) (lf 3187075)) (node (node (lf 10403094675) (lf 9150593976835685220424) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 7305577262904345001996) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 94568469331996)) (node (node (lf 121506840682651) (lf 9371999948313946046548) (lf 121506840682651) (lf 121506840682651)) (node (lf 1071978771065159878) (lf 909820590197129258) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 140204310257855) (lf 1144024264971190312)) (node (node (lf 10847144907794593103878) (lf 1103503963624030216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15101305051) (lf 3506485) (lf 954857684774584364))) (node (node (node (lf 13221666949) (lf 8043735284817523802176) (lf 13221666949) (lf 13221666949)) (node (lf 12752224410) (lf 16443179112) (lf 12752224410) (lf 12752224410)) (lf 66527500755045) (lf 10469212167)) (node (node (lf 1252017190627065862) (lf 136353669906516) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 56630687899719) (lf 6051225691885624573972) (lf 56630687899719) (lf 56630687899719)) (lf 2007157) (lf 116558702215196)) (node (node (lf 4228112411) (lf 1117019159478976598) (lf 4228112411) (lf 4228112411)) (node (lf 14698569875) (lf 972891881875308612) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 1117009263874179112)) (node (node (lf 129204227498147) (lf 1103473178103300116) (lf 129204227498147) (lf 129204227498147)) (lf 139653010940122) (lf 3457353) (lf 8634058105779951190060))) (node (node (node (lf 221195) (lf 8634103152771341254720) (lf 221195) (lf 221195)) (node (lf 17114341567) (lf 16443441256) (lf 17114341567) (lf 17114341567)) (lf 109412288167125515646877738) (lf 14227767307)) (node (node (lf 12416360585) (lf 128657893703776) (lf 12416360585) (lf 12416360585)) (node (lf 57729796874249) (lf 7010501426313609642016) (lf 57729796874249) (lf 57729796874249)) (lf 2040055) (lf 9150593952646429409308)) (node (node (lf 15101075617) (lf 9371999951612480929882) (lf 15101075617) (lf 15101075617)) (node (lf 12618104422856248672278) (lf 122060287049822) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211543) (lf 1144039658134208552)) (node (node (lf 97318390292621) (lf 134704671146006) (lf 97318390292621) (lf 97318390292621)) (lf 1013431976714764496) (lf 3359067) (lf 1008916274136809524))) (node (node (node (lf 9961448981879765155846) (lf 8634031099575349706824) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 869299194305052832) (lf 101164197412872) (lf 869299194305052832) (lf 869299194305052832)) (lf 1648386740300103726) (lf 1053965465221333003)) (node (node (lf 10537361555) (lf 1035944469373567060) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 8781587017975575740452) (lf 1663051) (lf 1663051)) (lf 1007725) (lf 119852807651368)) (node (node (lf 55528894308389) (lf 134701181263908) (lf 55528894308389) (lf 55528894308389)) (lf 104576584816600607743361050) (lf 3309863) (lf 9150449846254446313516)) (node (node (lf 35737416605737) (lf 1103496268653133856) (lf 35737416605737) (lf 35737416605737)) (lf 15772442787) (lf 3359083) (lf 1144030862041055284))))))
set_option maxRecDepth 524288 in
private def p20555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30560ab80690aef161c2bb4223844612f2609c28905613046264850c981f0d6c0604c0d972a0632600c03900e52fbe093807297db0cb424d4be99706103a5f1c0670a961504028454d85120ad20ddc0670a9a06ea5e2c5050b5e09aa5b6c28f051a12f2319c0510c5f2f3409e462d8c5617b41e34627819a08922cbc597058114ae02e852a832f011c0cb453b89f214ea002c049000918960458bee833f01240cf457d89f215f2310c05d17c5187e09b8c008c2f01745f6460d807a0632305c4f9178913de26484f680ab010c02a40518086014202bc04300ad014e021805288c313ec230445f89f6117a22ec4fb08b90df627e837c86f313f41bc440d89861032207c4c3081d03ee02f80fa8333011c0cc406b80ba01aa036c05d00d906ee03081ba81fb017c07e42c180920b02033c05d00cd0c0e031830285870124161419d808e06720cdc0470335030602280c08187011406140bf808a02fa180c063060101a602e80688423131c108420f898e083a109c4c704250d2e262834a869313141a44347898a0d1a106c4c70419145627c851486ff13f41bf437b89fa0dea302c4fd16d913be26084ee868b13141a2451789f2145a28dc4f90a35104626184108813130c204440b8986102a2edc6170bb517d630b85f48bdf189c312458d8c4e16322b7c6270add170e30f8be88b63187c2e145af8b6216ba2d0c5b10b41164e2d885928aeb16c42ba45ed8bde17b22f2c5ef0bc917762f785dc8ba717bc2e945c18bde17022b9c5ef0ae517fe30686048bf718342fd45bf8c1a16fa2fbc60d0bed17f631985fe8b4b16942fe45cb8b4a172a2f3c5e70c1514b6310852c8af718842bd45058c5e1412315c62d0a09189631285048c5318ac282452f8c521412006c52f001914b6296800c82ab02240218154978f011c5e3413d8132011409e4c0b826a302a5efc4fd17bd146627c8518882f132c20b4353899a0d4a20dc4cb08351066265841886b313341ac4355899a0d521a8c4cd06a10d5e266835689e7132427944f5899213d20aac15500a1302e02f8097021603ea604c3fd0035301e0ec859d0b2318342c8412b849a079a094c12b0a1604a2602c4830a4d300e1d987ac8acf187c2b34c01812a02fa5ffc40512592ff600b82b697f705fc5b94bf980320ada5fbc16b03252fd606280a68aaf00cc02d407f8aae01fa295c52b00d50a060ac828097e716cc29e4bf192be252c1d98926978f07c45e34bef85b60c8a5f6c01f00d52fae2a085888b8f010c14382d50581154603f85c70aa1156e2ad807e8b9315042e44be98aa201fa0cbc19703350c9e1e0832697cf010c0d3802300a118261e2832684b7144c12d45a38c12168a2a9c00d00fe154c29645bd8b4a16f2295c52b00fd2f960b6818c8a932f5c13841558a9205525f1c0430102019c0298be18a82152a5efc393066a0ebc1bd4bdd875e259a0dcc06103712f462608bd097b707fc138458b840a06322a7c5cb0b4a153a2a6c58b0bce15325ecc1e5040d01c60f2807097af18542d544eb89d62f5628286130c4e18922c1c60d0b0514e629c85d297a72e6c1e44bd189a213aa2f0c6270bc118c60fd84770929185630b86148c1f08bc13e45cf865a0f9a2cac6270b9d146626c83b30a3114d629a85048b0b18cc3188bba8ad7187c2c2419f82d210940cf45498af215063078540840715242b582028b0f18842a4457f8b2a080a29dc53b0a3115f6260853b177501c601c80708a6718842c3452b8aa2187c2a340058afa15fc29585330a7a16ec00245558aaa01fa002c00500a916de30785b68b2f15fc2f385ba858b0a1c1ad82c48ad718842cb45318a6201fa2b0c60f0ac114c62988556800b0014160455d8c3e15722b1c6090ad514c62988563017d2f2e5e5857c827b04f405f4bcf8c3e15f22b4c6210ad116ce30f85b28aa718842a94bcd8aba2f2e30f853c979314cc2bf46018c6a15663138600832f15fc03f85330ab1063e0c78011032d2f1e0b481988b2b01fc2ca861f0aa12f16268851717872dac2744bc1803206325dfc4d70a2e14ee318853b0c47188c2824bbd890e148a0b9c173097914e629c861a977713445d44bb98c26166631385988a6f185429b85ab04d12ede0fd82688b8f14ac2e38324976b136c15f835c9767137c2784bb196fe006a0c8c16d007206425d7c5cf0c4e17a25d6c15104d52eae0a480b702592ea627c85188b37166c13585370b552e0610785051702166a5d3c321092513b626084ec96ab0afc5aa45d18c2e17422efc6330bbd13c626484f08b9b0d742e685d78c66175a5d2c6170b352e8e0ba81c49743093c2864b9f89d22e761e38b9b8c2a185c2f54415899610525ccc4c506620d125cbc00f002e0ac25cac16d04852e4e1218b9182da07125c7c25f047d2e3639088bf089a22e25c5ca9105a62a2a5c4c24904852e1e126850c8b7316e45c2c6090ac52e0e28285f51703185c3144b7f82de12f25bec31d092513de1b684f696f7132427b4b7987b614325b1c50504d2189431385a88a6b18a429b859b0c4a14d43098b6296ef0de45bac5050bbe18cc3114b73898213ac2058b718c2617ce31385f296df075428285910c1a18aa5b6c39306f52dae3088b698c6618c25b3c0a5020d0cee19c833b00352d962608b6389da128c10644e9898213a2170c2bf05c1) (ReplayFast.packedGroup 6 0xd2c66382129a7f13742924b5588f22d5222fc4fb08e2117a69ec3471a7712bc107445f87d6117a69cc4f91a6f13446184d2597aa13ba0ddc4f909f62082041c0830375345e21f8d16804f020c01340c1828a0302682c3211a492a0e16b8a829a07340c6824c598726316269ac1f3037118260478608833f07d40cf4621803e1882698c3a31a61329e2388ca6991f0e64647461f808a187a5c7c247171d2e8e018805a88c7118c5d14d3380ea00440e24003884a000a698c103071534be0c081d89a5b02a41094d2b86ca0f7a672c15d19c9098613085e69923110c0be847519212f3600a800f032509e613c8160800b2f34029400380060012694c03d0179349e1ca839d0d8525ee1d2835289b7136c26a84d912f5349616a8b36971713941f7843495b32b645c54d23848607745c94d2195b22a5a680c7e110f602b435b4ad99a022b6268fc29f0e252f8e00f8be29a3b0cdc1c44d1b87f6006a5e1c4d1178614520b8c17103892f8e0408be285730e9c15c4d198382079a68bc4d307d233b42744d15872a0ccc1a24d0d8a2a17065b584ec804f009c2e0420384063432689c3d70a19344626684c906e5343e2ca8344981f09c41e685ed0b592cee0a28c0e966f2cdc16d82dd169d2cde59b82df1675305616e8a468b83044460a42e389d217041714a8385a62a0a686c1cb00d5342e30c84ee9a1316841094d0789aa13b25dcc4e91772083a682cb3905ba2d4a681c2d105ae2d12680c2d705aa2d720ccc1a7033133fe2c28bd099970e546654cfd8946083a56ccb4d05be2d4a541c2cf15052aae1f5847108152a961f784168b83170430d443d8b32084a21cc43d096e10e2538ca7115b2043c5554a718222042c5524a6d89961432535c4d10a29299e643837294cb16641064a6394ca29b4531810d14d529965328a67021e29c2532c111021629925b0c5950bd20b161cc83c88007002c00182c496b3092c67e441188ea1042279c3930a7508c626f823109e52d5e2ce820c9633094c1164b1789ba13c2588cb57162e2c4420f8b1896af2d845ab842116b12d86211842516c1321e1198c868c7b09a42d7863c99fb0e8c081812c99f714341d482b099f307741034cf7848e09fa67ac3a30a192bae0d581a715d530962848c24833711942338434800b00140cd4cf3849208fa678c16503ee066a2f3c4e30a451716181847d0bce171214bc2970979312e62584ee99df0bfc1c54c95848e3252676c6130be61022675c2470a1933a624384e10a410bf626984e885f30be418682fc99cf0fac2044cc98942128c6644ce5874e0f8a671c4e304c21492646c399191933861f7841499bf0e4c1d8837885470a8c155801a97fb003c5fe4cdd88ea05f40ff81da99b70d9c63b4cd984a62ef62708bbc882305f42084cd7850e154a652cca5079113d61b884f499ab11dc28b4cd3841e168430e84ec8b3b17dc2ce4cd1816e04c2667c0a902612a6e562810d153533361f5840a99970ccc1a34cc9868e083c663c5a10ba9331619b838c984b30940f54cc38c5217dc2044cc18bfe1172622cc4508b932e62d08cb897c30ec41bd4617803e014c5f08616997f14e41a34c5598aa14ba65ecc7d068932ee2418496997318742744cb782e2068a65ac4c70b3217bc0e88212977f13e42398479177d32ce0b581a2996309e41034caf89ae145a656c46903892b2e55a8027159532ae1358b658b5216ac2cc861516c916162c2861099532dc42744ca787d6103a192c5c9064932962f6862a994716a41354beb97d606e2650c0410035327e1fc8c9d89ca12f264dc41f0581326622e8253036e08f264bc49f0a29325612e823c99270dc45bd45bb84a616ea648c3e90815323e1988346991b0cc4646463b8bda18ea646c519068e174431b4c8b874a1432644c3a506a1321e26f84f2990b0cdc1a84c838bea180a640c4c90573094428642af855e004c15c4c7f89e212dc20b4c7d8ba618aa63dc3b118f30e4c1e44c7787420cdc1a94c3388e230ca63ac4ad081131ce19b835698e30ecc1e44c6f96fa0f7a22fc6290bfe117a636c4bb082e1054020828d056131ae1d68bba98d307045c44c6798ae0d1a632c24b0a19318e1f8846898c3094c11f4c5d8746317262fc595076617a41e34c5d82060e2262dc2a7082931661d8837c98af174c30d84ec98ab17441a34c5389a213b2628c3f507e6006a617c39b185d313e19b8386989b09242864047872a011a625cbd704d5312605b8352988f02b408c4c458bfe18a2621c25304d531060e0846a987f141424e84ec987b0fc420b4c3b838208f261cc25f186930de1028496986b120c2914c3380c601842aa4c3197aa13b228fc51f047d30be02f805d022f054408b4c2d97be30ae2db85e28b77052413e45b78c2a13b22aac3eb08bd011e199837e800f011c2dd85b717921554003819a9853003c0c64c27807601ca5f9c28705ae0b161608bf300a90306022835b058a16e40604067804e011404180670c3e15742a340678222019a612c4cb0325308e1fb8468870b0e145b3457786de0f920ddc0670aee055a0b4c1f102d206ea610c087005201aa604c3ff18110a4e1d4850c85230a4c14884bc97cf2db4158427784ee14325e5c48b0a4106660b28be71796066260fc3f108293076241846c98370e4c2974c1987d2103a60bc0410561)) (q (ReplayFast.packedGroup 6 0xe544a6491b898e25a4277891b0c3a16bc1358845108611e44244b558f4605ec39ac73507261cda4b4c90f120e248448e87a912d2246248dcb5509a2134c48d4b5589da184430e8b690b5e145c42487410f5625b60ff826890f324444858879088a182a4b4c393177d24ce44f897112da24cc5aa89689abf0dcc4908d5f123939d61c98906901f13f427d880e9ce739cc40983af101139ce1d983b1100134962608d249ce30e4c3f64e6f8496006c07f880a9b97098c2718e69047a033c6e54e6d8f822f7c3da4b81898e2e02735c4fd09f6257261fc61d187d39a613184e31c4608b2231c23d08c612f2733c4cb07ea12f2732c8f508e61e725d5c4fd0c46177c1d483af17be329407c8baa995f0fb423c8c99195d398e47984730f3509060db82409cc30ea472fc24b14d939761d480b706d20d6272dc3b31095396607c823e8c7b18f428b4e5784ba37da72ac17b041936666cc84189ca72e4c20d4e51876a29aa717c43b063610da5bfcb7f031916ae26f824b1c5d075e125858f0b5609a41388253029208f409981b700ca075a727c4f909fa257a699c3a31a6604c2667c4c70a5e18a45d28591042207640328cce9c9b02a40a4812c9c97098c11f4e4984c608f26f2c4fd1bc9391e2d482709c6f054471b811a9c5f08f40b88e2e9c8b0e641c989049c87325412e8dca9c83072c1094d4989aa362a669cd49093a12a46694e3f97a238f65b98613095a29925abc4a316ad2dee1c988d6846b08d45bd4e3b8fa211d44bb4d2d9a5a31da71cc4f91c2138de26385710aea2e9428284a9041d38d623a8d169c670cd41bc4d79876235e2718c39311a538be11982269c5b06040bf86f29c570ea46324e2991b20e4c47043fb89ca0fec25e4e27830205fc37a4e25876a0ec44994e2382e208f2405c1c504851aae71186ab072e202a711c39307361aa26a4c4c11a913886471839311b5387e2608c309c3b20cc70dc39310611c1e22587069c33134470a4e1783021bc270ac4d5125538262578e088d1f0e4c34744eb898213aa6acc1511ab1384e5e68d869c132e942fa82111c12103a708c4c11a6d383e1d084cd19d538361d0833706a231dc145803f056535266c5852f09463522705c4d109a623c2213c3ed084d382614d80a906ad381e366839b11c138161b483529c0723741cd86c69c031fbc1cd86a69bff0e8419b8041007a0d5a2f1c3b10bc618dc62c8dfd9776318607c8c609bf707fc5b14df39be622d26fcc4711171370e2648dc28c7718ec0e24df7845e089a3d1c7a107261e8a29bc53709d132a62388ca919cd37d619a89009be70e4c45b4df188ea17ba6f7c331125137b609281ea9b430e54469463b87ea18ea4a5c5151b420f1a29ac94b098a257c41087d112fa13f423a81810a69252e1ca8399129537ae1ca87ec9bd311cc3154de788f2135c28a4de5866632f2496c3b51259378e0be8b729bc30e541cc88d0929f0e541cc894e848303e41204ddf830236126eec4b1096610d26edc32d0aed37660bf86f69baf0ecc28a473d82f61cf2213c2bf088a13b430c85fb084d310e0a48c429aab0fb423c8d549bab094c5db459d8b3a084a6e9c4f909a2362a6e8c44d0e81373e1d9853a9b9b139411542c587660b1265ec4c519790d0e27686130be6166465383430425372e0b882269b93084c10784af09460d2420284e89b8f11dc2494dc5815a0e746b44dc389be12f224bc477092d0a5e0fd8498852b0a5414b4dc19a1214126dfc181042536ce2388db29b7b11cc3b54dbb865a124a6abcd3302e2355a6dcc24b02060e2425a850c9aaf092c081812f071204c425c80c71aad36de123825d047d36d647384750f3136ce23987949b63081c6c84daf9b5e1afc1cd88b69b5f0e641ce86c49b5b05445e24dab887e0bf26d4c30b07bd35a66648d689b4f05dc20d426d8aea16bc0a88249171208f407c8253022e09b403281fb03d1369623888dc9b4711c44744da188ee2e9a6cfc4710d8d367621f8d429b370c5c18584929b3305dc1064d978516006a6cac205049209746c9c22f04f53646185849a8b3f167c2d085d30a0a129c1a44d8f84c6363627185249a7734ec1a44d8b898e30c25b0c3b316c2323a6c4c3b3194935461d181031aa1361e08382429b0b13ec1f5847117072e0c205475b88a211143ad4d839a4213b26c0c4cd189935fe26c83b50a7535f60588bf49af712845d44d798766248a2dbc4d10b6d35de26084c3103135d626a8c308a9315242764d7389aa24f22aac4710aa935c6257820c9adf05d40b6841699bf13446158cde9adb08a46b5c0a1020d35a62768d3d8c2616642ca8d3c9acf184c2774cfd8bde14bc3098ba519fa13a2498c3b5126135960a8811a9ac702b41094c7d98fa0d2247cc3b1076623e2690c43d0c25337e1998cde95b32b646904d61815a1b726afc88112322d54480492f876a24ba6aec3b119fd356e020819297f711345fd4d5984e22f5c2744d538662354a5cdcb9b09dd355e06d822a8b0b16142764d55857e109a230c3ed08f2118231dc16d08310b1628c863b0589354e0568c669aa30e2425a8c4c98cf13546334d4f8b42083a2e0c5c10a3135364108519100918e62ff86390a2d352e0c584189a932e941074d47898213143fe4d45845e08926a1c4f90bde184c5e840f181e20bbc0764d41815a) (q (ReplayFast.packedGroup 6 0xe6412087d11c763a6c410424182ea1cf446083990496040c12181b70746130427d84710a5e117c2e882ff071a34c419783ad1add05d60ba8c8707861cf45f0897912ca245426289750f9611cc1cc824b0bde18d412089531d1e24ea120c24b020608fc1298519127505d664388e1190e1804261873d17c23a841cc86230bbe14142d085ef0c6a3a8c125817512fa207c4ae83b10f4e03e43b241758986321c39e8be10c023a841cc86230bfa177c2f786351d46092c47b8caf11b223bc12087a7192e139423b80f902e210dc0ba880a9d47040c125880b002208fc1298c870e7a3a841d188f71cf602a464688cc8f9f16342d4460188ea11c43e7445d8c021172750cc87117d3a7e1e188dc9d3b130c23a8e9a9bcb03e40db85299bd2188c2f285fd06f614a422e4d678732130c70e85ef1bca10146b34e9b8302387274cc30f09250c0e18185b10a8d342e2fb8d0a8a530eb423b85288aff02440f7857e8ea710fc22687529d2f098c5de4e958496040c7254b7189d22dc46664e93898630c2748c5d70c21388e7118226929f253c4884dd98302376270bc17f1c2d24261cc8393121137666ec87769d1f0e4c31185df0bde18d428c8c6117bd325e1d88393047a090c12980f90a761284302451b8766230a120c3b1098a17bc1208635192d09061d883930bde188c31a85df0bfa146c3d3845d04a60902746c29b081d333e0c08cce98070ec46014c078302301a72dc3b11cb518e631c8e8b87d61172744cd9b0715355e1d18d569d0f0e8c0818cdf18b9373e48b88fd09b2373a742c777191a1dba3fdc39907261fea741c4fd09f62542660c62907d63302662c3a902063312740c36b162d39fe0bd87189cf30a7c3ec4db39b6636d26c2c4c31b0937a627d8de896d713b45b585169cdf0e8c6754c2d89aa30b24a5c5ef0bd317a431a894a9ca7177c1bd4c5f98be2e624a5c4d90766252a6f9c4fd09f6235a6ccc03b02612f060208bc1056135be1a38e4d1949337e18a838c8b57098c2d543c3990e0f0a64cc3b51189200e1cc87e88787200c1e145158bde18d428a4be189f213ec4be48038746397a1e1ce611bc20f0c6a38dbd100620444078d7510012efe69c881290070f0c3fb873d078639846a388031cc20f0c6a38dbd0fd2203c6f0862b0bca39e2401ce611bc236f44078d7510052436245832909250f0e1e18e611bc2398c486873d1cc2241c4b087c112ba39ac263824b0c4617f45df89590e6a0cbc7378cbc8ecb1f3c11f82531752128c3b2820c921b1cf4486476582f61d92486c90d1cc237842638e6b1cc618ac6f2829b0bca23846b780f91ca5243673088be87870f0c4868e611bc21cf448d84c710f22f842508c3097c3246c26388790a5e2e9465e829b17c2326425184d312b60fbc6cc4c9990f2362a5f0c4c7123634e2486ce611bc2246c6e9873d12110f0e1e18df3193239846f0873d04962f8473f8e650762337c22c890d14d603e431a85e10f4d39fe27e84c70c5637942f2829b1ca603e473f4e538496394a73fc7a71cef2f7c4674be191ea134448680f917c1326639e8c988a4b0eb42924c999cc237843d18dd311c52efe5df847907da32626f9cdf31cc2131c6f08e771182398431d84fd098e378431585e50496392c07c8bdf116539de27e863b0c462da445e824b09a20ec429d8de704a622ec67082ab1cee2a926f9ce61116d37866f08df29cfb0a6c20d4e6f853633825cecb9d09d918ee45e84730f190f0e1e18e611a8e092c31d8e4b01f2363c1d687e90fde1fb46f58dbd101e2dd4737463b9cc20f0c31d87ef1a8e37ac6de880f0c5617943f68e799b7a092c73c8de501f20a6c7294dbd9b7a1fd273cc7a70ff118ee73087e887870f0c73088bf1cd638a473184c7049618ec72580f90c5617944708d8f075a2364737c3330c0918ee73088bf1c52398c263824b11c239e4737880b00220064158863a9cf701d40984e6f9cd618ac2f28e6e9cf3398c2638e6b0c5617941218e6f81f223646b7c7a711ed0f0e6b783c29c9f004400c82b09adf32546b781c4985732540b884e31cad0f0e1e1873d84c6122c2f343c38e7a0a6c1e18de110f2131c125890d01f230ac7328c31094232f2486c90d1726105a39ac4cb0e690f0e730824b0786230426388b71a7222d41d884d109da184430a85e316d2145422c88bc87871cf473084cb078631b4433844511761cd61f78c9c8787398412583c3056200ec01f8734878739842658b6d09ca0f0a43cc4fb1c9d1cf643c873d1bc2092c008880b01f2131c20d81771856399470ecc3f0b42083425484a3186130ae6f084d11ba61e8c48d8be198561e9a5aac3ad1bcd246e46b84730f211e9e1998be08f47237c23987928e7b39841258011101603e467088c10e760f0c39e473b8f461cea39ec4d1098e2f446a186130c22185445a85990bc22da445b83b10bc60dec28a84af08b2083439e87a6878722ec1e187a3888a111c38a43c391822f4430985990b1a1e8c281824b16aa0f0c1098253015208f439a81b700ca076239ac39111821e8c70e813317a2052430e85af17b61cd243cc41507ea0fcc73743c390f2241426384ef1236184c30885ef16d223041e18bba980f301c106473b90fa114439d490589fa13ec4824e7797ca08f2486c3f5101521e643c8911121611e448649698732) (ReplayFast.packedGroup 6 0xf0e278837102e90b161998df484cf05d41d383b91b7109061da826682eb05d474f8175078609041628393073225443a68912858b0f0c0ba824112720f0c6438175048225d426a8817058a1d347418db51b150b161e18c8702ea09044ba873d12ee1344489824b12720cc41d982c50c6e2542162c24102ea0f0c489893906621cf44bb8c8712ea092c08183a3047e094c1628e4d18cd09061208175078615443a68e308aa305d41e185d3073222e2120c73d0aa205d41e1824b0ba61d3437784730f9a1ec43dd8c0309a209022e9c73d0aa213ec0ba83c30496174c37984730f4a1f343d887bb0662134460186368de71bcc6c58dd31ae5174e1e181750e7a092c08183a3047e094c2e984730f4a1f343d88c8d1c9a0b122e9c24b020608fc129873d1d0e0cbc12183c302ea154426084fb0c56373c2e98347015234ca379c4c11a6e206a377c551078605d427d88c70ddb13046ba4551878605d464388e883af13445fd86ec82eb075c0ba88de881f2d5c20541758dde05d4268855108e20fac5fd81d70e4d05d6377855103ae11c41f581750f5e13545fd86f282eb075c471855108e2103c0ba46f187f2346a377c1d7190e2382133c3350c5635fc2f282531cb20dea0bac55103ae099c3e2818108ea05d439e896f09a238fc226875484cf099c1f5847102ea15440eb86ef09a22fec39b847109f6130c61883950ec91bbe13381750e7a15440eb86ee84cf0f2c13346ef8f92253c74e426783ae15440ba873d08e2099c37886ee8ecb240c3dc870b83020d0a378c47107d613445fd8e2d0e6e0d0c6e946ef89861f244a78e9a84cf1cf40ba855103ae092c081823f0486094c0db83a30dde134413346ef8f92217449a818109aa1d922fec3b50f5d17061da85848aa3075c3f7445d89861542120c3350c6d075e2e0824103ae11741e185fc8b2711d42c945fd872613f474e87b31b6a35222e0c24103ae11742fe85c08c6f161427645fd88e20e4c6e945c18482075c22e8471072613f412585fd0b820e4c2618e4b01f230b4377817f1c3917f623885b68b8335243db45b789863a6a2c7c3330b0b184c30885e116d237f41bd445f87d611c422f424183ae0e4c27e845d0986092c120877308ea18ac2f2839309fa20145ef8d3701f2392c410452989a21612120c1d70726117412582410b1e392c29480f9185a1dba2c7c4710986092c2c784710726130c5d588088a530ea41f5847109fa130c1258e4b04c6392473484e301f2388c05b81b701ae0d4c1978528848311c40eb845d098609042c7c3931a7115f6685840a8aa311d469c41d783ae15442aac4cd075233aa2a8c1d708ba130c12083cb0fda32540b88e5709ca154472287bf12ae11d46ce455189a2155460185510f791556238818116e210fc46a455188f210fc5e144038a3216dc31b43cb87463a1c25a8cea84cf13b430986110ab22da42aa8bbb05fe0eb41c541d788ba15f42c784d108061d340eb87bf08e20fac2fe41d78b8215f40c084750b1e100c3a683a908ba134470d84ed1c7e360c30986110c36185422580a90b3215645b485d70bda075c10681fd040212bc5bd8c33118613441d9851906ba095c13380490aa20f2a2e0c57d08ea163c6e9845c880711742c784d109f215f420185c10f7e1e8423883991b1517066f084751d25100e22e84d10496040c1d1823f04a61bc42e083991ba611c43d9877d07661d942018cfe8b8313442e0879e8de30e8c08184d1049611d40c086f107321d9442283eb17f61c2a3b2ccab1c9a360a378c4750746040c26884c30a760eb4744458f8afa1174120874d1236163c3df87ad07d613542fecbfb0de1163e120874d123615f422e840f10f224ac26a8e211b15103e0c083a90496098c7248e6909c602dc6e581b71c4604cc06b806506b234bc603829b0b1e12b4207457d88ba130c2fe850f0afa1d343b884751ce22efa2bec5fd0a1e1174261857d0ee21fec23a8bbe8afb143c22e824b02060e8c11f82530afa1dbc3b682c51c9a3a122bec24b0206090c0db823f04a60e8c23a88030a1e13e426185ef0c5215f431a85ff075a353467785548bfb09043a6873d1025164e26181810a5e17d45d28213041a02a42568e8d06ad117622e839309fa0dd40ba83a9190e1804261824b0bfa14bc31185df0b260ec464b81b70eca03e4736860503020cbc2558e088ecb130c27e85ef0c6a092c11f82531afe2ea43da84a3199d164e643845d049617f41c984fd02ea18042c980f9190e0e4c27e86010986188c2ef8bdf0e7a25122c9c3a90986092c72582430fa606dc28285931a5e019466845fd872613f430084c3103e1dd44038de90bca2f7c74780f91c96208a22ec5fd02ea321c300874d12ba24a41f58765076632540db81711cae13944ac847908ba379a3b2cc8702ea1d3461589608bfb321c0ba8765020620443e08181016e17f23b2c76502ea321c30084c3049608fc3a6825312520ecc26c8e290a751d96643876502061cf44b0476582ea321c1258e4b12c21d3619b8e86881f17d420745fd990e25743e088570c020ea43a681ff03ae17d46668ca7089e0a6c72e88948a6b11c471d445f889a378a120c1750e7a321c12088791212117c29a84710bfa359c3fc45fd8f863a74409445f921213043d5891f0ffe37446ef424182ea130439e83c31182)))) (q (q (ReplayFast.packedGroup 6 0x390413847c1898637c23d9c03f05611ec61b3897a8f3f0eec5e5474982a20e6c1e446379a062a1440f8a968bd32d7c5a882d7152916c610c84bc8ad3250c4b783af12bd151e1f982a5082910be3e0841a869315a429f4301885e12f2092c3330691048e433839910d902d61d4833b0f66006a041c3f50312105a014ce610052338448d8aa503160ac463684cb193d00a63a2891b01061df40c4818b0052094420a83f30c6d020e20d80298052246c12884cb0106155c0c5857d12560ac4144877d053623dc1b988e110ea2b6419084911abe317c46640839236132c62683a707460e4448d812504a207ac65b829b0052132c3be88f7117e105c25b83f317ce00d44108373059221d41a28ad90b2a1244499872f0bd21c5c224893e805300a472f406d87ea105a014c0b5074e0e8c48d81c7024a04240918d9b06e60efc5588b2b16462cc4014806d050a382c2a384ed0b62184c18085e106ee2b6c08f8ae50276020c3e18e768c6f006c07f8d228247246c05a83a7038e0494084812307e60a241b98ab1164a105c599855714f60b5c31041239236049412882b1031607ac65b8035016a0e9c0e3810906e629ec57887b1034e2c2a05ac0b50c6e246c3be80b5074e094420d818b03120dcc3a28d230aae048c08f88948c6f0fcc20a427f81fe02bc5fa40b584fe0a6c1d383a30722246c1288125099618dc15880b5031600d40f581ed196e07ec1b9879f09da1d24471479f89b61e7a3a4c6130c3a16542d7826904a608fc07c87490e2e1cec22383451a2a0cc4492471796062a5c0d38b148c6f0e9c128801316da086411f8123023e016c40940b5923609fc14d83a707460e4412881c7024a0424158801d031602d401a81eb03da32dc0fd837318a618742d78637077e09c41348149027222b404180f915762ae45578a69035a1c5a31bcc530c3a16bc309859504e209a40a982550c6e1cec1a28d150662230a31bcb03152e066458a427f84fe20f4629861116d209fc1d383a3107a0a6c1c8891b04a21df441f863710861ebc6f38844907f184c2ca8345108220fc1d885848c5b0ecc31649539bd61fa2318c63104d1253e265824086730a9419c8356929b1204235493588e620e2495c8bf0732238248fc91f166906be0d788e2879b0e641e64929873220b248fcb430a262d1a3b1c451088a1d8a48dc91b1cbd24766708bc115491ef61f88417120e1ef248dc3a702ea246661e88fb12132f941f8890684ff132c127857d02b209fa47cc015185109fe12788f9040a097413f48f982ea0fc447c88fb17ca241e0208414920713046a148f9824a093c47c8c3d02e923ee1f8876c91f308140f6474f9c4a24a41d9894c824b1d3c47c81248b37166c10648f980de105420d83f307ea07845c480ff003522b60778217047d22563d6801a824b132c125857d02ea0fc420c8039031a2e54092850c90bb131c6a34857844e212e06b822c903f0b3c545410187460cfc0808cdf103d20861628dee903f0e8c1c481010035205e73987ee8f671ecc059824b01fe029c068812c90270dcc5b6821f01dd1f2645684470e3d06960d28a7315d62b9a3e1c3b30762230a051c22b014612f23a7c74f0f6d1ef61f8846f17ca105a3dbc03b00e91eb606280ee8eb31f243e183af0f6d06960d287ac8e9f1ef40f28745900a126a38bc74f0eb21d1c38b84450e891d661da83b30e951d3e3ac87498e921da4616874e900b0c4424a47fb89a22daa3e2c4d11a191ebe47c87ae8f830ac41f984168f7b00ec3de41af873223020d2c1af034a29d23dec2510996105c1f98cfa8f770cd41da8bb48f670ea419d801b01660d4a3d8ca7b17c62ac23d7c8fb076a240a3d6cb0715d629e2060c42301811e861d4835301d204ca3cfc4d312811df61f8876f83821db6235870b862e11ba2bec3a70a1914d619983950ddd137622686f888bf060471f43c382060e321a1c0d905e9075e0eb84cd04cf05d4120c3a718c9075e13384dd03ae22f43b7824106860e5446b43439b66374c3fa42418a6a0f0c3be41d789ba099c23881d70ede09041a183950ed6374c3ce434388e21f0c3b884d11ba6385c1a1424184ce13740eb847109f6130c125845f072a3a743fc82410fd5117e13384dd03ae1dbc23884fb098615f4268845f1a6e1c2c37f457d88e2130c40981811c3a38541a141d787d611c426e82670afa1eac0eb876c8afb0fac238826709ce1fa40c08b8d0af913760ba824b074e39a427182631b1e388c0ad84dc8bcf098c2f3477d8986208474d87d08ee713e4379c4fb123d18de19983311095183e1b785ce8b570b7c4c5415d82ba092c12e860e84cf099c6d986f3049618dc3b788d917c2130c47b85ab11991dbe12581750206090c1db8d568c7312e4115463797c2130c1258901124218e431b8241120d18e648e8921120213641258175074e040c11f880b0486094c00881b702e239ec31c84791232355c0ad830f07ce032c0718dcc8ecb16846b846f382ea092c1d38c108ddf394c31145ab872a09021e1c95f072a247a133c267078616ac31bc8d9072a22fa26ec30f09b9174e14f887489bb035c1f343c39b660f0c26e879b04ce137473584e1098623bc31485f719221cba1e1c5ab0f360f0c2d582c509fa36cc261824b11e60fac7258e4904c637921e1c267078623622a8c371162d) (ReplayFast.packedGroup 6 0x3d403e8a39144e0ad451a854905b60c9a06ec0dd1475292e0448a21970a150c32eca4700a510c6218849280f303142658bcd02f201e403e8511002e003c32e8a13137a008451084cb0992133415a8a0d05b60c9c409465d82f201e403e851109921334011865d144e291c02983278a8a172c1938372944f05e40118a218596277619280528cbb05e4049807900fa14444ee865d0a7a15742b28a4f16762df452d465d82f215265238b408a23022c04489ff01d228e203ec4c9099a0ca4195837280f305e402584cb179a024c50a8023018a03cc4ef8079017e2e142a18a4700ae06c452f407980fa01e40a1819914860854511417982f214442498489002a068c0bc84b10a920314075822a8a93003c0bc85110a92159618d84928a93016c26584cd17fa0bca288c00f0652016a174c2e90842108c52a42e9944e107c5104179840a132c5e68093002a262c06289851496266c2488a471342268c2888989026e02fc2b28bc902f20ba40d1898d084206a467842e9896612c421a82e9133905e60498205001e03144c28a4b1336291c2888989026e02fc5c289a1092201142658bcd1316005c25984b10992133415a8995080a1f8445387190cba05e42238a791146266418984348a2312444d189a109962f344c5800f002e12c426484cd03f60524187899f0a420ca415a8995080a22a441388a70a221522525c4cd09962ff419080c5130a01142658bcd1316024c00a81c7132a00bc4d08493080a0c744cf8145017e157c2c3857b184226040ef898f00c2059c2968187050606a44cb843113191c562a080528df305841b786f888c7118c38a4a47859629fc52b8b0d148e29745248a4f05ae2cdc4cd4a4794ae2c3416584b309621424248843514ea293452382d7149626540758ba301aa30941154a75859629d2612ccb7196607aa586c30d14ae29fc16584cb099a0abc5244a59855e293252bc1c714b2012c02182d105ba297c5298c2501ae038c0748b0d139a280c04a861f00ce2e144db81df03ca28c450d831300c2059c53c8a56984b296416e8a3e94b329fc16584b3096214246128a5d134212442ab8ba314b210d40f58cb714be03ac06a822a984b0b3c53f82cb096612c42848c25149e265c528849101d6155c5d180d5086a08ac65b81ea984b29fc52c830d1335303e00c801318492c364c282dd13c1296653f830d14b203ac51c4a7f94fe0b6416d8ae794be26840758a3e8a9b00ec2a64a7f8596132c26682af149a0b7c4ca8a4b01d628d253ac4cb099a0aba539c39b181d21f643e8af5161a069c53f487d90fa06b40d48a7290fb2b9c0d88a748d7321f435c80ad0fc5317619a835c950f0b541668a86966f00d402d4ad5873a22ea4bdc3a702b6183a2d2c0ad1b9111561b285ce80ab0d944bd401f803e115402a85a50a892b161cd8dac957f0b5c59b4a9b95362afa553caa715aa043c5624c499a26126a61dc33506f52aa60408616953f043c5544a7194e22a7a246c4e107ee1232618c44d02fe34845e844ab865e12ac7468ac69857208465485f90946353a614c50316e311345b84c238492308c0de823c9847006c082823e98230ab46a54c07838209245fdc07303d52f8e1cd85ee9797268452e82d514a529962f98a65095a10320cec165034e06725e1c4ad0419103e23a840e9783070464a4bbf8116204a3f2c4c9099a22043f280ad0d79153626584cd0a992eae1878b7c8df3141c1968c6e88c71be40568688870b0e142314b9f899a2e361288292881f06042074b7b837a2e22246c48d08692dc60bf840e94df010c022804914dd2dae19b81051af9117e268847508bd2d5e26683a10a192d461d88a6a968f13541d78b9e95930d9c1ac4075873e0e9c0834031806201d21a8c03f06a117365cc83310b9925361fb894c958f0ea41ab4ac38902308a551c11102162a8a003c423000d01560408054958313141ce85ee953f2b0c54f4a9d95822a72561cac9021a2b0a560cac1021a2b1a37ac75d0e06060437a481982f605f440c4b4380662dfa5a0c02300a508760d1821d02e516061ba8106851f0a3c1594453848e09f2160c01f00a5002e007800a832b010400d82a50329002e00b82b28013108467885810b4a114a003c007058200240058196966b0edc6d48386881f2cd424f840e966b38f42744b17875e31e2572c5391a0d210e3c78c870f361bac223844d08a21e5c3ca878109960fbc6708aa505560a6c1538e9717ca1e343ce8ae510860e74133869e832b01040ca4b15808238bc0d0818c960f0e6c6524b03874a0cb46954aeb8976337c1c44ae5929a1e5a56dcd91157712142344ab18082365a557c4c31981210e4218c5294f708fc050801a94f30a14017800c869303f41a4805284e709cc2864a69890611aa4bec3a11a3925e66638c8e8a4b094c29240058112187c010800492df0fdc620495f873235a228fc4b902063174125851e81230244138495d82062566125823e92af0bfc23449438752312249fcc4d02e924ce1d480b71c0922b61688b40912b0e741a54845997e13a2421c6130b2a2e62420c249187510c621881a287870e8c1e1483f88e23a2a410c47119cd207e1248d1889eb0e8464244df898e35da119c4df046613d2298c0450a61204e16d802500a51f0e3e181cf89fe073c65a8e468f8717bc29785a9174a)) (q (ReplayFast.packedGroup 6 0x14c2010c1f103ee28ca000c0230112010c0128217042a00840ef800100e6291c5a0853d0aba2f3c0288199033a07dc0d38bc71462108c519831b1459014626689d50c3e04f44df89e7024203f2011c043004a0854028802103be000401189f713ea069c5e38bcf0a7a014a012c05100860004011802501ae038c03d89fb137627440a18095017e2e142a18a47140606c402b407b80f6010c01280d700fa276c044809680fb0224000807b02ce010c01280e3038e01f44e281f3148e2fac5a0407d811200040118a210c3d01ee021802501ae038c028802103be000401189d7138227dc525861e804b0144021802103be0004011804b00e6133403e808b01de03f4090807b004a06c4518407b8042012c02180510002077c03e808b01de133403980fd0242071c0b3807b0112026a03dc9fb13a201ec4f1409b8042012c02180510002077c03e808b01de133403980fd0242008c04b89db13da18cc0d88a4480f701ec09e40978002059c01181c71a6a16242a0865c8117032410d89bb138227144df808903e6066203ec051008600840ef8001009602a4077821b140228bc511808903e20662028c0430042077c03980e900a2056c5c48507096a2cd4083407b8abe14cc69a40518086008404e82788087008402881df012e014402180d11475010e26680730042014403e81df14520004025820501e6010c1ee81608087270c4ec804b01e628e4288816100860f4c045853d00f5022e51e8145012a01842ae85c3167607d451b831b148101f609380fc80a3000402881b1147d01ee26584cd1682204c16582af146901464fc8089000200840ef8a2902ce008c0fd81c700a214f429f856b0ace15ec0c3818500fa042403d80a9024227ac69a813502aa09a42d48599041e026c07d407b804627e404480510a8a172c02580f700f6132c26682af05da0b2c51c860916fa28f203ecc2700f728d42028a3e80a7291c02b402593d2275c4fb80890c6500860008023148e008404580530a7a157403d89ad004a26944da80e901ae26a430f89a680f700840458a4700f50086523800100e613340e3802100fa02f401f8aa90996132426689af136e06c420287390eba1c046e2869280fb042431089ad004b038c4da4021948e1424000817703d6010c10281c7004227244d284910102188416089cf021214f401289bb06560582012c05d021a26e411d89c5027207e42e14021948e14240398507040a071c010802500fa04cc2488a470a1212cc258830d086a309419484b3096210d426680db0d7229845298425144901f624884b309621424074830d086a309419480db14bd00964d68a3f0c42042408880dd0df227e2010c9b30c420424088810f13fe27bc08381611472141c25a80e91669000652380250116000403e8021135e0c944094021800203d4010407d804a071c0458616804b291c012407b838e185a012c001004200944d98491096626dc258830d086a32cc19480da804b071c55440218002071c4d58081148e185a000c00100f60c842b2400180f60c8401281e50002012c03984cd141e0b5403e8a1b00420bdc05780dd137a03f601b80bc81bb132c26687e51a02113423140af800202760ef8097823a2e22010c2d503ca000c5088c2702120474093831d13ca26f450c809700420ddc0a0834880fb2e9c03d40038076132c266800280f700940f281df140e071c509849100fa291c50e81f5013900960f281df140e071c03d808b1426291c012809d861a28342488a1d143612cc2588a0f086a0a0c64d809d0b6a068c29981630371009626584cd06520aba000c2050002022404089f317b226a2000ca47004a02bc26584cd040a00045098a4917b207740208c0f056d00060128073099a071c00080dd01ea27f44d786210212044469489c681eb077460784cb099a010415b40dd899a27cc50689ab0c42042408889bd00f300fc05e4001804a132c26681e5141a00ec000800385160ada000c02503ca283401d81df140e01844f9804300e6132c2668a1101ba014c0008021137a02f4090810913ca01e415b81350512000c2b6855b01fa07d41bb8a1d063a2862001ca0f0b7a172c2e38609083a28640d1831d0005037629e85450b66172c3048a19063201e450785c71436107421181a314090096057802501ba07940bc8a1281bb071c10280af01ea009406e89b302f30b6c4ee40dd80e6071c523802502f203745094179804a133402986210a7e042408885871a5230844e440f5804a27cc4ff8bd905b626a406ecc210e2a152a057c491096612c4057830d086902be52384910996132406e8cb314362874194830d141e107c05740dd80fa291c248809d03ba0ca418680db149a29845128a3114a60a0c0cf84250b2d036e26584c905d202be455871b089a228a04eca1b143a281421081ad0e5501f65238491099612cc25884cd055e0b9421a80790346356c001ca1b143a283c50281f7035a000a03cc4cb099a00445fc40738996003c5e6817900f2027404f807d01b602bc06e89d313ca27cc09e8089170a150c52382c100e626aa06ec17900fa01e405780db001e0374044808100e626a206ec07d00f2038c04f809d02f227c452389df0c5e2d0203ec07902f2003c03e8089010227e45f789ac80fb01e404e817909962f3450480dd0096005c00784c9099a) (q (ReplayFast.packedGroup 6 0x129c422454f866205ca2a5cb01152a069c589454989fa13aa2a2c39f0a19150e1d08c728a832b941ce8b988a7f0d9c644453d874a0f7a22ac3a508a914d60e18242807f00fc6cc4533866e2d9a160c2c10a6625cc22788aa8a67112422188a685831c743ae84410ec10a3e1478a93115a2d3a147cd0505822a32107c28f041e12a42578c7c8a630ea41ac452d84c630d2012c30d0049044654d8aa70222042c55042e78a0e0f7a0a2c03305ce016a029c199015a0842028c14506b6014c0284511849208f2191c4c3098a2452035c3230a9e01aa1aac0b106a9123e25e833f867e0cf400d43438d7e1b343608d27052d0b9e659848905ce00cc5fb42e797160b9c67041938b9e0cb41a140398072064a231c3ff037e11aa21dc249038207a2219c4c7073a02b46e04431820a0cfc053442d925a259a215c3b1075e2232211c3fd07fe02c2210c2470479107e6cd82b488132d2458d845b167910166ec870502fa05fc3bb43bb917e0e7436642f185e2020c151437791d211d43cd435d8c021f2c2398974869f135c1d88ba88693130467e432789a6111c274411780ca045a192c26b17ae2f42178c2f1082902f600b801301790c06180844d08a2209a180c7070e190bc6628818b083501e65cb8078832f065c49042ef88e223d2176c6cf1b8a2302175c82d0faa371435842e9862e0e1a108ccc704210b96189831b08d10b5619a83b506b90b4e26a8335075e13a4748835c81731d3c4b040b1816202e400d419f8742067a0fbc14703ed043e1d4810e858713646eb42c185a62a1a080c0150201075e20081d6856f0e7462341178736045a090c4b3024106460f081908257081409542b58742313a14bc4c51ae90a4e2638e1c8523130461f428f898a167a080c00f02010a2605b87a0850f11d46974283872a1e9a13dc44b0eb509e644188970766223a12dc4c1098e2042113c03d176107de0fc825a815f12241638b8a804300840578b38824312dc09041f582a229ca0f9c3a3127d07c60d18cb300d90796243826083732f4c683419f8616313a0cec2531b19066e2668c8a815f02bc5a640c3849a030a0ccc0ad1129065e056839d0229061e09d813919fd061626184c510f505e603d822a82e7131462a4167898e18a428285f70b42059a0b5c475030217cc2cc81679786102a0b2c3a9049604ca0b1cc0908dd055e27083bb091e14820aac7291a3e1c820a1c39d1a8105062418260827b08bc123825d0c4e09f2096c12f006e04b2098c03d007204c209bc06319ad04d629784a50811049e04f8106821f043c1b588f682430a44164410f8d9e0e941d088e307220d3c1a688db06d221dc1df88cf09aa0ebc19a810f168e13a430986110c3617842eb85ed17be0d7458b810b059a2b32087c44b021e23aa08ec71f089a22a2087c445082a0fbc478410d8e9e25c2015c1c1005503f623888d681f711c455740f5898e2d8a06ecac3129a0c4c0cd40db890225ba06ac4a516e5034e70c80d3099e098c29140d39c32135426984871249032649283b31291030e102827a815f008416d8a8a813b318c147846881370cd42e04097852e09a204ac9691cea243a045c24b099a0a4a044c4fd098a14d203ec4b7044d01ee0b981a2808705ac0214073885a10cc25e406788560c0202bccf302e20912029c5b9018501461ad82c280872db4650402b849207aa010c021150a0b5459f4021859a0b44548400788ea1e72001c8470d6602b43eb40018002000c0038989004203a44ce402180022644003c003000e03940758a00800f000c4fc80e71475000e0a48001038e001c0158021130a000c0768983042a019c30f89931302157c0ef81e50a66263c021898a804b068421840038056000401089850006266c0398025000e1424612800300a5009609b808f099a077c07e8121131e04244c38061013204f4298856103ea15e44d18157063a0f144cf4021800e0084012802b0006014400881a300a71224249405181d60524283805b0c1e0bac177849314120c7451f805114720f1451e40518996276451b8a35147a0d6c5ff402180660082015c025000203540284003804a001c000800301aa086c4c84003861a291c2488025000e05240008507096612c428484351966309465b81a30022058c0018229061e014c307805b1342268c4c28997133e107c1ad8888800703ac0718985132e29bc4c5898f130600ac03080950c3e157c2968283050e2654001899880a7085468882f11321009651d8001133a037c4e580df000e085410d81c713be0094521861f03be07942af8a2f142a14cc021c1671a6900862658bf6800f0004003898d144603ac50f40078002001c010804300a3035c4c8404380022672010c00701aa034c51d4007800e00040e38021008626144c080671306038c4ce4043800e008406f80eb038e00964da89df00ce272a003c007063600261868492800f291c25981e503be0004258843b001212440108025000e06a44c580eb1429001e2488043130a263c4cd8997026e07c40478006808703ac52884230e5500964d08a3113c2297406f806103e204dc047802313990086258822a8013291c0f281df000208142498025004212c4259843b0992262c4c2898f1346265c4d08165035204dc030842501b600243878761032e0cb40a98752804b0ca45d14023812a) (ReplayFast.packedGroup 6 0x19c42b401d8016121c23b800900a204742d280970f89002e74c8ce90012014427280dd083e025c08e800b0a52094c42b805703420074114808b1ad5007667480dd083e025c08e852904a6015c629861b0bda366c20e80e901c601cc21a831f09760fe4190801d06ae010c1c8845108960f1c3a84073899a0c340398499067614cc0b2806f040d002e02880090a3e068467484e501ba107c04b811d0a52094c02b8025086a12ec1fc894306aa002c083404389ce107c02b80f90712167a00ecd9b099a002c1598043003a00ec01a8123165a2c9c5798ab314fa02040d88bf28247107c083828902e90026028836700a2048c24484e5001210d2091c3a509760fe41a882b31911025e08e84e108a2112c6bc875080a3122427385d306e601441d68097024608541298529023a055c22882af02aa2c8a091c4e500a2174c5de83bf063210d425d83f7023a3a1c6d78e3906a611442258728812f0c6421c405189ce174c1b98301083a33a408e8c530c3a16bc09182530a52025c110821515a20094592835b00a211442258742812f10e4186809682470024674811d0ba6139421a83f7024500e60f3803903d1048e27c84e706e60abc48f8155089a1144443812306a61bb22f3c32b07c5174e19584928a3f002421c411d823a1144225875e87af0f5c24943538a3e21ba1a8c35106a5173e268839307622e72113c22706ad172e14b88088b87310c5ac45c184ba35b46db445384ba114a2d9c39d1aa5100e12984028af302cc00d455196ca09a21a3c4f909f625da108c331015a08441a3452d82a2076e1d981b88227044c0ed45218b821ad228ec51d10cd13ce1b383a507c1138613c83b1076a22120c2c18510ed13761d884f2890735ac1164385875e2c1a0c2c1571d020612145c483186a301425b857882af055c0c284cd048e097c145808b09c6338c13083851b6d0ef6123819a851706140ab8b9f0779055e43a88250516055a252c52d10dd0a2e290886e82af055c14584c1030a137427085b3094a2dc4260809d0aa22b141298bbd0e3516ce04e843f09a616cc1cd84ea89c3061404585ce89bb1304266809d173e31341c885050bde16bc3098dab0b9e154437685cb1759129604e87df0ba61f8a145c157030a027444c808b09c21ada0abc18502ae13341d28c4d0b6a108c1458b710d1212942e08e97074a1334626809d0f0e164c25c879e894b027421f84d30b8613aa145c09d0fb61f7435284d5072e13742754157830a13341d28c4d084622442da86b7072e12941458157114516d612585b48ba7336456245cf8d4a2dc434444e1873613822e5ccd91111171e22388a28b87108c2e044a5813a129427545c1872e21aa2dec6b5073621b22dcc4c716e916d605b83a902b60d9c09987b70a6116ce3ef840f0f05169670682b4851302dc1d4835704a20a2401d82b28b3f167c453452384be2ef42108cb709c637da1dec25f0b4a081424585230a4e12dc1de831508422e3c0838015195916962458527061e12622cfc899110e30b4448459789aa13aa0c2c867190e06122a8ce97113506162a88185024621bc43485970496092443a86b50a5a167a2cbc123013a21d4376851f0a5a0704724458784c6122c29145518aa221d42c3886f030a165a2cfc09d0bde14bc3098ba50ba2169414b87da8b2f027428e85210bde14bc3098ba50ba21ad42d287d88a43147c296848d89060704620848d096e14822c3c24109621e7a2b3c4750acd15ee1dc8d8e8ad730246204567830210ca296c4750f01147e23888728a3b0e7435a44e18dda221a250ccbd0942387a252c4d5110d123618a8c1c87131134389436b8906179a19cc44d087e1c6a145c4470e3104a60328128813b027427c887683e731b41c3409d89f61474296809d06721324145882910fe098c69f83ad077222740f986bb0fea140425380ad0ad50ce66c7852d07720eb427d828b115e027443f87f50af602b405485670d7605245ac42e59102174c453428b8a5a0a2c2858d8f0702392a145c28b077a14b2145c52d0473120c2938521097212c41c482370a1902762968337074208e41ab851f05ca0acc2968337074208e41ab833905ca0a2c241809c85cb14b411c8c7706d621d42968337074208e41ab803b067237fc015851f0a0213fc17287850fc239fc14942e58a5a0ce419b83a104720d5c14d82e5094a1f8c1fb848c894b13fc2528dab087e33b2246c52d066e133427084bc85cb14b419b83a104720d5c01d83391bfe00ac14d850109fe16dc68b8787091a0fdc172451f867214b419b84cd07e2138c25e4339847214b419b87b118ee0dac28e84fb105222bc445889d1a0e186c2c385ed0672147c35d87490b130eb420f458789f62294457852d0742133428084ff189a1e242db87f486730cdc1d08357099a0ce41568e67003612f40828aea84733a0411c442387420ee41b3819f07bd08e62c4852d015215ec21183a1066e161c1c6823908dd161e29680a90af6108c2c3458996ae14b22c3c3070162070c534457b8a0213ec27f87f519a622ba2b6c3b90a4115ae1a38baf0e9114b627184fd09f614b4449451d89fa15ac27d889319c615b425b851d0af30c54234456d89fa15ac27d8c39112515ae1de8ce28acf140427d889d0372222a2b0c7d910ce157e05686b48abb13f45bb455b893a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c222c3970d81044e2818bdb03fe05ec089443f872e1b1221cc691072e1d2a21ac6f11939109e26a8426886313d4054829b18ea2ee2062c4cb018904d627486130c2a17cc09a442d8746040c57543f988e63492174c50305d10f3e1d18a6c824f314420b40b7816e092409380b085ab13ec16a4127837a049c12143bf866e337c4be40b3817602cc62843b987363492180c29b1c690b562398be285830c0436140dd81ba0b02080c4d905a9035624e80d4802f005c080432389820c8a1c4c4c70f8509b627d8c44826b130c09a4137873609b2024c049026d03ee27d80fa81ab13fc06a436f8d4e0e5c3f643699272026c4a84355801234942ad8904869738c446e433f867624ca19ccccb18f6302c141412382461c8218fc0a70d8d0ba669382e9062f0e5c45a430187261b1217ccad50d910bde353839d0fd10bb6365839d11790ba62808342858f0a9c20d41b19af206c2159ca9d15462a7c56b42ab9b4222e213bc2771171032606483b1125d0a8e26582668513200c3f7427d8d9e0e74460427b8e4e0e6c3454277873a1b1a115c721073a1a2a113c4730e5908860a88bda803b0e7c25b801c83e30e9467541e98f0211cc43941a1899a03161d28c4c81832afc5418a8105b22a22057c8f9020d029e1cb88d281271284253834480e711cc365405389c61e7a00ec4bb07720ba42b6400b84a229b2004c73d00e6002400e805300160bc46dd831b065a07c404980c506de0bec18b831d0aee03945858b2515a22cac0608b3080e700240578052801700740298bed040e00740058053803a002402983a50a8e01cc0538083067603c605887b081a309dc1f14073801e0ab4039827c819f0e5c46a40a78012019c14440738a8e132c20a84bb096e089a033c4e519c22a941f78b1480a7139c0048029003a019c03981a10e76034426880a70936033c0bb81e301e20a6c536839f00a503c60338009014e033c0c5849308ee01cc0d080830346105425b8c510ff6031458c40cf803a0024053849308ee019c03981a10106068c20b84b7063a1fec129807d045a033c06b83e4814f0cac00e407384420022033c009014e00242738029123a0b1c1f880d10342019c14d807281a31474228844515aa1a52039c4f91c16387c18f80731b7a18ec19880ad0d4211cc36b4067801200742738029123a0b1c06883f10592068420d81770aae019c06b80f080cf002400e891d03420b1c1fa81a300fa094c195806681e318dc28e8e3901e236f42af863a81a30fd40d184b7045608b406881598656126a068c275040d029e00c8013031a10ba039c4c101a2184c2768c530946134c7328b8110390076053800900e600741f88c1f05561df45f2876c803b029c00e800900e605d4178825101fe348c194849a81e3134471c8d831b79037e117815908a503462ca85ef069618ea053c00900e600740538417097609fa053c41b00da0a8a00ec0730012007402cc2a706d20aca00ec00900e636bc068833f09960ca419c81771c16016427686130c2216545b480a70536104c13d82f1018a0f3c3b782f9015210c406f849908ee007417640df849207746918511014a16c2053c0d1067e002403983391c1601646598c010996105425d84b701be03c417880c5014e08b41298249047607a40fd84ed0c3a16bc13482ea81e30ca41038b4306aa126202cc33f001201cc06883391c1605dc0b08daf00b20a6c17b82f1018a03c405482f885ef0a6c0bb832904f7081c24c848506010166194841504f601640c582f7040e0c6c24c4339801201cc6d780d1067e106c20b806d05360aac61384b718a2068c062822d04a6382c1fc84ed0492184c308861d03da16545b485af03f60f3c1c483bf04d2146442442ed85da1ffa17cc4ed0c2616541a58d830fd1037e07180df05f10c0627686130b3236bc19c84a7095e0c0470f43f989da184c2ca8009082e30f462880c5079e18ec71c86f31c3d0f3e68a834b173202a421888011b8a1b521dfc90b088e1cda1c4c8ff088e1cca068c009067e01cc0f880d080a70e241998331100212bc199833100a61b521c4cc57068909ee13d80c518a10d5618d82f6867f01cc0578008867336bc18f8e6505da1ffc0dd85ca863f314c71c86131a1e18ea180c20d1b790b1e20a8c17082d0ace2a3841509760fd41aa407380e60a261448713088e21c2144c451088a1caa13ec41b082e0ab4628427b896e08aa079c55701e508ae0f8822a84530ecc3a441a18ec61f22039c00919c22a9402083ef09ca088471781a100e508866368734842f0e9426680b702b60d9c298824b189a1edc09942158e9214945d641658b86257209ec33f071d034612e8247045e04f413e822501a20ca42b282fa80170cb40af81570aee0c74005415782be183a004c00902ae05920d8c42d128d059647284470e51055e21f844d0e55037613d833904f6171c38c4009801208bc272825d018603741238e2282ab12ec1c3412387321c9a08ec0ef042e03da04bc93117e101ce266833b19390026004807306522df2040c481092501ce03980091b361224163831e80e70ca400440679b8e1fea02bc0e901a208aa028c1990df9010e17687f8803b1ebc535400b879e124a004c00b090e047423b8009075a1f12004c00b090e047423b800900a21334272801d0f8a1fec04b8253066e) (ReplayFast.packedGroup 6 0x69e028879505a613340048bd10c2613e426082e103e2069a170c1470fe205ec1178af485a70144394800901be2f44309859909a213e413b84eb08b61fc4363817b1ac509fe70087c0844f08ac2b642159cf21fa20d5cc2905ed069e70185ee83332dc43b541478aee1ca2070c8d308ea1e42043c251079d01465528051010e038420b84bb024f09fc17840e180a2132c61e8266810f1cf4304805080d7021c03540cf876e0c1415a40c988ee255a028c73d00a1031630e85af0c3617b446f8839042a1b2a028c051058e30f43078009018a032446780cf053610640d383f311c623c443b82bf05a60d6446d40cf9c1613a430d85ed119e18742d786190bf616fc30984c111ea238c478883d0ce219cc367887705aa0fb417082bf084e1d245d68d5908520b8c0a381ab0afd032602883a5018a002470584e90c3217ec1638c3d0996313473280e1019221e447a87f9019e362a070c419097614fa064c051055a0e941a28126818b031417483f307ea12dc61e80e10012382c27486110bae014416381a3044e0d6418b82530332182c67f84790191089e07080c5187a382c02882ad044d0ba60708c3d1c16014420c8c11018a089e02882a509f2002427486110bae2da430c85fb058e09245fd81bd00362dac2508199044e026c24342279186232430088c4818b014406280e083330bac43940e18c1e30f40048e0b09d218742d786190bf6014416382e9082e0fd41f9835501c20be4113819906b302c42a142f989d218442eb86190bf60ab462882f9120606641c8834485f32dac17c435587e60fd425d80f085f307a417c82ea844f1e8c11382f90f3208843654345820a0efa17cc4730f1e35543cb42eb91da235c3dd88ca85d3382c1ac8838852324d43bd419989f2128448140938af60ba2028c4cb00a2024c03681a309c609241318e4b1b1e31341c083168127382c004860f012613a430d85ed03320bac45988c1116e08a435f41999c16002404984e90c2616546d781991cfa2e620ccc6170fd5024e02882490836002470584e90c26132c2a284e705d2165414d8093116a230404d88b2812734545cc88010bee1b52028c051121a024c0288c3d09ce0dcc004860f033236bc27184ef1a4a0a4430d84fb142e16bc2f687f50f3205ec3aa8711042a1a5a0cccdaf0331024e028857b09ce0ba461e800903320d5469284fd09f6203c6b0890480a3106c14d860f012630f400480508127024c30782ed840e2fb2049cc3d01260d143078daf04a6002417685cb1a490bb6277861d0b5e36bc31d8dbd0bee089c175896d0d3d024e1a28c3d0012132c705809308320be42a2839f046e2baa049c60f187a0d1400484cb0536382c12984471b6215141cf809309d208dc1978613071616541d682ed19fe09f21a2c3450835024e7058447073e024a17cc87909ce0ba42cf8903033318ec6de85f700e5014627786130c3a16642ca85af00a20be431d8dbd0b4a06642578e550d3d0d1620b84cb096e2f9c01a8e0b1c9e0a6c00481a310ae170c274853900a10bb62d2834512061dcc2cf40938126140c28082ed04f9024e70584e90c26165421584ff01261dca215ce0b09d2184c2ca842a888f13a4309859509ce21e4174844709d510ae2cf82ed0a82187c31d405180a210aa17ccdaf120610ac04982f88c3f2e6430bcdc50d81150635387e90a821faa140c24f045e0a02059c4bb01662b1a307c25d0c1d05e625d8178890732546db8cb70905183e552822f082e01b40d1807c818708bc061460989ce00a2241cd6b0449114e0af845281c307a4241403181c200c2300c47916a117de0568cc91a7a13a2113c2270dd5172e48184fb11e9171e603803b0055120e04e85bd1a4910ae115809308550146281872117320144346438789fa236a18bc48319e50be642487ab0da6088448842ed97a218445b484d112060c5c17682f916aa0e1a223c4470c7634543c845c387ea068c38b45a58a060d1431d459f84fa3994275457788ea1baa2b6c4f917a2184c39487c10dd51596628848e80e701cc34f452786220c3c29341d583aa1f3c4b6455f86260c6c236455b87321e32299c6cd072e2362298c17d0841149625d8468870b05441c244478c7611cc68a88d685cb111c172452189862fa201bcc07006e00aa18bc4eb1a4e0c5a28fc00711d5058e00d830702c5146626a84d3126d145624f842089c30ccc47e44b988ea1e4a253cda311e5126627c84fd12c10a6623a877a826712e425b8298806300c40738132821b13e428a40c98192043222dc8b908ea1e32223c447122a0a7c4744447853e22fa222c39b11a110862618b8285bb2f744aa42d9862a11b2064c0c912b60ebc4a0410d819225aa05cc74f021a02e41d789448223044453142b395b2304c13ac27505660b6416d8a9685672a4416e8b5c834f0fd420c41118222069c15942df981211aa13acb45167e0b7c54241c584ea0714210442b92061d02204c44708120b44222428f83ba2e4213cc4e104f210ac45040c181820a3a223ca8f14ee116c54c444596b62d2c22d8b1c819f148422380cf088a12646aa83970d9d111622288c2819f033c36444a18a060b041dc839711a1126646d848790d612066aa88d486b320f441788251aaa20da18bc3170d7d064e1d2835916060c640c9444b8d3e0e5c3c8444789aa)) (q (ReplayFast.packedGroup 6 0xdbe1f88c9503862f042428d9b19590d960c78a1b06b71bd41ad88191c4e1dd21adc75d10321f2a1accca3040b16542cc8ac102df0e74203412b848e0704102812b007205bc3b743558012117a1a8c253079e00e21a1c35b15a50c7e0c5818900350c260c58c2285bb002411341b185ba06c449e428186520a02180c18f09960904484817485f3040c5c442eb83023062174c4c71b810b760d882dc83ab07fc0ea42e1820e202a0cec82b108e216c431884f033a2192160c4b702f10a7e15380b3082903161d880c4842305ec108429989fa0e1214bc337099a37fc5bf429585ca0abc57d4281890a124a13ec69908861b9a13dc48309ca170213bc0ad0e7d09563d480ad0d4508ae0bf8d8484070ecc26c84f91b1216ec29d41f189f236220edc295061100fe1d480bb007e2b1a0dcc0bb05522b1a0d5c4f90c59067626b82bf076617320ccc55b0f25064e6ff801c83070b041708444828f36143fa41358802046e0c780de822f11d429840c9876203241bd411385361032085c4c308ea06045b740cf88720e6c34740c9821631ea062c3b30da9024e14f8d14810b0d940c94077838204da029ce0109d5007606f8051003a20d4363805311ba0544701800900ee23ac46381b918960eb40ce40778012037c028801d106a1b1c02988dd09a2356408b879503fe1ca2029c01d00a2014c13b831f00ee0074028805304ee0c7c0048bd10c222da4042809311cd02160298051003a037c41a87f10d8e00245e8861d0b5e184c2c684290f2a044c394405380a200743f88051003a021402988ea810b014400e86c70012240c5e886130c2216642f08b69118e16cc45c84cd074a02140aa8795018a084c0bd8146818b014405480cf0f62234c19784bb076a394406483788127162413b831f066e13346f388e507f6327c0784077884623aa021c6110c3a2da42d786310a2d0076021801d00ee024c5b8811b04f62dc4004813505d60a6c05485431be6031208dc009003a024c2078077008600dc1ac8793073604d4175829b0152150c08d409380ee00740048e0112061fe42718263186a1fd427d809280ef007400480df00a211c40c18db311be20e43658077022f054412484d117a20c946ac861304a607ec2b78cf303da03e408b4183808611d428180df003a0024028803707ee0d6414c84b902a2076c3c740c5801213ac26a872281271bb43f5407791ea138c46580c51a0d007602183a5099a00240288077012602140cc840f0306138c00e8df31a4a3134225418380121b3c47a84fb1a4a0e5c0c188da833300243fa87f909f606aa049c07700860024049803703320dac3fc41ab89c600743f5836f0b2d066620781ab09c6007408dc78f09aa0e02049c051006e0fda03bc043074a1334004805100ee02144818093081e068408d418386ce0e942668009066e336c5b584f506a202a414d84351a2e30ac476411b8012240c61486ea81270024268836f0fea32a414d8198810b31346d94077801213440218077006e02141b38354810b00241748337074a13341b38b6b06a210d4180407780860f0400480df0a0611d4049803706920a641b38077010a052c028814702fe30c40138aac810b2f4430e85af0c222da430985990ade0c94138825503f6021466d87b10f1e07c43c84085815230c4109811b0306021410141f189763644728847708d1024e004803706b1010e00480931b5e010c0f8822b09f611c4692422b85f21b2a0f8c6a70fea1fbc27d84710771010e0f8836b008507c60498daf03e1024e273822b0502024c13e428184560a0400484e7052e109c36786cb0af613ec2388342884f109c5b882eb015a1c82213c47105f322f42d988ca852f1fa43fa84fb08e20a5a115c28100120be4281822b05ed0be65e886130b2a166448184710fea22f420386ca8503002414082f7081e055417c4281801201440f8815507ee0d64140840f05d602b43c6428185021bea1acc3590d4d05566038c69001e041c03a876f076e0c140aa43f786d6147a14bc2970fd507c600480df00a213444818bd108ea18742d783f7084e10a40a381f10ed510a64208dd5103d101e0568213080e34ea213c82d0faa02b4618870887ef037c358869f1082207c1f6c253079f07ec29b401d899a0cdc00e84bc877f0fdc64e4281889a1dac1a48280826b130409a849f093a330a1c0c40f089615243c84359881e1a7a1aacbd10c2617cc174843118ed0c0617484f50ed60c043f9434988ea1daa1a2c0ad05d50be63c6839d0d3d0bae1a4849d09522ee2174cbd11206184c225816b06dd0b8e20084a685c30e4c21f42d3872a163a0e7c503039d08461ce821084bf097c2458527186d037e29180de850305f41134037980e171c01b800f0a8609fe0838c6881bf365406f422b96e208ac48141a7840a0a0206fc051034e037c13f851f0012103c5b886f684ff037c3fc422781aa145427541ab881e1e7206fc1a701be06ac1de800908be13343c982471b6e03e428683a10f2230b43c741ab81be069c3b581ab0aaa00245e8861309f209fa0d5c0df099a0e945d081a701be1dac0048bd10c2617cc27c86fb08221f0414d836f03330d9c27a40df834e014406f8009044e06ac22f819903e3116c61880ad0d3d06ae0d5800917a2184c27c87c10ed5069e02888eb00a21e540d3808b05a5) (q (ReplayFast.packedGroup 6 0x103c130847702821fd427786130ab220fc0db8c94839b06a43f741cb839605dc084801c839700242078475044e0e6c3f741bf8d9a20ec0a888e0835b0ffc0df876c834b2dec00d4005800a278208bc3e90886045a0cfcb53161e06b454540c59b4a237a04bc183001213040cf8bd10c2603140d2890308e6025a0d2c5fd0f71067e43c80090eb20fe42b440c5818a0ecc1d88c0305aa249a0c6c5050a4216845e1417984a237b20afc7f500122aaa0adc3b105a505662388e108287089400e41258b3a11d4175412180fa390a088c395024903de1cd81cb039a38da077c00f10dd039e5e68106819b1444065c1dd0e8901e614f802880eb00f4014406d94a601061688a4c807b0a9c60f40138eea1ea40cb80cc801f0cac007839f00da0edc1f14011815a0332007c0e70022003c1b384b7082a0a6c2678c6d04de1cd42718013001213bc30986190b2a17ec01e8d1510ce230445d88bd1aaa22ca01ec8db10d6230c24088d68027132c00784b7082e00441b380e7082a393c068818d05720dc414d81770fee1b340a188be801f003c008836701ce31b426584bc801f0fbc1fa81a301ce0044007815b007a004c0208367085e05dc2658be702420dc45d5818d10ae094c11b8d8f02b2313468981fb07ae0304412847710d2136c31e88b10aa21f9a020c367085e132c0c6858b049a312201ec01101c6032c26583ef02f1004e008836701ce003c1fa83f318da2fd400d400f84de01b40ad801107ea003c009841b031600f41f781a3129e01045d5806d04de2e4c28585e6808335ac07682e1046e212a009c4cb048200441b883ef0082014401d83f301ce0d9c3d9812107ea056c036807501da35ac00940758082014401d83f301ce00441b387b3001e0fbc636837102b62eac03684cb06560f8c10e81210d9a01d408840138346057a008c07901a212dc278807901a22eac073801307de0b2403683e1074a0e9c0ad801100a2106c61387b301de03dc6b5821b02bf0444366401180f22eac03683e10a16003c00883a704de062c17040d1920e105a03cc0e7175601b41f083a5074e056c26580d1082a0ac403c80ef01ee087c5b640d180da039c0ad8bab07c20e9c1d2842f096e0fcc27883ef0592104c31b80d082b7039c5d5806d0996056c20b841b096e00d42798be682b7155c073cbab00da376a068c86910ea1f6435a85b310cd02be103830f093501b6265806d07ba0f6424d80af189a081a057c06d07ba126c1ec83d309960342036c06d07aa2df2036c06b062201ac1ed84cb01ce02bc139806d092a078c10340e789962de2035c06b092502be0ad826f0a160f7c196819f00da132c6268b91015e0912036c06d06e231fa036c32b092607cc195815f04b201ac07380e909963134103806d00a22a940d181a483e70c742e9419f833e07ca12ac3f3083107ce18581f28223044412a8a70834b0694397401f957217a400f426f84de121424a426f9b3630f41f8846f03ba1ef212cc3d907a201aa12ac8ef0e8e0afc38e41ab880a1d7c3e6817b1035054e1ce85f6827321944b881510dd1043626c83b3066213e42628d890a9e06ac315810d0a7604e404785dd03f2008c1af409182a602441e6422582ee0b72107c6d9057e1af20eac4bb08260d5a0d7c3b510a506661d3801c828f059c0a34163977e17243124123939a143208fc11f0246058c0bd828882c7047c0cc8163024637846d785030496040c4ae824304a606dc0ea41a98012103a0cccde1079636ba08fcdaf023e06640d4892b1bc23a544ae81af04a633fc1d68d5083d3040c63441a9801224aa0b1c929106505160c4818b0ac9047e0cc8daf07223202072c3a51591036618e82d8819b131410740c7820a058a051c11f170d01c60f48bd480d7033405183e500e201ac18d800901b22d7c5a980c7068621a206cc009159d03361ef806b074e01c400e85570a7a033402082b2819b01ac1ef83a700e200742ab8274814714f41ef83a700d61582038cbb30fee14f41ef83a7019a14f445f83df073e236403880a30baa332a066c8bf015a1b32051c1771a1101c60388bb311d22ecc3fb853d00d601c45d988750e5e113c0bf829480e331fc0358070812b1cbc3fb817b0f3501c620d8b3706362b6443a406b87ca0f7c1d38255184e057c035801d0a1601c415d8bed040e0bec0728489192630943978b3315e206a4585407187ca057c17683e507be0e9c12a8c2700d60074285831b09120bec61280e519261cbc5948b0903522bba035c3e500d613dc072831b05f501ae1f2815f17da0f7c1d3839f0a1614f417383c100e207ec165814908ee081c67c81c706360bec0a280e501b2033403580090916122411286390582094c6c380a317ea133c07c883b04de18f42d4856f012901ae5978acb00d62ad212ac31b05e507de03e8174832f09543ba40958dd2065c411407d812a01f412e830504f5025664a807d08ca119c5e0836f031e05040e181b71b6e0974118845704ca0f2c2aa8adb06260c5418581fb01be339424c835b012a0de41c081f7160a2bfc12c8ae287032b7c57c8af704b30f1440a87c7021625920fbc1f90702181c2d1825903ee04e4570438183f211fc23e8513083a2bf40d1842515d10de6658811f141233aa03ecc9503862b0c0d1825d157608bc03e427b845e09ea180c301082d) (ReplayFast.packedGroup 6 0x57c3fa81771042085410b801c816321d403880cd10dd01c6007800b816221bc05b80710722002c2de8070816f010c03881750b7901c643a8043016e130404e8071043d02de058886f0086007a058c8750086087c3098401098202741a985ef023e022c2de404390ea02c405b80bd00fa0304260821f0c2a0274065852f09a21294420825300862092066cc290e25032e3c083911b021472060c0b1030902f643a80b1017a02dc10f861116d21e040c2886d1082036c0f4825310e20d3c43540bd816e1e0415c84b30edd02de10f8613001221bc0b587d8816321d410f861d0b5e02c41b5800f00521c4c35a886d06de088441240b186d600a400788750efa1e0c3c5869d07360dbc3bc852d10d100461ce8010814b318426e40a1843e184c08f809f898217bc27f84fb05261fd2041c4fd0ddd01ee5cd83c880bf0c0447d403b89f2252a01ac77d003f2eac01a801f082a105c39e800f099600ec02f8547051a2db46e18223043200a41b980bd01e5017e20b8d95001e132c18f805f171203fc05280a1013e16c4060405f8196105a01dc01f019a105a01ac01f082e092401a82f101fe032c1214035803e03446cd808305e200d4082813c806b007c62d8224803f12dc02f80b109960fbc25d801f00f633cc1788105062d007e39e83ef00be02c405b84b707e6132c25d807b006a321c00f4035862e0c24028401f9b2a0b241248083001e100447780ed0316106c703829b006a0ab401d819d06e607b40fd801f021e2b6419081f50d32083c0cf410f90d20ecc458401f96be2a542a5801e81db092407640b787e60fbc02f8249096e12ec04184cb00f602dc076ca7b045902de007818b0836014401a80b709e223bc44f875708921c5a05bc00f0316106c1568a668163017c679873d01fe0bc4643802880bf1cf412483f30976366c64380b100be0e3c082823b063e07ac613841a816312ec093802880bf132c626800f00be01641d5405f896e132c1f784bb00f61cf46ca8c87189a094c1f98d9b001e0b2405b8373021e0d343a2841b03f6076c0bb80cb0162017c40b80b904f2154400484091cb6216202fc52900bd02de6ca800f02c2132c62683f303b6047405b83aa8183155c0b080ec81631d1424881e30a8e016418d8557031211dc6ca800f09960c7c05881610a1a1eb41a680c1043a043a112c00f09960eac626421d84f21f1443a421b89fa306a083c181020d0796103849483c30a9412a41db8aae2cdc20d41d99b362b0a0d7c4e5035d074e2f9816b042a104437d41af845e04820c8c21f0c26002426085ef12060e1a02ec18f0039008e02e8022821b0174086416780ba154a006c05d001901fe02e807e828b06bc430410788ea059a069c0ad0426034c65c40df889e08aa063c2770e05028e05689790425018e00784a680c307040638c6880bf2c44477405d8436017430984ed09a619a474b821b00ba184c62984ed09aa19e202ec657020e17842cc858d00be018c02e80610322028c06f81770426083405484af0a8619540ec81450cc5037e0c8821b0b1a017403080de8147064410d81070b1a017403080a301bf014433382870ca9028e14d817703a6199c2b780df0146086c273800f06d6199403a8c2f0c81074e10d8599041a12b42f9800908190646083824916ae037c083821b0492198433181cb03361992083c1070cbd0516281837e820f041c031805f0bc2011c2b780df00ba198c32b82b703d21902083c107044a19540bb858d0146017403081d303fe192a083c6670b1a028c02e80610caa0a1c66e864681bf19ac06f821b0012041c61940df8436028c06f805f0e7a1a1c62986130bc215bc34184cb0012018c028800f0cfe3164617867b0c86040c4ae801704ce2b7410c814481bf086c00480df020f180c30a84ee81bf1cf406f86690cce086c272800900c6017403084cb154a041c0ed8b1f156e07845c8410787de034455284cb04361394004806300c2123c6cd816d163d037e031806108c219ca051c0df0436079400481070146196c10e8c5303221a1a0f2c07d0cb5041e051865b0436314c06f81070cb206460f2823881bf086c0518c530012037c32d81910d09041e0bf81810436028c629865b0ca6097c32240df8146086c1228107001e037c051821b18a6086c02f867d0d0230b433c4245801e037c10d805f0c9e1944616864c847336ac334419183ca0bf433440df8cb6086c06f8009032236540c7419180c601742658e6f1802366c55b41079d2e0c9c33440a38cb6184c11c80a31c1e15642b786671866017c02e83cb00fa190c3fa82b70ce9028e122806300ba01f464a8db704ba0644147818f179a33dc6cd89b10146041a122c0df043508e61b7821b046f0144113c25d192a091c1478d92844b014410d421f801213ba10ecaab190630ca10dcc870cdd07ce0e08c6910820e0c1298cd508d907761b88234839b1dac0f487ec839730b407c8c68828709440f4815b1061050615e85c480a7014c0a081cb0286002420786ae835310040c7405389a213e423a814300120d5402941438116047c23a85b702821fe408f845c828306a400481430282022c08f414188ea349427e87ed02821f5423a81cd09de050c69284fb0fea0e8c30e85af0c3617b411c83ad078e0c8465d81fb04d2094c145414388ea38040a141418012)))) (q (q (ReplayFast.packedGroup 6 0x2439e88c1117a21040e08253026e357435f81e90049024e10f86130b2a1cf406d800b0196009404980e1023e1fa446080c51ba5038600380c30039036e00e897b0196100401280db018b11c4003801d04a2087c39e84010062031447a83b105a622f2065c007003a094406540719b2a001a029c6110bae2da430985e11ca20ed403881f91775001e003805280e30cd40808bb5028238ca029c40100b9001e0388007049602dc39e840100a6047c00487ab08b6240a038c24b0b6a05d43a6836b043e185430980250012014c26080e100e2140c04d878e81c3086c3c94007868213040038009043e184c00e817701aa03841a482f70bdd038610f86130b2a1664004840f0d3e03760b7839d0689001e12581a901ba06641d18007004903761258080800f087c1a0811f0e7a0dd40c8800702b612e206dc73d004a06441558953072a30a439040d786da08d2069c0d3071238da069c503039e35942b88573174a16b410980f704e103460f48c690086009407c843b176e16a42d385e116d235ec302402180420bd400540cf8302049203cc73d00f1000600083be819b00042a240cb800233d2061c00105710306000848e817b000413340b7800215f2058c00107f5029e0008cea8147000464f409d80022de2040c0010a1901ee0e080d880e31fe40b5879c80db1f344b6875e8063010c0154025990e009439e88da804b2364012803100da087c30985f3001201c4555403191b201b401284730a1e06440e38457006205d40078217055500963c8806d08ae007c03d8471004901ee000803104822364287807b128e38c40c8407b80da236427c80310116047c0ac406d800201b40188267000200c403d806d11b2087c30984f90982090408f804101c217ba03dc0011c5600c2036c00100da2e34018406d8002236410f806d00620ae403d8855105a050c428407b806a235c0d6803104a2236400484d103820d44420407182fa1c92036c06d034e00c2036c8d9026a01b446980311b2a0102036c8d31b2a0a8c018405f80020902020c3f100bd00c602088d9046600c2020c6c300121fb4020801d02ee034c45a40418062010410f80090c2600740bb87ed0b3217cc21e820d015212b408980e4808300c40368031008200c40078031074a000400e80a702ee0a4c62680e080db003c406404b80023132020c00f0db500c66438031009620c2018c8d111b200c41b588db18a6186c2f681830d86054463888c2806300c436188d70802087c309825b05aa0092018c0410e7a01b4281839b006101b643c821f0c26096c2f788db001201b423886dd02a22fc403d406d843e186c2f686db02a231c4491404184b61aac03687f5101e087c30985ef008211c400f880c80db1aa40a8821f00120dac30e88db0b5e0c94138825310821dc40ff86fe8097012c468806d08ae365411888d9003a091c64a816d11f20b82036c7ed1b2a08c446c852311b6003c03e87bf06aa2542025c52311b6146c025823111b2148c46d852904a6030a025c3c10462236429188db00fa025c29482531b6e32546b581711a8901063fa84730ee100c636d8b71019d009622b8791003e234a002c1830e7a064402e824903061cf400e8177043e18445b486130be618540048005004a0314013809b0bc62d4422c88ca804f23ac55588f4804b0174012801c800b0074002802581ce31a2002c0fd11a5000600280011009001624d8001800a009c0004005804a001418d8a530922028a012c031000a132c264802501ba2b9a012c4b3096210dc0128ddc806300c418680050096009c00584cb09921334157827506e60f0402080018002210a020ca5d02c62932018c0050016132c26682af009600c403640278996071c0c78026806300c460a899680630b3c16b8994804f009c0e38031000a002c0208a5d136e2e8c5e589a10a9a01c2020c0050016132c264800906b626ac5098ba30b5500c601381c7006212441868ddc8063001400584cb09920c3406e8a53136e2e8c3db80411341009e0e3800509961324013830d040e12446ee80dd02360272013c1c70062020428384cb0a12133450d809d03a21cf40d58a3f1c7232c408f83e714060f040718187004e048a040c005099612cc25884c901ba02040b88e2e8147002c26584cd14ba0b3452c4031800a132c26682af0146001426584b3099213341728031003a02c4189846f000a132c26484cd05ca071c6d980090e7a12d410f861303a60d1c69283c3055500c6002800b05a2071c28384cb0a12132426682e5003a02dc0e48a150062262a05bc5070a1228bc018898e8163283c0e48a2c814728340e48a2a800b0a0400280b1000a0304283815709920004265835d016e02f425885870652028c249875712ca122422188ee8183000410340b180020272002c2cb0a0e14240048a3f016203ac07480e301ae280c4d080050245028e2658001031e13241ad897f099a028c060893b100e24042b387b481830ecc5d58a18814713242668945104624840518970817b133408f84cb099212fc37186df0db209f401d8e970dd102de000850702ae05d2058c00914bd027626584c906c901c616d8a4c8017321c005404380de31a43b780ff1811002e43a8043001601c407784c1013a100410f861306a617ba038c8750086002c004807110de087c30985f30162) (q (ReplayFast.packedGroup 6 0x1433b40e9800a201a073c00510b5039600288be81c700143cd40e1800a1fda06ec0051199036e002883a81b3001447040d5800a19b2065c0050d31032600286cc818b001436f40b7800a1a8a057c0050ff902860028756813f00143b4409b800a1ea204bc0050f8d024e002877e812300143e9408f800a2192043c00511ed0206002894480ff00144b84079800a2482039c005104501c600286b280db00143744061800a1cba02ec0050f690166002874680a700143ba4051800a1ab2027c0050e05013600286d88073001439f4027800a1b4200ec005094d002600288f2800f0cdc01240058e7a007400280090efa0102002c009049602dc10f86130bc2002400e807d004e001402680070746040c4ae825300720eb4182838a800f001c002801d0012009c10f86130bc2013403e81b10072094c4ac80f900a20aa472e4007800a00740048027043e184c2f0804d000e070c03e81b10072094c4ac80f9067e014201cc21f0c3a16bc00285290071001e10f861d0b5e184c2f08005003a01f401380090496001c121823d01f203fc0818253004a014c23b846b08da0b7c25d82ff0372011c3d2896d105901360f481c118d2009407c80ff090a1dbc2b5846d097606e417f834b008e0df448b83b1116d009e0048109003a001c002800b08a2009c10f86190b0601640e381e9038200c40218177087607ec0d981b5009e0134061845701b206c459081691579016600e807d03ca121400e4053843e18742d780050ff600e60368860804f1824004c053006a0074004848d00a5002600e80530256016400280090072009c3728153122d00e610f861d000a007402981c10492009c3728861026e066c4b34027803a014c42082530492070410f861d0b5e18445b48005004e14643fd852908ee118c01c81fb04d221340a281f30101016600287f1003a1df4029c05d12320072028c025023e06c41bd8c3b09c1009e0ec801d803a08dc029805100e2007400f80271b7a1e8c4af80ad00e5009e00e801f00a6014410f873d00e20a4431d80590016018473287a30a06186c2f68097004a1d2401386c080ef23e425b83f503aa0a5c28582e080a701c400e801f02e90146273873d00e20074003805100a6087c3098599001213040c885ef1206021c03b405380f2047a028c071003a007c0288177014201fc029818280ff087c04f861280ef12a427d87d11caa06ea038c00f0039018600e801f003a01446ff8be5192a014e057841e804f18445b486130bc201c4029401d804e007402e40278e7a018400e8005004e1b840048bd10c3617b403b896312720ecc3a48d9510bd01de00e8005004e1b840048bd10342244c1ce8249019a0da2038c3b51c6611647284027804e00245e886130b32007400282490096066c1c8819902ee1fc414982131b3e02b46fc4027800a23740138d9500122f4430d85ed000a01c41d98749106901c600288c6804f00746cf801d001200147018902803b00741d3804b0179007639e8175000a087c308801d16d20184013802512ba0e8c081825318d63a22030c00511d5009e12880050136231a00ec11f0e9a0d2a003c73d004e001c1e0806102ea007426087670dee1a6c16a8613043d018600e836b0e61009e013877d00c1007601380350039018600f8026803b001c0388c530c26184430d85950bc22da42f6801d004a0ec419c82830b9e2d4463d85290ac604fc0fc808f0c9201fa00ec02700a2018434583a302060072038c061004e139c34580790e4101862688027000e0e6c0288177043e184c30d85990bc21bec2f68dc51b06083439084af00c2032401240619b362eac15a4007800e009e0028728803b092c0988c0c800f003c393400580ee001c002873d0492009c00e8009043e05dc30985f31556066c038883d105e20e441984031081009e03b8b9f000d001639e8005001201dc0038249033601dc2008007119e238c26a84e90c2617cc30a861d00c200943a6801d0d9e05dc09b81c1004d018600384c103960bbc10d400580ee001c124819b00c2002403b84011b36024429483ad056a022c002409180ee001c6cd8bd10c3617b430985e10be6094c67980f901222aac0bb808b0039024646588df17be0ecc0128749198a1b2a030c00900ee001c42082530a52182c23b8463034201840128d5d193101863a6819300c101de03b805f018a01dc004821f0c2617cc04981771556024445e40c580ee001c061821f0c26024c0bb80090be62aac03b80c50fea0246003840101210316004821f0c2617cc0bb8aab01aa001c20082050d9602461248c69019a039a03bc009043e184c2f9809302ee2aac03885950b321cf400380c500ee20f43ea8833107203740a186b080ef024c0bb8009043e184c2f980c50e7a2aac2ca8599000e01dc3fc88f501ba083436784a3008621041f6843a80ef024c062811f0196134404981770012087c30985f3018a2aac003861d0b5e186c2f685950b3201dc06e820d14ca1b2c31f86c504160824150829d1082024412985370ff609ac0f7814d02cd01de3f787f500ee1a9a065c177000e0944004821f0c2617cc55581c701961fbc3fa815b0399032e0038251043e184c30e85af0b32083421e84af01520594012809b0b0a0ec446240c580e2002410f86130be6024c0bb8aab000e20b445b821f0c3a) (ReplayFast.packedGroup 6 0x1e200dc4fd00d6029a00ac0150b022e5200cc08b12360006024808b0496001402f803f00021cf40128019024a036423a80bb098613f429785f5095603041d484fd0c5617b404180f9025a05241e44019808201a400280e1008e036a000c08b0092001423a805f02ea00fc00c80250e7a030400284c315860bfc2ae832f00010066093805f007e022c0ba8049000a11d4261824b0e7a009427e862b022e179400c80430082027c26b801b014a0a0a00dc05f00d2001402480e700461fba00cc01500320ffc00d404380be00fc00280490116009427e8175016a0ff403780430fdd01be19d83a90b25010e02f803f000a0124045802509fa1f0431a8475098618ac2f2817500e6010c1d8847708d20bfc71980e880d3017c04581f6807f047c0458175017200fa00dc01b03861c2c16f40498116038a01fc24b00ea001c01f83a9049601d403885350af239ea023c08b01c6008e011825300d1008e23a84c5004a13f41ca85050b4218a42c886230bbe1f042ec81810666092c0348bc501ea0334174820d029202340fe82a1053a02a405584a3041201bc12180f90112011c09d80490046059c1b080ea80df06dc11d8129050d01a60128395098a13f4045824b021208fc11e80f9036e01bc00284750302033408586230c520a8414e82010bbe1644023828703ae01a422b830280df022c48d40418116026c01284fd007202f402f804100de047c0028117024d01be39e80790116026c01284fd017a017c0208ac3023e22dc002832305fe0ec423a80af030214143b2855c804b01d402f806f011605d40428025011e0c74292407180e201ec047408b8e7a030c04580750496000c11f408b811603b60018cf2811703e40438035000a03641d880df0226022c04480e481bf000c420402580ea01bc01240d7803e0ba2069c073015a01b2068c0d101ae0ef407280d101a6035c05680e081a7057406880d7019103461de81dd001e3654092818f055e04741178aec818f031c06540cf803e0384066c4c30319002e002800b00c10306079807f075e020205cc39301b102c607080e3010e13e408340558b520152005c44f0015028e167800a813b0afc005402587160092047c38d00490216182802480f70c1c012407582060092038c33d004901be1d1802480d70e840124065873e0092031cc8700e9015e1cc810c80ab2f6c02740298e7a00a2021c2c301d100de07080d90192007c06d81350056034a019c5f10b5e00c65ed8060805713e4010c73d010d007e076810f0042048c19b80b1003e03c2010c0ed001e00140768123021e0cdc01081270056021402a829b0152038c06780e08057049c002800b088203b4093800507d2048c010810f0a06038c0708181081617e42d083671a5900861c8804a803f0cf4051401d816e0544049400d970a003200bc0e10302038a001c2531b2a00cc0018017001213ec00f8005098611c40258b9f0722018a00bc033002e12344a68127003a00ac659807b090a11b42af830501722c4200ec00304922d5c0018017008600dc3be82491c25000e01982531b2a008400e877d000a123400184ff01ca0384018806a800700743be80050066094c6ca800309f2015c09c8072803b002400f84fb003a000e6ca8249002e00840f381eb00ca07ec01980030492005c121802102f2012a010c2630066094c010877d1b2a05dc02b800501b6036404380e501c201ac0f4802507620342035c0db026a0d64064405789f212a408d8073011e166c0f4812a804336541298033003e03f400e8057002e0be4010405790ba047c0314021804a007c00e80fd0066047c00b8249048603e405c810106f616e4070400390ba047c12982430a0a2d8c07c857500e2000c08c40178042005c0ef823b00ae070400f8249025e36541298009072200740fd84fb013a038202bc1c1003e007426f800909f600cc1298d9500ad005e0e0800909f600cc1298d95003e137c00e801700af03b4031401780d6009402b823b049200841d18017025d01ae0e0801f0066015c005837501de001400480df01c1005e0e0801f037a08ec21683a3002e01bc0458e89034a03041578315063204ca02bc1c10012007c002847109be00cc6ca805701da002427d825300c7036c09a8bc480af0704004801f000a0fac23884df036e00cc045811f06520512019c32b04920334012805f0246003c002814700ae00cc0704057801e001424984890286049a019c4fd00c50086070874504c636540fd825300d605840a681c1090a25342318c690ede00c423681a301fe12dc604803306162ac418980570041053601a80051b2a002407e808b08e2047c04ec0f501b501ae124804b013a0f441ec806a80c7018c0bf8060828f0924066805f001e09fc5e6815480c7018c0a34145892e09b20a1c44300c1050605680c881bf037c030413f84ca002400f84df000a11c4045813d81da021c09a80d903e2037209cc17f013d04de0a880d2800b00144744063800a018a063c005018d04d600281be802700140094131800a065a095c0050271049e00288ee824b00141ad4095800a0252091c0050a65047600282e48237001424c4113800a0b8a05cc0050171043e00283ba820b00141bb4003800a000a080c005058903f60028be081ef001473140f3800a3892077c0051c5103b60028e0681d7))) (q (ReplayFast.packedGroup 5 0x36fc066820d005a0a14104800d017d002e02380128007004439e80030209001e39e801100060024003800b1266038c010800509f2007c00a80088017002c008873d000a000c000801f0161005e0008016803b004406d4017808e038c01084f9020a001400e8017019d007601080110e7a007c0028009003a052409a8455014602c200ec10509f2001426180110a0a16bc01880da80271cf404380130022036c27c801f020a00142618dfb00b213e400f8005098600246bf801580d6001c2c980e0802713e40828011003e001426180090126017405b8bc509b22b140a4853b012e0eb427940119b2a06bc6ca8011001200740098e61002a183200ec01100120b1c0f082c9024e037404e8095045e2bba00dc09d18b9004e00d80110012004c1538061055a105c61e83f50346016c3a281c510f9006e008800900260a9c01488f9032a005612380a7002a01aa009c0090836105460f80b300ed00460028127028600446ca8104802300246ca8125024e00141f485550036007c2104009802208bc0088009044e01f400840098022007400487ef0e7a01cc08f885d006e091c10180e880130074009800902f600446ca80970e7a024408f885d006e00ec02e4009803200446ca8a0b003a047c42e873d006e17bc31482e90c6a17fc011824700fa048400484e50081007622980108027013c0088d950e7a027c27c80370026003c068812500be035a009c03900b20cc4008873d013e13e442e8037023e02840b98203049e031a008c0e10032010c06d802b023e007442e873d006e004c0088079116e009c27c8be300910046008806d005e0312015c0e501c2003c002801d0e7a00dc015800109f2007c00e873d006e03340c08003002500ae008800100d9007606d80190536217439e8037003e010c072802b009600fc00e8035009a0ba409b817b0195013627c84a900ca027c108806c806b1cf401b802309f200d200ec73d012204c400e8b6100b900d600f8035009a015c036403f8e7a01cc028805309f22f8c0a880548057010c070800f024a007c01f803700560ba2032c4f90101012e3f7873d00fe13e40628097006e159c2198da7000901262d4815117b600e201bc01901c2011c082800f01c603dc01f807d006d011e6ca80438e7a000a01ac0ad026d00be02b804c8007000c0178035000a037c00484710986022c09e402f80ca012a001c0030a2206dc07680f9006a001406f800908e203f4261808b003e09240e3808701b6141429780fb0aea174423d80e1005e066c09f402f81aa032400f803f01ca044408a811905d200bc0a5814f0a5501066578126807f0504072402381a6) (q (ReplayFast.packedGroup 2 0xc00080090e7a03dc031803d00421cf4000800f0182037406c80c909b208a42f585db00ce006c093400381ba0004007801901c2036406484c705310006000804701c6001c00284c3003e000c01080dd076a007419a808309f2188c2eb84d9002e0d8c04c85df1c66002c12b80e1008a130c28285a10302) (ReplayFast.packedGroup 1 0x64380470022036c000800f0e7a021c07180030022037406c8135019200cc1144003804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20555 : (runProg 6 (evenMask 217) (s20555,get4 s20555 0) p20555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h102 h103 h107 h116 h118 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u39 := (R u103 Z1977 103)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5382 u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1196,(R Z6334 u44 44),Z1196,Z1196⟩,Z2560,Z3803⟩,⟨⟨(R u7 Z335 7),Z5670,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1658 u128 128),Z6856,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u120 Z2852 120),Z4671⟩,⟨⟨Z632,(R Z5759 u107 107),Z632,Z632⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z7561 u44 44),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,(R u62 Z3182 62),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z882,Z5954,Z882,Z882⟩,Z2325,Z3506,(R (R Z5247 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5414 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1384 91),Z6422,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2620,Z3868⟩,⟨⟨(R u65 Z424 65),Z5692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1732,Z6918,Z1732,Z1732⟩,(R u57 Z2940 57),(R Z4928 u107 107)⟩,⟨⟨Z683,Z5788,Z683,Z683⟩,⟨Z2030,(R Z7685 u116 116),Z2030,Z2030⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z5138 u38 38) u84 84) u102 102)⟩,⟨⟨(R u91 Z958 91),(R Z6022 u116 116),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u126 Z2380 126),Z3570,Z5269⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6566 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2669,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R Z515 u12 12),(R (R Z5716 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1788 u39 39),Z7055,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5810 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2136,(R Z7810 u116 116),Z2136,Z2136⟩,Z3353,(R Z5156 u84 84)⟩,⟨⟨(R u93 Z1058 93),Z6122,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2454,Z3658,Z5290⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5642,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1586 91),(R Z6710 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2745,(R (R (R Z4519 u38 38) u102 102) u107 107)⟩,⟨⟨(R u76 Z587 76),(R (R Z5736 u38 38) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1839 u44 44),Z7408,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z3055 121),Z5043⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5837,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z2213 u44 44),(R Z7852 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3425,(R Z5185 u84 84)⟩,⟨⟨Z1108,(R Z6226 u116 116),Z1108,Z1108⟩,(R Z2503 u128 128),Z3735,(R Z5357 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5389 u90 90) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1244 57),(R Z6362 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2581,Z3823⟩,⟨⟨(R u7 Z339 7),(R Z5675 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1689 65),Z6864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u103 Z2857 103) 120),(R Z4909 u84 84)⟩,⟨⟨Z652,Z5767,Z652,Z652⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z7590 u28 28),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u126 Z3206 126),(R (R (R Z5116 u38 38) u84 84) u102 102)⟩,⟨⟨Z897,Z5970,Z897,Z897⟩,(R Z2344 u125 125),Z3521,Z5254⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5594,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z6454 u28 28),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,Z2637,Z3876⟩,⟨⟨Z440,Z5697,Z440,Z440⟩,⟨Z1753,Z6933,Z1753,Z1753⟩,(R u57 Z2944 57),(R Z4944 u90 90)⟩,⟨⟨Z699,(R Z5794 u107 107),Z699,Z699⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z7752 u28 28) u116 116),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R Z3263 u125 125),(R (R (R Z5142 u38 38) u84 84) u102 102)⟩,⟨⟨Z974,Z6042,Z974,Z974⟩,(R u126 Z2393 126),Z3615,Z5275⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6610,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2676,(R (R (R Z4145 u38 38) u84 84) u102 102)⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7075,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z758,Z5818,Z758,Z758⟩,⟨Z2161,(R Z7817 u116 116),Z2161,Z2161⟩,Z3373,(R (R Z5164 u84 84) u107 107)⟩,⟨⟨Z1082,Z6150,Z1082,Z1082⟩,(R (R Z2477 u44 44) u64 64),Z3691,Z5297⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6727 u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4535 u38 38) u102 102)⟩,⟨⟨(R u76 Z591 76),(R (R Z5741 u38 38) u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1849,Z7498,Z1849,Z1849⟩,(R (R Z3092 u44 44) u64 64),Z5056⟩,⟨⟨(R u1 Z823 1),Z5845,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u76 Z2283 76),Z3443,(R Z5192 u84 84)⟩,⟨⟨(R Z1126 u118 118),Z6246,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u57 Z2509 57),Z3759,(R (R (R Z5363 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5395 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1312 u28 28),Z6378,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2586,Z3858⟩,⟨⟨(R u7 Z344 7),Z5681,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1700 65),(R Z6874 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2914 120),(R Z4914 u84 84)⟩,⟨⟨Z663,Z5773,Z663,Z663⟩,⟨(R u103 (R u71 Z2013 71) 103),Z7615,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3228,(R Z5123 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5990 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2348,Z3531,(R (R Z5260 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5600 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1427 91),(R Z6486 u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2658,Z3880⟩,⟨⟨(R u76 Z470 76),Z5707,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1760 u102 102),(R (R Z6997 u28 28) u44 44),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2949 121),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z703,(R Z5798 u107 107),Z703,Z703⟩,⟨(R u57 Z2086 57),(R (R Z7763 u28 28) u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324,(R (R (R Z5147 u38 38) u84 84) u102 102)⟩,⟨⟨Z986,Z6078,Z986,Z986⟩,Z2404,Z3620,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5625,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u126 Z1546 126),(R Z6638 u44 44),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2686,(R Z4163 u84 84)⟩,⟨⟨(R u76 Z579 76),(R (R Z5725 u38 38) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1822,(R (R Z7253 u28 28) u44 44),Z1822,Z1822⟩,(R u57 Z3019 57),Z5019⟩,⟨⟨Z774,Z5824,Z774,Z774⟩,⟨Z2183,(R Z7827 u44 44),Z2183,Z2183⟩,Z3382,(R Z5172 u84 84)⟩,⟨⟨Z1095,Z6174,Z1095,Z1095⟩,Z2484,Z3710,Z5309⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5658 u38 38) u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6764,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2777 62),(R (R Z4549 u38 38) u102 102)⟩,⟨⟨(R u76 Z595 76),(R (R Z5746 u38 38) u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1862,(R (R Z7527 u28 28) u44 44),Z1862,Z1862⟩,(R (R Z3118 u116 116) u128 128),(R Z5065 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5852,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u76 Z2287 76),Z3454,(R Z5200 u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z6278 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2538 121),Z3764,(R (R (R Z5367 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5406 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1374 91),Z6390,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R Z2611 u118 118),Z3862⟩,⟨⟨(R u1 Z398 1),Z5687,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,(R Z6883 u116 116),Z1706,Z1706⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z4919 u84 84)⟩,⟨⟨(R Z677 u30 30),Z5781,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z7631,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R Z3234 u64 64),(R Z5132 u84 84)⟩,⟨⟨(R Z938 u27 27),Z6006,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u62 Z2360 62),Z3564,(R (R Z5264 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5604 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1481 93),(R Z6550 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R Z2662 u116 116),Z3884⟩,⟨⟨(R u76 Z481 76),(R (R Z5711 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1764 u102 102),(R Z7031 u44 44),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u121 Z2956 121),Z4997⟩,⟨⟨(R u7 Z713 7),(R Z5803 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u121 Z2117 121),(R Z7799 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,(R Z5151 u84 84)⟩,⟨⟨(R Z1044 u29 29),Z6106,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2430,Z3647,Z5285⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5634,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z6674 u44 44),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,Z2722,(R Z4311 u90 90)⟩,⟨⟨(R u76 Z583 76),(R (R Z5730 u38 38) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1830,Z7300,Z1830,Z1830⟩,(R u57 Z3030 57),(R Z5027 u107 107)⟩,⟨⟨(R u76 Z796 76),Z5830,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2188,Z7831,Z2188,Z2188⟩,Z3388,(R Z5177 u84 84)⟩,⟨⟨(R Z1101 u30 30),(R Z6194 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2493,Z3718,(R (R (R Z5352 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5665,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1649,(R Z6829 u28 28),Z1649,Z1649⟩,Z2836,(R Z4619 u107 107)⟩,⟨⟨Z599,(R Z5753 u107 107),Z599,Z599⟩,⟨(R Z1868 u116 116),Z7536,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z866,Z5862,Z866,Z866⟩,Z2316,Z3471,Z5235⟩,⟨⟨(R u7 Z1149 7),(R Z6310 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2547 121),Z3783,(R (R (R Z5372 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5383 u90 90) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1205 u56 56),(R Z6342 u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2573,Z3805⟩,⟨⟨(R u7 Z336 7),(R Z5672 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),Z6858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2853 120),Z4679⟩,⟨⟨(R u93 Z635 93),Z5761,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z7562 u44 44) u116 116),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u62 Z3191 62),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z884,Z5958,Z884,Z884⟩,Z2330,Z3512,Z5251⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5417 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1386 91),(R Z6434 u44 44),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2623,Z3873⟩,⟨⟨(R u65 Z428 65),Z5693,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1741,Z6919,Z1741,Z1741⟩,(R u57 Z2941 57),Z4935⟩,⟨⟨Z685,(R Z5790 u107 107),Z685,Z685⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z7744 u28 28) u44 44),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6026,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u126 Z2384 126),Z3610,Z5270⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5612,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z6586 u44 44),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,Z2670,Z4107⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R Z5717 u38 38) u102 102) u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1790 u39 39),Z7061,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z5813 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2154,(R Z7812 u44 44),Z2154,Z2154⟩,Z3355,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u93 Z1067 93),(R Z6130 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2458,Z3661,Z5291⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5645,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6713,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,Z2758,(R (R Z4523 u38 38) u102 102)⟩,⟨⟨(R u76 Z588 76),(R (R Z5737 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1842 u44 44),Z7410,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u121 (R u91 Z3057 91) 121),Z5045⟩,⟨⟨Z811,Z5839,Z811,Z811⟩,Z2215,Z3427,(R Z5186 u84 84)⟩,⟨⟨Z1113,Z6234,Z1113,Z1113⟩,(R Z2504 u128 128),Z3737,(R Z5358 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5390 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1245 57),(R Z6363 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2582,Z3824⟩,⟨⟨(R u7 Z341 7),(R Z5676 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1692 65),(R Z6865 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u103 Z2859 103) 120),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨Z653,Z5769,Z653,Z653⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z7593 u28 28) u44 44),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u126 Z3209 126),(R Z5117 u84 84)⟩,⟨⟨Z909,Z5974,Z909,Z909⟩,(R Z2345 u125 125),Z3524,Z5257⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z6462,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,Z2652,Z3877⟩,⟨⟨Z450,Z5700,Z450,Z450⟩,⟨Z1754,Z6939,Z1754,Z1754⟩,(R u57 Z2945 57),(R Z4945 u90 90)⟩,⟨⟨Z700,(R Z5795 u107 107),Z700,Z700⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z7755 u28 28) u44 44),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z3318,(R (R (R Z5143 u38 38) u84 84) u102 102)⟩,⟨⟨Z976,Z6046,Z976,Z976⟩,(R Z2396 u102 102),Z3616,Z5276⟩⟩,⟨⟨⟨Z141,(R Z5617 u107 107),Z141,Z141⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6614 u44 44),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2680,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1818,(R (R Z7135 u28 28) u116 116),Z1818,Z1818⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨Z761,Z5819,Z761,Z761⟩,⟨(R Z2162 u44 44),(R Z7821 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3375,(R Z5165 u84 84)⟩,⟨⟨Z1088,(R Z6154 u44 44),Z1088,Z1088⟩,(R (R Z2479 u44 44) u64 64),Z3696,Z5301⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5655 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6732,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4539 u38 38) u102 102)⟩,⟨⟨(R u76 Z592 76),(R (R Z5742 u38 38) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1853,(R Z7512 u28 28),Z1853,Z1853⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z5062 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z840 65),Z5846,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u76 Z2284 76),Z3446,(R (R (R Z5197 u38 38) u90 90) u102 102)⟩,⟨⟨(R Z1127 u118 118),(R Z6254 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u57 Z2512 57),Z3760,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5396 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6382,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2596,Z3859⟩,⟨⟨Z387,Z5683,Z387,Z387⟩,⟨(R u65 Z1701 65),(R Z6876 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z4915 u84 84)⟩,⟨⟨Z667,Z5775,Z667,Z667⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z7627 u44 44),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3231,(R (R (R Z5127 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5994,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u62 Z2351 62),Z3534,(R (R Z5261 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5601 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6490,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,Z2659,Z3881⟩,⟨⟨Z473,(R (R (R Z5708 u38 38) u102 102) u107 107),Z473,Z473⟩,⟨(R Z1761 u102 102),(R Z6998 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2951 121),Z4989⟩,⟨⟨Z704,(R Z5800 u107 107),Z704,Z704⟩,⟨(R u57 Z2089 57),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R Z992 u28 28),Z6082,(R Z992 u28 28),(R Z992 u28 28)⟩,Z2407,Z3642,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5626,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1553,(R Z6646 u116 116),Z1553,Z1553⟩,(R Z2689 u56 56),(R Z4187 u84 84)⟩,⟨⟨(R u76 Z580 76),(R (R Z5726 u38 38) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1824,(R (R Z7288 u44 44) u116 116),Z1824,Z1824⟩,(R u57 Z3020 57),Z5020⟩,⟨⟨Z778,Z5826,Z778,Z778⟩,⟨Z2185,(R (R Z7828 u44 44) u116 116),Z2185,Z2185⟩,Z3384,(R Z5173 u84 84)⟩,⟨⟨(R Z1097 u30 30),Z6178,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2487,Z3713,Z5312⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5659 u38 38) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1635,(R Z6796 u28 28),Z1635,Z1635⟩,(R u62 Z2781 62),(R (R Z4551 u38 38) u102 102)⟩,⟨⟨(R u76 Z596 76),(R (R Z5748 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1865 u116 116),(R Z7528 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z3119 u116 116) u128 128),(R Z5066 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5855,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2289 u107 107),Z3456,(R Z5204 u90 90)⟩,⟨⟨(R u7 Z1143 7),Z6294,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2541 121),Z3776,(R (R (R Z5368 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5407 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u91 Z1375 91),(R Z6394 u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R Z2612 u116 116) u118 118),Z3863⟩,⟨⟨(R u1 Z404 1),Z5688,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z4920 u84 84)⟩,⟨⟨(R Z678 u30 30),Z5782,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z7665 u116 116),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R Z3235 u64 64),(R Z5133 u84 84)⟩,⟨⟨Z940,Z6010,Z940,Z940⟩,(R u62 Z2364 62),Z3566,(R (R Z5266 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5606 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1487 93),(R (R Z6554 u28 28) u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2663 u116 116),Z3885⟩,⟨⟨Z484,(R (R Z5712 u38 38) u102 102),Z484,Z484⟩,⟨Z1765,(R (R Z7032 u44 44) u116 116),Z1765,Z1765⟩,(R u121 Z2961 121),Z4998⟩,⟨⟨(R u7 Z714 7),(R Z5805 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2119 121),(R Z7801 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,(R Z5152 u84 84)⟩,⟨⟨Z1046,Z6110,Z1046,Z1046⟩,(R u103 Z2435 103),Z3649,Z5286⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5636,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1578 u27 27),Z6678,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2735,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨(R u76 Z584 76),(R (R Z5731 u38 38) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1831,(R (R Z7358 u28 28) u44 44),Z1831,Z1831⟩,(R u57 Z3032 57),Z5030⟩,⟨⟨(R u76 Z797 76),Z5831,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2207,(R Z7832 u116 116),Z2207,Z2207⟩,Z3390,(R Z5178 u84 84)⟩,⟨⟨(R Z1102 u30 30),Z6198,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2495,Z3719,(R (R Z5354 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5666,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1654 u128 128),(R (R Z6844 u28 28) u44 44),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2840,Z4635⟩,⟨⟨(R Z620 u29 29),(R Z5754 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1869 u116 116),(R Z7544 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102)⟩,⟨⟨Z875,Z5868,Z875,Z875⟩,Z2318,Z3489,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨Z1182,Z6314,Z1182,Z1182⟩,(R u121 Z2548 121),Z3789,(R Z5374 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5386 u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 Z1223 120),Z6350,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2576,Z3806⟩,⟨⟨(R u7 Z337 7),(R Z5673 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),(R Z6859 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R u103 Z2854 103) 120),Z4691⟩,⟨⟨(R u93 Z644 93),Z5764,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u103 Z1911 103),Z7565,(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z885,Z5962,Z885,Z885⟩,Z2334,Z3517,Z5252⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5587 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6442 u116 116),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,Z2632,Z3874⟩,⟨⟨(R u65 Z431 65),Z5694,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1746,Z6925,Z1746,Z1746⟩,(R u57 Z2942 57),(R Z4940 u90 90)⟩,⟨⟨Z687,(R Z5791 u107 107),Z687,Z687⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z7750 u28 28) u44 44),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z5140 u38 38) u84 84) u102 102)⟩,⟨⟨Z971,Z6030,Z971,Z971⟩,(R u126 Z2386 126),Z3613,Z5271⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z6594 u116 116),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,Z2674,(R Z4123 u84 84)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1791 u39 39),Z7068,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z5816 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2157 u44 44),(R (R Z7813 u44 44) u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3359,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6134,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2463,Z3668,Z5294⟩⟩,⟨⟨⟨Z247,Z5652,Z247,Z247⟩,⟨Z1606,Z6715,Z1606,Z1606⟩,Z2761,(R (R Z4527 u38 38) u102 102)⟩,⟨⟨(R u76 Z589 76),(R (R Z5738 u38 38) u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1845,(R (R Z7449 u28 28) u44 44),Z1845,Z1845⟩,(R u121 (R u91 Z3059 91) 121),Z5046⟩,⟨⟨(R u1 Z814 1),Z5841,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2279,Z3428,(R Z5188 u84 84)⟩,⟨⟨Z1114,Z6238,Z1114,Z1114⟩,(R Z2505 u128 128),Z3739,(R Z5361 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5391 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6370,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2584,Z3830⟩,⟨⟨(R u7 Z342 7),(R Z5679 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1694 65),(R Z6867 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2862,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z654,Z5770,Z654,Z654⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R Z7595 u28 28) u116 116),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z5121 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5978,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2346 u125 125),Z3528,(R (R Z5258 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5598 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6466,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2655,Z3878⟩,⟨⟨Z459,Z5701,Z459,Z459⟩,⟨Z1758,(R Z6955 u44 44),Z1758,Z1758⟩,(R u57 Z2946 57),(R Z4950 u90 90)⟩,⟨⟨Z701,(R Z5796 u107 107),Z701,Z701⟩,⟨(R u120 Z2073 120),(R Z7756 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3319,(R (R (R Z5144 u38 38) u84 84) u102 102)⟩,⟨⟨Z980,(R Z6062 u28 28),Z980,Z980⟩,Z2401,Z3618,(R Z5277 u107 107)⟩⟩,⟨⟨⟨Z157,(R Z5619 u107 107),Z157,Z157⟩,⟨(R u126 Z1541 126),(R Z6622 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2681,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1819,Z7149,Z1819,Z1819⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z768,Z5821,Z768,Z768⟩,⟨Z2173,(R Z7823 u44 44),Z2173,Z2173⟩,Z3378,(R Z5170 u84 84)⟩,⟨⟨Z1089,(R Z6162 u116 116),Z1089,Z1089⟩,(R (R Z2480 u44 44) u64 64),Z3707,Z5302⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5656 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6733,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4545 u38 38) u102 102)⟩,⟨⟨(R u76 Z593 76),(R (R Z5743 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1855,(R Z7523 u28 28),Z1855,Z1855⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5063 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5848,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2285,Z3449,(R Z5198 u90 90)⟩,⟨⟨(R Z1128 u118 118),Z6258,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u57 Z2518 57),Z3762,(R (R (R Z5365 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5401 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1372 91),(R Z6386 u44 44),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2607 u116 116) u118 118),Z3860⟩,⟨⟨(R u1 Z389 1),Z5685,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1703 65),(R Z6878 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z4916 u84 84)⟩,⟨⟨(R Z675 u30 30),Z5777,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z7628 u44 44) u116 116),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R Z3232 u64 64),(R Z5128 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5998,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u62 Z2354 62),Z3545,(R (R Z5262 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5602 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1439 76),(R Z6538 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2660 u116 116),Z3882⟩,⟨⟨(R u76 Z477 76),(R (R Z5709 u38 38) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1762,(R (R Z6999 u28 28) u116 116),Z1762,Z1762⟩,(R u121 Z2952 121),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u7 Z707 7),(R Z5801 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2095 57),(R Z7772 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3331,(R Z5149 u84 84)⟩,⟨⟨(R Z996 u28 28),(R Z6086 u44 44),(R Z996 u28 28),(R Z996 u28 28)⟩,Z2413,Z3644,(R Z5283 u107 107)⟩⟩,⟨⟨⟨Z164,Z5628,Z164,Z164⟩,⟨Z1562,Z6650,Z1562,Z1562⟩,(R Z2692 u56 56),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u76 Z581 76),(R (R Z5727 u38 38) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1825,Z7293,Z1825,Z1825⟩,(R u57 Z3021 57),(R Z5021 u107 107)⟩,⟨⟨(R Z779 u12 12),Z5827,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2186,(R Z7829 u44 44),Z2186,Z2186⟩,Z3385,(R Z5174 u84 84)⟩,⟨⟨(R Z1098 u30 30),Z6182,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2489,Z3715,(R (R (R Z5341 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5661 u38 38) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1637,(R Z6808 u28 28),Z1637,Z1637⟩,(R u62 Z2790 62),Z4575⟩,⟨⟨(R u76 Z597 76),(R (R Z5749 u38 38) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1866,(R (R Z7529 u28 28) u116 116),Z1866,Z1866⟩,(R Z3120 u128 128),(R Z5071 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5858,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2295,Z3458,(R Z5206 u90 90)⟩,⟨⟨(R u7 Z1145 7),Z6298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2542 121),Z3778,(R (R (R Z5369 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5411 u90 90),Z35,Z35⟩,⟨(R u91 Z1376 91),Z6398,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2613,Z3864⟩,⟨⟨(R u65 Z415 65),Z5689,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1720,Z6888,Z1720,Z1720⟩,(R u57 Z2938 57),Z4925⟩,⟨⟨Z680,Z5784,Z680,Z680⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z7671 u116 116),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3254,(R Z5136 u84 84)⟩,⟨⟨(R Z941 u27 27),(R Z6014 u44 44),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u62 Z2367 62),Z3568,(R (R Z5267 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5607 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z6558 u28 28),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,(R Z2664 u116 116),Z3886⟩,⟨⟨(R Z491 u90 90),(R (R Z5713 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1767,(R Z7034 u116 116),Z1767,Z1767⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),Z5000⟩,⟨⟨(R u7 Z716 7),(R Z5806 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2126 121),(R Z7806 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,(R Z5153 u84 84)⟩,⟨⟨(R u93 Z1054 93),Z6114,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u103 Z2441 103),Z3651,Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5637,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6682 u116 116),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,Z2741,Z4491⟩,⟨⟨(R u76 Z585 76),(R (R Z5732 u38 38) u102 102),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1834,(R (R Z7360 u28 28) u116 116),Z1834,Z1834⟩,(R u121 Z3045 121),Z5032⟩,⟨⟨Z800,Z5833,Z800,Z800⟩,⟨(R Z2210 u44 44),(R (R Z7844 u44 44) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3422,(R Z5181 u84 84)⟩,⟨⟨Z1103,Z6214,Z1103,Z1103⟩,Z2498,Z3722,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5667,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1655 u128 128),(R Z6845 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2848 u39 39) u56 56),Z4647⟩,⟨⟨Z621,(R Z5755 u107 107),Z621,Z621⟩,⟨(R Z1870 u116 116),Z7549,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨Z877,Z5871,Z877,Z877⟩,Z2319,Z3498,Z5243⟩,⟨⟨Z1184,Z6318,Z1184,Z1184⟩,(R u121 Z2550 121),Z3800,(R Z5380 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5388 u90 90) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z6354,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,Z2579,Z3822⟩,⟨⟨(R u7 Z338 7),(R Z5674 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),(R Z6861 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2856 120),Z4719⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5766,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1914,(R Z7578 u28 28),Z1914,Z1914⟩,(R u126 Z3205 126),(R Z5115 u84 84)⟩,⟨⟨Z887,Z5966,Z887,Z887⟩,(R Z2342 u125 125),Z3519,Z5253⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5592,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6446,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,Z2634,Z3875⟩,⟨⟨(R Z436 u89 89),Z5696,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1752,Z6932,Z1752,Z1752⟩,(R u57 Z2943 57),(R (R (R Z4941 u38 38) u90 90) u102 102)⟩,⟨⟨Z689,(R Z5792 u107 107),Z689,Z689⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7751 u28 28),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z5141 u38 38) u84 84) u102 102)⟩,⟨⟨Z973,Z6034,Z973,Z973⟩,(R u126 Z2390 126),Z3614,Z5273⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6602,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2675,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u103 Z1797 103),Z7069,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u7 Z725 7),Z5817,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2159 u44 44),(R Z7814 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3372,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨Z1076,Z6138,Z1076,Z1076⟩,(R (R Z2475 u44 44) u64 64),Z3689,Z5296⟩⟩,⟨⟨⟨Z268,(R (R Z5653 u38 38) u102 102),Z268,Z268⟩,⟨Z1614,Z6716,Z1614,Z1614⟩,Z2764,(R (R Z4531 u38 38) u102 102)⟩,⟨⟨(R u76 Z590 76),(R (R Z5739 u38 38) u102 102),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1848,(R Z7491 u28 28),Z1848,Z1848⟩,Z3071,Z5049⟩,⟨⟨(R u1 Z817 1),Z5842,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u76 Z2281 76),Z3441,(R Z5189 u84 84)⟩,⟨⟨(R Z1124 u118 118),Z6242,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2506 u128 128),Z3756,(R Z5362 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5393 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6374,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2585,Z3854⟩,⟨⟨(R u7 Z343 7),Z5680,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1695 65),(R Z6872 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u103 Z2868 103),(R Z4913 u84 84)⟩,⟨⟨Z657,Z5772,Z657,Z657⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z7614 u44 44),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3211,(R Z5122 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5982,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2347 u125 125),Z3530,(R (R (R Z5259 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z6478 u44 44),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,Z2657,Z3879⟩,⟨⟨(R u76 Z467 76),Z5703,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1759 u102 102),(R Z6967 u44 44),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2947 57),(R Z4951 u90 90)⟩,⟨⟨Z702,(R Z5797 u107 107),Z702,Z702⟩,⟨Z2083,(R (R Z7761 u28 28) u116 116),Z2083,Z2083⟩,Z3323,(R (R (R Z5146 u38 38) u84 84) u102 102)⟩,⟨⟨Z982,Z6070,Z982,Z982⟩,Z2402,Z3619,(R Z5278 u107 107)⟩⟩,⟨⟨⟨Z160,(R Z5623 u107 107),Z160,Z160⟩,⟨(R u126 Z1542 126),Z6634,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2682,(R Z4159 u84 84)⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1821,(R (R Z7168 u44 44) u116 116),Z1821,Z1821⟩,Z3018,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨Z772,Z5822,Z772,Z772⟩,⟨Z2175,(R Z7825 u116 116),Z2175,Z2175⟩,Z3380,(R Z5171 u84 84)⟩,⟨⟨Z1092,Z6166,Z1092,Z1092⟩,Z2482,Z3708,Z5308⟩⟩,⟨⟨⟨Z290,(R (R Z5657 u38 38) u102 102),Z290,Z290⟩,⟨(R (R Z1631 u28 28) u64 64),Z6757,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4547 u38 38) u102 102)⟩,⟨⟨(R u76 Z594 76),(R (R Z5745 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1859,(R Z7524 u28 28),Z1859,Z1859⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5849,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u76 Z2286 76),Z3452,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R u7 Z1139 7),Z6274,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2535 121),Z3763,(R (R (R Z5366 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5404 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1373 91),(R Z6387 u44 44),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2608 u116 116) u118 118),Z3861⟩,⟨⟨(R u1 Z392 1),Z5686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1704 65),(R (R Z6879 u44 44) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4917 u84 84)⟩,⟨⟨(R Z676 u30 30),Z5778,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z7630 u116 116),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R Z3233 u64 64),(R (R Z5129 u84 84) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6002,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u62 Z2358 62),Z3546,(R (R Z5263 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5603 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1476 93),(R Z6542 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R Z2661 u116 116),Z3883⟩,⟨⟨(R u76 Z479 76),(R (R Z5710 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1763 u102 102),(R Z7025 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2955 121),Z4996⟩,⟨⟨(R u7 Z710 7),(R Z5802 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z2115 121),Z7798,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3333,(R Z5150 u84 84)⟩,⟨⟨Z1023,(R Z6094 u116 116),Z1023,Z1023⟩,(R u103 Z2429 103),Z3645,(R Z5284 u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5630,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1563,(R Z6666 u116 116),Z1563,Z1563⟩,Z2719,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 Z582 76),(R (R Z5728 u38 38) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1828,Z7294,Z1828,Z1828⟩,(R u57 Z3029 57),(R Z5025 u107 107)⟩,⟨⟨(R Z780 u12 12),Z5828,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2187,(R Z7830 u116 116),Z2187,Z2187⟩,Z3386,(R Z5176 u84 84)⟩,⟨⟨(R Z1100 u30 30),Z6186,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2491,Z3716,(R Z5350 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5662 u38 38) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1646,(R Z6827 u116 116),Z1646,Z1646⟩,Z2825,(R Z4613 u107 107)⟩,⟨⟨(R u76 Z598 76),(R (R Z5752 u38 38) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1867 u116 116),Z7534,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3123 u116 116) u128 128),(R Z5072 u84 84)⟩,⟨⟨Z864,Z5859,Z864,Z864⟩,Z2310,Z3470,(R Z5207 u90 90)⟩,⟨⟨(R u7 Z1148 7),Z6302,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2544 121),Z3780,(R (R (R Z5371 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5413 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1377 91),(R Z6410 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2619,Z3866⟩,⟨⟨(R u65 Z418 65),Z5691,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,Z6894,Z1726,Z1726⟩,(R u57 Z2939 57),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨Z682,Z5785,Z682,Z682⟩,⟨(R u103 Z2024 103),(R Z7676 u116 116),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3256,(R Z5137 u84 84)⟩,⟨⟨(R Z943 u27 27),Z6018,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u126 Z2377 126),Z3569,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5609,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z6562 u28 28) u116 116),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,Z2668,(R (R Z4077 u38 38) u102 102)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5715 u38 38) u102 102),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1773,Z7054,Z1773,Z1773⟩,Z2965,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),(R Z5809 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2128 121),(R Z7808 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R Z5155 u84 84)⟩,⟨⟨Z1056,Z6118,Z1056,Z1056⟩,(R (R Z2450 u79 79) u107 107),Z3656,Z5288⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5639,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1583 93),(R (R Z6694 u44 44) u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2744,(R (R Z4515 u38 38) u102 102)⟩,⟨⟨(R u76 Z586 76),(R (R Z5734 u38 38) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1837,Z7402,Z1837,Z1837⟩,(R u121 (R u91 Z3048 91) 121),Z5040⟩,⟨⟨(R u76 Z803 76),Z5834,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z2212 u44 44),(R (R Z7849 u44 44) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3424,(R Z5182 u84 84)⟩,⟨⟨Z1105,(R Z6218 u44 44),Z1105,Z1105⟩,(R Z2501 u128 128),Z3733,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5668,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1656 u128 128),(R (R Z6846 u28 28) u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R (R Z2849 u39 39) u56 56),Z4659⟩,⟨⟨(R u93 Z631 93),(R Z5756 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1871,Z7560,Z1871,Z1871⟩,(R u62 Z3181 62),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z879,Z5899,Z879,Z879⟩,Z2320,Z3505,Z5245⟩,⟨⟨Z1193,Z6330,Z1193,Z1193⟩,(R u121 Z2551 121),Z3801,(R Z5381 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20555 ok20555)
