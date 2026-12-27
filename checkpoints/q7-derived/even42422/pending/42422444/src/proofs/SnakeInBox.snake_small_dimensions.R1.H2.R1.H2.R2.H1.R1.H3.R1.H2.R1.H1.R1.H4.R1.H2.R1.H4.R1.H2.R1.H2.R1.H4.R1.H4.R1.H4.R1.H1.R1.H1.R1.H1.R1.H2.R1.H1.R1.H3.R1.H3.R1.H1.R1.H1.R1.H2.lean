import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25198 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026926274868150312) (lf 155653) (lf 155653)) (node (lf 59926672416811) (lf 12885884992) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232909840411) (lf 1130511271360757822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 8560289137286418513952) (lf 3506485) (lf 3506485))) (node (node (lf 112711552868493) (lf 125355869110316) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642841255) (lf 1032276) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003074085041038983332) (lf 6272631650169745866760) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408249) (lf 1071984267011932264) (lf 3408249) (lf 3408249))) (node (node (lf 12416376981) (lf 8053850164) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 1103509461182251016) (lf 14161584323) (lf 14161584323)) (node (lf 1007735) (lf 6272631652368769122316) (lf 1007735) (lf 1007735)) (lf 14630871130)) (node (node (lf 12953329821) (lf 105561169854522) (lf 12953329821) (lf 12953329821)) (node (lf 121509793849541) (lf 1103478676735262756) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007261) (lf 8560009908611962896406) (lf 2007261) (lf 2007261)) (lf 105563585773596))) (node (node (node (lf 1335435) (lf 7114326056) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 15301640264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510321741) (lf 1130525565817438282) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 1695879) (lf 12214255668) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909018) (lf 15301640288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 828750302433935496) (lf 981884780365168694) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125907840311429) (lf 1130525561656688652) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056439) (lf 7674728317161321299980) (lf 2056439) (lf 2056439)) (lf 85767544438812)) (node (node (lf 1351717) (lf 119853210615866) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 101166210834470) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907)) (lf 85770363371548))) (node (node (node (lf 9463472261) (lf 918828887084269612) (lf 9463472261) (lf 9463472261)) (node (lf 3288703017) (lf 1026932871938179148) (lf 3288703017) (lf 3288703017)) (node (lf 53332689952801) (lf 7305541231908302716936) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 999900283486847014) (lf 3375445) (lf 3375445))) (node (node (lf 1812111379) (lf 981890277923356724) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 15435907174) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638249700) (lf 8560226073697495678984) (lf 15638249700) (lf 15638249700)) (lf 9060483112)) (node (node (lf 18143888236557) (lf 918834385179476022) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 134702523662358) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 7010483405318030360596) (lf 2023543) (lf 2023543)) (lf 981870486713958428)) (node (node (lf 1368103) (lf 126451891093562) (lf 1368103) (lf 1368103)) (node (lf 14027440332) (lf 1130512369530224682) (lf 14027440332) (lf 14027440332)) (node (lf 3260685) (lf 828753601236353050) (lf 3260685) (lf 3260685)) (lf 10469851164))) (node (node (node (lf 145140366778372) (lf 8412580083304722071596) (lf 145140366778372) (lf 145140366778372)) (node (lf 100067571941522) (lf 119854821228628) (lf 100067571941522) (lf 100067571941522)) (node (lf 57731139264581) (lf 7305586267904576503816) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375461) (lf 7674737344151785357360) (lf 3375461) (lf 3375461))) (node (node (lf 46732801122309) (lf 13690830900) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115288670369) (lf 1130493675550572552) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693645) (lf 8559955859918876213260) (lf 7315693645) (lf 7315693645)) (lf 100064887128118)) (node (node (lf 12819112095) (lf 1026920777712959542) (lf 12819112095) (lf 12819112095)) (node (lf 8043708269824413548682) (lf 1130514567479771162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007723) (lf 891813891221798932) (lf 1007723) (lf 1007723)) (lf 918820090991296540)) (node (node (lf 57727112241161) (lf 105560230494272) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 1130525564072607792) (lf 51132995625029) (lf 51132995625029)) (node (lf 3490077) (lf 7674593220167616217120) (lf 3490077) (lf 3490077)) (lf 5637570600)))) (node (node (node (node (lf 548883) (lf 112156629106728) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 112156629106760) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410684874907) (lf 1130525565012131902) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 7674593222366639472676) (lf 3424567) (lf 3424567))) (node (node (lf 6346382602072256233604) (lf 1035922480751755308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010591510958326464662) (lf 14630518874) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731273252903) (lf 6494001586253917896712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506553) (lf 8560181067388035842110) (lf 3506553) (lf 3506553))) (node (node (lf 1319063) (lf 125352379449396) (lf 1319063) (lf 1319063)) (node (lf 15235342531) (lf 1130484879725854732) (lf 15235342531) (lf 15235342531)) (node (lf 1007715) (lf 7674593209172499939340) (lf 1007715) (lf 1007715)) (lf 9060679776)) (node (node (lf 2617548835) (lf 1026932871938015290) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 1130507971080994852) (lf 130305886871693) (lf 130305886871693)) (node (lf 1810621) (lf 828753600967917590) (lf 1810621) (lf 1810621)) (lf 10469572636))) (node (node (node (lf 7158066364012550996100) (lf 15301640232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 8456585288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241755165) (lf 1130534362313244752) (lf 6241755165) (lf 6241755165)) (node (lf 3211591) (lf 8560199067492894195748) (lf 3211591) (lf 3211591))) (node (node (lf 10805715085) (lf 4832313396) (lf 10805715085) (lf 10805715085)) (node (lf 12953559197) (lf 126451891093600) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266394278) (lf 909828288926007304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539327)) (node (node (lf 1270046982634954770) (lf 12214288438) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 125357547602052) (lf 1130491477332590612) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056419) (lf 8560226075896518934540) (lf 2056419) (lf 2056419)) (lf 10469310492)) (node (node (lf 29140078370853) (lf 119855223881786) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 1103490771497566246) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 8560181045397803286550) (lf 3449251) (lf 3449251)) (lf 981870489130188828))) (node (node (node (lf 10000375941) (lf 94566053478444) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 112158642536524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 7674728331454972461094) (lf 3539285) (lf 3539285))) (node (node (lf 5570256915) (lf 105560230330420) (lf 5570256915) (lf 5570256915)) (node (lf 105565935550622) (lf 8456700010) (lf 105565935550622) (lf 105565935550622)) (node (lf 61030211084363) (lf 5903624713299868942348) (lf 61030211084363) (lf 61030211084363)) (lf 819749699509993516)) (node (node (lf 10478164982626875817996) (lf 100062001266742) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 1130514567211335702) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 8560027921910960783380) (lf 8523800679) (lf 8523800679)) (lf 10469408796)) (node (node (lf 10847144912192706764834) (lf 983098) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14027440272) (lf 1103509463463952426) (lf 14027440272) (lf 14027440272)) (node (lf 3277077) (lf 855785094605422618) (lf 3277077) (lf 3277077)) (lf 10470015004))) (node (node (node (lf 9731907717) (lf 918828887621337132) (lf 9731907717) (lf 9731907717)) (node (lf 11363716796102272647188) (lf 786516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 59930162274341) (lf 6125012661583527231496) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457383) (lf 1044939579503476798) (lf 3457383) (lf 3457383))) (node (node (lf 10537312389) (lf 6443139124) (lf 10537312389) (lf 10537312389)) (node (lf 9445602264933595545776) (lf 1103478674856214536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 8559964867118130970636) (lf 15906676909) (lf 15906676909)) (lf 1138760)) (node (node (lf 14966579355) (lf 1035927978309894198) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 1130494776672829472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007709) (lf 7305793440084505690132) (lf 1007709) (lf 1007709)) (lf 1035913683047759900)) (node (node (lf 57727649128457) (lf 981890278326222912) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544308438262509764628) (lf 134702926594110) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3277089) (lf 8781442900588476366880) (lf 3277089) (lf 3277089)) (lf 8456142888)))) (node (node (node (node (lf 1204357) (lf 125351037141032) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 119852807913544) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224362949183415074970) (lf 1103490773510832196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440955) (lf 828759099465662500) (lf 3440955) (lf 3440955))) (node (node (lf 7527046286980775231620) (lf 11543707692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651826838) (lf 1035947768177016922) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608643239) (lf 7305658325498614562824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375485) (lf 8560289157077627813956) (lf 3375485) (lf 3375485))) (node (node (lf 1319061) (lf 868404) (lf 1319061) (lf 1319061)) (node (lf 42336097181763) (lf 1130494775330652172) (lf 42336097181763) (lf 42336097181763)) (node (lf 811059) (lf 8781415867995595816972) (lf 811059) (lf 811059)) (lf 9329164394)) (node (node (lf 11476967587) (lf 112158239719482) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 1130525563267301412) (lf 121509793800333) (lf 121509793800333)) (node (lf 14093884496544902529086) (lf 8781415873493153955862) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 112160655638556))) (node (node (node (lf 2483101701) (lf 15435874344) (lf 2483101701) (lf 2483101701)) (node (lf 909361) (lf 112156629172300) (lf 909361) (lf 909361)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 828759099599880230) (lf 3195211) (lf 3195211))) (node (node (lf 11879456905) (lf 6442926132) (lf 11879456905) (lf 11879456905)) (node (lf 4362592315) (lf 983136) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755045) (lf 7305793433487435923464) (lf 66527500755045) (lf 66527500755045)) (lf 819740903416971292)) (node (node (lf 120407194820755) (lf 8043645207327418089526) (lf 120407194820755) (lf 120407194820755)) (node (lf 179225227747394) (lf 134702523645972) (lf 179225227747394) (lf 179225227747394)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763)) (lf 8043555121041219354652)) (node (node (lf 88255274378863047984037892) (lf 786490) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 1130525563401519142) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761)) (lf 10469769244))) (node (node (node (lf 13221666949) (lf 819749697295401004) (lf 13221666949) (lf 13221666949)) (node (lf 12886352016) (lf 1035940072937799756) (lf 12886352016) (lf 12886352016)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779)) (node (lf 3539291) (lf 8560226090190170095654) (lf 3539291) (lf 3539291))) (node (node (lf 14161191059) (lf 6443040820) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 138001460928574) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 6493920523659648335884) (lf 61030076604459) (lf 61030076604459)) (lf 9328820276)) (node (node (lf 103914386186389) (lf 100064014532662) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729796874249) (lf 1130493676758532122) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781943) (lf 8781397857995132813332) (lf 16577781943) (lf 16577781943)) (lf 7084369465202851627036)) (node (node (lf 1035927981061849222) (lf 12885491776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933443) (lf 1130507971886301232) (lf 5704933443) (lf 5704933443)) (node (lf 3277079) (lf 7305793443383040573466) (lf 3277079) (lf 3277079)) (lf 918828887084204072))) (node (node (node (lf 1400971) (lf 1026915279752036396) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 125352379449428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 128108474425541) (lf 6272613635771236352008) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539307) (lf 936857586492899398) (lf 3539307) (lf 3539307))) (node (node (lf 18656452626) (lf 8456405044) (lf 18656452626) (lf 18656452626)) (node (lf 9445602263833815416992) (lf 1130507969201946632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438324327) (lf 7010456379322219577356) (lf 69826438324327) (lf 69826438324327)) (lf 981896878281670732)) (node (node (lf 1318945) (lf 12214796342) (lf 1318945) (lf 1318945)) (node (lf 59928551710789) (lf 1130507970812559392) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056429) (lf 7674755343157132083220) (lf 2056429) (lf 2056429)) (lf 85770363158556)) (node (node (lf 58827831877675) (lf 12885688384) (lf 58827831877675) (lf 58827831877675)) (node (lf 2023647) (lf 138001998348358) (lf 2023647) (lf 2023647)) (node (lf 3260711) (lf 7305766425083811184672) (lf 3260711) (lf 3260711)) (lf 5637619752)))) (node (node (node (node (lf 1204359) (lf 119853210615848) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1026940568519524424) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869909) (lf 1130517868967493702) (lf 6241869909) (lf 6241869909)) (node (lf 3408193) (lf 891813892295540772) (lf 3408193) (lf 3408193))) (node (node (lf 1695889) (lf 100060390408244) (lf 1695889) (lf 1695889)) (node (lf 34638576115755) (lf 119855224012890) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108608413863) (lf 7010528434717234380808) (lf 128108608413863) (lf 128108608413863)) (lf 3473789)) (node (node (lf 12416458889) (lf 1032244) (lf 12416458889) (lf 12416458889)) (node (lf 55531042086981) (lf 134702523580428) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056437) (lf 909828289194442764) (lf 2056437) (lf 2056437)) (lf 774704900767809564)) (node (node (lf 12013854883) (lf 7114227770) (lf 12013854883) (lf 12013854883)) (node (lf 8707800064226900869260) (lf 1103478676869480486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3162371) (lf 936849887629803542) (lf 3162371) (lf 3162371)) (lf 85768350105628))) (node (node (node (lf 4630618117) (lf 1032232) (lf 4630618117) (lf 4630618117)) (node (lf 516135) (lf 112158239785036) (lf 516135) (lf 516135)) (node (lf 14967070927) (lf 6272523563778688778248) (lf 14967070927) (lf 14967070927)) (node (lf 3244369) (lf 882806693175001126) (lf 3244369) (lf 3244369))) (node (node (lf 14027202705) (lf 8053538868) (lf 14027202705) (lf 14027202705)) (node (lf 8523358271) (lf 15301689444) (lf 8523358271) (lf 8523358271)) (node (lf 66527500738633) (lf 8191246156226359771144) (lf 66527500738633) (lf 66527500738633)) (lf 10470121500)) (node (node (lf 981870491076804746) (lf 105565330604086) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15503777987) (lf 1130493676490096662) (lf 15503777987) (lf 15503777987)) (node (lf 958565) (lf 7453178241490100633620) (lf 958565) (lf 958565)) (lf 819740897712701468)) (node (node (lf 125355869642914) (lf 15301640250) (lf 125355869642914) (lf 125355869642914)) (node (lf 1513262256791060552) (lf 1130500274902138922) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3326217) (lf 7305631313796454940698) (lf 3326217) (lf 3326217)) (lf 1026906485001322524))) (node (node (node (lf 1368199) (lf 94565114003500) (lf 1368199) (lf 1368199)) (node (lf 3557187603) (lf 112158642733132) (lf 3557187603) (lf 3557187603)) (node (lf 15504007331) (lf 6124994647185017716744) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 7674737340853250474026) (lf 3408225) (lf 3408225))) (node (node (lf 7748434236364146507923) (lf 112155823800372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389089) (lf 1130485978969063432) (lf 106115691389089) (lf 106115691389089)) (node (lf 1941613) (lf 7305577262904345001996) (lf 1941613) (lf 1941613)) (lf 864791193341919286)) (node (node (lf 8117414157133615939724) (lf 100062672453686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1486246156249423938) (lf 138001058578458) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 206716307161204) (lf 7305703368091958116372) (lf 206716307161204) (lf 206716307161204)) (lf 100066027552796)) (node (node (lf 22542605918217) (lf 918839885153534016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1130512369932877872) (lf 1728707) (lf 1728707)) (node (lf 3244315) (lf 7674584212968361459744) (lf 3244315) (lf 3244315)) (lf 94566053412904))) (node (node (node (lf 1207006483456303108) (lf 119858310889516) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 105015777091751) (lf 868436) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003074085041039229124) (lf 7305631303900850290696) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391859) (lf 1044946176573243466) (lf 3391859) (lf 3391859))) (node (node (lf 1302679) (lf 119855223881780) (lf 1302679) (lf 1302679)) (node (lf 5570601027) (lf 1130514566271811592) (lf 5570601027) (lf 5570601027)) (node (lf 1958118) (lf 6272613637970259607564) (lf 1958118) (lf 1958118)) (lf 1138772)) (node (node (lf 158336117375009) (lf 981890277923356730) (lf 158336117375009) (lf 158336117375009)) (node (lf 44535388872717) (lf 1130531060557086752) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 5903651740395191353366) (lf 2105581) (lf 2105581)) (lf 864776896805077020)) (node (node (lf 11476942986) (lf 1035933475465379904) (lf 11476942986) (lf 11476942986)) (node (lf 1108007568218308758) (lf 134705074077790) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3375413) (lf 7674737335355692335136) (lf 3375413) (lf 3375413)) (lf 475176))))) (node (node (node (node (node (lf 286725) (lf 105560230330408) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 105561572966464) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961242) (lf 1130512370872401982) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522869) (lf 6272640672762163413028) (lf 3522869) (lf 3522869))) (node (node (lf 112710479093893) (lf 1026915281094344748) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617327796375) (lf 8456699988) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 828752500516749320) (lf 1892455) (lf 1892455)) (node (lf 3424633) (lf 7305793463174249873470) (lf 3424633) (lf 3424633))) (node (node (lf 1237141) (lf 8456503348) (lf 1237141) (lf 1237141)) (node (lf 15235326147) (lf 1130531058946473992) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 7674584201973245181964) (lf 974947) (lf 974947)) (lf 119856096591962)) (node (node (lf 106113677893777) (lf 7114129466) (lf 106113677893777) (lf 106113677893777)) (node (lf 130305886871749) (lf 1130500274499485732) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007229) (lf 6272631657866327261206) (lf 2007229) (lf 2007229)) (lf 864776898415689756))) (node (node (node (lf 1335443) (lf 786472) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 15435874376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510321693) (lf 1130534361910591562) (lf 6510321693) (lf 6510321693)) (node (lf 3195205) (lf 7674737337554715590692) (lf 3195205) (lf 3195205))) (node (node (lf 1695903) (lf 100063611633716) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957843482) (lf 125352379449440) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 131407143297191) (lf 7674638242969750470664) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 1269787) (lf 100062001053750) (lf 1269787) (lf 1269787)) (node (lf 125358017388738) (lf 1103509461450686476) (lf 125358017388738) (lf 125358017388738)) (node (lf 2023651) (lf 8560172032700990390284) (lf 2023651) (lf 2023651)) (lf 85768349745180)) (node (node (lf 29139809902627) (lf 1035947767908483130) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027448519) (lf 138001058676774) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 8560172038198548529174) (lf 3252619) (lf 3252619)) (lf 981870487116922908))) (node (node (node (lf 10000343173) (lf 94564442865708) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 112157300359244) (lf 4362477613) (lf 4362477613)) (node (lf 1585320401457348688) (lf 7674476113383164837896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391829) (lf 1044936279760633894) (lf 3391829) (lf 3391829))) (node (node (lf 5570207763) (lf 105559559241780) (lf 5570207763) (lf 5570207763)) (node (lf 105565935550622) (lf 15436021862) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638249700) (lf 8560289124092278980616) (lf 15638249700) (lf 15638249700)) (lf 1138728)) (node (node (lf 15944730714125) (lf 918834385984782390) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1130507970141470742) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523817079) (lf 7674566191972782178324) (lf 8523817079) (lf 8523817079)) (lf 85768349843484)) (node (node (lf 3691323431) (lf 868410) (lf 3691323431) (lf 3691323431)) (node (lf 114912791199888) (lf 1130514568553513002) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326221) (lf 7305658335394219212826) (lf 3326221) (lf 3326221)) (lf 85769960898588))) (node (node (node (lf 1188989886728839172) (lf 864785693569187884) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 29140480991253) (lf 125351037239380) (lf 29140480991253) (lf 29140480991253)) (node (lf 59930162520133) (lf 7674521149379438624776) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391845) (lf 8560181059691454447664) (lf 3391845) (lf 3391845))) (node (node (lf 10182836931262867980292) (lf 112158239719476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 141300197695665) (lf 1103473177297993736) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693613) (lf 8781316788803793485836) (lf 7315693613) (lf 7315693613)) (lf 12214951990)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (node (lf 927853687049044106) (lf 1130517866014703642) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007707) (lf 1044936278552674324) (lf 1007707) (lf 1007707)) (lf 85767544586268)) (node (node (lf 26940786647049) (lf 12885590080) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308438262509879364) (lf 1103509463866605616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3178785) (lf 6494019613846566944800) (lf 3178785) (lf 3178785)) (lf 6442876968)))) (node (node (node (node (lf 1161964990027153412) (lf 13690830888) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11068532859376786292772) (lf 1026932871938015304) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9224371956933029675210) (lf 1103509464806129726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522871) (lf 6494019616045590200356) (lf 3522871) (lf 3522871))) (node (node (lf 7526974222789667537028) (lf 11543593004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 119854821277786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539321) (lf 7674737355146901635140) (lf 3539321) (lf 3539321))) (node (node (lf 12416376969) (lf 125352782102580) (lf 12416376969) (lf 12416376969)) (node (lf 15235375299) (lf 1130488178260787212) (lf 15235375299) (lf 15235375299)) (node (lf 1007699) (lf 6494019602851450667020) (lf 1007699) (lf 1007699)) (lf 9060728928)) (node (node (lf 2885984291) (lf 1035940071326974010) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 1130511269615927332) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445858999802391134396) (lf 7305658333195195957270) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 85770363273244))) (node (node (node (lf 1089541) (lf 125352379449384) (lf 1089541) (lf 1089541)) (node (lf 401451) (lf 983112) (lf 401451) (lf 401451)) (node (lf 14832853197) (lf 1103509466953613406) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 8560226089090658467876) (lf 3227975) (lf 3227975))) (node (node (lf 11879456909) (lf 112155286782004) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 868448) (lf 12684992669) (lf 12684992669)) (node (lf 9076843046387410583718) (lf 936849886690279432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85771235426332)) (node (node (lf 1270064574820999186) (lf 100063611666486) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1026932878448541828) (lf 1130493676355878932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056403) (lf 8560289126291302236172) (lf 2056403) (lf 2056403)) (lf 85770363011100)) (node (node (lf 55528357437477) (lf 125351037239354) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 1130512369261789222) (lf 14966972619) (lf 14966972619)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795)) (lf 1026906483659112476))) (node (node (node (lf 11074117765) (lf 94566456131628) (lf 11074117765) (lf 11074117765)) (node (lf 105564995944592) (lf 1026932872340865100) (lf 105564995944592) (lf 105564995944592)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 7674737338654227218470) (lf 3359067) (lf 3359067))) (node (node (lf 10134659219) (lf 12885426228) (lf 10134659219) (lf 10134659219)) (node (lf 12819284126) (lf 1032312) (lf 12819284126) (lf 12819284126)) (node (lf 61030211084331) (lf 6051198665889813790732) (lf 61030211084331) (lf 61030211084331)) (lf 11543863340)) (node (node (lf 88521223397525) (lf 1026920777310175286) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874309) (lf 1130525562327777302) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800631) (lf 828753600833699860) (lf 8523800631) (lf 8523800631)) (lf 85769960456220)) (node (node (lf 127005875298467) (lf 1032250) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027423888) (lf 1130531061228175402) (lf 14027423888) (lf 14027423888)) (node (lf 3162391) (lf 891813891624452122) (lf 3162391) (lf 3162391)) (lf 85770363666460))) (node (node (node (lf 79174032212100) (lf 8412634126500250615852) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 8053850196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 107598678076773038304280644) (lf 8559982879317617229832) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359083) (lf 891820490707484740) (lf 3359083) (lf 3359083))) (node (node (lf 85771907383428) (lf 125351037141044) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545760) (lf 1130500272620437512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906480301) (lf 6125012663782550487052) (lf 15906480301) (lf 15906480301)) (lf 9060679752)) (node (node (lf 12819095703) (lf 12214681654) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 1130496975696117792) (lf 1679437) (lf 1679437)) (node (lf 893021) (lf 7674728321559367811092) (lf 893021) (lf 893021)) (lf 85769020981276)) (node (node (lf 10920940892388331929636) (lf 119859653066816) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1827027) (lf 138001461477438) (lf 1827027) (lf 1827027)) (node (lf 3326241) (lf 855785095008075808) (lf 3326241) (lf 3326241)) (lf 100060390408232)))) (node (node (node (node (lf 1335429) (lf 7114227752) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 6443139144) (lf 130304007577771) (lf 130304007577771)) (node (lf 9224371956382669815962) (lf 1103496271069052996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522875) (lf 7305703376888051138596) (lf 3522875) (lf 3522875))) (node (node (lf 1187979) (lf 11543756844) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 126458467762266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777095) (lf 7674593206973476683784) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391869) (lf 8560226107782356140102) (lf 3391869) (lf 3391869))) (node (node (lf 12416360585) (lf 8053932084) (lf 12416360585) (lf 12416360585)) (node (lf 46734412161093) (lf 1130496974353940492) (lf 46734412161093) (lf 46734412161093)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987)) (lf 1106040)) (node (node (lf 12013838499) (lf 112158642372666) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 1103509463061299236) (lf 130305886822541) (lf 130305886822541)) (node (lf 14093884496544902398014) (lf 7674638250666331865110) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 918820093944234012))) (node (node (node (lf 4630585349) (lf 126452293746728) (lf 4630585349) (lf 4630585349)) (node (lf 352295) (lf 1026932871938080844) (lf 352295) (lf 352295)) (node (lf 69825498701915) (lf 5682227753418909384712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391821) (lf 7305703377987562766374) (lf 3391821) (lf 3391821))) (node (node (lf 14026940553) (lf 125351036928052) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 1032288) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498665) (lf 7674728314962298044424) (lf 57731273498665) (lf 57731273498665)) (lf 864776899690758172)) (node (node (lf 711654513434574986) (lf 864791190456238134) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1468229558448218178) (lf 138001058529300) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1728691) (lf 6272586620770541846548) (lf 1728691) (lf 1728691)) (lf 8412490002516081475612)) (node (node (lf 125905692565667) (lf 8053850170) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1103509463195516966) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529)) (lf 85769960816668))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 13691076684) (lf 1466419) (lf 1466419)) (node (lf 15369789635) (lf 7674512142180183867400) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 7010555475006696325162) (lf 3162463) (lf 3162463))) (node (node (lf 10403111059) (lf 589876) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 1103458883646619656) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261609034) (lf 828743704692031500) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 119856096297012)) (node (node (lf 6936696433977169445004) (lf 119858981978166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 1130494776270176282) (lf 1663051) (lf 1663051)) (node (lf 2023607) (lf 6494019607249497178132) (lf 2023607) (lf 2023607)) (lf 819740899725983772)) (node (node (lf 126456052375686) (lf 918839882737614912) (lf 126456052375686) (lf 126456052375686)) (node (lf 5704933395) (lf 1103489672657010736) (lf 5704933395) (lf 5704933395)) (node (lf 3326231) (lf 7674737332057157451802) (lf 3326231) (lf 3326231)) (lf 94564442800168))) (node (node (node (lf 1663115) (lf 94565114216492) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 125352782102612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108474425509) (lf 6493974564656153624584) (lf 128108474425509) (lf 128108474425509)) (node (lf 3285391) (lf 999907981276201030) (lf 3285391) (lf 3285391))) (node (node (lf 18656706583) (lf 119853210615860) (lf 18656706583) (lf 18656706583)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 7449960551) (lf 7305604284502109274124) (lf 7449960551) (lf 7449960551)) (lf 112159515033676)) (node (node (lf 53330676293661) (lf 12214845494) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 1103490771094913056) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056413) (lf 8560226080294565445652) (lf 2056413) (lf 2056413)) (lf 7527136358968959959068)) (node (node (lf 7181131819) (lf 105561572769856) (lf 7181131819) (lf 7181131819)) (node (lf 1826967) (lf 138002266783818) (lf 1826967) (lf 1826967)) (node (lf 3457321) (lf 7305793446681575456800) (lf 3457321) (lf 3457321)) (lf 119852807700520)))) (node (node (node (node (lf 1335431) (lf 1035947767908483112) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 14630469704) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241869901) (lf 1130525565549002822) (lf 6241869901) (lf 6241869901)) (node (lf 3440961) (lf 936849888569327652) (lf 3440961) (lf 3440961))) (node (node (lf 1302667) (lf 100062001020980) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 14630715482) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526599) (lf 7305676339897124077576) (lf 131407143526599) (lf 131407143526599)) (lf 3506557)) (node (node (lf 1319049) (lf 8456699956) (lf 1319049) (lf 1319049)) (node (lf 97926681079912863791333380) (lf 138001058463756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267)) (lf 85765396955164)) (node (node (lf 15235080355) (lf 688186) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132620) (lf 1130500274633703462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3187075) (lf 1044936278686892054) (lf 3187075) (lf 3187075)) (lf 1026906483659014172))) (node (node (node (lf 2483200005) (lf 819749693805723692) (lf 2483200005) (lf 2483200005)) (node (lf 909351) (lf 112158642438220) (lf 909351) (lf 909351)) (node (lf 14967070879) (lf 6493884492663606050824) (lf 14967070879) (lf 14967070879)) (node (lf 3260753) (lf 891813892429758502) (lf 3260753) (lf 3260753))) (node (node (lf 7674638256168252833928) (lf 8456192052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 15301804132) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738601) (lf 8560181037701221892104) (lf 66527500738601) (lf 66527500738601)) (lf 85771236130844)) (node (node (lf 981871590588432522) (lf 864791192066850870) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15503843527) (lf 1130494776001740822) (lf 15503843527) (lf 15503843527)) (node (lf 958549) (lf 7674539170375017906196) (lf 958549) (lf 958549)) (lf 85765799706652)) (node (node (lf 1026915284114751620) (lf 125352379449402) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184723389907016) (lf 138001058709546) (lf 184723389907016) (lf 184723389907016)) (node (lf 3178765) (lf 7453205266386399789082) (lf 3178765) (lf 3178765)) (lf 1026906485403975708))) (node (node (node (lf 1630343) (lf 11543199788) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 119853210615892) (lf 3959873587) (lf 3959873587)) (node (lf 1035953273856082082) (lf 6272568599774962565128) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440993) (lf 1044936280431722544) (lf 3440993) (lf 3440993))) (node (node (lf 1220629) (lf 112156629106740) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 1130488177992351752) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742821) (lf 7453151215494289850380) (lf 7315742821) (lf 7315742821)) (lf 918834388870463542)) (node (node (lf 8117414155484147122316) (lf 12214599734) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1486246157188956235) (lf 1130507970409906202) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 206716307144808) (lf 7674638249566820237332) (lf 206716307144808) (lf 206716307144808)) (lf 819740902141902876)) (node (node (lf 57727112241189) (lf 105559559405632) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728659) (lf 1130514568956166192) (lf 1728659) (lf 1728659)) (node (lf 3277083) (lf 8560027928508030550048) (lf 3277083) (lf 3277083)) (lf 94566456066088))) (node (node (node (lf 1207006484530044932) (lf 1026915279752134700) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015777091735) (lf 8053932116) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003074085041039229092) (lf 7453205256490795139080) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506547) (lf 999913478834339920) (lf 3506547) (lf 3506547))) (node (node (lf 1499287) (lf 125351037239348) (lf 1499287) (lf 1499287)) (node (lf 5033746499) (lf 1103496267042521096) (lf 5033746499) (lf 5033746499)) (node (lf 16040902862) (lf 7010483400919983849484) (lf 16040902862) (lf 16040902862)) (lf 1035947770391609434)) (node (node (lf 10805829789) (lf 105559559241786) (lf 10805829789) (lf 10805829789)) (node (lf 100344827939109294114897932) (lf 1130534359092019232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105565) (lf 7674539171474529533974) (lf 2105565) (lf 2105565)) (lf 8412580074508629049372)) (node (node (lf 1417261) (lf 12885770304) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 138003608961118) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 8560181050895361425440) (lf 3391797) (lf 3391797)) (lf 8456192040))))) (node (node (node (node (node (lf 548869) (lf 12885426216) (lf 548869) (lf 548869)) (node (lf 59926403964965) (lf 112155823800392) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584816600607743361050) (lf 1130514569895690302) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359031) (lf 828753601907441700) (lf 3359031) (lf 3359031))) (node (node (lf 112711552835717) (lf 1026915281496997932) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 1026940568519573594) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616135) (lf 7674584199774221926408) (lf 61029942616135) (lf 61029942616135)) (node (lf 3449251) (lf 7674728344649111994430) (lf 3449251) (lf 3449251))) (node (node (lf 10805764233) (lf 125351439925300) (lf 10805764233) (lf 10805764233)) (node (lf 13624729795) (lf 1130534357481406472) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 8560027917512914272268) (lf 974931) (lf 974931)) (lf 1106016)) (node (node (lf 864779649745649808) (lf 589882) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713566560397) (lf 134702523777060) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941725) (lf 7674584207470803320854) (lf 1941725) (lf 1941725)) (lf 864776898818342940))) (node (node (node (lf 1597587) (lf 8053850152) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 126452293746760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6241820749) (lf 1130525566220091472) (lf 6241820749) (lf 6241820749)) (node (lf 3227973) (lf 8191246171619522560036) (lf 3227973) (lf 3227973))) (node (node (lf 927828394321723526) (lf 100064014286900) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11585104749883086422042) (lf 125352782102624) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295)) (lf 3441023)) (node (node (lf 50029725442067) (lf 1026920777309962294) (lf 50029725442067) (lf 50029725442067)) (node (lf 112163408068740) (lf 1130534357749841932) (lf 112163408068740) (lf 112163408068740)) (node (lf 2023635) (lf 7674737324360576057356) (lf 2023635) (lf 2023635)) (lf 1026906483658653724)) (node (node (lf 29140078338083) (lf 119853881704506) (lf 29140078338083) (lf 29140078338083)) (node (lf 14966989007) (lf 1130507971215212582) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675)) (lf 981870487788011548))) (node (node (node (lf 11074084997) (lf 94565113954348) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 13690994764) (lf 4362477609) (lf 4362477609)) (node (lf 1585320401457348640) (lf 6124985639985762959368) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424597) (lf 1071957877524906022) (lf 3424597) (lf 3424597))) (node (node (lf 1812127763) (lf 1026926274868150324) (lf 1812127763) (lf 1812127763)) (node (lf 12886466742) (lf 983146) (lf 12886466742) (lf 12886466742)) (node (lf 1908966) (lf 5534689831825006821388) (lf 1908966) (lf 1908966)) (lf 9060679720)) (node (node (lf 18143888187405) (lf 112162400469046) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 1103489670912180246) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147495) (lf 7305649324896429572116) (lf 8121147495) (lf 8121147495)) (lf 1026906483658752028)) (node (node (lf 56628540153895) (lf 8053932090) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912791199888) (lf 1130517867088445482) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195157) (lf 6494019610548032061466) (lf 3195157) (lf 3195157)) (lf 85770363551772))) (node (node (node (lf 1188989886728839172) (lf 105564659515436) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1387172460461703204) (lf 126450683084884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 59930430971973) (lf 8559964864919107715080) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457381) (lf 8560226095687728234544) (lf 3457381) (lf 3457381))) (node (node (lf 10182981046450943836164) (lf 112158642372660) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 141300197630113) (lf 1130494775062216712) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315497005) (lf 5682272791614206427148) (lf 7315497005) (lf 7315497005)) (lf 1138746)) (node (node (lf 10671579287) (lf 1026920778652483638) (lf 10671579287) (lf 10671579287)) (node (lf 981897982156300426) (lf 1130525562596212762) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007675) (lf 7305766418486741418004) (lf 1007675) (lf 1007675)) (lf 981870486714007580)) (node (node (lf 57727649128485) (lf 105561170018368) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308438262509879316) (lf 1130531061630828592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3211553) (lf 8781415878990712094752) (lf 3211553) (lf 3211553)) (lf 426024)))) (node (node (node (node (lf 1106053) (lf 119852807913512) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786243596) (lf 13690830920) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9224371956933029675162) (lf 1130531062570352702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7010528450110397169700) (lf 3359035) (lf 3359035))) (node (node (lf 7527046280383705464964) (lf 94566053920812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 119855223930970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798886) (lf 7010510420318724866056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 1237129) (lf 15435874356) (lf 1237129) (lf 1237129)) (node (lf 8338874188302428700867) (lf 1130491476795719692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007667) (lf 828755799320117260) (lf 1007667) (lf 1007667)) (lf 15301959780)) (node (node (lf 2886000675) (lf 112157300195386) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 1130512369127571492) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438225983) (lf 7674593214670058078230) (lf 69826438225983) (lf 69826438225983)) (lf 918820091528314908))) (node (node (node (lf 872488965) (lf 125352782102568) (lf 872488965) (lf 872488965)) (node (lf 401447) (lf 1032264) (lf 401447) (lf 401447)) (node (lf 14832853149) (lf 1130534363252768862) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 6494019617145101828134) (lf 3260743) (lf 3260743))) (node (node (lf 14026940557) (lf 5637619764) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 8053932128) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1044936277747367944) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774704907143184412)) (node (node (lf 120407194837147) (lf 7527136373262611120182) (lf 120407194837147) (lf 120407194837147)) (node (lf 125358017388676) (lf 1130494775867523092) (lf 125358017388676) (lf 125358017388676)) (node (lf 2056371) (lf 5682272796012252938260) (lf 2056371) (lf 2056371)) (lf 774704901304713244)) (node (node (lf 55528894308389) (lf 126450683084858) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 1130514568285077542) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 8560226081394077073430) (lf 3547567) (lf 3547567)) (lf 1035913683048071196))) (node (node (node (lf 13221601413) (lf 819749695013699628) (lf 13221601413) (lf 13221601413)) (node (lf 12886352044) (lf 125358016593996) (lf 12886352044) (lf 12886352044)) (node (lf 7181475939) (lf 7010429355525432049672) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 8191246172719034187814) (lf 3391835) (lf 3391835))) (node (node (lf 10403094675) (lf 105561169854516) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 137999716098084) (lf 1581121) (lf 1581121)) (node (lf 59930565173291) (lf 6124985642184786214924) (lf 59930565173291) (lf 59930565173291)) (lf 100064886702132)) (node (node (lf 88521223397517) (lf 100062672355382) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120437257) (lf 1130534358420930582) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798647) (lf 7305658332095684329492) (lf 7986798647) (lf 7986798647)) (lf 85770363109404)) (node (node (lf 100066766635142) (lf 8456699962) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728595) (lf 1130534359763107882) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543)) (lf 819749693805658152))) (node (node (node (lf 1155211) (lf 918828889097732140) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 8456503380) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280612) (lf 6051252706886319079432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391851) (lf 936856486981271620) (lf 3391851) (lf 3391851))) (node (node (lf 1237015) (lf 688180) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595480224) (lf 134702523547656) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307430383788) (lf 6272586616372495335436) (lf 130307430383788) (lf 130307430383788)) (lf 9060728904)) (node (node (lf 14966841503) (lf 100063612059702) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 1130500274231050272) (lf 44535388921925) (lf 44535388921925)) (node (lf 1711434936395595868) (lf 7674737328758622568468) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 10469457948)) (node (node (lf 1400875) (lf 981890280339488832) (lf 1400875) (lf 1400875)) (node (lf 1728711) (lf 134703329247300) (lf 1728711) (lf 1728711)) (node (lf 3195173) (lf 891813892027105312) (lf 3195173) (lf 3195173)) (lf 1026920777309929512)))) (node (node (node (node (lf 1597573) (lf 688168) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 125351037141064) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810525) (lf 1103509465208782916) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 1187975) (lf 100059450884148) (lf 1187975) (lf 1187975)) (node (lf 12953526455) (lf 14630600794) (lf 12953526455) (lf 12953526455)) (node (lf 131407277777063) (lf 8560036922513145774088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3416479) (lf 8560289158177139441734) (lf 3416479) (lf 3416479))) (node (node (lf 1220745) (lf 8456585268) (lf 1220745) (lf 1220745)) (node (lf 55530505183301) (lf 1103478675124649996) (lf 55530505183301) (lf 55530505183301)) (node (lf 111830139851395718072385586) (lf 8781442889593360089100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1138808)) (node (node (lf 15235063971) (lf 6443139130) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132676) (lf 1130534359360454692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 14093884496544365527102) (lf 8781442895090918227990) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 918820094346887196))) (node (node (node (lf 1409392645) (lf 868392) (lf 1409392645) (lf 1409392645)) (node (lf 516139) (lf 112157300260940) (lf 516139) (lf 516139)) (node (lf 192420978090074) (lf 5903588682303826657288) (lf 192420978090074) (lf 192420978090074)) (node (lf 3178833) (lf 7674638259462424887334) (lf 3178833) (lf 3178833))) (node (node (lf 11879587985) (lf 7114014772) (lf 11879587985) (lf 11879587985)) (node (lf 4362592311) (lf 8456700000) (lf 4362592311) (lf 4362592311)) (node (lf 66527500755017) (lf 8560172030501967134728) (lf 66527500755017) (lf 66527500755017)) (lf 85771235786780)) (node (node (lf 8043492070650799079562) (lf 8412580088802280210486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 179227241021511) (lf 1130507970007253012) (lf 179227241021511) (lf 179227241021511)) (node (lf 9224480056518695862450) (lf 828747003763834900) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94568469331996)) (node (node (lf 125905692565637) (lf 8456503354) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 1130531060959739942) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 828750302701420570) (lf 3227913) (lf 3227913)) (lf 85770363469852))) (node (node (node (lf 1122439) (lf 918828887084318764) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 13691191372) (lf 3691421747) (lf 3691421747)) (node (lf 15369789603) (lf 8559955857719852957704) (lf 15369789603) (lf 15369789603)) (node (lf 3244383) (lf 8560081977201117233194) (lf 3244383) (lf 3244383))) (node (node (lf 14161207443) (lf 8053653556) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 1130480481410842632) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609002) (lf 7010429357724455305228) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9329000500)) (node (node (lf 8117288054694580748428) (lf 981884782781349942) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979623499) (lf 1130496975293464602) (lf 58829979623499) (lf 58829979623499)) (node (lf 1693419988264583272) (lf 7305676346494193844244) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 819740900531290140)) (node (node (lf 1035927981061849222) (lf 918839883542921280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404363979179180050) (lf 1130511270421233712) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3162395) (lf 6272631663363885400096) (lf 3162395) (lf 3162395)) (lf 94565113888808))) (node (node (node (lf 1155085) (lf 11543412780) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 15435874388) (lf 105015777091763) (lf 105015777091763)) (node (lf 125909316706469) (lf 828750301493461000) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 1044943977549987910) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 119853881704500) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 8523735147) (lf 7453178237092054122508) (lf 8523735147) (lf 8523735147)) (lf 9329000532)) (node (node (lf 158333969637404) (lf 100064014827574) (lf 158333969637404) (lf 158333969637404)) (node (lf 51132458688525) (lf 1130514567882424352) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056381) (lf 8560289130689348747284) (lf 2056381) (lf 2056381)) (lf 864776895999770652)) (node (node (lf 11544125578) (lf 125357211287616) (lf 11544125578) (lf 11544125578)) (node (lf 2023623) (lf 134704134553680) (lf 2023623) (lf 2023623)) (node (lf 3391789) (lf 7674728328156437577760) (lf 3391789) (lf 3391789)) (lf 6442926120)))) (node (node (node (node (lf 1597575) (lf 119853881704488) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 786504) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241869853) (lf 1103509465343000646) (lf 6241869853) (lf 6241869853)) (node (lf 3506497) (lf 1044936279626416164) (lf 3506497) (lf 3506497))) (node (node (lf 1695883) (lf 1026920777309929524) (lf 1695883) (lf 1695883)) (node (lf 32439015923739) (lf 14630764634) (lf 32439015923739) (lf 32439015923739)) (node (lf 127008828350631) (lf 828759097586614280) (lf 127008828350631) (lf 127008828350631)) (lf 3539325)) (node (node (lf 1515681) (lf 918834384642457654) (lf 1515681) (lf 1515681)) (node (lf 97926681115941660810297348) (lf 1130507969470382092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007251) (lf 1044936278015803404) (lf 2007251) (lf 2007251)) (lf 864776894657396764)) (node (node (lf 12013887651) (lf 8053751866) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 101166210785318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195139) (lf 7305766419586253045782) (lf 3195139) (lf 3195139)) (lf 10469670940))) (node (node (node (lf 4630683653) (lf 864785690750517292) (lf 4630683653) (lf 4630683653)) (node (lf 909375) (lf 981896875395989580) (lf 909375) (lf 909375)) (node (lf 122610177917086) (lf 828739306377019400) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342673) (lf 909828290939273254) (lf 3342673) (lf 3342673))) (node (node (lf 1204243) (lf 918839882200645684) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 15301853284) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139051561) (lf 7674755336560062316552) (lf 57731139051561) (lf 57731139051561)) (lf 112159246352424)) (node (node (lf 1286173) (lf 12214403126) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 1130496975025029142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958517) (lf 8781343814799604269076) (lf 958517) (lf 958517)) (lf 864776894657495068)) (node (node (lf 125355399856260) (lf 125352782102586) (lf 125355399856260) (lf 125355399856260)) (node (lf 184724396580940) (lf 1130507971483648042) (lf 184724396580940) (lf 184724396580940)) (node (lf 3195149) (lf 8781370839695903424538) (lf 3195149) (lf 3195149)) (lf 1035913684256079900))) (node (node (node (lf 1122313) (lf 864785692092792876) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 1026940568519524436) (lf 12282388643) (lf 12282388643)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 7305793455477668479024) (lf 3490145) (lf 3490145))) (node (node (lf 46732801122323) (lf 1026932871938015284) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115557171377) (lf 1130491476527284232) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742797) (lf 7674512144379207122956) (lf 7315742797) (lf 7315742797)) (lf 100064886947894)) (node (node (lf 8117414157133615890572) (lf 100063611977782) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416455883) (lf 1103490770692259866) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056315) (lf 8781442893991406600212) (lf 2056315) (lf 2056315)) (lf 819740902544556060)) (node (node (lf 26940786663433) (lf 1026926274868314176) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (node (lf 3391773) (lf 828753601639006240) (lf 3391773) (lf 3391773)) (lf 100059182432296))) (node (node (node (lf 95118293082253) (lf 11543511084) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 8456585300) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003056068993060733092) (lf 7674566185375712411656) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3252619) (lf 1044949475108126800) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 7114326068) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 1130517864806744072) (lf 13356277955) (lf 13356277955)) (node (lf 1958094) (lf 7305631306099873546252) (lf 1958094) (lf 1958094)) (lf 119856096428122)) (node (node (lf 106113677910173) (lf 105560230330426) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912724082885) (lf 1130494776941264932) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105533) (lf 7305631311597431685142) (lf 2105533) (lf 2105533)) (lf 8486367050803601473564)) (node (node (lf 26941055131685) (lf 105561170198592) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133398278219) (lf 134705745166440) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424565) (lf 7674755349754201849888) (lf 3424565) (lf 3424565)) (lf 105558753935400))))) (node (node (node (node (node (lf 286739) (lf 589864) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 981896874993221704) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 1130517868430622782) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 7305658340891777351716) (lf 3408183) (lf 3408183))) (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 119853881753690) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029942616103) (lf 6272640657369000624136) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473785) (lf 7674737351848366751806) (lf 3473785) (lf 3473785))) (node (node (lf 12416458903) (lf 15301640244) (lf 12416458903) (lf 12416458903)) (node (lf 14161600707) (lf 1103463281961631756) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (lf 1138784)) (node (node (lf 1335331) (lf 112155823800378) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 138001058660388) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941693) (lf 8560027923010472411158) (lf 1941693) (lf 1941693)) (lf 85768350007324))) (node (node (node (lf 1597603) (lf 8456503336) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 868424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241820701) (lf 1103509466014089296) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 8560181053094384680996) (lf 3162439) (lf 3162439))) (node (node (lf 9731940489) (lf 105557411708980) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 15435874400) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266394310) (lf 891813890416492552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506559)) (node (node (lf 50031738724379) (lf 100062672142390) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878448541828) (lf 1130488178797658132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023603) (lf 8560181039900245147660) (lf 2023603) (lf 2023603)) (lf 85769020833820)) (node (node (lf 55528894275619) (lf 14630469690) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040730831) (lf 1130511269750145062) (lf 16040730831) (lf 16040730831)) (node (lf 3416479) (lf 8191246163922941165590) (lf 3416479) (lf 3416479)) (lf 119857237147676))) (node (node (node (lf 13221568645) (lf 11543150636) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 112158239883340) (lf 35737416605737) (lf 35737416605737)) (node (lf 1585320401323032608) (lf 6272559592575707807752) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490133) (lf 7305793449980110340134) (lf 3490133) (lf 3490133))) (node (node (lf 5570224147) (lf 1035933474257109044) (lf 5570224147) (lf 5570224147)) (node (lf 12886466718) (lf 1032298) (lf 12886466718) (lf 12886466718)) (node (lf 1908964) (lf 5682263784414951669772) (lf 1908964) (lf 1908964)) (lf 94567328546860)) (node (node (lf 10478164982626875818004) (lf 918834387998048310) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453641) (lf 1103490770423824406) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447)) (lf 85769020932124)) (node (node (lf 6912663591) (lf 8456585274) (lf 6912663591) (lf 6912663591)) (node (lf 114912791199888) (lf 1130525563669954602) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227925) (lf 7305703371390492999706) (lf 3227925) (lf 3227925)) (lf 10469965852))) (node (node (node (lf 145140367032329) (lf 11543314476) (lf 145140367032329) (lf 145140367032329)) (node (lf 1387172460461703188) (lf 7114326100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 57731139018789) (lf 5903651732698609958920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506533) (lf 882809992917844030) (lf 3506533) (lf 3506533))) (node (node (lf 10537312403) (lf 119852807913524) (lf 10537312403) (lf 10537312403)) (node (lf 7121298999747529801888) (lf 1130496974085505032) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676941) (lf 7674521151578461880332) (lf 15906676941) (lf 15906676941)) (lf 1105992)) (node (node (lf 12819095707) (lf 1026920779055136822) (lf 12819095707) (lf 12819095707)) (node (lf 981896882577490058) (lf 1130534358689366042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056411) (lf 8560145015501272629268) (lf 2056411) (lf 2056411)) (lf 85768349892636)) (node (node (lf 57727112224777) (lf 105561572671552) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726246480931749908) (lf 1130534360165761072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321)) (lf 8053489704)))) (node (node (node (node (lf 1138821) (lf 6443139112) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 112158642372680) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224371956933029609626) (lf 1130534361105285182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 8560054952304818077732) (lf 3391803) (lf 3391803))) (node (node (lf 7527046286980976582794) (lf 94566456573996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076626847213796245654) (lf 125358956118106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643271) (lf 7231871349203642138632) (lf 128108608643271) (lf 128108608643271)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847))) (node (node (lf 1515671) (lf 126451891093556) (lf 1515671) (lf 1515671)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 8560054939110678544396) (lf 811091) (lf 811091)) (lf 1138794)) (node (node (lf 11208532131) (lf 13690830906) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 1130514568150859812) (lf 121510062301325) (lf 121510062301325)) (node (lf 14093884496544902529118) (lf 6494019608349008805910) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 918820092333621276))) (node (node (node (lf 1409359877) (lf 126450951569448) (lf 1409359877) (lf 1409359877)) (node (lf 516145) (lf 981896874993287244) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1103512766159634536) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 828755801064947750) (lf 3342663) (lf 3342663))) (node (node (lf 10805715081) (lf 119852807700532) (lf 10805715081) (lf 10805715081)) (node (lf 35738356244535) (lf 8456585312) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908841) (lf 7305766411889671651336) (lf 1908841) (lf 1908841)) (lf 85771235524636)) (node (node (lf 120407060603027) (lf 864791189650931766) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1130496974890811412) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 7674521155976508391444) (lf 1859795) (lf 1859795)) (lf 7527046286976412385308)) (node (node (lf 55528894341157) (lf 7114326074) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 1130517866820010022) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 8560289131788860375062) (lf 3383707) (lf 3383707)) (lf 85769021292572))) (node (node (node (lf 11074183301) (lf 8412535047308448284716) (lf 11074183301) (lf 11074183301)) (node (lf 11879678096) (lf 126457528238156) (lf 11879678096) (lf 11879678096)) (node (lf 7181492323) (lf 7231790284410349322248) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 8560181054193896308774) (lf 3440987) (lf 3440987))) (node (node (lf 12013707411) (lf 105561572507700) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 138000521404464) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930564976683) (lf 6272559594774731063308) (lf 59930564976683) (lf 59930564976683)) (lf 112159514787892)) (node (node (lf 86322065875085) (lf 12214501430) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 1130491477735243802) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023655) (lf 7674593213570546450452) (lf 2023655) (lf 2023655)) (lf 819740897981153308)) (node (node (lf 126455045701766) (lf 105559559307328) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 138001058758704) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 1044936278955327514) (lf 3227927) (lf 3227927)) (lf 864785690750451752))) (node (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 15301640276) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598678058756990325784612) (lf 6125039683181291503624) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3441003) (lf 1044942878038360132) (lf 3441003) (lf 3441003))) (node (node (lf 152835740327954) (lf 8053751860) (lf 152835740327954) (lf 152835740327954)) (node (lf 9445602264933327044768) (lf 138001058430984) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1957999) (lf 828747003226963980) (lf 1957999) (lf 1957999)) (lf 112159514853452)) (node (node (lf 8191210140627843104918) (lf 100064014712886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388921869) (lf 134702523744288) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105595) (lf 8560181044298291658772) (lf 2105595) (lf 2105595)) (lf 85769960505372)) (node (node (lf 3020251171) (lf 1026926274868412480) (lf 3020251171) (lf 3020251171)) (node (lf 1827015) (lf 134703463465030) (lf 1827015) (lf 1827015)) (node (lf 3260709) (lf 1044936279357980704) (lf 3260709) (lf 3260709)) (lf 12214255656)))) (node (node (node (node (lf 1138823) (lf 8456405032) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 688200) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510321755) (lf 1130514570432561222) (lf 6510321755) (lf 6510321755)) (node (lf 3375425) (lf 8560081973902582349860) (lf 3375425) (lf 3375425))) (node (node (lf 1302673) (lf 864791188308672564) (lf 1302673) (lf 1302673)) (node (lf 12886417590) (lf 119854821359706) (lf 12886417590) (lf 12886417590)) (node (lf 135805324288199) (lf 6494019600652427411464) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441021) (lf 8560289163674697580624) (lf 3441021) (lf 3441021))) (node (node (lf 1515669) (lf 983092) (lf 1515669) (lf 1515669)) (node (lf 55531042054213) (lf 1130500272888872972) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023669) (lf 855785093665898508) (lf 2023669) (lf 2023669)) (lf 1106046)) (node (node (lf 11476983971) (lf 125351037141050) (lf 11476983971) (lf 11476983971)) (node (lf 8117504253868195217548) (lf 1130496976098770982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105536) (lf 891813891356016662) (lf 2105536) (lf 2105536)) (lf 981870486714220572))) (node (node (node (lf 2483134469) (lf 983080) (lf 2483134469) (lf 2483134469)) (node (lf 909355) (lf 13690896460) (lf 909355) (lf 909355)) (node (lf 192422991364191) (lf 6124949611188743929864) (lf 192422991364191) (lf 192422991364191)) (node (lf 3211601) (lf 855785095410728998) (lf 3211601) (lf 3211601))) (node (node (lf 14027071633) (lf 475188) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 126459138850916) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500754985) (lf 7674737322161552801800) (lf 66527500754985) (lf 66527500754985)) (lf 85770967449628)) (node (node (lf 981871590655615114) (lf 864791191127326774) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 179227241013314) (lf 1130488178931875862) (lf 179227241013314) (lf 179227241013314)) (node (lf 991349) (lf 7010456383720266088468) (lf 991349) (lf 991349)) (lf 774704906270769180)) (node (node (lf 94569074278532) (lf 125351439925306) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750395977) (lf 1130534359494672422) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681)) (lf 125354795368476))) (node (node (node (lf 1237127) (lf 981879282807029804) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 13691240524) (lf 3959857203) (lf 3959857203)) (node (lf 15504007363) (lf 5903633718300100444168) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 1044936280029069354) (lf 3342687) (lf 3342687))) (node (node (lf 12013756563) (lf 8456306740) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1130484879457419272) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288167125515646877738) (lf 7231790286609372577804) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1138740)) (node (node (lf 8117414157133615939732) (lf 1026920777310273590) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1486237360156401730) (lf 1130500273828397082) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1693419988264583272) (lf 8781415872393642328084) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 8412535038512355262492)) (node (node (lf 26940786663461) (lf 112163071557696) (lf 26940786663461) (lf 26940786663461)) (node (lf 1794259) (lf 1103490772168654896) (lf 1794259) (lf 1794259)) (node (lf 3195163) (lf 7305649331493499338784) (lf 3195163) (lf 3195163)) (lf 11543085096))) (node (node (node (lf 1206988891270258692) (lf 8486484153190006341676) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101717107957927) (lf 126451891093588) (lf 101717107957927) (lf 101717107957927)) (node (lf 128108474179749) (lf 7231844327605877866504) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359091) (lf 936859785516154954) (lf 3359091) (lf 3359091))) (node (node (lf 12282224791) (lf 14630469684) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 1130512367248523272) (lf 5033730115) (lf 5033730115)) (node (lf 8523735143) (lf 8781343810401557757964) (lf 8523735143) (lf 8523735143)) (lf 1106004)) (node (node (lf 158336117121052) (lf 105558753935418) (lf 158336117121052) (lf 158336117121052)) (node (lf 59928551710733) (lf 1103509462792863776) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105589) (lf 8781695095570539806740) (lf 2105589) (lf 2105589)) (lf 8043645193033766928412)) (node (node (lf 94569476931722) (lf 1026926276210622528) (lf 94569476931722) (lf 94569476931722)) (node (lf 1630359) (lf 138002669437008) (lf 1630359) (lf 1630359)) (node (lf 3457325) (lf 8560172043696106668064) (lf 3457325) (lf 3457325)) (lf 7114014760)))) (node (node (node (node (lf 1204363) (lf 125351037239336) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 8456503368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (node (lf 3522881) (lf 7305766427282834440228) (lf 3522881) (lf 3522881))) (node (node (lf 1302663) (lf 100062672109620) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909034) (lf 125351439925344) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135805726941383) (lf 7231916385199915925512) (lf 135805726941383) (lf 135805726941383)) (lf 3359103)) (node (node (lf 1515657) (lf 100061195747382) (lf 1515657) (lf 1515657)) (node (lf 125907840311491) (lf 1130514566540247052) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007219) (lf 7305793435686459179020) (lf 2007219) (lf 2007219)) (lf 918820090991149084)) (node (node (lf 15235113123) (lf 8456405050) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898083468) (lf 134702523793446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3219847) (lf 7305793441184017317910) (lf 3219847) (lf 3219847)) (lf 85769960718364))) (node (node (node (lf 4630814725) (lf 94562832252972) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 53332690051105) (lf 7231754255613330292744) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277139) (lf 936849888703545382) (lf 3277139) (lf 3277139))) (node (node (lf 1543675923) (lf 105558753935412) (lf 1543675923) (lf 1543675923)) (node (lf 8523341883) (lf 125352782266468) (lf 8523341883) (lf 8523341883)) (node (lf 66527500509225) (lf 8560199052099731406856) (lf 66527500509225) (lf 66527500509225)) (lf 9060384808)) (node (node (lf 18143888236565) (lf 100064014434358) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 1130500273559961622) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 6272613642368306118676) (lf 2007269) (lf 2007269)) (lf 85767544537116)) (node (node (lf 125355869642884) (lf 15435874362) (lf 125355869642884) (lf 125355869642884)) (node (lf 184724396580936) (lf 1130511270018580522) (lf 184724396580936) (lf 184724396580936)) (node (lf 3244301) (lf 6272631660065350516762) (lf 3244301) (lf 3244301)) (lf 1035913684658733084))) (node (node (node (lf 145138219294724) (lf 864785692898099244) (lf 145138219294724) (lf 145138219294724)) (node (lf 12282388627) (lf 14630469716) (lf 12282388627) (lf 12282388627)) (node (lf 59930430972003) (lf 7231799291609604079624) (lf 59930430972003) (lf 59930430972003)) (node (lf 3514795) (lf 7674728336952530599984) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 112157300195380) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557105825) (lf 1103472077786349576) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742765) (lf 8191020978444014092300) (lf 7315742765) (lf 7315742765)) (lf 981884783653765174)) (node (node (lf 10805829787) (lf 100064014630966) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 1130512368456482842) (lf 120410282221763) (lf 120410282221763)) (node (lf 1040507) (lf 855785094202769428) (lf 1040507) (lf 1040507)) (lf 864776894657544220)) (node (node (lf 57727649128487) (lf 1035933474257272896) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569875) (lf 1130517867491098672) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 7305658338692754096160) (lf 3440925) (lf 3440925)) (lf 105557411659816))) (node (node (node (lf 112710479126669) (lf 1026915280154820652) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 983124) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003074083391570215076) (lf 8560009900915381501960) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375481) (lf 1044957171689521246) (lf 3375481) (lf 3375481))) (node (node (lf 10805764245) (lf 786484) (lf 10805764245) (lf 10805764245)) (node (lf 13624713411) (lf 1130525561388253192) (lf 13624713411) (lf 13624713411)) (node (lf 16040902862) (lf 8560009903114404757516) (lf 16040902862) (lf 16040902862)) (lf 14630838362)) (node (node (lf 10805813393) (lf 12885426234) (lf 10805813393) (lf 10805813393)) (node (lf 114912724082829) (lf 1130496975964553252) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007277) (lf 7674566193072293806102) (lf 2007277) (lf 2007277)) (lf 864776897476165660)) (node (node (lf 26941055131661) (lf 105561572851776) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909905947) (lf 138004682702958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473717) (lf 8560226086891635212320) (lf 3473717) (lf 3473717)) (lf 105559559241768))))))
set_option maxRecDepth 524288 in
private def p25198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c2ae825b0542184434286090c1a1a842fc8ad1106a3e8c76d81d704ca24427d8cac90ace2a5c2198aac9f5f1a143414fad96b606fc5a14fab9e5e3cea321c6950c853e8629e825704cd24de16689371f42271a7d4c859111e0acc4314b3796a62d6c2968521166e0a4c1378937124d3e9e16b8b58926f24dc15782bd13fd24de4b782b3126d3e9630b82a09f473e4c30bc2d10c2e18327d0c2b7124d3e7e12b82649f3b01bc0fa4f9b82ce0b2a7ccc1ed05c2175c5878b1704062e0a0dfc165037d3e5603785671f293e5e0378567005a00bc58e8b351f2b03340a781389f27096c15e82a09f230e9c27e4f8f8d421a7c77c4b2996521f5a7a8cb5509a22d82594c23f1ea21cc45948f271746075c0ee8b8715de3e3c787c097015e3c3a7c7c04500d53af675e8ada9ea33c747c38f5105960a1427c85210a56128c7c6c3f91f170ecc27e4f51965208fc290852b014605ac0b6816109fe3e047a84f89874e02927c3c22b1f0b08b45cb4f83876610f27c0c4a307f109ee0b5827b05953d5e0538f56969f03347914b299ed63df47bd4b0d831e06da585cb0d16522c2409f8b0a965305140a08b26961b2ca45a7814316193dd629e8f749eff026427e4f7d814613f27bdc2cb052a0b1a7bac2571dd12c3e7ba8b0f16253de6016805e9eef00b403c4f75840e07fc5bf4f738bce3dc633e85b49edf159c57c8ed715ed3db60ee8f5e9ed708c42cf4f67817a03147b34ee984ca3ba41504f698d4218327b3cf2316a53d9629e82651ec73bdc2ab4f6182322b9a587c1fd161d3d7e017805e9ebb17ec13242d98a5a14840b082d9051e0b2a60bcbad0916305a7adc68f0b793ab628a856d1d5a19da2d7c5af0b253d6602580889eaf01b402080889eab15d42b980410086056a78cc3a11e313d4e33e862a9e3301b42b38f189ea315d42b7852d0a420a3c17882c49e9f0bec19b4f4d804607e27a5cbdb1dae2f620dfc06f037d1cc62cf82310e612f3e11b859e964b011476247318b3e2c943988bce96db01cc1d080a48e633cec78e80590aea15cc2b3827905b20b2c0e6809b014605b40b38027031e05641b4823116da2d5c58b8b8317722f845ed81410802080c3984f498cfa173a7a3c23717753d1634685ca9e8306b44234f2580b209e40e645db8ce6176a5c6cbcf03c62bba592cb250b3d2e2e5c58ae106862e32592c06d1e8608dc1188bb88b3f15d42b88f250b3e01b45928b951e8208847a1c19703f13d065ca8bff1e7f0b5c13c82c49e67015478fc04100d52e565db859f1e4a3ccc5f3821104662f32592c59f1e4a085410b8bcd04562f9a2ebc14d1e55166e2cd85cb01e1167e2cf809b1e3d167e5928f251e763cbc5bd85750ae62e545e68f3f1e3e027c0b6816b02ce30b45a68b6702b205040628233176e073413680ef0b9617342cd859f0bc6175c0bb812b025210cc0f987c49e3f3c9479d8f1f058d3cfe7928b95179a15d42b88227031e08cc5db4f3d8d1e175a5cacb251e4a3cec7978b7b03f6159c10781f9172a008c01380371e462d9c0a080770b76166c2ea8f3d058e028c0b6816b06d230b45a68c23018a10040954f3d9e4a3c7c79dc5750ae23ce611282291e6b01c479a4f3784523cd60c881f89e6708b45db4f318d1a189a797c16105b60b1a792cf2517fd3cb62f181769e1f15d42b78f0e9e57159c794c06f026d3c9e296852100ae01641478f169e4b3c945f382d7058e025c12542d982c20b641634f259e3a08ac5e645a38b46173c0784f2382ce3c0a790c5cb0d1a16c22e2c68f0b893c7e16b8bfe9e3b01c40fa4f1986fe0d92336c6950cd906fe2b38f18837306e400981be9e3701bc78cc0d302753c5e04f82ca9e2b025c1654f1380b23c460c781cc9e1f02c417882c69e1b150c2c88f0b9d461552784c0151e0f009c0db4eb5808e3ad2782c5910b5f1a7c2d786918d2215b2781c5671d4b01bc09d460b8a863a922d6c5ad0c15169e150860d0c1e16bc2d385f90cfe181c132855703b609c2774cee90c193c060cc819b0a6901fe154842f00fd16ae2d586889dff03ec1474efd8a8a12d42aa4efb824e051a77cc5431ddd3b8e771860c9def1a0477ac6950bf516a634185a90c360b42779c1950051185e2d786169de3152c2c946058d421812777c55f0b253bb62fe82d30b52186a775c69f1dd31a842fc4ee784ce3b362b68ecd0bf93b9629b85588c8b1a1432246418c82192e350864a9dc71a8433f4ee18b5218241394edf8bbe060e34285fc80ff060c03f81589dbb110c1e5c6830d0a196a1e0c3c101320f2a76dc54b056e09c276cc011004a0c9275fc3051d7d3b5e03983a9060a0da276ac05b0a9e0cf2769c62d1da319cc2e84ecf80b60ea424bc33d091e125c29a4ecd8d0a1a5a0cac193032a14d2765c3b30149194e34686529d930e941e44ec780aa02c40354ec580aa01aa761c0b51d830b841284ebf80e60ea41b04ebd95f2100457f4ebb87463ae602d82fd06793ade1d183c89d6b0154059806a9d67058c1d2843c9d6315b416886930d2a1862757c42f0556162a756c6a10d213aae29b855708da3aa634086638d2a198a753c20b0ada17dc33a869883ab128c0ea4ea58aae1644751c67f1d431a8434f4e9f8a6e12fc2ad4e9d8a6e151c2ac4e9b89be20d274cc56504b60abc14f41d5832e07522aac5370aa9) (q (ReplayFast.packedGroup 6 0xa5444689ff0ab20a4c0b389050be607845cd4559906a0aec13185fd02160a642d3860d00ba2d3c14a888d13fe150c29b81c1159212fc2ac86810d061a5434285fb0c36183c16882b313052b262ae81eb0a321a1a4ffc53703d207745da855d16f209e43408c0d0d2a0b3c2fd860e911b042c15d82630bfa0a642d3860d0a6e12bc2ae86810d2a17ec4888f9f138517ce08582bb00ba0a642d38b4f037e14b429085f31ef60a4a2f9c299106a0aec08582630bfa169c02e8b4f052a183429b855d0d021a542fd860f0d0e19d42f981c1048a07aa307c97d1f3e23222d3c1bf00de15d429685210ae2057c2eb8fab111a0a322aec5370b4d0ae614c810b00de0ae40af8f030bae008c4ff42b984c62b3408581bf16720a642fe806f057609b441a805d0aea14b429085710c1a2d3c2a18fbb052607047a1822704423e5411f8b2b005e02fc2ac80ef0d0e172c33a868d0be616c40f584bf00c10a662fe826302160aec41a805d0c1e0ae42ae8b4f052a3eec7ce8b7f159a2e247d48137170607a412385a712fa232434082990d2a3d7209bc06f0aea15cc2b3824b012e02ac09b89139e0603340ae455d8216098c3078f9d00de20d415d856702be04dc2eb8b87030205fc2ae8b891f522c3c1258b828abb3cbc13c8b8303ba2df215cc10b0c1a01bc2b3815f026e17f441a855d030227f44e282b91225183e08582bb0c1e06dc0df852d0a42008c0c78f23052522d612382d48c1f01bc2ba85730ace0044027804b027204ec0af815c8bfb245408585fd02be3c0c01185d7138e098c0df806f057614b4290860f111e27fc45a8b65051922d62ba852d0a4215742b88f75055a22361498f431d860892307c15f1e06004401185d7037e14b429081fb1f3a06dc5878b831e5e02d414682950495098e085806f106a068413185fd02be3c0c2eb802313fe24540d4888e84c7223429b883503ce078c08582bb00ba169c34186850c36183c1318b4f052a22d44648a2985660b42307c83503ce223429b85a70d061a1430d81e30342042c0df806f057601740b8815f0c1e3c0c2eb802313fe3e7451481a905aa23247cc82e1177128a6085806f0342057c2eb8f03004627fc02e8835057606fc307855d108a216415c829510c5223641a81a1021601bc306815f1e06175c0118913035222344ffc5750ae207e4113460f8a5a14841468f2f1719183648985fd0576042c02e8b4f052a20d42ae89fd138a0ae61598fbc84c720d40d481e703c6068415d810b00ba2d3c14a853d0bfa06fc03785750a5a14842b885a705721a0c12b82630d0a25f442c861b05a20ab41498f4313fe089c7ca8b2e857320d40f3853d0576042c02e8b4f0bfa169c34186850c361a0434a860f03c60a5430682b905a127fe2b885751f8918362ae897d054a08d415045fd8576042c02e8b4f052a20d44e389ff122a2b2429e82570c1a17f413281e303ce0b5430f855b0c421a2a2fec60d106a0aec085805d169e0a544ff8915159214f430185fd0c421a14345861b05aa07a42ad460d8aba20d415d810b00ba2d3c4e3829513fe24545648fbd037e14b42908fbb0526070412b853d059e183413285ff0cea17cc0f584bf145118362ae88350576042c02e8b4f138e0a544ff891515923ef412b85750ae206840f381a91f523efc350860d054a3f160f682211f87089c7e0c0ab04a13efe29e867f0ab53ef612b8f750542078c30b4fbb82ce3dea5a7c1bf0a5a14840908b4f05193e067c084fe9f731a8c7dbc6950c1d3ed60ba80ef1f673d242f34fb1812e09427d2c0b504a13e8e31e8f598c2a170a5a8c5b10d1a172c079410b82162c9c08b8b588e8f02ac10b824a82172d6408e8f5916ae15d42b980db02ae2d6415d82950e8e2c2c7748b5100da3e8c5ad810b1e862cde11a8b5482170aec5ac8295106a2d4c59b81d902162b6a7d1cf5916ae15d42b980db02ae2d6415d82950e8e2c2c055827916a6092c108823316a91d1e2ae87470efe1f143b5825705663e927acc2bb16b220d408f8adb03ba2d4c13c822f16b53ba603680ab042e3d62568cfaf0c35155e2ab896f8ada1a0434a869291fb05d42d185e68a3319d42f942bb8a32270c15d88fc92db0044020815d027123f628c89c3057e25ba07fc10101fe0baa2d5c5ab0c8d164e1e584448a3320d428c88b50a7a164c4e284bf1305164e2b389a5138e164c4e2489f8ed6037c4cc469f85ae0b122c9c5a70cfe1a8434f8ef9086626ba28cc593113e164c41a855d04ae0a8430686a10bf219fc4b6853d12de146429485710a86155c13284af0976068423d89608b4f150c2ab45939f46157412d85930342169c1628ad11dd223222d3c5a711fa2faa5b2c1611e5e3c8c2eb802300223cec0db48fd8596059c5ac45a791fa0b2c47e8fb302ce05b45b2854b106a159c2ae85a691fb164c7d9854b106a159c2ae8b5b1f6a2f44170890502d230242d3cfb10b4e23d421988fc920b01bc2b3813b026e15d42b980230022033448281b69f6b01bc2ba85670ade08fc176815f030204da482c21702b9193634a864c8b273ecc2a5825b0aba241415086130c421aa47d88592920b152c41a855d0a6e169c48285570d021a543078f92920b14642948571095e12ec23d89048b4f14dc12d85a69f67096c41a855d159214dc2a385a712293e8e16682c512d6) (ReplayFast.packedGroup 6 0x2e8a2e7c5b5039204a40018f67056a2d4c0518fb502822c445648b97046e27fa2dac1290392000c0518b9b09fa3daa158c2fd0649000e00182b10bce19f42da85cf0d06070c02f4683800203c2158c2b1000605b40bc8175027a2c3c2e5868d0b62070c02f802b005a00cc1168be10882025c04d8b1717aa1a0c5ef4b0f8ade000c13682c50aea05c415882f1056a23f407880bf022e2c9a47ec0c501e10ac6001826d056a1a7c5ac80c505622e1c446c59b0e8d0ac62fe82331775000e15a822d05622d5c5ac82d700050ac611680c505723ed42e5813d02821a3400185b10e8e3eec16b82b08e8f0764018805e85632c6c7748b868253072415a82b1025208b44468b5b17a2031415c8fb50b9604f40a0868d0e8e2c742d880611dd200c45c4488d847204a2158c1c9056204a65d2812916223f1411a8b9682530ad45a981c9013605040ba81290bd20a6c3398b970b8207d40fd85f1805a01da094c0c502510ac615a826f16b60314158813d11f90ac613780ed1119072607682cd056209b416285f104de0724446c747111a00b40188b1d17123ba41168b82911b0ad45ad80c500c2166e2cd85b08e8f05c407682b502de2c3c603874718020d0c4464b0f868e22361f78c028e8f0ad45ad80c50146025c07885cb0d1a16ec3a383c306d60e347bb8b1c8e8f025c04d813f02822cd458e80490d070e3404541c98aea15cc0b882b502b209b4162826f16b60314076816f0146025c07885cb0d1a16c40e483ef18060d0c1a38c01180e0e341e141c98aea15cc0b882b502b204f413682c504de2d6c076816f08620184033803103ba07245c145f1859a0ac413682c5056a2d4c5d280c5055e0adc5d185f1027a04a609485a30bb117c615a8b530ee204fc08b8b2c85630b3415a80970562000c5a982b90b961a342dd85b10d062df4018805f03c62e6c5d1824b161e07ec2f88b108d07025c04d868300be00ac0168b111dd202245cd82151f0d1a0e15a8b53059a025c1228b9b1dd2092c58881fb005a17c2001c2b5012e08b4001825116ad000e11680030572172c34685b11f622c5c7dd802d03b2017a2f8c14100ed000e04b8b430572172c2e8868d0ce616c42f8800303ba07641288fba85630b3415885750ae605c415a815916860ae42e5868d0b62174433985f1000607640ee85cf0cfa1764062813d111a04ac094840103922d945f081ed02da1a0a0e4cac90e8e2e445bf816d16f22e22001c0a300be08b4119823b000600c45b281c91592120c27f8bcc96870ad4116823316ae2b245aa488d9f5605c42db888d0be215d42b98171056a0564051809b0ace00cc5a18365070a021c0fa8233177d2d0e0188003171e2e2c0ee8b429717028c0e482390476120c60284ff172922362ba8573056a05640ab805d00be01840ee81d9111a2e3c5a1c74717b5223602480a30136159c76b836506d20e145c580871e0d0ac62ba857302e20ad40ac813d0146026c2b38b53018a0ae42e585cf0d1a19f42d885d9025204ac1588bad1dae0d9478c838517562ebc5d38347059f00cc03042b188022ec40b682b117490ad604d856702ce057c5da8b43056a3e045d28b69181a3efc5cb8f9d03f207ec0118139027a22341678b9b1f322b243398b110b8201da446cc0d02ea3ed42f4888d0ce62cb42e08f9500ee2c427c0c60f02d2059c0df8fcb177a183c05185210a5608f47c08bcc9f9b08d41158bd09f9705a40b381bf014614842958235046e3e046074fc998122f2e11a8bc68b7b128c27f42b5976a057c0b3809b0ace2f2c5d28b69181a3efc5cb8f9d03f207ec0118139027a0ad434785bd00ee2c447e2cac9045e2e6a15ac5e5056a05d27dfcbb502ce08d45d24c0d805a00bc5888f9516592f2e30781671f7e189c34685b11f8a00c45e58bbd046e017c60781e71eea30325e5cfc500623efc313868d0b62183c11a805f03ce2f2c7ba8fc7847a2f327e2c26d02ce3f147e3823517113f1e3078fc516fd3efe7df860f04da059c051809f0136159c0e6802706d2301411a8bc29f7f183c091826302ce3efc268823d17793f1604f8f109f7f183c0b380a31f7e13fc30784831e9e128c601823517813efe607823517992d0e5da8167037e2cec5a1860f046a2cf27dec441077d3dd60518f73892a13fa5dac167037e3dcc7ba8bb503ba07647ddc23316c93eae3398f989eeb3dd45dac239176a059c7cb8fa996a2017a4aac56712aa0acc4904f998ba203ca7bac1d904723dd25bdc4fd16f53dd60b38b890bfa08cc5de4bb59eea070c5da4f7582ce06fc7b9c23916853d761668f2583f6092a5dac1670136159c1378f9700be16cc34785bd045a08cc5e88bbd1f3a2b240fc81fb163a008c03b813d02712e3605f80f097072f441378b3e96f3031414d826f02520ae44becf490bb124de49b897c96cb2e0c79a8bb896732ce45b345fd832217f259cc29b1799189633e8624965f06441124b2b8c2a18ba587c0ab15922e5c11a8ba5159b0b5c1284ac980da08440fa49ff89fa2eda4c1c04b042a24160c881b6911b030405f8b53037e2cea341cbb905362f42307c0711e85183656882d48bfb01c410781f68bf73dcc0ba45f3831e3c922d3c07700c215667b885be85730314077429982ce0b1a131c05d0a5a148441a82bb021606fc13185fd05320ae42d3860d169e))) (q (ReplayFast.packedGroup 6 0x724307862b17750afe22082be8c570ecc04c81c90c1e18ac7608b71046a2daa315c1c90c1e049415f84411f910afe2b389a1151a2a1c0f982bf177907260e48003058e0b5c79381250ace18bc3158631175e02e459084fd014a2eb42cf80710dfa13445cb463183920494317862b09fa167c00182c705ae3c9c2b3863117e22fdc76b80b917e6029403886fd09a22eea318c62b0c5e072400182c705ae3c9c09285670a52148419784fd0b3e12b42458bf70df602e4052462b8c5e07240018f2f024a159c315863116d22ec42208a888c630ab411d8bb68c5f18bc0e4859f00060b1c16b823b174518be00181c9058e0b5c1d38bf703920ec400182c705ae2fc40e48003058e0b5c5d181c9075a000c16382d704662e2c5f982fb04f6000c16382d7024a18a4347863106ae0dbc5dd8ac9163507263178b11180e02e409280030ace3d6427e8bcb1ea2300c02d8ed7180a02942b3807103921bf27a8cbcb174a159c2948521065e3d427acc62f1622301c5d281250ace14a429083a3074e300c2568f5917953d462568f5896233d445884b2d82822cb27acc48b15253d46094862f074e08e45d74f078d1e18c2600c07101490d9603983648c5f18bc5884bbf8b1a2a72317c62f177e300c1d88128977f18bc09483b104722eaa5a1c1fb00f518be3178b1189fa04a2317c62f174a04a409283ad180a0bec5888b1d971609ea588c6290d1e18c41ab836f04662c745648bbc8c5f04a41d6809d068e08d411c8b43172e0bec56481f506622c440fd862f06de3d645d34bb789fa2f2a315c52d0a420b1c16582d707e60a3a092c1250ace000c315843c976b0184002833096cf0a1416549bf8ace0da603983688c572ed409285290a420ebc1d98bcb0c56300c4df8bd90e622eac25681dd169320c441a84f1107126fe0018bb5024a0ebc600862b976a04941d98bcb075e0e9429485210c56301c4df8bdf0e622ebc256848b03ba20c24dfc003176a04941d2862b180e0b1c16b8bf68c572ed409283b3179608dc315499385f60cc2315c12507662ed431589930c1e1cc45de4993824a0ecc3158bb51796262e118823b173518ae5da862b0c1e2d9c5de462b976a04941d98bcb07560ebc1d285290a4212b431589bf13162edc5648bbe931715cc2b8807506de0e6c4c6899309e2262a315cbb50006049c5a4862b176e2b245de82c705ae2eea5dbcbb5024a0ecc5e5823b16212d265da812507662f2c1d58b488c5700b417d836f00f216fc33e862b176d309602c80a4982f0d341dc4bb5846a2ed2607c099049d26fe60b89be976b08f45da4be187de2f025e6c56708792ede1a38330976b04945db8bcd00e23d0c5da4bd5845e08e45cd4bb78ace000c7c14b7b846e30b238fc4d10536270a092cb7b176e30240928b7b185a1c7c1188be08e3f000c38f82c696f72dec0928bd5181b08dc5e54c0198060b1c16b8bf0964301cc2b38b2097ab08d45bd4b21874202e4590836896f7159c5bd8ed7000614842958bb717aa183c5de8be585960a141fc4bd5824a2edc5e58003025208c411d82c717360b5c5d14bcb8b3e303a5dfc23b172d2ede0928b3f024a2ed61568128974f00b403d4b91813209425bdc401024a308c5c8807116f52e4611b8bc296f73d0c5a4c23b175904965c38f91024a13f213dc2fb030f0d1c199412584f63084612809d0762306c17d834716f630240928bc700060b2c1a3827b18420bec0c38ba68e3f0b5c5fd418784da18b433985d104662ec414282b9169104967a181f91762061c0c88b9103b200c403185b10d1a166400581250e3d2dee13d809d16f62f2a5d3c3331717120c27c4b7b9e8608e45d8427b89fa2dec20085210a560ec41d6827b07f12e0e03881f900362e0a5bdc2350802159c5a18b7b00e60eb400e8368970715d42b8807103ea07e4052819117052e26004833096430074052471f8e3e08cc5e3471f984a0d4c09185750ae615c41168be115923cbc590839b02b20dbc38f4b87875a13f213dcc0504f62fca5c1c0ad04512dfe05480a496f73e4420080030ae6159c2b88b4300e60eb41b28369004e0bfc1cf822f014a07e40558bb896872f0c0388f4304722eb2593cf7100c50ad605180970791000e001860f1efa028c5a18b270b3e08dc15a8b679e7e2eea5a5c60f17752d265a5840116912c9e5938235046e300c2de8c0e964f183c5de8bc10b7a2c9a5a6cb2716992d562b38c0318123b5c2008c0496872d0c0b68b4302d62c3a5a1cb431efa000c3078b4d977a08dc6074b4380063df459fc60f164d2cee04b824e84c7098c7a88b66965b159c2c684010f512c9e11a8fc6962f10c4587c32f13db148429583f889ff3dc431c42b580060ad405189ed16ae2c3c5e8816b0e622cfc27f8f750b7a03142418be517b20d240788ed306692c3e001860f13da08d45dc49ff8062078c02f49ed8006183c05184fd0e6225567e68931845e2ef2001c0a309fa000c0b58129926208ec0944931976e08e4607468389a22692001c00316763df411d8b4c839313445de400380061a0c0e48b71023a2faa33cc6950cf214520e4c1c9000603b405182d904762dea341c2390391173e2b38955055e0adc4d441c9814607244ff45b58ace24c44f682bd12f107260018b6901da0b64094c23d1749000e0e48129000616d42e7826d0d3e) (q (ReplayFast.packedGroup 6 0x100415f8bcb09a2173c601810d161d0afe6048b710c1e3e4415f8c068df704a4001881d15f2308405886fb1846163412881290c1e2f0c5ba800315f215d42b9856f0ae20bac54689a5163e05641138b8f0282080c39b46fb80062be4290852b0b7a1bea40ec129103a26a443b4a8d8162016478f481d8252183c7c8881d135302c44d482508b7b0ec42de49a98aea15bc17589a50162183c02c8571049e3c7c11349a580b20a54788481d80062b9c14d881c9347000c08c8af0928f15d42b7811905d11bf637e82b3128d23d614d88f492ab000c38fc71f15cd24de0538f3283eb01c42ba85711e6e07d2245c0030ace3af42458ad4924f000c7b0492186aa215248ec11917d523d6268893690ef000c2ba8573160a3af457f8add13522b9c5648159165a2b5240ec0030ace3af457f8afd15ba11044d046fd8ace249c49083551239172600d801300d504a62e48128874b02e41d280a48b9313f41d883b30006148429585c915e21bee08683f88b931a0c08685c88d07000c11c8ae48b9f000c578832f00b6159c5aa806b008601047aa8b0b0f491726290852b1f1916d62da823504662e922dac81d17790b665f9826388022fea092c6730b91000e2da826305b2000c5c38730800716d413182d900060b2c142826d058e0b3430780730ace3cbc0928f2b02761bf409e80bd075a2f3c3414125800616d409282d884c716d416c800305960a1413c82c70c1e15d42b782631e56173c318c18105e1173e13180030b6a0b2c02e8f2f169d098e13184fd0a4214ac1d98630824b0b2c13c812516b1172e14c8f9b05ae0a3a16cc5b50006159c2968521058e0b2c166826d0b9601bc0df8f2b02760b64147813d004602f416b81f90df61a0a2e5c5b500060b1c0928b53045a3e9c5ab45b58b9e16d42e5881b1749172e2da85cf17a204947d68b5b0ace01bc001813b019a2cd47b685b10d1a172c05e80f09037183c31545cf8b9e2cfc09485cf8b9e13f2315cfcd0c55173e2da83b30b9e06fc290852b0c630ec41fc45cf824a08bc5ab45b58b9e18c45e582370c6216d237ec5750ae6159c37e4263824a098a341cb3d1f6a2daa318c5cf167e173c09445d184de03ba2e7c125000615d42b985671f22173c5ad8c0700de3cac09d8019019a1a0c0928b5b1f2e0eb41d88c0518060bec31845cf89fa3e4409285210a560ecc1d885cf0ba2206c5b145cf8762027411a85ce8ba304941d983b1075a148429585d116c2206e0df83f88ba3206c30780a1013a000c2b38877037e04ec01180bd039e120c13d862d046a19cc59e85d101e121de40d860f024a2cda40dc09d0006159c40d813b004607e411a881d84722e5a40dc12504722d4a37ec06f1e5604ec00c80cd0d07029405580b502b918c61a3862f92620182313cf310b6116d609280030ace2d6c5de806f0b69173e09280030ace2d7c5e085b59e9a04ea245c1ff10ad07262e785b4824b0724245862f024a08ac09286271f222f140388f43045a2eba245c12503922554318429d86d60f12092c62703920494001856717be2b3c54686fd17ce1cc45cd848b17b21a0c1d18b83177213444d28a99103a0a740f081d911ea2a5c13285431ec5122e3988b9b17ce15d42b385290a4215c4197848b095a2a444d1881b03b22d940f684d103e22f6c43b8f1904492a360e48bd10dfa08f45f346fd8392189c7c88bde8d07159c7a5462783921bf4313862f8e62262a313c6fd0c4e04942b38b130c1e18bc5468b11134e1a0c14d8be0951b1bf4589860f024a189c317812315192c4e37e81288c5f159c5e58c03177a3b5c3174a8d96722a32588c567177d1bf6313800316260b2c58884fd04f21bf2588c1c9162213f41d8822d17552c4e31381c916262c5c4aac60f12a92c5e31384fd07622eac11c8c0296270724588cbd9150f0ec427e4627839204942948521065e189c5888731172a12b45434b118c4e2c443078b4c962304a4313c62709f918be60284d11529189e0e486270c1e18bc3988b4c951b04942b389a68c5f0ecc313832f000614842958be503923f34313860f0c5d2a1e2b38a9d152a13c454946278392189c4c5c12913162e52313c1c90c4e07b437dcf8704662e6a313c3ad013a0d1c0e486fb03f20644543822d175a2df401881e300c616c4346862716392a1e0e48b9b17b62d9417d803103b2018c498c5b10d1a189c19846fb9f0a2ee2318c1c90c622e941168bd08c6307245ea462f839218ae4988bb8839318ac0e4860f00b2000c31786311e5e0b1c16582cd04da0a1437d84fd0b3e08dc0018bc516d62cf405c80c5014a3ed4036814116251bee54382370df526a62b3829b0b1a26a237dc6fb18520e8c60f4a87978a0e8c5e046fb874e0ec460c462f8392183c001863105960a1431784fd162e2f3437d462f8c62072400182cb050a18ac307862f0b3e2c5c37d83a5046e2f12317c32f0a4214ac31746318392183c543862b0392183c5a683a7180e08d45e2462b8c62072479f82ad0c56183c7a38bb68d07159c60d8bc7185a3b5c14d868318412a1e27e8b4c8c6307243078b4d09fa18ae0e4860f0c563cfc31886fd1e8e167a37ec3b117e118c631586310b3e08dc0e48f3f16951bee5bd8bc68c6314ac31581c900060b2c1428521065e18be1d983f88c5707243078b4d0c5618bc11a8bea8c5f) (ReplayFast.packedGroup 6 0xb7616e858a934b00b41a68379134701842ac807892fb3d14796497985ea0cc24b6c17700f217967ad85e492ab0c0c1944947884a15b22e3c5c70b7d24b612b829e924f166c02f492186f201e248ec3a3078523d623b84c6843b087410d858a90ef3da4348485789061312350c13d01d51a76078897d02551a6e00d81b68d330ec475c469785ea0cca111c3b10149087e1118587043d1a5676880f08d1f03142df85c11e9217a4077817504da0b34161468d85fa0ca22d1c5a30b7d1a162b6861f05a50c0e18183010a6919f6025821d07260232148c05f1e420ae2144c2890a4e0a422d7c55f0b5d125e02d84968cf70c14767460b8abe182a33ac5651f2519ce0018ebc8cd7157c786465f8abe3bc226bc56109ad13562b084d489a71584269446f8a7211ba134c53d04d1099e29e826684d714f413543e98a760fa21f3c53b07cd0f9629d83e484cb14f4132458f8abe163a14fc565053d10162b184048807158c20142a58aca0a92151c56505450a862b282a08ab714dc2ad43e38a760f8a2c8c55f0b2116562af859488d714e4235446d8a7211b2304c6850c1118ce34a867a8c431a5431945f58d2a17d22eec6950bb9168633e85a08b8f19f42e345998d1a166230fc6210c3d184e31086128c071884301465d8cbe1972323c65f0c8d178632f85e08cd319d433446658cea19922d2c6a10b49195e350866a8c2b185432b463d8c2a18f21eac67307a917a633985e88b3b1a3c2ce46238d1e188a2f6c68f0bd915b634e856c8d271a6c2b6467b8d2615b233bc6990ad918fe34b856c8a2b19ec28a45a58cee14521eac63f07a9002e2d2800a8b431684005459d8b3a002a2ccc5990015207629e8f9e903702cc75b436180e60d82048c06d01210236036808c88f714fc23d41d580b207520e6c05903990d8e039836286cf01cc1b341d180b207420e7c059039d074e02c81d283f301c40fc41f780e207da206c5670819103e2b3840e8823159c208440b8ace102a19ec05b0679022e036808a811301b4044408f80da023a23cc53f08f1120629f848088fb14fc23e447f8a7e11fa09ac06f026904ce0378132827301bc09c44138ace104a035c35300d51fce0018f6e8f4b0114763473781662c9237ec00316091a0e0018afe8bf7000c57e45f780062be22ebc00315ed17560018aea8b9f000c57345cb80062b922dac00315b9122e0018ad8878b000c56b42ef80062b52173c00316050b662fd805e857f07ec0db42bb8b2e162a0aac6750bed054e0aa858902a5098e2758220837f06fc7d98174837f09bc15c413b816e0f12085c2ef0afa0b9a035c1050a5a148403581bf0b9501ae08282bf1e2a3c5c165810b1e3a026c0fc80131e5e05ac0b685fd159207ec035800302762b62085c2bf0216041434f81c900823c5c78a806a8217122c0858105057e0b2c0b6869f1e5e15d42b9856702b20aec13182d90f49098e08282cb02da098a15dc0031d7a0aea245c2bf020a1a7c16580a31776134427e8b9485b3045458542bf8a5a148477f810505ae3ec416342bb80062b7408585750ae6159c0ac8ad502821e9209dc00315b62b7475e8ae115aa031401b814100ee04ac2dd81298d1a1752082c10505762faa082c129020a046c16c41058576072408282bf00aa04ec04b806a8277041415f805500de15d42b985671e5604ec066815d014e01aa1d2c207006e01da16cc003045e2baa15dc1291036000c15d811f15e10aee0948bd4826f02fc07741298252016408281bf00de159c2968521026e057c09d8023039a3b0c14641378252041409b8c0517d6048c0018af100b202c43078bbd06aa0aec0e684d100462f2c7be8f02826f04a43078059020a06fc2ba852d0a4215bc2b882d905d60a3409b8f111f850b6608f82d902510d5614a825085d301bc0b483a485b3183c2e74129820a01bc2b382e902be04ec01181f9020a0ba40df852d0a420a4c00182d90ace01bc0af813b0022006405a85d702460aec0df812900d607260018aee82530b8408c81c9000615cc2b88ae515f22b64573826f06aa13440948b051f220e6a174c10505d2000c578806f0aea15cc2b385b5159207e4011813902ba044c5f542e9820a1a0c02a80b100d60afe021806f0aea15cc2b3896c82531bf44964105820a04a43078b3716b504160828beb020a268c15f42d9923a2bc2082c877057e14b429082e909160464082828d05b220745ff42d98a5a148414681c91f160b62245c2bf05d21cdc4a342e990ee0a6c39b82bf0252183c00185750ace15c4575892105d2122c3f98979048e215c5778221031e23d2245c0031f163af2174c1290aea15bc17488f50026122a490c00315f22554582448b8c1e122c054806d00062bac02c85750ace15c447a818f15c208840fe808910ae05f47658ebc91eb16f402c85210a56073413e8f8c8917000c5758af90aea15cc2b38571044a2b5424581ff1d66216442b839b124121de15f81290c1e249c5dd481d91ea2fca39bc2bf103a02d439b8250903b046c15f473780060b84577471f892a13e215fc129057e206a37dc18f03790afe15f80030e3e2bc215fc2bf00061c7c57c42bf82520afc37d871f816215d42b78251023e0baa37dc003160a000c307871e857f3e2c15f45cf800608d457342bf8252183c00186fb15e230145de8c090162)))) (q (q (ReplayFast.packedGroup 6 0x41e36580ed08461ab4323813d0aca01b400f800f020e037c07583e50a0a3b946698bd50d01041e21185370aca1b8c74e8681020e18ca356c5370aca1a243498e9d180d04661bc836d1a3103fe3408ef51f4103b6076871502321b9407f86ca85370a9413340ff81fe00840e682a700da01c43718547053613a411381a10dae2074152c6030d163b9214dc2d705c20a6c153806d00e200843868afd0db2089a14dc06d00de054c35c82a50e020a6c35646d98d86151c26c870f0db206b436b46d9889a1b0c25d8eaa81ff0a9c0368071044a087c27480fe8da319942ff46ab84aa099a08cc6e50e2a03b43688b5502321aac08e8702823300840fd800f036e046401081cd03f601c40378dbf1c061b643708e0a8db301bc0388dbf0042073416b8bc70db1046601081cd03f6024c03881a90de204645a58c8703c6093c7164b4b80da01c40ec8b4b18b630e416b8bc7193231c413781410d61046608c8113054a1aba378c1fb012601b4038806f0de233b2370c1dd19020464370460b8a6e0af430546ad80da01bc356870096ab07c43874b4b83b2075c64b47119d9a2072381cbff05491b8637086b88db31b6437086b08de71a0477a881c8de3081c1278dc48ddf113423642a580e20a943778141028634fa377c2a500da01c4667813f19f11b8603680711a0205046ea46d5883e14dc349863f0c8e2d2a369c4df0de51b46154809d0136005c036806f0302054c0ac807f01b6105421686cf1f42180430186470da21bbc36486f08da3159429b86d48d9f159429b86cf0da21b4c2728b548db338346c1826f1c051b56272856c8d9b0f941e786de8d930f3c1f246c787ca1aee13386498c061922359c00f004206da356c6ad04de34b46bc814519c903b607687148d5b01b40378db11a620514675441395c2089a152c06d00e201bc6768db3028a34ca076c6bb0dca2fc407686b9082a027427e84130d5a01b403786b3054a33dc08181091a7a05146de46b380e601b40378cf50206042469c81451b750a9629b8565099213442b6861318420a92356c6e1057a1c42209c6e517e203b435c807300de049c35683d707e6104a356c703057a1b7a161c22501260942100c4510a6903fe0078021037903b65f886b901361aec07682cb01fd06162b28632820f1b1c26f86d481ff041c2c4857b01fd041e380810700da01bc5ef41018aca2f42076c6bb17e21b9404d82c301da1ac436c84150a6e1594036806f030a18cc30c82d302e21c040808bdb1b9106162c4858500da01c460386c9044a089c11f81a105a2186477a881d0d9903b635d84150b12161429b8bf10dca1594076806d00e2096c2a381850d6609cc30386091f6e18cc30d8e9905a208fc10082250d59061604d82c317e2024c03681850e0204045ed806f1b911c06036806f17c22f9235dcbf10dca03b461087010d62302415e86ba8e031b94081810f0e02042460c4c2184b6095c366470197ee1c02604c54718112f865f08d41028633ea60dcee10d492f965f28db697cf180c5f34b9b85f62e6a60cc12700da01bc6da8cef028a34d2604c2731dca16b62d6868a980f137c3704c0587920e6a601c2571dcd2ffe00f800f01d52fee219840297ef01cc0378bf387ae10425f8c06d00de040c084815296ab0f3c5aa863e97d72dac1f14be78d1615525f2cd37028a33c25f0c13f028233525efcdc91a2e050c6af4bdb9a2e05046f54bd9832e073a046c04d01192f5629e8ef50c6608241354bd189be07c43488f69053d2f3e2bb856f179b06740cf85349797063c0e74599831216625e3c0b505c2092a5e2c1e91c852f0e0b38132978315242c84bbf9f1e19fa5decea90aa92eee29b896f1d392ee61a38bb795ee0cd25d8c02d06de01e25d7c4ff07752eb632e8692975702fc0628cc6974b035c7524b9b8b3a16ca5cbc05300512e5622b85510a692e3e12482a709d60204112409188fe139c27480908b9302642e481ce865b0ea41964b8b883e110c32c865b0c863ebc1f483e5068214142aa4b838306186a5bfc2bd1d3a3a8c7774b7d885e021c0ae4b7b922e1f9425d89068d4f1974353432d860a0cf2191c323002a0cb25bac04d070a2dc617f832496d7191c3494b698866105c222450f8c86198c235850f07c52d9607d8b638aa60fe25b0c55305192d7e12a82b704e52d6e2a980fb05192d66218840c96af11540144b558c8a0f925a9c5431dc92d3e3408ee4969b196432d864316973ebc1f285051dc92cf659e8266967f11542298028967b141c7724b3987ca0f8c06d830f02ba0e7c0b883b5088d2cde1eb840c961f10645874b3595a20b4a596c56d0a023b92590c69104ae3da41524b1f84ae0a9258ec19103ed2c6e4b78ee4962f05cc0a44b139f5e3b92588c44d09ad2c3e1e78404961701b45bf4b05802206da03fc42f00fe0aa4052806d02b12c0e21584108bcb05d42f2807695ff01340454afd809e06f257cc2fb06920ccc57bc62700c52bc67a78ed301dd2bbe01a8ae515d704dc573cf450b752b960a2807695c314fc0de4add80660d0c199862700c10106020808a887310e41eb840a95b70594069813295b313ac1ce4ad780ee17940bb4ad581622b3e0238ec4952f00e41bc807a8613126c24f8534860f0c24183853495230b5c4d442df85ca0b7c2c54a8d87460cf24d4c0b904a1) (q (ReplayFast.packedGroup 6 0x15402c805718aa1a0c6558d991c7e0d2473e86f51c3600c40ec805f0b623cc47a280f301e200240e383368d071a0c62a8055068e0d14625811118ea110402a805919161c2411d82390cd61c2a62ac68300b6358473881111bda110402a805b194e31546f641c3818a070a633c5551dee099a632c23f03ba2ed262dcbbf0ab92f9e5f386aa98b30074006853f065117de04a824e80d701ac2fb46c988321b2262ac00d00b6016400c834706a239d471d86f51c321d1c2db85e90d4205da152c2a51f41314600e800d0652139c1924c4f9be60d1c6fa46838d061c12626c6811dea1aaa624c26f1d0d070e0a081c2988b015402c8c45012a08e41168c4d159a31225e3c5550b4a19fa341c055000e1a0c5e38c398de2314a619c341196530a622684db08d92f1e34180a1012a0f245e34be588a211ea5e3c055000e045c6554857898e1314228847e8d7f025426384e9049d1a0e3418117000e028404a86bf10ae0d245c5c3c91ae5215e00380a1012a016c42b46bf800e028404a805b0d7e215e1e48d6c8d7f001c1a186f11ad601646a786f51a8e076435f47178e2e0d3c1a18e748e2f39ac1a48e6e8d8b39c41a18e6c8d07001c341805900ae007400c800d0036215c1a183490de22fd473d8e3f1b3239b473e83f107d60ca437a84711c361c5c29a46bf8d8a2e2c35f48578142025402d83d3879239c2003c68300b6016402b8055003a0064006801b07a6001c5f78ca71c76365c739835117a239d419483f107d611c423b85351c321c5e3a385b11e8a1c5c07946f78e8e386437ac4770de91a7e23b82170375070e01680790b7e3dc47a4805f038603ba2e3c1450b8d17b62f68db9028633f22f6c145027e33ca13acf4501dd001e37b834d07a60edc02d805900ae0074006801b022e001c1948bdb1b3e391c05f80f10b9a3b447ad85b70e8e3db47108e5d04ea06ea003c007069a016c02c8057001a006c5ed8d9f1c8e02fc07885cd1da23d6c2db87471eda388472e81b704eb07ec10b8ba71a3d001e1a8805b00b2015c006801b000e393c6d48d6f017e03c42e68ed11eb616dc3a38f6d1c4e398c0db81fb042e2e9c69340078a7e1a0c04a805b00b2015c2388477000e362c7268d4d07e20fac01780bf0a6a03c476885b700be2ed41aa801900360982003c47708e214fc02d80570032006c0038da707e20fac29a82391b3a09d413040078a7e117402d885703f6001c3a38e251a8a0fc41f58f6d0a6a384c5e382750d3d001e02d85b10b663d142f680f101e6000400380bf1a8a070c0d84857812a016c42b85b10e8e35147b68e1304960b5c5e3c2391c3d215e02d801b1e8a03c405f823303ee355238bc26d04c11c4e2a1858e8def0f4c02a805b00b2324404f8239045a32bc65082d7058d101e2758087073d0f4e1a28347067e1c4c2ad86810cfe190c75084070dee107c1f1850507a60f4442b805900ae015462c871704723bba42bc0f10ba62cac37fc857066d101e38983450ab61a04321834700aa32b419f83b70dee107c1f18407079e1bfa203c345068e015408b8c5517ca2f1c203811d17c1101e1fd80bf0da603c463585cd080e3c1c6148cbe985b0acc77c4c2985f60d5a611c09f00323a92341c0a1013e01542b3843d0d0530863408c199dea0992603c1ad103903fe07f855a97ff2ffc61a814318cd2ffe0a2813f1865171e03c85c701c92fc602d8055194e0d146564be580b6015c02a8c65068a31825f0c05b00aa31fc1a28c7897bf00cc030831b0c4616ca5edc05b17b60d1c1a68d6897b7016c02a8c51067e313a5eac4170b5d2f461a3834d1cd52f1e02d8055178e3a541a88cb8978f0d1c1a28cc295bb13a42c542f585ea2b725dac05b00b201546488e0703c638ca5d6c05900aa324c70481e31c692df6368826496ab0b343874b4b8c3e1aa2593c2ab16f92bf677a82668e2310bc192470f812a0942386c42d0b151c1e3248fa083b7016402a870703b638240f08c8483b7016402a81db03ce324a383c05900aa330472881d91c551c0e0ee81d91c211c0622884aa8deb003400d81bc8de3028404a83c88827160c20946e980260732316c5b70c5a0d1c5da46e5885a0572371c3b9164e18e2370c3b106790d8617f83608dbf03040a1812a8dbb3c040e646db87b20c2c29a46d988560d7421c46d3818a04fc34e46cf8aa614d2366c44d08d51b2e07d85530d851b1e28285070d8d1b0e1eb840b065a0fe235cc2ab09d6021c11246b5856e0b4a358c53d0e211abe6458e39068638ea356ce2f1c7a134472245158e2a1b0c25f86e8881f18fc0c18264841314dc2118b1a8233395c68e81ff1cb5005e00b86e48203107c29d825b057a040200bc0170e29041e5d68444802f005c38340ed8a2a01fe32383e2802f1b2c08380ed0232005c03f409b885e0e6a03fc0ed0232151c29b856500da01c435a841f0d5e3b943408ef50c66207410482051a19005e12d85370aca027404d801700da01bc154818102b2054c03f8415085a036c36782670c0615b427286d2823314dc2b28c070d620aa436e841f0d26191c32e841f00da01bc08c817102b2054c21686ac8233107c039806d088e1114218840f085e10b436d86df079e04641f1440f883e01cc036806f02b6103c356c0db0d99041e08386dd0d96041c2a384230a6e159458d84df0de9) (ReplayFast.packedGroup 6 0xafc0ed859b00061d1c2f641db868e00bc05f81db124d0afe3478343068e16741a48003012a0afc747867d1cca085c63c42bf86860d1c2ce8003017e1bd43858c851cbd006e1a1834706921a7c00d8d210dea34a200dc145005e003400d8b8d0b9a3d6c15f80768d3f0d241a380bf00b21a7c728888d1c551a7e1a183470b3a00bc00180bf0d3e249c3858bac8d3f0d0c1a3859d000602fc446859b1eda17b63858e148ba30d0c1a38349017e016c02c8c4f1bc237fc37a888d1bb106260e181bf031a0d241a38343005e047405f805b00b2007400685d1189e37846ff86f5064a37641c0874703122e6c6fe45d1837e0d241a381c3017e17441c880f1003a0034192836b005e01642e68ed11eb616dc5ed805f1a1234a40ec86f51a0517460c681bf06860d1c02c8e49047208b47428c551cbd167662c8c12831b06fc0e18055001a006c0c686f119560cfc5f88ca50d7a32742ce8035007630f434f8c828b3b17441b58055031a070c02b8c5d017e1bc465581bf067e329435e8c9d0bda17347ad8c7f17e201646458aed0392025462886f5190606242ce82fb19520e041c282df187a3c9403d45d180aa06343788cab037e0cfc2e88ca48d7b015402c822d19151a6e1b583248bdb063402a81c300ae2e3462e4391803a00341c88324831b06fc1a4834700b601640c686f10d8a38fc73e87470bd90f4e1be83c2831b06fc1a48347038600bc050809500b6016402b801b0b663d6c1e987171c86366c73e80bf07860dac1be838d1cf2347417d807b031a07ec0fb8e5687a716cc1e986f10d36070c0df83471eb600bc00e800d064a027c00c836b070a346c03c813d028604cc6e6469b838606fc1a380571b3202fc02c8e3f0b6200bc73b82fb0b3217b637a8e1a87a706fc1a183470de239b20dfc0a1012a016c62081bf0bda2f441e945ed9882016c0df80a1012a17b473a835107a517b60df81c300ae016c6cb80bf01e231040df805b00b238ec76885b70ded174600e800d06490c461038076837f04740df42d985b20d341a78e9285b33a2c1a88e8c84330d3c60841bf9882070c02d8059037e37b46ef82d91bce0c442fb8219042e375c0ec809500b6028435e83c30d820edc6fc42198bee086402d8b7300aa175c171838f072217b2188c05b00ae35f405f80591bbe00bc00e800d19fa31842e885bf00ee01e40fd836b0d36375c3a381890b66167418883251be5174602d80571afa02fc02c8ddf005e3dc47a4805f0e8e17440f08dd71be237ec37a8a910bdb37cc1a68df885b306fc02d8059045a377a0dfc6f10bda06fc62081c300b6016402b82d91c963694730868f817e321216ccc41038600bc02d8059069a0d4400381770bce3dc402f8bb505b23db472386f51c9d0b6602d8e5d0dea398a0dfcc7f0d1e001c6208351069a06fc2f681c3168e0b6416b81770bce3d2409b826d052d0b660e18c410bda1a3c1a68351037e1c445a380bf16aa0b62388c05b00aa175c02c801d001a2ea472387111c9d2d1e02d80550bae015c00e800d168e367c6d487118e221c2a16cc02f00b63ed416c826f03b23a0c74486f51c3d1a3e2f686f10386016c02c80571ce2392c6d280bf0e1e0b3416b8c491f6906fe2f686f11882070c06d805b00b2015c02a8121190e1adc7258da51ba61a3c16682d7037e3a1a347c05700b63694017859b00ae016c6d280591c96027c04a87471c46092c10b85fd03f6349472c807716f21a3c7434c878032027c099459b817e166a2f6c6f10386027c02d8019027a04fc2f681331ba517b600c813d013e070c620834d026617b2642c59b1ed92d7600e800d08560c922f6c13f027a016c02a85d7012a01640068b5d0bda370c6e58dd101160e441c982e3045a371a640c2b318b51ade00386b698ff070c06d805700aa0482632c5591ed92ed6632805b176a0764709469b801a1a6a63cc09505ba092a630c09f00b6006409e81330bd9310602a805b00ae31840e18ca7023a31e405f80f11e92179c3788cb7000e05dc09e814518fe3102003c441000d31fe02a805b190231fc64d4c8180aa016c02c8233192131fe04a800d0112016402d8055192208441168ca097b7051403c418d831a16725c5c03500f125b60a2896c8b8f00d42e341c3814202541e48b8b0386016c02a8bdb194e329419f8caa98ef016c02a8c7718fa0cfc63c4c7580b6015463a8cb1196e0d2c65d4c75986632d419f8cc097b72e2c0e1811717b531c619f8c92987f310c19f8c3e98bf327c19f8ca298a7015c02a8c5f067e318a619c34518652f6e02a8bdb18a5311613680f297171bc4622834d1716016c73881171ad931ae103807a988b2e2c0e1805b1cd6045c6b44c398d0e156a5c5c3470386028404a805b17160f243624b8b83860d0c1a381170de235aa0e3c4350c2a174a0e1c01d001a0c940e3811703851c2e35f82e28387311402a83c50e16071c62c805918720d245c586f11a9e070c66e839107260b8c1168d5a838701541e28c590de231ac6ad86bf03860b8e38782dd85c60b720e1c0591a9e015c697836b013e0064217842b023a04d46a181c31a7531ae02c822d1a9d2e2e0508095171530e602a8c38988b1c2c0e3834718891c2e0e3870b00b2016c6a6822d047235646b28c5585ae1c3a385c117038d1a0e0f88e988b5716ac2ad41c78de2))) (q (q (ReplayFast.packedGroup 6 0x30f433f843f1d42197a63fc1730d69318e26e84db14651e5e3cb8417083a1e623cbca5b08461e5a2d4c5a90aa92ef626d8bbd0d99199e11f8c6280ff01fc33347cf835e06b43e74c7b884e31ea36ac0df0da911862308eac98fb0c5c1f14c7b8832107c3d14c798a8a317a63bc4f10a92163a63ac3cf17d52d3e12a8679169d31ce18c850e98e3106420f88f2947b1064212841f1479116e0b9845a98df109c3c64c6d8a2e146c2534c6b8352204235dc6bb07d11f6e0d687da98d3107c3aa4b57890211ec1908b5698cb157c2a18c5e8403154c1004beb8a762faa610cc211d39318e0b882d498c3163445247178e2e233a525c25504c91e3e26d878e90ff137c26e884090d721ac27184e110d921ae43f84e514951e3e26f84dd10d51e3606f88c688531e3c214878d08421e62214c423085228c23c7c425083e109c3c74be182e61a125dac23f0441231e3638be08e2f13c4463445b856e2ed2185c30b08b50f9e38b83e698bf14f458d4b6b96d60fa262ec30507520d8a62cc4db0c65308612a8c2098af11442a7853498ab0e841e4490d921a19aa629c253177d314625c88d2989f0da41d0839e989b1844589c5431625312629b85391211310e0b98c41855e2cd2376c0030dd91bae00186ea987f05cc61ec2b7166930ee42b8480986f008c0fc4bff81462ffa61ac123163d2ce659c855a8c1b18347724b1189b62c42619c54b056e16420bdc17b01492ce621786810d12190c32e8b38978f15842278545178d30ae2b28c038a7a300a611c2b30aba3b8c4964c139f423bdc2ae4c11875a2ffa0cfc19f032211ea5ffc1f9004e0da25f8c16501a604d25f0cee50e331a0477a86430e312f6e28983e497a302dc1e44bbf9842156a5daceed0d552eb6340855a97531f0406f8a78973713c45114b8b89e22a9a5bfc4f114e92436278890c96f30f6c29a40fd81fa0f6c06c4b778866316a5b9c01503792d9e124822896bb2efc7724b55989a3a7259acb351d392d1e19081b508fd2d163e380df14fd2c863088b0d8306099a572c5370a7623ba548c15f014926b6190839e92df157c31986810ab925b63408554924f05cc0a34915819a03aa446c17314011cce26d87b68e5b2ddc6158441184d1c964d684f113691c6e26d8a6e8e330f9438bc51304cd1c462b28b208e1f157c2a18b1a8e1725bc2ad47098a86151c2a0829311491c1674e88a48def157c2b089148deb241c26d89108de3152c5bf44138afe104a2ccc3b50b3100de01b8c6a8dc30d2461946c5806a2b922d3c02d0b4d1b0601a8bda880f10bc20346bf82d62d9a35ec2b70cbd12462b38139004a3ca4051836902ce041204ac49101291ade132851307c51a7e0228b0c8d1f013c07544d19cf23a042688e568bef174455c84e114a5174626e84db149916661a382d88727154422884a6872302c41284041814e01020ddc19103750e3e20e8efa870314d4181835788b200a2171c5431e16163a0e1c2f706da0d5a0dfc4930dc106360c681bf0e5a06b439941bf835206ac3a2418d8e321c940d7871a8143153c25340958a46146c294852f001b3c040e7400789c211aa001c05700aa000c0c681bf000e003408e8c56801b028404a83c9068e015c08e8d7e800f015c02a8003091606340df81c300b2001c0178343068e0d242fb800d06d60b8c1c086f11b1a36b4673870b17b631946c943818856308c378836b00b2015c2e88d8d1b5a339c6bd83810dea2f6c0608dab0b323612171c00d05c60e441c785d085c7028404a83c9068617dc1a3805700aa122c02c85d11b1a0e4c171822d1b2500360508095003a00341e183250ba119f6217815c800f015400180570de2318c00387048623051418845f780ae31645a245d180ae314c1a183471b41022e0a6808a8b3b0f341f1438388320f3c1f141898b1e3a8c772401b806a25b2001c1c3017e06340df805900aa0074006811d0006006c1c1859d031201d401a85d10bee2d7419286f518460dac2178bff0d6e01e46378c7b18da16662dd82fb0b3117de0e181bf031a000c1c1801b0b3a062403a83b5003a00341928c51073517461a2805517c232fc1b782be831306fc0e1818d0006006c1c1859d068a062462c811d00b201542e88c6f186e325400383910bee1c2c64445f780aa016408e8c6f017e00640788f49045e179c6468177027a04fc5e18c688ba306fc0e1818d0006006c1c1859d068a062408e80bf0ba2001c07887091e9208e42f3822d02f217b62d4855a8ba3314462c8055186a0e44171822d18e5167608e8055003a00342ce86f118fa1a6c15f459d8de2062462c80bf00b2015465e8c9318860bec1c8859d194603c42e98b2b066e12243858cc08b3b015402c822d19250e0e00d801d001a0c9400d801d014226fc62c818d07020e0c1718003031a047402a859d18e6015402c822d18dd167600d838506d6000c02c80550b3a30dc1168c3a8b3b070c15fc0bf028a168c5c541db8a3a145c1fc401b8de2006a0c4c09f1ef6041200dc055000606240df8c5f045a006a0c4c003031a04740df81c300aa1bc463b8c750d7e17dc387885703f60b3410b8c3f006a05142f2401b80b201546388c8e80071bc40df8349068e0d0c0e1802f0006063408e80590b3a06242e8801b03b63944724859b00be1c2c37a8bac83b70d0c1a3859d0d1e) (ReplayFast.packedGroup 6 0x7326f0c1ad192935fe274847a8b5b35fc0144271857a151c25b82710b5a1572138c1c504e1377e219871290db0dcc101886c9bb326fc17f81049baf0af412d829e9bab139c24040d1819a03442064b4b831e0a140e646179d320abc30b46b596961ad2259c53b084e18ca258c4b1096620da3ecc82b0fce06bc3ec4dd3835206ac48444b19ba612c4414483b907622740d4884e907706b40d5883a896312c44184dd3896e12ec55b44b3957612cc5614dd1897a2aea6e6c1e900cd372e062812a9b930aa40ac4dc7805a01826e2c25b0541370e0b48132992f065c0e64c95992e140c64a4c97992e15525a7c53d169d34fe6de8d431a7d36fe21181069b7b115c19c84aa9b770b040854db980a6356a41ac83509ba202a60dc54b1836197a060c0c102552bae57586c09b5736ac30c4db7883e231a6dacfb70c3232726d9c2af1b4d36c621086329b573edc6d34da981be1aaa6d3c257054109c612d82709b4b048c33a4da186863a3a6becfb7053d164e2c98efc9a1b109c1f44bcd979a07e263dc4a3039d0c4601a8310948b021c52244d389b6134a624c4db1a191e5e63d8796968f13ac5a346cd89b61b3260fc4e91af9271e2af89c68b3f14f462443998ace307c2cf8ed702090e5e1cc8585072d0b3e1a682ce8c5f18b41a38ed101e20024000862e96d714ec5b54d9f8492029220dc41b0c7d367606f8fa09b3301441924d979dbe3e82435c86b1939364e0b984230889363656284dd14a9362e0fc822696cf01f45b34d8580da01cc1ce4d8380de01cc2084d7f9a862c6a6aac2b31aa931d620c8c7499eb3cf42d94a0999ea107c2128a089afb11540d9847a833f067c0fc43d98aa60f62388c1f10e212ca62ea8b2905dd35ee12b8d68970706a45c14d7983fa0b424e3c5650ac2271a6b9c5071ddd2de62a78b789adf15f40ae4ced856633b26b6cea502b1356e0398d5a9ad7107c40b4d658ace35926b4c2b30541111e20f84469acb350c367c3d70d9d244e2c5891302b12ca678e8b2903fe173a490c0391241342629881931a11357e0b38ea4960b008c5824d5b85fe00a24b7c53712dd356601380230ace3a9479180a3137f26fc0824d559dda09921ffcfb70cf20ffc1504ae58a7a2b92145c28b021e0a4a6a7c3af067934d62a58b5e993b0acc1694b8399da2e0c40e412d825a1032641c5511a8614d24d7cd35135d1c0e64e8c830e0638126a6c1a903d5351e0d4881c9637154c5bc49698a6e25a458d4d4384ba351a02bc05900ad2f1e29b8bc6993b350c64e4d4784be00a2373c5430dcd06262a181889a8b14141f148c9884223224d7c981057a24ea464c3b7088d1c5e38b88c88e4b1c944d74d4383c6075c6454d418aa60f6c12f85349a7f154c77f4d3d84ae2efa69dc087013534e629e87109a6f0acc14f4c9d9c621c0c64e4d35856e0acc495459585660a7c7dc859482ff033c068853482f705fc0bd4a45885e2b62517c25704aa248a144c6f30ab9027e522841f145d015e02b809f058e0a22699c54f095124fe25c893e92e7150c2a389729a6307b41a984d689a711342694d2f897212ec4034d2d8aa212a2693cfa3077916465a585908e1f14dc64f870f12cd325664a846c9a4b153c29a835788ae0d5a201c51308052d762a18b5c987330e4236480d883e2032377c4db0ddd34867d183b89a3f14c40504c398cca30e25a7c547169d1bbe2aa8ea90ddd346e18c8317141919f6041867c97172e2c55947db835e1f6a68cc41f11d9345e09181568fb71f6c4254bdb8c7e339c3228bda961b2c3426f84db1101343622684d48da306b43684cfb883e33ea52ec41f082e2972320c6410d911b4652586d10ddd2df65be86ee90d72e0c133448d838a1232111c05b04451e3e3c7886a9a1311e402981b68dcf3b9475185908007000c3734d038a6e1c3a1ecc3d90a6934061db8a1699fb0c3c1c14cfb882e297a522ca4514d12366210841f11b133e62bc82f0948b10945224a3d87560d8a517c421146d11f6228847c91bf0a545ad487f947a28ba439c313070521a676e8ee489cb21a427284dd10e521a651a84df10d1211643f88df108933de0098027064928be67b8421082e28ba67bca310836296a100c53f040133d6502842114252a662b08a98965b2cb430182650a1a141c58d4bfb879e2fea672c53d19c933ce53c84df10e926b621784e7010626b2678c38311ed33be12a854704e12a2e20f8419151533b612382d0980b01b40398093013a3012530c41714c125a62a185470a8a25a2675c7e5097e234a385c5370e15237e27288de99cf14f47734b2d8d162cb2672c55b1f5e2efc286863e989f313c1ce4cbf9dd6099a65ecac709be224a64ccc9909ba137c4374cb9876e286a659cac509be2242657c4df10a532a60d48264994f048c2024ca381be249a54cc55f0ac62a62650c1a91495327e2a38c5e98eb158c63a4c9b8c66186416a4c9994a61394445436785fe0d9a586cab909c6222a280cb0d0a02143414d4c979d561a042888c18992b141c5be49278846249a3e9c1af035a1f4a22cc55108b214d2649c1af035a1f62648cc910e8610744794c91882e108c3a04b0d8a6e2c32647c2550535323629b8b1a99131ddc20b87788aaf14dc2ab4b0d98be18fc2838b0c94a3150c2a28a50990f06a440f4c8584aa2efa61ec2b71d3a)) (q (ReplayFast.packedGroup 6 0x628a8e49186200640328b09160e000413d81e103ce33346658cd3184a3c4c0c7827f0be609dc5cb8cd7069e0a0c17a8cd88507335c66a8ce3075e0ea41d18cdf072e35c42c6427b8002338c13d823b199909ee13d80010a2a12bc0328c250676336468f82831ce63372141ce4918620d2428a801916122c1c1418ccb1e26063c2a88b9719ae1a5c0198af684f709ec6668bcb19960a0c0cc8cd885073924618834900622eda13dc16b000314547248c3100ca02941d883ad19b2336c000801f15f200c46658bcb199a08cc727401f9c9230c40f081e7199a2f2c665400180ca145406a8cdd1c9230c41d68cdb0762336413d8b2b0b720d446648ccd094201847248c3100322c245838001006600c466b8ccb1e26063c5cb826d0506007a664ce49186207840334697867e1a5a63dc1970456333a13ec065184a074c05c8cdd012b334c136827d04f209dc662809519a913ee24984fa86ab0d546688ce1074e3dcc5dcc22d19992d462628ce095e302dc35fc3a7079106fe17e81be86ab0e9c143c0b9079106660cc81ce81df3cc44c940d581723e2205ec49d094a14d200cc355004607341aa8c7b06aa02f40118019074e0ec41d68cdd19b2336c35f81d104da2bc406a8cc501de3b4c4c940d580460d5435f81d116122c1c06a8287050a33545e68e8295e30d1c72546bf8032120c1d68cdb076233641aa80bd004601940fc8ccf046a335416586bf04da007e5788cc480330d5400c801f0046019405281f9199e08d466a81cf1772397a1aacccd046630dc6674187846a333c2d88f31001208e41178ccd19a20d546188bd90906128c0c38cd886ab0d5464b4095800a2d445848b0700c20d1c1a88cd919c202547194005800a000401880ef1996174c5e58b2b0906061c66c84a31cf52eae1dc836b1d7e05861fd843480cb392c0b082b519ba39dc66c8065199a028c1a6835119ae338475c849302d708ec6714161856a33740b08cc91d1633540b5816702da33145d58cdf01e2174c746c63d1f793a2e032823919993a2624984c49cef01946668e77198a05ac7284e87867e25e273bc2b519ba18bc725416180ca33340b08e5184723352032c06502d633547428e5100c9398e1188ce298f7338c11e8e4d19a90cce0cc80f78932073a032ce49198a30c407b8c7b19c601940c78ccb0062017c2d88f45066639dc7444c7b986231ec0188ccb046208dc6688e4f8bfa333a63dc0f71d0e0a44663823d02ce335207bce4901ed0cce0788167175503de61880f717962f647458e63199d03de07b8ce1092a338c11e82371c9e335207bcc3103ce332c6698f1304fa09e473b8cc480cb073c24a8c7b19b2073407b8cc519c209b40e7848301e6174c7688b2b0b6e3924618834906660192745cccb03ce3a267ba8ce09d0f09b464b8237199d39ee11e8ce29cef30c466a8e7b03ce39dc6654333800a0cca73dccd51cf609b4742cc971d0708d46674e7b986239ec66580311f5139ee73b8cd485733d1415c8cc69cef025c117823519a2333c107824e9cc308dc671822b19a22ee47304e738a2a39c466a8e731c9f393c6674e71845e08f47384e73845608dc738ccd119c602e41d38c249cd7325c667435581620d546694e6585ee0d625dcc099012e024c5dc8c311cb239925dcc49519c2079c5dc8e65845633425dcc0b919ba00c42418e6517723362732c4a31cc708dc6714e61846633347318cd91cc2073a731c0b1186202e43178cdc9cc308cc0cc8ccc9cbf334c2f98cca8b9312642e4833c9cbb024c7624e5980aa02c40524b9786062e5a0cdc2d719a506665838b09033606647194e5184fa334a374c6e91d89393e64b8e4d84f2334a725cc311c93047c6694e47821e334a71ac4e910ad01f6155807d02b938ce1fa83ed0a6927964f2878301be2332096c42d025935c67198d7106e63372719c37906da336a716c5bf0df73d245c645ef8a7e1bea092c1250bdd012602480ea941f0144075458d8b1a283a713c1ad104938967d183ba9c472f645e582269c430a5c5fe492385660adc4914e1f81ae04ca400c951133e0abc4f347df8fbe1f3c4004cb5868e0cfc65a4e1982e60e3a70ac42518bd37c606f8df09c273a747718e98993714dc64d46b58d6a1af2708c4eb1d5d2f862118be090d7095c43542d9895e0d2416c4e0d8b7e380e7a98992980b139c6024b5789ce2d5a546c32d151a0e6a6f6c4e708f137862288dec8da3136c3684dc39b861d9c20f87629b87108c2138994960700941ee8b031b86102a644c9db08461dd2643c79f083e1eca60cc56b134312ec6f0479b8846107c3cd47659832268421187649833107420b876693d33224211841d13d116461598591193921ee1598dab1939156618c86cc80432c040108c268a2315645d34413868e0d347018c1c80430d1c60e4017804201c4007806d0826005a237c6631832144423748438fc623ec0d588428fa71f4c643887a9c1714441324e09828a0632703c53f098d189e313899292db138c4b64e03982a014c6fc4a139426037c3c34dfd871a2bfa6fdc0470d1937e629f868c9beb131c6994df38a96157c15e8f048a9b06b4144448d8a9a1232137ce431b3609bc7344bb5855e3a6416881ed176937c62138ce69bdb325c2564deb82fe00a24b6c1af1929143e287896c9bcf14d42568f010502) (ReplayFast.packedGroup 6 0x13d615382ab08b6095c27a8a03127627944d7865f0862311232fc2a70556279449d82570b122cdc0918b211b8913d615382ab08b616241eb82a50ea231bc49742a58a8e3b9415286810cfe19947db8ea1057a19d45ac865e88b715ac22d8977114e1d7c06f88c71301116e22d88bb0e7622c444a82b702e62cd445c445b8ad61b9c22d80df09e9116e46389b308b62732373c6e7123d13d63b1874f09ea227a22dcccd04aa152c22d829b0edd333648f88c7125530fe3b8899f18de2732373c99f133a1d8c61f899489eb037c3b8876f056e13d43734ccb8d7a266a65fc89f12211af63b680df116d100e157825b08061af2622ccbf0cbd08e64718793132227645238c4514b108d611c82351c5d32d62788188911b2ac444687c698e7137453c8cb50ad60aac63989c90f1a1db2639ccb50556332c5158c730f8d332e65a84dd0556331a664c13f1939331e53c8c6f0f813316324826899730acc5ae4cb589ba2442643c8b1118630b44814c7d8ef6037c4ee4c7b8f6e241c537878d157531ce1898186988b05cc4354c3187e62b6c59b4c25985a29cc63787ba8f731ee455f8aa313ee1ad44b24b5982462d62208c5270a3e104260dc233053d300629384118a5a14cc5e6416982d2104209cc0d702711d1e270874697f7107c63e4bcb868a32d2581c35f1605153625d854c96cf0aa45b34b1788462c5a5e2c1dd17892ee61b68e6495bb0d4456e42138a9e084a5dbc0b10dd12ca679d8b2880c700b40314b978a9e36f2060c13f01812df60b28f1a950f148429484f9150e12aa5afc0ad1bf90ffe2b283fe81db14ec0764b51854e362a596c4db16f92c6e29e8b2c8d9f159c3674b0988322fea22cc25d08b104ee1d1813a838f071c5c64b0781522bfa045c0a901152be61d4832d07da02f424b8d3295ef013c77945f183fe17c256ec03103ce018a287c4210632143a566cc9d15a22d4a545c6811f6e371235ac1730d6929862288f8b094d25d606d8d168e8f109463947118a7e2b72383c1671e511bce06f8d0c828f037c21381468d972a7409387c88d2f2b0c2788ac48cef10ac273835f063e0e72332c9e701be1e12096c43b0259181e29c853b1429163602883288a13095c134400d801a0a3a13ac44b04e912862a38556890f06b424344958aca096c33c448988561b2a243c53d0cee15b4332860308db382c236446b8566340c5a98b5d0d1610fc23544858566115c5ae446b8c3e3272201cc1b0d461aa477a8fb70c3e100c7d04457886210fc59b812310f510de2a582b704aa14f42af86330ada16bc67386070c32184c2198b5f080732743698d6887a71bcc5a943af883e317a1c5c4cb1af90d9e6a48ddb1a0a361c7148e2b06de2baa1aacd1b142e0c5451b43338a7e2d1c6b242a19df21a8c7db864d08060a820b4c133027205a420542f58046009c67b8b570651023e054808e85c7351477242dd873e10ac1b4839685af18fc284846a826b033409a42b9895a12ac27784af05c50a464d78974850732e451f427f8aca323213ec2571ec909d618c800684470aac0ab421388ae0ce4253420f84ee072c2f98dd916362e5a0eac4990659006600c8d131a0a07f468741978a7a1c4202cc0590445061e21380df0e0e0fa20b5c4e908fd02ee0f88dd6812b039c593407d990e109c2118a6a80cb2a2c5308a6a80bf13ac69d402b870a0d9a00cc0191caa080c70b4019840e07fc70740058af635ba000c00504da084c6668e47198a00047898ccb1cc239aa002c213199a391c6628e49186205ac000801900ca001466880bb046208ac11781d519c6333c66a8cd906aa065c1a48dcd00fa0ae42d84005842633347238cc50002001466a802b199e398472f402b800a33541098ccd012a391c6628e49186205ac000801900ca065c03e8cc7052200ac0188ccb041e06da002c001017233741098ccd012a391c6628e49186208f40028ce300be16c40c3827480fb2f0c0fb8ea5085a01f2109ccd3045a334411c8cd505ae0a5c7238cc51c9230c41098ccb0e8e16c47a28c44842708e466a822d19a20b5c1198213199d02567248c31012a33341168239046607646688cd5199e332c66982d70425025600080931c9230c4032827d19aa39c466e80951d0907561178cd50456333c1188ce3045a333472681d484fb39347238cc50002392461881d31e26332c0f181e719a2338405c849919ba18bc66c4223831e2e5a109c20f0499007e22084368003000400f8bb8833700cc1a6806283330e841e9416b823a334a00fc01f19ba0164000816b06aa398a0b5c00100ca145405283a71cc5007e00f8e49186233841a8800103d2201a00fc001003e1254731401f800231ec0e7400199a20004670801f02d60ccc666416b99a2007c02d8065033230041d8816a833308cc667401f99b20664128801f199a08e40cd8cd4803f093c2c485850002007c6708e23092a338c109822319b909ee64b8f13044d088e7248c3105ea335c1c583c0842739246188237199e025464b4199849e06641288213199e334c16b823519a906661288b09160e0b7466940ef868e018a00fc00109062d42000ce49186214540008483003e088c666827d1796332c018819919b212141a48ce300c60eb42d880ef19b5088e000851500ca121c2448ce304463362000ccd300022b3402c8e511999))))) (q (q (q (ReplayFast.packedGroup 6 0x5429e8291054a2afc1628aa288070aac1538e35052e2b3c5078120858b25944dd87b913ee10dc21f887a841316241558adb0d860a9c1eb89c7017a04c420583f9060a016c09180151b06161c27a859f04120a44152896513762afc55187b913ee115c21b42a5854a0b1438742a5935627bc3328aa48523271c2c48291054a100c4da89f312be36cc7718e9c8807340c6e186650cbe24ca152c3d713660a94535429187f616241488423058a1dbc3ad87830f96115c20142c588460b142a38ee50d023edc22d87711b661e1222dc4230cea30f43af42c58e9e1d74332875085231a442b6863f1ed2187c7d7826f1a06156c64f893e84df09bc49582911b4d09be13786751b66280a137c9cd130231fc3b742098b0e0f5c2c48d8308160aac56d83f900b60c1405e81310d8613d44e389110b120aac56d86c307ae102c1a98123054e116c10484ef09a619bc3388faf0c2609bc382891a84df2d4c45188b9135e3712104c2a705560b1456d8123002a0f5c2c18575052e1b746998531041209bc5a985490d02226c45888c31f6e12f61578dc484df228c46a87e7097a09ba2a4cd0308461cec235873c8413246c481874d0e12082227acb5708a2307c6dc847887a31d34199c4230e1502f61eb858908160aac56d83f9060a0a9c2c185751c3e04cc29a801106661b0c33d8451061202f41e8845b8c1222ca1e8c2c5088a0f4414b8e811cfe09bc63043d1858a0ca414b83d0888b314448b43d19cd2399c62888d5062e23ba199c2a70556271c1998123002a0f440b4807d1b8619943d0842314d90f4653f8c9f1a062542199c53d07ae0aac2c48123054e00541528dc30d7a2f6a152c53d04ae37c415282b91b4e184c2b6807d083e19943da42b985660abc3ae42a58f060a943a8421d883e1d0a0f9c17319390036298800c83ab05cc6df41a3884e037c60141699912109c20f877881bb2a0420f8ab280af1f146378a7c803b245c3e3888d14022b2c4e48a7f01be21aa00ac4f503aa0fbc2c482ab086211142a98c730ad60f5c6c183fb054e160c2ba8057002a00740b480dd0402114413b833305721bb206ec21d08b615243e287710e561e843a687b50f161efc12b84bf118e3a7c2c98bc7177e00ec06e868107a2068c7db85a10bb203040f98b1e8a932d740c482b30ed613c43b4445b8f0a1dfc65a877c843b087411c81890e2e1e344ef84f113c108e64f38c6f119d087610e82391b26196c7d78ee50a8a289474f88328473240c6378a6c843b2d740c48b5305661a2432e8d930e4905a62ba85830b120a9c1558c73088a075400a801d08620f5c6c186eb066611440b4891111721d2c466891b120208e4487416982d21e0c3b787c30f7a1f2c12b84f103e616520b4c169043a3e844f280df14ee29ac53d8a830473152427881730b2108764d98981139a27144e08d930d4e31da0b4c5f90c023a8432e81691b2627e44fe8c77140505a65548aad18ee2ad200ec01d0f2628e447180df04710076373845b0d6a22aa00ac44507ae0aac2c48583004e0074012801508a605a46ad821d0d9d116e218845b08a22944772867f0d123a8432e8c2d1492364c3ca445b87ae350451e816880af07542c482ab186210ec21884450aa631cc1eb8d83054e160c2ba858700ae116c2988e1f04ba097c5f9821d061e0bfc5078db91ab60ccc23d8047095e04840b887450afa26443c98187147115f6354857d0d6b261c63787608d531ad44e9457d959a1e546378a3a843b14c40ea84310556111463983d70b12360c15385830aea15f42c3847f034208740da8d4308f219dc25786a90e8b22f445588e51902238a354c25318a6296452389910f2627640b98d5488b7080400641d589ea116c1eb8589081611141558b3715b62d8c182805b0aa6360c35481d5052614c41998c5c8dcf274c45e86b598de1dca354c3d70b12102c1558b3715b62d8c182805b1b0615d42c386a904022f940da8d428d530f5c2c4840b05562cdc56d832d16c519966268d7a89eb0aac27a461d8b0615d405e82928c13242447d8745118a242c0b98acc89eb1bd42b58c7b09b6331c562445b8b122cdc1538298888b15ac15582a708b613d43328445055e0acc3ae880101be231c1484445888a13d415382ab08b61824308861d1292197c535461d855613d422286090c220a9c22d81730ea6197c3cf461194da05cc3d04609888a199427a82a70556116c2b583fb0c12184406f8173118e2ad2308c2570f961d744638c091d3a1b4c5454609888a199427a82a70556116c1eb83fb0b1218740b986091b4e048c206843108062d743ad4609854e0aac22d866504ae13d43088faf0c122d4c3ad46098c261aa430886091db608ec619461d84ae15ac1fd861d080610c459b81231b6618440c1860904ce071c69a461d8eaa037c463895c888b0a9c155845b0cca095c27a856b07ae0fec2c482d30c32187477a8fb70cba099c6d38123081a10c422286b501be1ed420187548d6b29b420189488ccb13d415382ab08b619944528739113605cc56688a28ccb13d415382ab08b60abc3328b350cbe1d340b989028ccb246c27a82a70556116c12d858912021d2c0b986b508622cdc0918db51ad113d615384f5119a0a9c27a8897119e0aac22d865f8a960af42c48b5d1dca10c43408b371f6e36920a3cd97028d) (q (ReplayFast.packedGroup 6 0x1f40a4801505561e5c463805b1f4218042f0879d1c32297a0a4c2a713a101f615389cf00b600540a4807d05561e1a0a4c10700ae016c7d085f91ed235ec50f407d824e2a2202dc9b1002a015c08382ab0eca016c15588c700fa1d8a02dc01505561d940838057054e016a03ec17300fa0b5430686190a0e2bf203ec173045e01f2083c057002a0aac1538c9102ce041c45888a7115e22b40b98b4d16d222ea083c8ff002a23dc153805702ce005408381730291041e1c785df0c8a1b2408388be82cf0aac3a44139815e2c9205ec1391e52059c5ad405780ae005415580bd054e08e410d826f11d108e646088f30e8205cc56688f88437015c15582a7017a086c39e874304e21d3210dc057002a0aac64880bd0aca16242c38127047223443f184bf0e16156c34086430c9a0e0c587830f06e20c5c1a988db11f60e7410d8c3a847302f40938057002a0aac64882a70aca16242c38ceb0e16156c34085dd0c8619341c18b0f16120c3c1b88353119e239458b80750739041e47882b30472041a137c8e7117e09c44784057854e015c4f182a7002a0aac02b80df0eee0f3c13789e9017a095c2b285870522068414f84af0ab61a043218383061e05ac228877f178e1df214fc48117ca11ec187877d08921514076429181be02f440e86030d160a442ad426f80ae02f415582a704de037c63e871d097606b469e426f854e015c4f1420985660822130ca7909ba28da02bc0bd04ae0054155826104de037c02b82b316a61a043458fb70c3e0a7c1158a2880af1e2c3d483cf05421eec02b84bf0e55015e1e7855b177e1a040d0864307060c3c0b5845100ae2f1c3df42a1897216ac5fd429988a205aa148c29105561e22148c2ab097e1ca2138c433197109be13782ab0f3909be05e826102e62b345404261817a0054155826104de296c093879884df0aac50980150f2e02f412b856501be1e8c1e7826f0ab61c2c340864307062efc18781a108d21eac0b587af08a22f1c3d6426f897e1c8a130c2ab017a199413080df0f69098605e866514d909466d582d2847323a421988e684130b4c568855c83ab1374470415f938613744c74149854e232a0a3c12701be051a083c127083a0a8205ec2ab199501f616986190c363bd47d78b3c80b7231c4bb401580b6154c2a78541054e0aac00a8107017a2b942c4814902be075403e87830ede10dc3ad41d58abe075420f896883ab1d8c3ba848518c9057e2af8589084618cc34886191ed2057c2d78431166e048c4b4826e82bf157c4b489ae8293157c572814904122f842a489ae829315244664107854e0aac00a805b0a82153c2a980bd0abe2b9408388c30e8623a4458889b1246109c6f982311d61041e02d8553055600542a0854f017a157c51781070ece37c44ca410780b6154c51782ab002a15042a780bd0abe041c6f887b30f5a1d541388722820f016c2a982ab002a15042a780bd14d629944a48271101d02f605e89030f6a26d45368a2f0aca37c205ec15f017a159411c40bd817a1d341d787a0817b108c4b4405b854e0aac00a83d70b12016c20684310292057c5728587017a240c3a688cf1176108c0b98106817b07543da89b5017a29b20eacc3f0aca075421186330cb21b546c989e683ab1dc43c287a10aca107c1d786330d621c2c63c85050d46068425787bf17d62f9413041498292007615382ab003905262af82a7055600542c38537029205a431f81830c8a25bc0ea84af13c6232c3c080df07d2142418781a108ce12044fa41d5854e25fa0a4c14911fe05242c483d700b6103421882ab002a11ac29b855f03aa1cea0a4c58905560524148858907ae016c2068431197226c20a4c01518c9016e0a4825100b610c400a855f02460a64152c54319190a6615382ab0b120a64211842705720a944ed42b9854e321c58986a4854b0a946e1429985321d0c3b38779054b30b47dc8d7a853305a420f873f052312146e141498556052414887b5083e1e82148c423084e29b20a4c2ab029208e661f88ba8293094415582a7029208e43c24149802a094429b82ab0aca18cc32c805b086205244818d930e99052612882ab00b610ec70f8431024600541eb856518f21c2c35881a11a7207b429b86911ed2369c12b863f0c8a18cc3518681055615d40a482b90f421efc171820104c3119c61241498a6e1a4c2f082ab1be218440a48c9b00ea08fc10f42518556016c21882a7002a09443e58ab51236280c4e68173084614f4083c565020d0946155805b0862048c15380150abe2b9403e86330c7e1a4434986a303063da42f08251136626043b788b919462672128c251056635cc6b4425193ca3e84466415f8f96246c4e68a83017b15940d1405b8b120aac56d86c3017a0f5c1fc82a700b60a6430e405b87ae0aac56d83f90b12102c62e80bd0b0615d43618459060a016c6c18e1f01ae350c6008097010a057c1eb83f90b12102c1d483c884131d2c2a4874c82bf0a9c2c48587073e09446dc821e817b0f5c2c4840b05562b6c1fc80bd18b904c622081c6817b0aac1eb89c7017a04c40af80970b12102c56d83f9060a0ea409180150b0615d410484af092e09840ca84030522167c15282c51206226c32f88b0858b0aac00a83d1002a0aac1538548854b228c3a5891b120222e433a842310ed0a4615382ab138e) (ReplayFast.packedGroup 6 0xf241c6831f016e10dc014855109a20b1c10744d181ea2e3c14a81f502fe048225dc4bb07b1133e1d183a7072512ee25783c109ce2f942288ded00a606dc7c88250830f1fa440b872b030e1fea21ec16d087912962b2899e852714c414943db8a620f6a149c52305250f6e684847a85270a4c14740d9886e00a416a83db09220362149c0bd039d016622885510a7e14542578d411c660164380420f81f615445ad820f05250bae2708db0850b1594142412d87ae04b20bec17d05d5125e15486e488c7107c2128808888b01ac59443ff84420a8411243df82f603a409042f58a86105c2198868843b109c10e428d8842107c51942858ac226da0f5c79b084e1eaa0e0c1c103d50566043842f02b107462198bd481db28ac50b8985145a288449e8285130a03b4516893d04b6150c3c488d302df037c63340ed942e26145168a2103a203b40b78285888a0af412d85431dca1a0433f8fb70c0a306c677416f885a28b430382bd0a86157462d86810cfe10c47db86050cea375c091840d079a12542268911046633ba076c985145a074412d8a210a86181c142816f14360f3c20c80ec83a328844c28a2d113215343f5416f927a151c2aa816f130a074415e8a2c83a3285c12d85470c0e28b43788a1b0aaa1a04321838308320ffc231896e82df1a043268643050a285450c8419079e1b241c1870b02de036c18783df085e0bd20b7cfaf0d02181c142828d0c6605bc50881d114090f7e1ef8a20860f0c1c24b449d8846155a242c6610cae3122201c3d914422614515855b0d023bd44698c07100d0a361468403141512060d082dc88d7292c35581a108cf036c16ecb270cce0732008c2ab05b9000e0018010858b000c16242d580060b52232c00315ed083e001820e86af000c1ab44618006349222fc0031a7d116e0018b6c81ab000c06a44598006320a22bc003167d11560018d9e82f7000c0bd443f8006356a21dc0031ac910de0018d428837000c5ab438180060e02202c00316150ba600182e8814b000c0524029800600a2201c4e114190f7e271886682df10642128a0681db05bc22f846501d90f461ec8a171442287420f82850aae136c513436785a207b411f86b880ff2fac2828c8c800f109418c818d0a06141403f800685eb0aac0438a4502b60d4c65342dd89d6021c11342d38e8e2eb2146c4e114410a162b2898484a3072c69642398342308210fc2af1af23a620e8c5630835052612a8148839b0aac04384eb04510636270850e82df11845f54137855e0b4a099c1331982368474941338b322f2c65d4131930a0edc4c740bd88aa063c23d405586de2e9a01cc7d3108500460378a90801f047c251804503a2094423e8937039a072c0c680b10722093c76282cd03f60a9c007801100860f6408d8055014602f40b38133007102f615382eb0af22d4202ac11b021a0a9c0fd826d00aa367c1f782c1103605bc201828d05d60bd400280bd07f60f4409b8a9719fe04c467441378b7e16ec7a48653026e10d42208d80831b046c08a818c84370f645fe418d839a063449b811f03a20944022881b050a128c398828104da127410d821f1cb634746b18d9b1bde081c577421f97262be41b3421b88fa0f620c6c11b008a09440e884a3094a127408f81cd039609b449b847d067603ec5b0841d0a3e086c40d8c0107b2087c201818d05ba317411c418d8b0a161c276815d06d60f7c0c683979a3a05146f7421b8086397410d41cd823e12942518bb7080a10740e6811b07da1b742bb858305e107360e68251008a074423e811f080a0f6471084a3176e107449b8c97043e12940098f011d8a0f5c0598ed7072e08e220ec731137d101604c86e88807359c11e8d7687bf376c6a48d8715d634121ecc3d907bb34bc51084bf10510f665158dd1106d0bd66918df715de368a146cdaf1c0234ac5778d7483a3047c1fb804705fa09440228055051a0f6419e809d05ea07421ecc04704a2011417e83af86520c942738be4851b011c76282fd0aa6011c6fc8055012602646a1833d051a072c24e83ae82731bcc06f8cc4808b01147628f7f02710f466948dad15de37fa1d7cf0f05a904e634f860f03f6063c0e6826d0f4a04e449b83d1021a0eba1e8c3d1046e08c46f18d0b15de04546a943d187a208ac6888de5022a2bbc6ab43d19a2a37a408a8aef1ab90ebe3d283af1b2208ac6ca43af8f4a08f411b82311b1e2d2c72940399b9e39bc6f78d1d007205042f2438f848e22421b8c36f07723e8c03d42d587b216b2162c3df07ba00a215cc7c109ba1e42151c68f141e11fa150c04b03790a7e565891918de2a02148c0c119ea3d7a138cb8b155509be1d6836284a3172424c8027039d08e673c8d1d1cae39bc70e84d110d9086e02a80431bd5054e3ed87e9035606b44254107820e054a0b3c15302ba10b46af41078dca2df203ec697159500760918250802b005400e405b8c921b2202bc1ed0545005600a807d020e016c02b80ff097e0a9c40241498a8e319a00ac10700b6095c2b28057002a0aac7d085f90c963da40a481670436304c6338505151210740938ce7163e10142678aae84370aac00a8057020e016c03e814902ce12fc41141679f42180c34586010bc22d4c36589268293041c02b805b1f42180c345807d002a0aac3cb8e9f118e1c8203ec057020e))) (q (q (ReplayFast.packedGroup 6 0x3a74345861f0d023edc64281a1176a16ac0d8898e8b5701fc2b082610b53027c2504495802a0be474e868b0c3e1a047db807f051a06c426684db11ba32140d0849509b22ed2266c1b10ac2151c250854107c600fc52041b18ac206c2146c56118c612841f1803f05190be62b0854700fe155434084cd05f214dc3198541084a2752266c56113b6274c26e84210aad12ee03f84e50aad125626d84dd1311118e0d08bb483af151c29b81d685bb12ec52e84191509075e70984cd092906c626e84250941062e26f8846824b158462f84df08c61cd2072c07f108a1282062c93715aa08a201dcc850a8e15543408ef50d5600ec12a867f0c0a3edc16e82af097a384c0eb8273018a062c0d8812501c91696456841f116116863c088cb1b52278a2cfc8c50ef636a44ee4599861e164a2cac5610a6e31622c9c4e710ae37522bec547194215f22a2c2ab0a89111e0b884468a8b021c2a245918a8e15842ab4509949601fc2c881d7194214222c8c7d5043e1fda0ebc547149616a40eb8cee8afb1ffc2a087fc8aa72c9c287cfa503990a361468a62807f151c2aa86810cc630a4366866d09b63bd42b08c5f034e00fa269c5610e150ff63e787df035620f21eac4df10c90be626e89d6834f136c74e867f0ac2151c12a83e118bd030e2878840807f00fc22685610d56069c5a782f90186002c1ea83fd09a608dc588450b89b6142a2a4c4dd1289142e377844d177a0684187850a8837094420d445388562c0a128c45304a1151620f8b3885af14e416b4541883e155a28fc0c50d29104e1a884128a2b1594358450f8d0622aa285c0111a622912284c2af10b114167378e75067e39f2181c3031b310f8629b844d177a0f842d2450392b6107c4a744f594de12cc3db42ef8ace2fdc17744ed94e6107c55244d1938e1c2a267c94b083e255a25dca5d14c50a6e55c89f514de0a6c48344b5883e207a245c8750d06266a23eca3f09ba2a52231ccf309be037c5aa88528847118c3ce842314d1118e20f84270f61117e4a5889d0f1a1d5a21cc8a1081f31bc3ac43e391b223a421288da879b0f344a1842512910f764ac841f12990f36210841f12810b8e171894908461d4a1c9c393109e136c428439389be138c4b041eb809e00a205ec79b03d6298a03fc07f01790b6621380df0d7502ee16c86e119620d2c65b407f87ba114403f84af19d602ec02284511afe06841e640bb895e35fc0d08045097e30843f7407f80fe285c03f84bf102901fe05d8ceb07ba0114257807f083e2aac4f8895b10fa0b744d8407f938e0e4c2a3896b10a6137c03f8b1a87273b9434086431dea114464684d908f22f9418781a10d6d01fe0d0807f061e11f20cbc56112d502ee05d81a1008a065c1c983e31222235c44c88ff020222a21f1c1a1008a0f36610893c832f271c02284bf017606841ee8451095e0f341f187e5055230844b588530302065c20f895a832f137c63a8953085a2dac06d81571252048c0cb43e3861e0c4c6f689451842238205dc3dd095e01145f284e709b211f418789c712e601fc77284250d02251452b886f14a63edc05d898e879b01144b984bf0fde33ac39480df191d0f1628583e287272134610883e85df0f5c23042e3884e31a209cc25702710b760f88e12853709542a385611d3a31bc610829b0d161edc0d080db0c3e0b7452685d11c290b1e1898a4c84ef3b8c05d42698aca158442c4251863e37b210ec815096e29d210bc1d51221084e025804f02b9083e10e873f084623a2022c045017906262a28888830f208c20f881482f73a6c3eb40d99582137c44340bd817a201c25b8a22817b12fc25a883080b32b1c26e8a56808b03ec05e83d9095e11446bf81b509d211e460f81fb0aa214fc1368515008a047c08b811d00b214ac24583c50b6a05ec5778b6505de0ce410b821504a21ae406c4059895e11446bf81b509d211e460f853f0a2a350402c802904ee2e5a022c0fb017a0f6425784511afe06d42748479041e154428a845f008a14ac29685670ae62d840bd8b651dae16f4398821706720e6c128417b87de2982022c4af07b2114405e8d7f0aa214540da845f008a03ec2748479061e068460f853f1a820164014853304a60c7c17e821316ca13bc21883b304d204840bd8189030e12fc5164269858e33ac06d82690bf2180475086470e260fa454042c7881e282205ec3d9017a0b1c0d084e70b0a13642578ceb05c60cec1c983ad08720f32171c3d908a212bc17184fd1a65103e25f83df88c62052171c2c7017a0f6422881cb07b206dc02284e719d614fc07d81a109b20b8c36783cd90fe2c6a171cceb07b2139c26c85370a2a094c13b89c707be10a420742c787b202f427384af08fa0b1c187858509b2154419d839314c20eb45b28439079a21fc54c8beb1a062a02163c4af07b211f42a882c706020bf45308b64858f0f64257847d075e13f41ec84af08fa011c228853f017a15c407d830f0aa20e4c2548e3307b2139c26c85370a2a09dc4e383df085218fc7d786451a060b8c54040bd87b212bc5f2845108f202f4784825180a60c9205ec3d9095e2f94582851507b214fc257845108f22f94029831f086e154401480bd04a21c045438e32841f0f6422884af097613a423c8eb5095e11446bf81b509d211e460f84cf0a7e145415a83c1050e) (ReplayFast.packedGroup 6 0x131415480fb030233e40cb4019803213a41538221098a307c0fc401980b210a407284c5003203ec0cb4019993201fc2bc858705e23c7404789c7003225bc0c48556832f0a4c23d40ef81f60482072c29500b103863f185410fc1030e210896e80b3016406483cd00fe030a064c54912d5030e0cb870a80b3271c03f854700b20f7c41a855680b3030c01d826903aa0164166813d153201fc2a385550d0207ec12a853701920c3c0b5844908a2039433c40c980fe151c2aa86810c86032407040e580fe151c2aa86870cd203941e78a8105ea28da072ca9d152a039454940e181de28fa064c07f0a8e15543408643044611f443f862105ea0fa41c180e11512286c14180c90bca0dea17aca6914be340417a447d84c20e0c23e4223953a0e0c540405983aa030c134842d0076060404f807f0a8e15543408fb7138e151c5f38c9f01b6088c091815f0cea0162134c1d500fe121464c854700fe09a425dc8750a8221f224accf111d9075603f891103aa15842a388e111da10942ab448f81be049636387190aa9030e092842900fe030c53c82610b21030e2a3807f018615543408ef5057236a410b40c380fe123c15a85470185123e2a3807f0f821ec42b08540891b134c48842b5922223b447f88a10ac20ad2245c5111ef112160d48c84878b0f143194481995e25aa204c9a90812017a1fcc87d083e21d21c7c38f106d043e08783f8871f0e3c500446b890a30a2231c31f0b25114e229882888bf13844a2445389c2202a207cac509b62aea044c013011103be1c18a36806300c407743e388521c2a1f0c9b909c6216a1e5c41f13550e4e4d8841f13350d964bd841f12ed0d5e67d8a89083229a21aacc5507390b1e1aa82c684e30c5420f8270862b2a045bf8a7884e714cc13942ed8ace1c32172c57b05ca3722163c2c714dd0b5e531831314810b0e18a8317146104ce2b985670ae204146ec8132856b151c2a042af885e0e3415a8d6c82cf123c7194005800a059c1764285850a322a132c265144d0a1671d83471c7d080e7028d07040638ba099c39f06c90006017802d000102ee05d8132836306c4142835106963292142ccad069a39ba139c531061909965cd8a2c83af0edc52a41b19cfa32ac1a78e6c831b159c216871082e7114c21b416f972a0d5c22c4169979a004209bcd7b19923e82064c8c907963a7a01dc03b019225aa092c759129e31bc45040c9819200ec28140c98076256c2b0807f01921c2c01d8cae819300ec450807f0076032409b8939024a103c4a741258ab61a2c30f86811dea139c4a78125114104de064803b0ac201fc29b855b0d021a2c77a86330c3e136426d8393126a255c44e845f129604962a288c70a26036c2408264819300ec1e6807f007615842a4870a807f1c9c06f8812807700ec01f89110a8e01fc2aa86811dea1a2c30f867f0c0a3edc28488631942200a038c07100da0b0a01fc03f0076151c03f891104aa2ea4633403f8076151c03f803f0aaa1a043458ef50c3e0324235891081930324274803b007e151c03f85550d021a2c30f8fb70556244464281a1176a270a064c03b007e0494064891109b2151c03f85550d16187c3408fb7055632140d08bb51319032601d8125019228d2092c03b0a8e01fc2aa86810cc63ebc0928a9f14ce138418c842505ad049601f803b024a244427084d90a8e01fc2aa868b0c3e1a047db82ab190a06845da89b6824b108401d854700fe04940c6828518be2442092c911193e15944cc40c99222290c20f8c9f0aca263201fc9fb007700fc01d85470ac201fc211813709be0494423403f807605a40b7813d0a8e01fc2aa867f0c0a1a0401f84df0192216a0b7c54700fe15543408fb7091504de2118556807f151c03f85550d023edc2b0848b0a8226c4341887c807701fc0b4803b007e13ac00a813702de23fc3a48c43116d05be2a385550d16187c3408fb71dea321435581a1176a1af209bc5470aaa1a2c30f84630f3a04dc4cd403f82d200ec01f83e300fe151c2aa868b0c3e1a0477a846b11da13ac47f816f11ed00fe01f81b10a8e01fc2aa86811dea05cc3998da90de905ce2a385550d021584259855709ea151c2aa867f0ac20f8412a8748807f06c403f85610e3600fc250413782e604da064c2af1f6e151c12d84bd03ae09cc06483cf0d39118e2a385550d16187c3408fb711d226542318c84853701c40368226817b24dc645403f841e00fc05e428d8c16132c6eb416982d201fc1ea85610a8e15543408ef5051a1504461857d10bd0a362a385550d023bd41ea856110ba15f445f416980fe05a42a385550d023bd42d04169807605a403f829b051a0f8e21780150ace0be62cb87108537151c2aa86811dea22fc12a8c671496036c0d08552851b13ac4f8816f13d505a603f81690363151c03f85550d0219b401d850b053505a60b485610a8e15542ab868109b63bd42cf416f879e1512072c44f09e21232061c25502dd00ee24a803b0ac2151c03f8429097603942ab8c6f0362137c397403b892a04f417c8e9d0d023edc77a856100fe0a3422e803b0186095435585a91d3a1a047db84df09ca215415784bd1882075c60483cf0da500ee2b084dd036212841f1842100762652146c07f0f1e133414644958ac2151c03f849507c607542ab449580fe0be424a84e9002a)) (q (ReplayFast.packedGroup 6 0x11dc00c8567014601b40128c4f06d23ba41ca8f91083a262a036c4e90ae611dc6c281b3003206d403680950a5214ac78c8737061a0cbc07b8f91073208ec2e5409588ee15cc1ca830501f23ba44f680a30ace10f4315406d88ee15cc274839f1f221cdc37e82370b9d006629f82ab010e02140368b2702b2033404d8e1100320f8c6af8d59014604cc0fc8094813701b459382ab02b203340378085010e026c04e856f00da2c9c1558159019a01bc043853f01d206d418f8677148a1b6c5ff8ba481d301b459382ab02b2033404281cd01d20734155806d02b202742b780850a7e10245e6409d8ade01b459382ab02b20334037853f0a4a149c2918b47013a106c23084c480bf10bc02f82e9081503a67d88ea4813b02740368b2705560564066806f010e06d418f8677148a2ffc752409d80da2c9c1558159019a01bc04280870137004435c81b51f6219dc752406d810a10bc274809b080e01b418f850f036a30dc7d286b8813710bc0428087055613a429f89a90d7207d415d4085810a026c23b8a45080e0e845e8809b010a11dc203809d085e021c15584e9164e056406681b50cee3a9404b83008137021404e853f010e0aac274801103022c9c0ac80cd01d2115c23f831f0052067426282ef1d4a0abc5ff809a85df10bc1774085810a02760398093013a0f2402f4085830202121b3c1a10c3e119a00ec01d01b63e842fc8ef51ed218641b3892c803b10bc04382ab164e056c0b8801c83a3152c15e81d086eb12c474041858a7a0612121c53f08fe15c429a41ef88ee0c8a0d2c5c106ea0ddc3628175034a07bc1218ea6889325c421fc03f12c510a621487d8836f084c0db44298852374c6498848885320ac6e988828807118c00243d187a201fc51543d1945a28ac1e888d3145615743408ef50806068440e89848807100c4e888d308521e24515855d0d023bd400289851826036c0c08b2710ce351c403440394561574345861f143a100c40382cd0b2e19fc75084290f1228ac21f88670032286c2198c2d130910fe6768984885310a44694427884e123a214ca2b18de285a1e8ca2d0a860f420cfc6431dea12cc213819e882f068400340fd81fa27d20dac1b5036600a2000c00100c10b1616287df118a06a443043fd90e231ac475406d80da01cc1cd43e786da305a1ddc33f07750b567a28f31171203c212fc0450cd503f64148247110102564d486b8810b094404a808481db14fc18f832108e210dc01482d5092203b2042cc1f005206d420d401389d2004c0da808516a103b612f80fc81bf037c32080ec87ab0f544fd43e3885e139c48943df863e0c8421b43cf8962130470b43cd849a0f642638e1685d714e417543c595620e0e20f8a7e86f70dec407841910310dee20b880c86ab346447f433393e2107c4f14303848e211a0d5c1ab1e821f5a0d5c1ab035e1f92180c35507810b0655a841f150505f615482c102f90bd6480841f11dd03a6154818101d10bc62af84a485c710c424441d79562075c51542d79ad6209a139c33904e50b1622e83fc858724dc7628047073d0ad649b8b2501660e7a149cef51f6e09a2141c03f0075047608e8117164d00fe03f803e81871ae479a81cc807f00fc0c080c281ab3df406a8b8700bd030e01f80c3050611740438b2703f60b3409e84c7022e37bc68e81150bca00b4656428388ba2c344e38973056a25b425d40e981d219f20eccc7111d9030e2ad86811dea001c0d080c30cc6076423640c3800e068406189108503009c5b942699f4225d46d341a78372001a076c127161100fe01f84b908ba03b201fc03f09b6158414182690a8e0a0424e86d1034e203a134c03f09b615841344283807e136c2b0820f09421ce4199889a8503069c3ce403f922225ac2a38c8517ce06b401f426985c61c2a111c1ad0e4d0766642845e83ab01fc246419f81be09ac23483e6831b0634483419792da1f5a0b5c66d09a9001e00283d9000d030e22684db1871001e0b580c3000e065c4d08838832f138452b416b8186001455e40c3800e00142ae86810cc617dc0cf8197018605aa0cfc5f71542030c526419793621534411418d8f6e31bc537416b901615340d68c291319001e0028b7b11c205ac47f800711d905ae0028906824b0b0c16b410b97262ecc0ec8b00817702ec08f850480b324440d6882e80330aac0c64005800a01fc00c859700b20aac0c6887f0ab61a043218a9909d21c2c23e830f1875023e32183c4803301fc214808f0ad60062047c70b0aca15844888cbf0a01016604f8c9909a1003629785290019006613082170216037c15c4005800a023c00c84e9187601641248acf00fe049414a818101dd04964e3809f01b61c2c085c261024a085a047cc9900fe027c2684019811e13a4153801908a205ac002824915fe065c11340e582fe0a8a00cc005011e13a415382491876131457f819f044d001600c845104460aa400284e903a9001611182a9000a30ec2bc80e50c61001600c822300b2114429f80e503020aa42a88dbb02160bc42b7857b000a02340268f7f064a0c0417e8de6800b3b6467b82a90aa200146e480e9060636640378ea5087e0b1414082fd08163e2c25642238032114404784e9054e0756110816b032f33dc0fc408f993201fc0474189898a35fa047c9c707c5006602c801901ca) (ReplayFast.packedGroup 6 0x9bc7b8808181020e1458e8e390e06066a036c06d0b8618f4056406d9c82017c71e8305012601b464580b1015e38c46ee823104563914717826f06d63b5c01b86c1085638146a580d1032207aa036c05f1c7a015c71f806500da16c42dc86530c7a2eaa036c0651b8d017e03280ad0c7218dc7b886251e0e3d6c02f8e31015602c40368d0680bf019402b8e3f173e2e8c1178231045638dc7228e2f016e341c1b780371c0a064406a8e39037e014c05c8c8b015e030c02f8ddc81ab070c49083fb080204f43838dc08187026404982fd00520cf476a849b02fd02e65e28062816f38bc02b8e3f014e322c05b8e4315ba260c70240b79c8a019402b8e3f095e06fc71c803306da066c17b8bb90636078c23540ad80ca015c1df8e3e80d7322c0168e3100ae38fc032836f06e21b8c0fd81ff01061c0a032c0571c7e02645cf8ba300ca01ac72183510696322c71c80b105fa38c419e83ed04623914184822b082238ba035c065013213ec03280571c7e02645cf8ba31c8a02dc720806b1c723ae417e816707ee36240568e31015602d46838ddd088203546a58051018602e206ac14512fa2e32061c097012610dc16540b9847a38da035c0b71c82015c71f834d1916029c0578d071bba0de403584411a4d02de1f7806580ae38fc1428e3b01620cfc1a28e311c72390c03280ad8462391204ec10d1b11026e02b8e3f01320dac1b78e3d01230bfc1b1408586d60dbc5b88e3c80d71b0408a8d4a80cb011c0538d07015e37740588e3100d638f417f8115021a352c6c480bf0b46019418884771c0901ae0538d0700ae38fc1b780af1bba02c471888f51c0a00dc2e1863d1f16390422083bc80af02e405680b31c62341c645802d00d627fc0308f791c0a2f1402b88f50d5d015e02b8e45017238c40598c8b015a341c0358f791d122f12035c0571c8a02cc64580b71bba02b468380b91c6202640498b9f174616cc7ad83d1010a352c048806b1c720d3c27d8e4280d73aec17e81bf00a2127c24d83af07da01aa048cc8b005a38ec357834900a208bc1158e431c6e38bc0488e05006e0e941b5813d02823b645e18dc0812307bc23b836b168606ea042c5b31eb6051418886c50be238140fd8083963a38ba036cdc7191501ae0bf846480cb0c9c2c6836b00bf1b046a54057817208c4718401b8036015c1c9805f03e2019430b8247030d006e281801b008a0f1200dc3c50036061a032c0650665006e1aa809f06d6019402b81a9003634f41b2401b835215ac123801b0aaa141c65485ff0a3205546a682330415006e12381a90ad61a0434585f51dea006c1064065813e01ac1e28083008a015c0fd85690ad601b403282d70a8603844b68289096a0ff2036c09100d7020c0428451082a108c1ab853f17ee0aa402b81fb00d63c24036835d087626b45e8821280db015c0fd84231e121144273853f082a2fdc036843a80d70d5c042845109ce105429f808317ee0f1423f840300d5020e1e2807f00ae026c48883dd184206a4041409b80ae0f141c980dd0a0609dc2ae4085810a061a048c3c5012230641aa4085872603741e28057010a2a9c25b855d0d023bd46a38354810b03741388057078a15ac20f821d14ea157402f868103e2113c0b540839042107c40940658fea107c3f8405f94f2107c555405780be019402b8423013e0fe4042809b05b9017e211809d00ae027c1fc841517ee017c2bb8295010e13ac154817d1e721b6422a405f882a2fdc211809d00ae159c04f83f9010e13ac04282a905da020c29785310a4605a40ca81f90d720b9416f805f025e084c0b7830a8107027c36c84150846015c1fc809f013a0a545fb8083010a04b422a86b90c1e37d4263827106e9027604e80570846027c1fc808500ca00fc16e409d80ae108c04f83f9010a0274276803f0581027602b809d007e0f1204ec0570846027c1fc8085082a0274267807f0a8615543408fb701860f2c4cb40c38ace13ac15482bd18b610c46eb867503da048c35c8159081a147416f405780ae027a04ac15b03da30d202bc0950706015a04ac057012a0fe204dc56b01a90256061841f0ad623b44d0818680af0fe4061809b00ae2ab404a82f504ae389c596405780ae0cca06ac1d913420dea02bc3f9018615ac02b85a513421fd202bc3f90846026c02b80c51205015e155855d04120acc340868b02e23edc30f815905a208fc09180570d71031612b855b01fe2efc1b3868a8187108c00c8090813b29c420f8aa2813701fc1e24095933a107c4d9409194de107c550408381aa030a036c08306420e72035c3210875006e654826b04b2187c45a85c7083e006a015cb45122d009629480190922159c274802504a235fc23c81a1061e01ac015838d126e17ec17383d1068a175c1f7867314be269c3d3813911ed01ae2ba806b15aa3ce2035c5670a521484173806b06a63b5c1be83690fe617ec1d68345094e099437e406b820a11142f981c8804b009403581b303f101ae012860f0aea159c29685290a4214ac2748243018a172c036822900d6304411d86fc80db183c2e58211045a1752012c529168e15d42b3801909d20094113809104c600ac56a810500d6173c156871f181900962ba857309d211dc6c2802500da089456c839f074202e4052406d80323ba449b85d50456173a012c4e90ae6)))) (q (q (ReplayFast.packedGroup 6 0x3afc1fd807b033238fa03dc0231a96007c1fb8d89038e11041db80771bba341c0a68afe80630ea400f836b06fa0e1468380771b122b3c01840778046352c00f8b8d0b9a000c7ad86c11bb900a664580231a9600bc6e0807706d60df41c280311a0e36240a1802900f101de17f801f123a0c941918e3f00a600140eb400b8046352c05f8145006a2e745d08b8d0b9a3d247688f5b0b8a179c36080e306d60dcc71c8047064a0bcc0d2800a80db019c2df8f4900ee01b46e0407791fa0272036c0231a96007c5c68d8902ca116a035c3a1003e0f0a033c0231a960dac1bf86c11a0d01965c68d8880c7100436f405f86d60dbc192804d1a0d014616784ff07cd00ce6e385b70bd205da014cae711f9008e0118e39022a322c01981031b12006c06d805100c216c42d98f450c4603cc0788009018e00a422e8bdf063a0dac1f283c10c8e38fc3448e9d03ad01460118e39003e017c357804f9d6e38fa014c4c707b2390a011c0231c76045464580290206362431783c11c7d00a60118e3b191600a471f804f02223772027cc8b071a341c1be8e3d009e0d2472182fb0dfe322c016836b00a218a47ad8079027a050448a8dc08053008c71d862f02063622011c051173e2e8c34682fd064a0dac0318dc10052283c01180cf01963624032845116f1019617e832d1a9e1a6471e8e4111fa10042e68f0706b607e4356402980a20bf4192868d085e301407380510d1a0bf4014845700a21a3417e83250032018c6e08b9f174604540818c8b1b12147c03281931c6501962db801f1c0a27fc1278e3080c7014434682fd064a139c00f8b9f174601bc066802908ae018c6ee83ef022a390464580eb027a10bc0a781511a0e2a342c5802d07da0fd419d8bcf08ca080c1e48ad7088238fa031c0cd02960a8a02fc34d022a322a02bc2070915013e17d89311b8d01261b5832280630fdc142401f8062341c0538c8b015638c40368e410092377402b8e3f00ca08ac717801f042a1c0c0338e8d0b71007e027801e806301b472080491bba015c71f844100ca01ac1dc863b0bd205dc0318d4b009237740188097027a050402f406b80ae38fc1bc809b1c71018e02b8e3f00da39040248ddd0882019401a8145016e38e404d8d2100f1012600f8099012e101405a8d071c6201240fd81ff1c5e013e0ce81f6809301242df80970132101468380af191600b401880571c7e2a5c02a807b1c7238f41b583608093025c04c84051a0e02bc0408c8a806301b400f853300ae38fc1fd803100c6370420685850b1210ac0248d070282050c6ee8d4b015e02d4718806b009e01443818e05045238e410383790fa101ae00f83fb0062018c6e080491a0e050c6a580cf0d41012600f83fb00c63704018813d0152377409f8d4b019e0122031c031027a007c04b8e1e806301b403280ad1a0e02446ee80af016a322c718806b006238ec1fb8d8900c6372c0418dc080c700b42ec85db1ee21704031824100ed020e05a8e31015e322c03280830b4d02e61fb8d8880d702446ee80b5015e02b40358d068123015c71f806d0122390205bc3791a422482056c0571c7e01b472080a91bba024622084350c2a17ac0bb408383f607fc041408587de38ea041cf9d1c5d01b602b8e3f010601b46454083813202c4718823109fa3912036c3ef00da38ea02fc1351b81007e02b8e3f00be38ec0418d07003e38e41bc80b6806f02b41dc401f8122020c68380571c7e011c0428091016238c40418d0700ae38fc032801f1c0a389401b401f8122007c5cf8ba3008e0fc41f5853508ea2552048c05f1c76024400f4093812616fa05bc3bb015b18e4049cf531d0d0246645805700da38fa041c0571c7e007c02f8e3b014e322c036c3f30c5e362202fc3ef003f015c71f8099012e2e7c5d18e41003e11046ee80af080a02d46458d071c6200c471d805f00da0fd41f6830680db019402b8e3f175e02e202fc01f006238ec04b809900ae38fc72084411bba1014683836b06de317471e4031812e026402b8e3f1c8211046ee84051a0e01b471e8091012e026402b8e3f088237742028d07016a38c402f80970132015c71f84411bba101468380af191602d47188065174e16fc7a98f71017200c474383351c72120c23b84c280db015c71f84411bba02d471880970132101468380af1916019402f8e0d00a9017e0fd820703fe020c702401f9c82017c71d806d003e341a035c09300d638f2049c0af191600b405a8e3100ae38fc032809307721b8c31b87031eb62e9c0fd81ff0105024e02b8e3f013202461b58379012238e200fc01f00ca024c64580b11c6208ac71780ad0c7218dc7a98f5b016e264c71e40b780ae38fc05b80371e6a381205bc36b06f209bc17f8e388127015c71f80650132020431c865507720dac1b783791c7a38e40b08360810301947b88dc6803f39141188e31016a377403280571c7e3ef431c86350102194c27b801e810301947a9833480db017c71d806d015638c4040822b1c5d020671e80ab014e015c71f8081130600c6645870300623812040c2fb00ca24c2036c0571c7e019403685b90c7a0efa036c0ab1c6202641158e2f00da0d8c01381f880db02ac718822b1c5e029c6458057010238fa02fc0571c7e390402f8e3d060a01b468380a70156322c7188231045602b47228e2f0c72) (q (ReplayFast.packedGroup 6 0x1d240938b0f0c9e19447d786130aaa19d4011401f9222158400f821700fe23b447084250e1500be18983d0803f244401488ed116e007c450802f0032211c48c810111fd00be45b801f1142096c03f8911041e24642ae896f057a1a041c5866a803f246447f8911116e01fc2ad801f0e92083c0ea818b0d16187c01486d703e6232c0098173005e01fc4888567005224341eb8200803f007c48885611232006c1524029805223fa017c2ad11bd00a64838c5111da107c48886f509a5008e02288a0803f244437a8019031500060e28000802310bc1558087012a0042005c4cb00130acc12f400387b2000c0dc824d001203f444089f51052241c0d48c85079e258c2a8855b177e17b43438253055a0a2c28c81c080130f6400181ab0012002c4238c950ab61a0477a8c0707c1002e00183d9001206ac0dc800b11960c0c1e6400b80060f644b64009832e1f92001c38f037210a41e64001800238e40058c8b0012007c0148ed10b6e0b3c02740018016322c00480031bba000471e801f004606fc722802f1c7e00a42e6823d046e3d6c1188e371c5e38c416d824b03f6084402a8d06805f007c75b8008804700240018ddd000238f40118d4b003e00bc71f83a3006236240198d0707de04ec720836b005201dc2e68dc11e7a018a019c38d123900c61fb8008805f002405c800b1916390c1a880231a9600bc2cd80608013000c6ee81090016362471d80011c7a008c6a5800900ea264a004c0231a9600246c480bf000238f471d82fb000637741428af11c8a03c42e685d31e0e2cac1ac84f3066d002e001811b1bb900266c4800900d638fa004c36b000238f40018ddd003e0dbc1b68d071c720134583808d011604f46e080231a9602fc0018ddd000238f400485cd1e7a04ac2008e4102c610141d98e45046208dc71882111c5d00260118b8d1a95000e0118d4b003e000c0058e3f0012110468380311c7200cc1b58aff027a05dc2f38f49006a00dc0324035801638fc0188e390066000471e82fd00bd00ce0198d89006a0fdc01bc00b1c7600dc0868284806f00047018e3c806b002c0018e3f088218e41de40338046352c001800b1c7e11041de86fb0c7100c600580091a0e000c71f8441000238f402880bc8017008c6a580331c7200f40008e3d001636240188c8b07ee38ec357803480630274005c0011c7a008c6a58b8d006e322c0058030806f3b442db80231a9600cc71c803d003e01740308eb70d5d00ce0118d4b006601046c48b8d1e923b442f385b702ea0b3475a8c8b006e3d7a020ceb5008237040b8806680d70dac1e0406781a605940378023003e02941d38e45046208f411b8e311c6e38bc4d48bc305522b2408340419916008c6a58033000238f400184010522030409485e302ea0b3401bc245135238c2019c0231a9604f40a28b5f1a0d000e72083ef000600cc0048031050900ce720801f1d9100c649b8d068007000c72040098046352c0a2803080070fbc71d80011c7a008c6a583f3132601d46c440018066000c68380011bba008c6a581450062002471c803d00d60dac0368c8b0d5e268a019c0011bba000c68380231a96051401883a1003e00a42e68f5b00ce0f0a001c04106fe38fc0008ddd006e3904220803307120e1c0048e39173e2e8c039813d02f20b3400185b1059e322c7ab8015057500de01b808480e700046ee8e41006611040bb403780f600dc03c8073003e02940b68e37046a08bc7188211011207da03dc03700f201041bf800900e6007c20380a502da38dc78e8234806f01041bf8e3f001238e419f80011bba0dac7208441006d01e6020837f1c7e002471c833f000237741b580231a960eac1ae8e41006611040bb83b9027a04fc31a8dc105aa2fc46c4404180d638fc0048e390046352c02083ef07e638ec6c4833f12f201d67698b8c808300046ee806b1c7e002471c8e41088200cc0bb813d0082322c16780030b6100ce00185e28003007c0008d0700660e841bf83c6806738fc0048e39000616c4167811b1915000e0048e391e623d1474380291c75000608d80750046352c00f80330286370400083a90005000664580091c72008c71d86af000216c479889788067322c0118d4b001238e401e801f00620e8401986af053a268a019c0310046352c0048e39007a04ec1b5803300f100265ba80091a0d00d63138060806338fc0118d4b006a01ec64580811c7a0dbc5d889a30b7e00c414240818012020203dc0811c7e008c6a5810d1b1201ec01a8082810338fc71c89a5191602440408e3a8123024c490408386de2e3457380788103008c6a58035005217347ad892100f238e41b58047056101ee0048e3c806716fc018cf490053008c6a583f700c9002617f80231a96002401483f71b122e342e68ed11eb616dc6e38c8b008e046c6ee869b0d8100260048e3f06fa01aa004c00900f6322a004c0311c76008c6a5803500c216c47988331001202046c483f31c8200cc0418ddc8067008c6a58145088200ca041ce3b0062008c6a5803500c216c47988331001202040848d8881031a54316407b96ea341c01882ff1c76011c192836b0046352c08d810d1bba362436082d50b7500c617f83b50046352c142804716ea046c1928d071bba04341b586c11c5a3622014c3ef003e39040188acf005100c61d4801f0062) (ReplayFast.packedGroup 6 0xb1a01ac021023e00842c0853f0afe0f4401a8bfd006e2fd401c8bef037e124c5f6832d07de0e5408d8bf9024a11045b7403997ea0f4401c833f17d900e601085810a7e15fc023832306520bfc49b839a806f02cc35f403587a200842c0853f0b0615dc2bf803717de0d041a28bed17ea045408d810d064601845b78b4106d60afc01a403787a200842c085830aee15fc1d8802717da0d2c5fa811502360434059806116de2d041e18b8d06d617347ad86c1126e2c62013c0210a7e37ea010c04d004214fc01380170a7e00845cc807d098e2f8a014c34d07a1009e01381e903ba131c5d94027809a14fc0108ae300fa026a010c0170a7e160c2bf8021098212c45ec8b0117c6009c0148b930442078c3eb4029802e14fc2c1857f031e01c2013c53f03f606e400b8be3172607f45e440218a7e00dc0148027098e008201bc03700521264024402180420f4201bc01700522f8c24c801715d2009c5ee8bd7068e0f42014c027002e160429f85830afe00dc5ee8041031e00e402f81b917a60e7c58a802907fd010600b803715d22e040f3804c8073014c2f740378072009c57d80170b0214fc2c1857f009a079456f818f0bde017c0dc8053073e2b4c1ff8af30053325c1bc804514a9009e04c83d1006e14fc02084c71726015c0148027002e01745f1404989460122013c3a3002e2f8c19e8027039e01aa02bc01717c6078c29f8323071a0dac02b8b228137131c58040419c0e2c0201bc041006d01f600b81e103be2ba2038c3ff037100de1e88e07006e381c00b853f074602645f18281067a017602e84a300d708b45d9405d802e01665f18049846230ba020c053002e14fc2c1857f03720a04570832b071a01aa01cc1e9009900d65f6838d163100a602e8029006900de01b80298052086457a402986820d2457940179c0e005c01482950a7e086a00bc029002e010459d8c0f1cb2010429f81b9181e00a414383d1098e0f64024802117260b841f7872d0071010602080290492016429f83d1098e0f645fe82e100e20f2461381d700fa026c58083ef08261cb45c9882511fe06b4551409b8b0215fc161407d87a2146c28b807d095501c61e880590a36145c04d40418052005c02c853f0a36145c01f8071000e02641e884c70082115404dc33b095602847c8807d976e0082020c0290a7e131c5fe82e107a2092405183c9023e0474010804107de1cb2038c029007e01c402c853f0a3606847898df509de0264335807d113a0af445940998a7e0f6203ec03f0a7e0a24642892480e300a4565803f0a7e2af2024cbfd17ea0d44576402980fa00a45c8857f0b0601c47d88e5913523f0413d804880533ec414b853f03722e1416280290592008c15b8be880fb016429f89a91f820e4402483d11c0e0f640108bfd094609e4617823d1815012629f800303f60f4426383d9184e2c8c580834d0826305408580490915016629f84c10a7e12c402c84f900fa30ba02cc53f00fe13e46178315013217f45c9805901360a0c03286810cc619b413a809d122206b45a4409d889607b42c0857f09e2136c26b86cd1232295c1a9830f035e0e74108889281372ae42788abc80b314fc55b807f0bfa2e4c0f684f9185e0c542c0857f0506019434086630cda0164366855916220c3c527835315920e7204cc07f09f230bc03f82371791025e2a6804c812b0acc3424093856609a2048c01b1775023e0d687f6808323fc02087aa811b159428685610dee32fc133408b9a8e013203dc07b10b5022610b881d02bd02163db801f084e29ba041c01b0e1502060278c21090101ee26f89c280f314fc07240779cda11dc70d4075826226c2039ca5f18de1e9a034c11500ea01a40578def016224dc68e8d6300ee1b1403985be80ef396c68e81fb040e04644828e1c80eb24dc68e8ec5164a010c70e8d6300e616fc2f3811b1bde0e5c18886c502ea3d7472d40739e9204345c68d9a8023036c008406f8a76251a036c03f008a25b4027406b965e08a2033ce911d2e0d34661405b80b623fa032c0450ab5018e2078d8d003232ca030cb311666162a02fc18f0541016e40e89b080ab13842108486809b208c3f2804d01b620546db8836809b1f9440a801b106e31bc394805b100a017c3f78e9d18421a0434581a11f6e187c026855300a9013640580051052114c18c804c80bf006c3f28837102a016c6378729106e01142ad86811dea1f943fc8185103a068402f800508a5017e3f28837008a1fe440280c502f5016e3f28837102a31bc394801b0552016c3f780450ab61a0477a8fb70ff2061440e81a10302001c008842f0fae055c1028c3480b71f9441b881518de1ca40c08815106e151c77286811f6e09b401f88290fca31bc39482a91072016c2178157024619d43fc405b8fca08e400240558ff2087c3eb405180b61aaa006c5230019013e00f8916809b14ec047400d8a360032020c01b091e29a201ecacb0566280201bcb01006b30741a18c148067105c61440318a7e315a014c83b0fba1f340d787ec8047054c41688850352242a00fc8ed003e23dc20c85631232008c488818b0549008e011891900fe157433f8ea1003e23dc6ef88fe8047246403f855d0d02190c48880290a8622dc476801f11ee106446984950626238400c8023099209fa011c9190a8622dc00f88f711da))) (q (q (ReplayFast.packedGroup 6 0x3c1ef805704e50006004802d004a00cc005802b009e00d400f803b09b2001c12a854b000211442a780791b520b6402885f90c020c3c01180311d42197461d82b500b2012c2a7856b002e043c218858f088613bc26580291bc2311a00bc04b06720fbc0da80d7002d016602c8c4b07ee00a42238120800300b4005802b09f201040248007009a074c0e28001022e354202fc63f0306022c00240438086051c0104031809600c202ec09f1932001402681a90a2a0082017c42f006e10bc0068053003e00bc63a405b9856008202ccc4b1ac20d0c1e84017881a005a02bc35f002d014e216801680970f5c00b400380062aea01ec003007900ae001802a8093000c561404580062d12021c003111901060018696807f000c659403b80061c5201cc003140100de0018a54806b000c3e3403380062ac2016c0031595008600189c8803f000c53f400d80063632005c00300c500260018ac4800f000c4b840059122000e0278003000a002400381a1003601fc6728c850192253c00c84388013001400480071222068400d807f01023392004c561000a006c03f800912de15743408fb709be216c1468cae8013001400d807f12e632f42ab40058016002403286810036271c29b8035000600143198261002613a400f8ef513361be440e8fa10342036c14a800d0aa20a645f280fb07be03b40e5828e801b0024006800280170134001800900ca1a04002801f00fe109c4e38ef50036002c273876d103a351c0d08735054e004c14d8021001b062422b829501ea0032010c02500ca1a0432184510aa20a64020830f07be1674016400b8a6e0ae4319400580120a54010801700ca1a04321800300fe007c00581a1000a0064019400b803e01943408ef500b6207400589ca804301943408ef50036000c03f804d0042114401c83d1006e00141e081a1003e02240c2898f133601d418980771cf900de12e842d17ee0024154800309ce006436c83df07b630ec01b81b717a226b2010c01b0042271c032867f1d421a0477a801b0a6e007c01f8633193232f406c82e318ed00864e380650d023bd429b8019000a068404486328017019433f8ea116ee08f46ef40098076002400d80650d0214dc4e3863280130024001802113f613744eb80190016278a010c009007601943408ef50006008400c800503420222010c04f00760194345861f0d023edc77a800b0f3a266c09b8a808017013c010800b0d7a36dc4d84021853e1f22004c03b009a0084021804f07aa01ec032868b0c3e01fc67680091846132c445404380fe008400d896e804300ec03286811dea013429b8cbd004214342b0888f19521bda01bc4730d663c2401b403f9116351c4e1400b807601fc2ae86811f6e3bd46ce82570f82002c3c04033809a06840d4887519fa164a001c03300060632019c033007e01fc001801f137215743408fb71dea0a2400884168067013401f807f0aba1a0477a80030066241c6a38880807f000c55e4033800626e2005c00b1a6d000e1418045007e0b4c0198003131d00ce001845d0bee00cc03286811222006c0c2403380ca1a043318045000600ca01fc003146e019434082f105d629a2001c01b07a2007c14180650d023edc77a8045000600fc0218011011e266418b846e8087010c01f801f050601943408ef50ed6088c40e4043807e007c14180650d023bd409e808d033e29e201fc28300ca165434040038086000c01f80650d023bd40d5885b103a007a023c40b002d010e0368002802320747d081a10021003e00784588083003c6a04039801e1b3a01bc00f087500b60078380800f001c002802d085e006403f85990a6e006c2ad8681138e00d432183e901b63edc4e3803b05521c2c0278081197a01ec0c081570526048c15e8b1f195e0814428403599e618ca016c0350872001c002803509ce30ec187807f005a156c340864300360fa42b0855b0d023edc048804f084e1f241468cca806b253c03f802d0ac2151c2aa86811f6e2a04048828d133500b66638910804710ac00b4007807600e421f8547007e001c77286811dea29bc6d487b6800f001c016803907b2112401f80230aba1a047db842f03020aa40a480db02ae048c33a855f07c2020a011c96700463212016c1a7000f0f4401c8007007e00b440884bf010900b601f8c6f0f6d001e01c803f07a200b44b3882d1d3e1a0477a800703022c9c06d8fa11379001e1e8882d097e151c00381a104fa26f2016cb530d02190c016800f06460604003803f07a20f641e084c7006a06c405d82e7022e0fbc1fa83ed00ce06540de804b092e005c2198a4110e629a2016c13d03f60b340438181164e00dc1ec84c7023a32b468e8def005a179201cc03f120d00d608f8034806f044c1ec8035898e01a2013cb830099008600d8632802f005c54d8a9d11ee025c4d34017951e008454d8a9d00fe15743408ef5002e23da010ca9b0042006400281a1153a23dc1e989a680432a6c03988f680071174001401790f201346a389a6801f003c0868020801f003c703803518da005c29f84b100b1003e1f78021001e02cc39b8021126e3b14021811f0afe005c2c182290042160429f8577170a018458c811b16de0574704400f8a7e131c01a80210a36145c0ed80270672003c2544027804e0f442bf85810a7e12c41968c15072a) (ReplayFast.packedGroup 3 0x840198c2b0a2a036c0d0818116ce003400382bd03a2014c134400d80120a540778acf1875002e027801f006a36740104005809e007c01b84250a760004016855f0ada180c0028d47004100260278009008a108c000805a801300b402780390abe007c29d802f0002008401e8009006e109403780950c06184c0b88093002a0172004c021003a009c0024001801a000400184db001100060278001001600d400f8043007e0054012800100460be2000c03f005a0094019804f001600d400f803b0012000401080131b3a037c2fc802300963a840078049008231dc5e08431055a011c02b843711bd003e02584510062)) (q (ReplayFast.packedGroup 2 0x68a001c0210aca006c002801f0a7600042b686030c26000c008804e8007001c00180210036000402781ab0a29001e000801f0a760014010801b0032159402f804e800b00b42af8037009a00cc0028003009e0f6402a4005809a00142748009054e007c01b84250a760004016855f0ada184c301804f0016) (ReplayFast.packedGroup 0 0x278021003e000c01a85650002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25198 : (runProg 6 (evenMask 217) (s25198,get4 s25198 0) p25198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h3 h5 h15 h23 h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25198 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5121 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1080,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1080,Z1080⟩,⟨Z2310,Z6572,Z2310,Z2310⟩,⟨Z3569,Z7486,Z3569,Z3569⟩⟩,⟨⟨Z289,(R (R Z5300 u56 56) u120 120),Z289,Z289⟩,⟨Z1378,(R (R (R (R Z5787 u56 56) u106 106) u120 120) u127 127),Z1378,Z1378⟩,⟨Z2612,Z6794,Z2612,Z2612⟩,⟨Z3859,(R Z7768 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),Z6022,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2938 57),Z6947,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R u76 Z796 76),(R (R Z5519 u93 93) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1955,Z6358,Z1955,Z1955⟩,⟨(R u126 Z3205 126),Z7200,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1124,Z1124⟩,⟨(R u62 Z2362 62),Z6664,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3620,Z7539,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5840 u56 56) u112 112) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2657,Z6832,Z2657,Z2657⟩,Z3881⟩,⟨⟨(R u76 Z593 76),(R Z5423 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,⟨(R u121 Z2954 121),Z7011,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4911 u84 84) u106 106)⟩,⟨⟨Z864,(R (R Z5559 u93 93) u112 112),Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z6411 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,Z7267,Z3321,Z3321⟩,(R (R Z5020 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5197 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1183 23),(R Z5732 u112 112),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2463,Z6724,Z2463,Z2463⟩,⟨Z3707,(R Z7594 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z392 1),(R Z5344 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1585,Z1585⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6876,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z654,(R Z5454 u106 106),Z654,Z654⟩,⟨Z1821,(R Z6194 u28 28),Z1821,Z1821⟩,⟨Z3018,Z7073,Z3018,Z3018⟩,(R Z4944 u90 90)⟩,⟨⟨Z917,(R (R Z5579 u93 93) u124 124),Z917,Z917⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6468,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3376,(R Z7322 u28 28),Z3376,Z3376⟩,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5241,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5766 u106 106) u124 124),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2563,Z6757,Z2563,Z2563⟩,⟨Z3775,Z7713,Z3775,Z3775⟩⟩,⟨⟨Z460,(R (R (R Z5370 u56 56) u90 90) u120 120),Z460,Z460⟩,⟨Z1649,Z5976,Z1649,Z1649⟩,⟨(R u62 Z2789 62),Z6899,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z5495 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1919,Z6272,Z1919,Z1919⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4968 u93 93)⟩,⟨⟨Z980,(R (R Z5613 u106 106) u117 117),Z980,Z980⟩,⟨Z2141,Z6524,Z2141,Z2141⟩,⟨Z3456,Z7418,Z3456,Z3456⟩,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5141 u84 84) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,(R (R Z5656 u100 100) u112 112),Z1095,Z1095⟩,⟨Z2339,Z6592,Z2339,Z2339⟩,⟨Z3575,Z7496,Z3575,Z3575⟩⟩,⟨⟨Z294,(R Z5306 u127 127),Z294,Z294⟩,⟨Z1388,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1388,Z1388⟩,⟨Z2623,Z6807,Z2623,Z2623⟩,⟨Z3863,Z7780,Z3863,Z3863⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5406 u90 90) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u65 Z1701 65),Z6032,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2942 57),Z6966,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5536 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,Z6368,Z1960,Z1960⟩,⟨(R u126 Z3209 126),(R Z7217 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1128,Z1128⟩,⟨(R u62 Z2368 62),Z6688,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3644,Z7555,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1542 126),(R (R Z5845 u112 112) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2661,(R Z6842 u28 28),Z2661,Z2661⟩,Z3886⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6112,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2958 121),Z7029,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z875,(R (R Z5565 u93 93) u127 127),Z875,Z875⟩,⟨(R u71 Z2016 71),Z6422,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,Z7276,Z3333,Z3333⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5206 u90 90) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R (R Z5737 u112 112) u127 127),Z1222,Z1222⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,⟨Z3715,Z7607,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5348 u90 90) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5871 u117 117) u124 124) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2722,Z6886,Z2722,Z2722⟩,Z4196⟩,⟨⟨(R Z676 u30 30),(R (R Z5466 u106 106) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1828,Z6212,Z1828,Z1828⟩,⟨(R u57 Z3029 57),Z7093,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z941 u3 3),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6486,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3417,(R Z7353 u28 28),Z3417,Z3417⟩,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5258 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2579,Z6766,Z2579,Z2579⟩,⟨Z3789,(R Z7739 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1654,Z5986,Z1654,Z1654⟩,⟨(R u126 Z2816 126),Z6915,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5502 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1923 u117 117),Z6300,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z3182 62),Z7145,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4974 u93 93)⟩,⟨⟨Z989,(R Z5625 u112 112),Z989,Z989⟩,⟨(R Z2162 u44 44),(R Z6534 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3472,Z7443,Z3472,Z3472⟩,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5151 u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5664 u100 100) u106 106),Z1105,Z1105⟩,⟨Z2346,Z6602,Z2346,Z2346⟩,⟨Z3593,(R Z7512 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z298,(R (R (R Z5310 u56 56) u120 120) u124 124),Z298,Z298⟩,⟨Z1392,(R Z5828 u117 117),Z1392,Z1392⟩,⟨Z2643,Z6811,Z2643,Z2643⟩,⟨Z3873,Z7815,Z3873,Z3873⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1713,Z6052,Z1713,Z1713⟩,⟨(R u57 Z2946 57),Z6981,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5540 u93 93) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,Z6392,Z1968,Z1968⟩,⟨(R Z3233 u64 64),Z7237,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5710 u106 106) u112 112),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3663,(R Z7578 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5333 u90 90) u93 93) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u23 Z1555 23),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2668,Z6856,Z2668,Z2668⟩,Z4064⟩,⟨⟨Z638,Z5435,Z638,Z638⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z6130 u28 28),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4929⟩,⟨⟨Z887,(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),Z887,Z887⟩,⟨(R u71 Z2022 71),Z6440,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z7294,Z3351,Z3351⟩,(R (R (R Z5039 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5218 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5746 u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2535 121),Z6741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3741,Z7625,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5918,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6890,Z2735,Z2735⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z684,(R (R Z5472 u106 106) u127 127),Z684,Z684⟩,⟨Z1837,Z6240,Z1837,Z1837⟩,⟨(R u121 Z3059 121),Z7106,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4953⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5595 u56 56) u100 100) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2091 57),Z6500,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3427,Z7370,Z3427,Z3427⟩,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5271 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5777 u106 106) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2589,Z6781,Z2589,Z2589⟩,⟨Z3809,(R Z7749 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1658,Z5996,Z1658,Z1658⟩,⟨Z2836,Z6923,Z2836,Z2836⟩,Z4524⟩,⟨⟨Z758,(R (R (R Z5506 u56 56) u120 120) u124 124),Z758,Z758⟩,⟨Z1930,Z6316,Z1930,Z1930⟩,⟨(R u126 Z3197 126),Z7158,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1032,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1032,Z1032⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6544 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3503,Z7454,Z3503,Z3503⟩,(R (R (R Z5105 u84 84) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5165 u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R Z5681 u100 100),Z1118,Z1118⟩,⟨(R u62 Z2354 62),Z6636,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3615,(R Z7524 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5315 u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1458,(R (R Z5834 u117 117) u127 127),Z1458,Z1458⟩,⟨Z2649,Z6820,Z2649,Z2649⟩,Z3877⟩,⟨⟨(R u76 Z589 76),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1729,(R Z6062 u28 28),Z1729,Z1729⟩,⟨(R u121 Z2950 121),(R Z6995 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1973,Z6406,Z1973,Z1973⟩,⟨Z3317,(R Z7252 u28 28),Z3317,Z3317⟩,(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5715 u106 106) u124 124),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u107 Z2438 107),Z6719,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3691,(R Z7589 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u23 Z1562 23),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2680,Z6866,Z2680,Z2680⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R Z650 u93 93),(R (R Z5440 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u107 Z1805 107),Z6180,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7062,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4937 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6452,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3359,Z7300,Z3359,Z3359⟩,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5231 u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5752 u124 124) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2548 121),Z6751,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,Z7668,Z3759,Z3759⟩⟩,⟨⟨Z436,(R (R Z5363 u90 90) u106 106),Z436,Z436⟩,⟨Z1638,Z5964,Z1638,Z1638⟩,⟨Z2772,Z6894,Z2772,Z2772⟩,Z4320⟩,⟨⟨Z702,(R (R Z5490 u112 112) u117 117),Z702,Z702⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6256 u28 28),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7121,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨Z973,(R Z5606 u124 124),Z973,Z973⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6508,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3445,Z7406,Z3445,Z3445⟩,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5289 u56 56) u120 120),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1372,(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),Z1372,Z1372⟩,⟨Z2607,Z6786,Z2607,Z2607⟩,⟨Z3835,(R Z7757 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5396 u90 90) u127 127),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u1 Z1668 1),Z6008,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6934,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5513 u93 93),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1937,Z6344,Z1937,Z1937⟩,⟨(R u126 Z3201 126),Z7173,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4984 u112 112)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5645 u124 124),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u107 Z2241 107),(R Z6558 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3563,Z7469,Z3563,Z3563⟩,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5123 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R (R Z5652 u124 124) u127 127),Z1082,Z1082⟩,⟨Z2318,Z6576,Z2318,Z2318⟩,⟨Z3570,Z7489,Z3570,Z3570⟩⟩,⟨⟨Z291,(R Z5301 u124 124),Z291,Z291⟩,⟨Z1381,(R (R (R Z5788 u106 106) u124 124) u127 127),Z1381,Z1381⟩,⟨Z2613,(R Z6796 u28 28),Z2613,Z2613⟩,⟨Z3860,Z7769,Z3860,Z3860⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u65 Z1695 65),Z6024,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),Z6954,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4648 u127 127)⟩,⟨⟨Z798,(R (R (R Z5528 u93 93) u100 100) u117 117),Z798,Z798⟩,⟨Z1956,Z6360,Z1956,Z1956⟩,⟨(R u126 Z3206 126),Z7203,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1125,Z1125⟩,⟨(R u62 Z2364 62),Z6672,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3633,Z7547,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5325 u90 90) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),(R (R Z5841 u112 112) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2658,Z6834,Z2658,Z2658⟩,Z3882⟩,⟨⟨Z599,(R (R Z5424 u93 93) u112 112),Z599,Z599⟩,⟨(R (R Z1759 u100 100) u106 106),Z6094,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u121 Z2955 121),Z7014,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z866,(R Z5561 u93 93),Z866,Z866⟩,⟨(R u71 Z2010 71),(R Z6412 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,Z7270,Z3322,Z3322⟩,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5201 u90 90) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1184 23),(R (R Z5734 u112 112) u117 117),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6726,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3708,(R Z7595 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5345 u90 90) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5866 u56 56) u120 120) u124 124),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6881,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z657,(R Z5457 u112 112),Z657,Z657⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨(R u57 Z3019 57),Z7077,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u23 Z922 23),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6472,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3380,Z7325,Z3380,Z3380⟩,(R (R Z5052 u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5243 u117 117),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1296,(R (R Z5768 u106 106) u112 112),Z1296,Z1296⟩,⟨Z2566,Z6759,Z2566,Z2566⟩,⟨Z3776,Z7716,Z3776,Z3776⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5371 u90 90) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1650,Z5978,Z1650,Z1650⟩,⟨(R u62 Z2790 62),Z6900,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R u71 Z740 71),(R (R Z5496 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1920 u117 117),Z6276,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4969 u93 93) u106 106)⟩,⟨⟨Z982,(R (R (R Z5614 u56 56) u106 106) u120 120),Z982,Z982⟩,⟨(R Z2157 u44 44),Z6526,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3469,Z7423,Z3469,Z3469⟩,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1098 u30 30),(R Z5657 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2342,Z6594,Z2342,Z2342⟩,⟨Z3579,Z7501,Z3579,Z3579⟩⟩,⟨⟨Z295,(R (R (R Z5307 u56 56) u117 117) u120 120),Z295,Z295⟩,⟨Z1389,(R (R Z5821 u112 112) u124 124),Z1389,Z1389⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,⟨Z3864,Z7798,Z3864,Z3864⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5407 u90 90) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1704 65),Z6040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2943 57),Z6971,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5537 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,Z6372,Z1961,Z1961⟩,⟨(R u126 Z3210 126),Z7220,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R Z5001 u100 100) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5181 u84 84) u124 124),Z35,Z35⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u126 Z2382 126),Z6702,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z7559,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5329 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2663,(R Z6843 u28 28),Z2663,Z2663⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5429 u93 93) u124 124),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1763 u106 106),Z6116,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2959 121),Z7034,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z877,(R (R Z5566 u93 93) u112 112),Z877,Z877⟩,⟨(R u71 Z2018 71),Z6424,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3337,Z7278,Z3337,Z3337⟩,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5207 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5739 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,Z7613,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R (R Z5872 u56 56) u120 120) u124 124) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2723,Z6887,Z2723,Z2723⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z679,(R Z5467 u106 106),Z679,Z679⟩,⟨Z1830,Z6224,Z1830,Z1830⟩,⟨(R u57 Z3031 57),(R Z7097 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z958,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z958,Z958⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6488,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3422,(R Z7355 u28 28),Z3422,Z3422⟩,(R (R Z5056 u124 124) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5262,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5772 u106 106) u112 112) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2581,Z6777,Z2581,Z2581⟩,⟨Z3801,(R Z7741 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5376 u90 90) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1655,Z5988,Z1655,Z1655⟩,⟨(R u126 Z2818 126),Z6919,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,Z6304,Z1924,Z1924⟩,⟨(R u62 Z3191 62),Z7147,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R Z992 u28 28),(R (R Z5629 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6536 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3475,(R Z7444 u28 28),Z3475,Z3475⟩,(R (R Z5090 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1106,Z1106⟩,⟨Z2347,Z6610,Z2347,Z2347⟩,⟨Z3596,Z7515,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,(R (R Z5829 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2645,Z6813,Z2645,Z2645⟩,⟨Z3874,Z7825,Z3874,Z3874⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1723,Z6056,Z1723,Z1723⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5541 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,Z6394,Z1969,Z1969⟩,⟨(R Z3234 u64 64),Z7243,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5186 u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5711 u106 106),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2404,Z6715,Z2404,Z2404⟩,⟨Z3672,Z7581,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5334 u90 90) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,(R (R (R (R Z5851 u56 56) u112 112) u120 120) u127 127),Z1557,Z1557⟩,⟨Z2670,Z6858,Z2670,Z2670⟩,Z4072⟩,⟨⟨(R Z646 u93 93),(R Z5436 u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6132 u28 28),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2963 121),Z7056,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4931⟩,⟨⟨Z897,(R (R (R Z5570 u93 93) u112 112) u124 124),Z897,Z897⟩,⟨(R u71 Z2023 71),Z6442,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z7295,Z3352,Z3352⟩,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5219 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2541 121),Z6743,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,Z7634,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2740,(R Z6891 u28 28),Z2740,Z2740⟩,(R Z4284 u90 90)⟩,⟨⟨Z699,(R (R Z5485 u56 56) u120 120),Z699,Z699⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7107,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4956 u106 106)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5598 u106 106),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2093 57),Z6502,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3430,Z7378,Z3430,Z3430⟩,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5273 u106 106) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5778 u106 106) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2590,Z6782,Z2590,Z2590⟩,⟨Z3823,(R Z7751 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R Z5390 u90 90) u112 112),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨(R u23 Z2838 23),Z6925,(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R Z4540 u117 117)⟩,⟨⟨Z774,(R (R (R Z5507 u56 56) u120 120) u127 127),Z774,Z774⟩,⟨Z1931,Z6322,Z1931,Z1931⟩,⟨(R u126 Z3198 126),Z7165,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4980⟩,⟨⟨(R u23 Z1038 23),(R (R Z5637 u112 112) u127 127),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6548 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3512,Z7461,Z3512,Z3512⟩,(R (R Z5107 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5167 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1119,Z1119⟩,⟨(R u62 Z2356 62),Z6644,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3616,(R Z7526 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5320 u90 90) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1461,Z1461⟩,⟨Z2651,Z6822,Z2651,Z2651⟩,Z3878⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1735,(R Z6064 u28 28),Z1735,Z1735⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1974,Z6408,Z1974,Z1974⟩,⟨Z3318,(R Z7255 u28 28),Z3318,Z3318⟩,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5193 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5716 u106 106) u127 127),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u107 Z2440 107),Z6720,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3692,(R Z7590 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z386,(R (R (R Z5339 u90 90) u93 93) u127 127),Z386,Z386⟩,⟨(R u23 Z1564 23),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2681,Z6867,Z2681,Z2681⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z651 u93 93),(R Z5441 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u107 Z1808 107),Z6184,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7063,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R Z913 u84 84),(R (R Z5575 u93 93) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6456 u28 28),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3372,Z7301,Z3372,Z3372⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5761 u106 106) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2556 u117 117),Z6752,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3760,(R Z7695 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z440,(R (R Z5366 u90 90) u112 112),Z440,Z440⟩,⟨Z1640,Z5968,Z1640,Z1640⟩,⟨(R u62 Z2777 62),Z6895,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4328⟩,⟨⟨Z703,(R (R (R Z5491 u56 56) u112 112) u120 120),Z703,Z703⟩,⟨(R (R Z1895 u5 5) u39 39),Z6260,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7123,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4964 u124 124)⟩,⟨⟨Z974,(R (R Z5610 u106 106) u112 112),Z974,Z974⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6512,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3446,Z7409,Z3446,Z3446⟩,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5292 u112 112),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1373,(R (R (R Z5784 u106 106) u117 117) u124 124),Z1373,Z1373⟩,⟨Z2608,Z6787,Z2608,Z2608⟩,⟨Z3840,(R Z7760 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5397 u90 90) u112 112),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u1 Z1672 1),Z6010,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6937,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z4632⟩,⟨⟨(R u76 Z785 76),(R (R Z5514 u93 93) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1950,Z6348,Z1950,Z1950⟩,⟨(R u126 Z3202 126),Z7183,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4985⟩,⟨⟨Z1076,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1076,Z1076⟩,⟨Z2295,(R Z6560 u28 28),Z2295,Z2295⟩,⟨Z3564,Z7472,Z3564,Z3564⟩,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1083,(R (R Z5653 u100 100) u106 106),Z1083,Z1083⟩,⟨Z2320,Z6580,Z2320,Z2320⟩,⟨Z3572,(R Z7491 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z292,(R Z5302 u127 127),Z292,Z292⟩,⟨Z1384,(R Z5817 u112 112),Z1384,Z1384⟩,⟨Z2619,Z6801,Z2619,Z2619⟩,⟨Z3861,Z7771,Z3861,Z3861⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5404 u90 90) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1698 65),Z6028,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),Z6957,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z808 u112 112),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1957,(R Z6362 u28 28),Z1957,Z1957⟩,⟨(R u126 Z3207 126),Z7210,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R (R Z5701 u100 100) u127 127),Z1126,Z1126⟩,⟨(R u62 Z2365 62),Z6680,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3635,Z7549,Z3635,Z3635⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5326 u90 90) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1472 u30 30),(R (R Z5842 u112 112) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩,Z3883⟩,⟨⟨Z606,(R Z5425 u93 93),Z606,Z606⟩,⟨(R (R Z1760 u100 100) u106 106),Z6100,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2956 121),Z7017,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4915 u84 84)⟩,⟨⟨Z869,(R (R Z5562 u93 93) u117 117),Z869,Z869⟩,⟨(R u71 Z2012 71),Z6416,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5204 u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1187 23),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6735,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3710,(R Z7596 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z398 1),(R Z5346 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6884,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z663,(R (R Z5461 u56 56) u120 120),Z663,Z663⟩,⟨Z1824,Z6202,Z1824,Z1824⟩,⟨(R u57 Z3020 57),Z7088,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4946 u90 90)⟩,⟨⟨Z926,(R (R (R Z5582 u93 93) u117 117) u124 124),Z926,Z926⟩,⟨(R (R Z2079 u100 100) u120 120),Z6476,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3413,Z7332,Z3413,Z3413⟩,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5244 u56 56) u120 120),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5769 u106 106) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2572,Z6762,Z2572,Z2572⟩,⟨Z3780,Z7725,Z3780,Z3780⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5372 u90 90) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1652,Z5980,Z1652,Z1652⟩,⟨(R u62 Z2792 62),Z6901,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z5497 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1921 u117 117),Z6284,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7138,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4971 u93 93)⟩,⟨⟨Z983,(R (R Z5615 u106 106) u124 124),Z983,Z983⟩,⟨(R Z2159 u44 44),Z6528,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3470,Z7433,Z3470,Z3470⟩,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5149 u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2344,Z6596,Z2344,Z2344⟩,⟨Z3589,Z7503,Z3589,Z3589⟩⟩,⟨⟨Z296,(R (R Z5308 u117 117) u124 124),Z296,Z296⟩,⟨Z1390,(R (R Z5822 u112 112) u127 127),Z1390,Z1390⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,⟨Z3866,Z7801,Z3866,Z3866⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1706,Z6044,Z1706,Z1706⟩,⟨(R u57 Z2944 57),(R Z6972 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5538 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z6376,Z1963,Z1963⟩,⟨Z3231,Z7222,Z3231,Z3231⟩,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5182 u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u126 Z2384 126),Z6708,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z7567,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R (R (R Z5848 u112 112) u117 117) u124 124),Z1553,Z1553⟩,⟨Z2665,(R Z6846 u28 28),Z2665,Z2665⟩,Z4056⟩,⟨⟨Z629,Z5432,Z629,Z629⟩,⟨(R (R Z1764 u100 100) u106 106),Z6120,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u121 Z2960 121),Z7037,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4921 u90 90)⟩,⟨⟨Z879,(R (R Z5567 u93 93) u112 112),Z879,Z879⟩,⟨(R u71 Z2019 71),Z6428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,Z7285,Z3339,Z3339⟩,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5210 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5740 u56 56) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2512 57),Z6739,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,Z7615,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5350 u90 90) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z5898,Z1606,Z1606⟩,⟨Z2726,Z6888,Z2726,Z2726⟩,(R Z4256 u90 90)⟩,⟨⟨Z680,(R (R Z5469 u106 106) u117 117),Z680,Z680⟩,⟨Z1831,Z6232,Z1831,Z1831⟩,⟨(R u57 Z3033 57),Z7100,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5264 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R (R (R Z5773 u106 106) u112 112) u127 127),Z1341,Z1341⟩,⟨Z2582,Z6779,Z2582,Z2582⟩,⟨Z3803,(R Z7743 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z493,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z493,Z493⟩,⟨Z1656,(R Z5990 u28 28),Z1656,Z1656⟩,⟨(R (R Z2821 u117 117) u120 120),Z6920,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5504 u117 117) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,Z6308,Z1925,Z1925⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7153,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩,⟨⟨Z1023,(R Z5631 u127 127),Z1023,Z1023⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6538 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3489,(R Z7446 u28 28),Z3489,Z3489⟩,(R Z5096 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5666 u100 100) u106 106),Z1108,Z1108⟩,⟨Z2348,Z6622,Z2348,Z2348⟩,⟨Z3613,Z7517,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5313 u90 90) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2646,Z6816,Z2646,Z2646⟩,⟨Z3875,Z7830,Z3875,Z3875⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1724,Z6058,Z1724,Z1724⟩,⟨(R u57 Z2948 57),Z6991,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1971,Z6400,Z1971,Z1971⟩,⟨(R Z3235 u64 64),Z7247,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5713 u106 106) u117 117),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z6716,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z3689,Z7583,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u23 Z1558 23),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2674,Z6861,Z2674,Z2674⟩,(R Z4084 u106 106)⟩,⟨⟨Z647,Z5437,Z647,Z647⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z6136,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u121 Z2964 121),(R Z7058 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z909,(R (R (R Z5571 u93 93) u112 112) u127 127),Z909,Z909⟩,⟨Z2030,Z6444,Z2030,Z2030⟩,⟨Z3353,(R Z7297 u28 28),Z3353,Z3353⟩,(R (R Z5041 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5224 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2542 121),Z6746,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3753,Z7641,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5956,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2741,Z6892,Z2741,Z2741⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z700,(R Z5487 u127 127),Z700,Z700⟩,⟨Z1879,Z6248,Z1879,Z1879⟩,⟨(R (R Z3092 u44 44) u64 64),Z7111,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4959 u112 112)⟩,⟨⟨(R Z969 u87 87),(R Z5601 u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2105 u43 43),Z6504,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3441,Z7399,Z3441,Z3441⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5274 u56 56) u106 106) u120 120),Z247,Z247⟩,⟨Z1368,(R (R (R Z5780 u56 56) u106 106) u120 120),Z1368,Z1368⟩,⟨Z2596,(R Z6783 u28 28),Z2596,Z2596⟩,⟨Z3830,(R Z7752 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5393 u90 90) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u23 Z2840 23),Z6926,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R Z4576 u106 106) u117 117)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5508 u124 124) u127 127),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1933,Z6328,Z1933,Z1933⟩,⟨(R u126 Z3199 126),Z7170,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4981 u106 106)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5640 u56 56) u120 120),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6550 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3528,Z7463,Z3528,Z3528⟩,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5168 u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1121,Z1121⟩,⟨(R u62 Z2358 62),Z6646,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3618,(R Z7529 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z326 71),(R Z5321 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1464,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1464,Z1464⟩,⟨Z2655,(R Z6829 u28 28),Z2655,Z2655⟩,Z3879⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5420 u93 93),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1736,Z6068,Z1736,Z1736⟩,⟨(R u121 Z2952 121),(R Z6999 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,(R Z6409 u28 28),Z1975,Z1975⟩,⟨Z3319,Z7258,Z3319,Z3319⟩,(R (R (R Z5018 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5195 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5725 u112 112),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6721 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3696,(R Z7591 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z387,(R Z5341 u90 90),Z387,Z387⟩,⟨Z1566,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1566,Z1566⟩,⟨Z2682,Z6869,Z2682,Z2682⟩,(R Z4146 u84 84)⟩,⟨⟨Z652,(R (R (R Z5451 u56 56) u100 100) u120 120),Z652,Z652⟩,⟨(R Z1814 u100 100),Z6188,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7067,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4939 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5576 u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6460,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z3373,Z7306,Z3373,Z3373⟩,(R Z5049 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5237 u106 106),Z141,Z141⟩,⟨(R u121 Z1276 121),(R Z5762 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,⟨Z3762,Z7705,Z3762,Z3762⟩⟩,⟨⟨Z450,(R Z5367 u90 90),Z450,Z450⟩,⟨Z1643,Z5972,Z1643,Z1643⟩,⟨(R u62 Z2780 62),Z6896,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4332 u106 106)⟩,⟨⟨Z704,(R (R Z5492 u112 112) u124 124),Z704,Z704⟩,⟨Z1899,Z6266,Z1899,Z1899⟩,⟨Z3124,Z7127,Z3124,Z3124⟩,(R Z4965 u127 127)⟩,⟨⟨Z976,(R Z5611 u106 106),Z976,Z976⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3452,(R Z7413 u28 28),Z3452,Z3452⟩,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5295 u56 56) u112 112) u120 120),Z287,Z287⟩,⟨Z1375,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1375,Z1375⟩,⟨Z2610,Z6788,Z2610,Z2610⟩,⟨Z3854,(R Z7761 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z6012,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6939,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4636 u117 117)⟩,⟨⟨Z787,(R (R Z5517 u93 93) u117 117),Z787,Z787⟩,⟨Z1951,Z6352,Z1951,Z1951⟩,⟨(R u126 Z3203 126),Z7195,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4986⟩,⟨⟨Z1077,(R (R Z5648 u117 117) u124 124),Z1077,Z1077⟩,⟨Z2300,(R Z6562 u28 28),Z2300,Z2300⟩,⟨Z3566,Z7474,Z3566,Z3566⟩,(R (R Z5117 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5655 u100 100),Z1088,Z1088⟩,⟨Z2336,Z6584,Z2336,Z2336⟩,⟨Z3574,Z7494,Z3574,Z3574⟩⟩,⟨⟨Z293,(R (R Z5304 u56 56) u120 120),Z293,Z293⟩,⟨Z1387,(R (R Z5819 u112 112) u117 117),Z1387,Z1387⟩,⟨Z2620,Z6806,Z2620,Z2620⟩,⟨Z3862,Z7777,Z3862,Z3862⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4664 u56 56) u112 112) u120 120)⟩,⟨⟨Z811,(R (R Z5532 u93 93) u106 106),Z811,Z811⟩,⟨Z1959,(R Z6364 u28 28),Z1959,Z1959⟩,⟨(R u126 Z3208 126),Z7213,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1127,Z1127⟩,⟨(R u62 Z2367 62),Z6682,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3642,Z7550,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5327 u90 90) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2660,(R Z6841 u28 28),Z2660,Z2660⟩,Z3885⟩,⟨⟨Z609,(R (R Z5427 u93 93) u117 117),Z609,Z609⟩,⟨(R Z1761 u100 100),Z6108,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2957 121),Z7020,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z873,(R (R (R Z5563 u56 56) u93 93) u120 120),Z873,Z873⟩,⟨(R u71 Z2013 71),Z6420,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3331,Z7275,Z3331,Z3331⟩,(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z5736 u112 112) u124 124),Z1193,Z1193⟩,⟨(R (R Z2480 u44 44) u64 64),Z6736,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3713,Z7605,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z402 1),(R Z5347 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6885,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z675 u30 30),(R Z5463 u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1825,Z6206,Z1825,Z1825⟩,⟨(R u57 Z3022 57),Z7090,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u23 Z935 23),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6484,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3415,Z7346,Z3415,Z3415⟩,(R (R (R Z5054 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5770 u106 106) u112 112) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3782,(R Z7733 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5374 u90 90) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1653,Z5984,Z1653,Z1653⟩,⟨(R u126 Z2815 126),Z6912,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z5498 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1922 u117 117),Z6292,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7143,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4972 u93 93) u112 112)⟩,⟨⟨Z986,(R (R Z5616 u106 106) u127 127),Z986,Z986⟩,⟨Z2161,Z6532,Z2161,Z2161⟩,⟨Z3471,Z7437,Z3471,Z3471⟩,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R (R Z5662 u100 100) u127 127),Z1103,Z1103⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,⟨Z3591,Z7510,Z3591,Z3591⟩⟩,⟨⟨Z297,(R (R Z5309 u117 117) u127 127),Z297,Z297⟩,⟨Z1391,(R (R Z5825 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2642,Z6810,Z2642,Z2642⟩,⟨Z3868,Z7810,Z3868,Z3868⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5410 u90 90) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u57 Z2945 57),Z6980,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,Z6380,Z1965,Z1965⟩,⟨(R Z3232 u64 64),Z7227,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5183 u84 84) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5709 u106 106),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u126 Z2394 126),Z6710,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,(R Z7568 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5332 u90 90) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1554,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2666,Z6849,Z2666,Z2666⟩,(R Z4060 u90 90)⟩,⟨⟨Z632,(R Z5433 u106 106),Z632,Z632⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨(R u121 Z2961 121),Z7048,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4926⟩,⟨⟨Z882,(R (R (R Z5568 u93 93) u112 112) u117 117),Z882,Z882⟩,⟨(R u71 Z2021 71),Z6432,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,Z7290,Z3341,Z3341⟩,(R (R Z5038 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5744 u56 56) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2518 57),Z6740,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,Z7616,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5351 u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,Z5910,Z1614,Z1614⟩,⟨Z2729,Z6889,Z2729,Z2729⟩,(R Z4272 u90 90)⟩,⟨⟨Z683,(R (R (R Z5470 u56 56) u106 106) u120 120),Z683,Z683⟩,⟨Z1834,Z6236,Z1834,Z1834⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7102,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4952 u93 93)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5591 u100 100) u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),(R Z6496 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,(R Z7360 u28 28),Z3425,Z3425⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5265 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1358,Z1358⟩,⟨Z2584,Z6780,Z2584,Z2584⟩,⟨Z3805,(R Z7746 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z5380 u90 90) u106 106) u124 124),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1657,(R Z5992 u28 28),Z1657,Z1657⟩,⟨Z2825,(R Z6922 u28 28),Z2825,Z2825⟩,(R Z4516 u106 106)⟩,⟨⟨Z754,(R (R Z5505 u117 117) u127 127),Z754,Z754⟩,⟨Z1928,(R Z6310 u28 28),Z1928,Z1928⟩,⟨(R u126 Z3195 126),Z7156,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u23 Z1024 23),(R Z5632 u112 112),(R u23 Z1024 23),(R u23 Z1024 23)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6542 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3493,(R Z7451 u28 28),Z3493,Z3493⟩,(R (R (R Z5099 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1114,Z1114⟩,⟨(R u62 Z2351 62),Z6632,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3614,Z7520,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z320 71),(R Z5314 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5833 u117 117) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2647,Z6818,Z2647,Z2647⟩,⟨Z3876,Z7846,Z3876,Z3876⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1726,Z6060,Z1726,Z1726⟩,⟨(R u121 Z2949 121),(R Z6992 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4726 u56 56) u120 120) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5545 u93 93) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1972,Z6404,Z1972,Z1972⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z7250 u28 28),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),Z6718,(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,⟨Z3690,(R Z7588 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,(R (R Z5854 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2675,Z6864,Z2675,Z2675⟩,(R Z4094 u112 112)⟩,⟨⟨(R Z649 u93 93),(R Z5439 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6172,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7059,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4936 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5573 u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2041,Z6448,Z2041,Z2041⟩,⟨Z3355,Z7298,Z3355,Z3355⟩,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5227 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2547 121),Z6749,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,(R Z7650 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,Z5960,Z1637,Z1637⟩,⟨Z2744,Z6893,Z2744,Z2744⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨Z701,(R Z5488 u112 112),Z701,Z701⟩,⟨(R (R Z1893 u5 5) u39 39),Z6252,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7117,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4960⟩,⟨⟨Z971,(R (R Z5605 u56 56) u120 120),Z971,Z971⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6506,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3443,Z7404,Z3443,Z3443⟩,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5287,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1369,(R (R Z5781 u106 106) u124 124),Z1369,Z1369⟩,⟨Z2602,Z6785,Z2602,Z2602⟩,⟨Z3833,(R Z7754 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),Z6004,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u23 Z2843 23),Z6931,(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R (R (R Z4578 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5511 u93 93) u106 106),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1934,Z6342,Z1934,Z1934⟩,⟨(R u126 Z3200 126),Z7172,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4983⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5641 u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6552 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3531,Z7466,Z3531,Z3531⟩,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5172 u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1123,Z1123⟩,⟨(R u62 Z2360 62),Z6652,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3619,Z7532,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5323 u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R (R Z5839 u112 112) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2656,Z6831,Z2656,Z2656⟩,Z3880⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5421 u93 93) u106 106),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1744,Z6080,Z1744,Z1744⟩,⟨(R u121 Z2953 121),Z7009,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4910 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1976,(R Z6410 u28 28),Z1976,Z1976⟩,⟨Z3320,Z7265,Z3320,Z3320⟩,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5196 u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R (R Z5729 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2458,Z6723,Z2458,Z2458⟩,⟨Z3703,(R Z7592 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5342 u90 90) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u23 Z1568 23),(R (R Z5862 u124 124) u127 127),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2686,Z6872,Z2686,Z2686⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z653,(R (R Z5453 u100 100) u127 127),Z653,Z653⟩,⟨Z1819,Z6192,Z1819,Z1819⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7070,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6464,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3375,Z7308,Z3375,Z3375⟩,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5240 u112 112),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R u121 Z1277 121),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2561,Z6756,Z2561,Z2561⟩,⟨Z3763,Z7707,Z3763,Z3763⟩⟩,⟨⟨Z459,(R (R Z5369 u90 90) u117 117),Z459,Z459⟩,⟨Z1646,Z5974,Z1646,Z1646⟩,⟨(R u62 Z2781 62),Z6898,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4340⟩,⟨⟨(R u71 Z733 71),(R (R Z5493 u112 112) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,Z6268,Z1902,Z1902⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4966 u93 93)⟩,⟨⟨Z977,(R Z5612 u106 106),Z977,Z977⟩,⟨(R u121 Z2128 121),Z6516,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,Z7416,Z3454,Z3454⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨Z288,(R Z5299 u117 117),Z288,Z288⟩,⟨Z1376,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z1376,Z1376⟩,⟨Z2611,Z6791,Z2611,Z2611⟩,⟨Z3858,(R Z7766 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1692 65),Z6020,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6944,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1954,Z6356,Z1954,Z1954⟩,⟨(R u126 Z3204 126),Z7197,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4987 u117 117)⟩,⟨⟨Z1079,(R (R Z5649 u117 117) u127 127),Z1079,Z1079⟩,⟨Z2308,(R Z6568 u28 28),Z2308,Z2308⟩,⟨Z3568,Z7481,Z3568,Z3568⟩,(R (R Z5120 u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25198 ok25198)
