import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s33714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 57349) (lf 57349)) (node (lf 827429) (lf 1117004865827602456) (lf 827429) (lf 827429)) (node (lf 57729796874311) (lf 1144034160575987796) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 972881983049285652) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1144000075715477532) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 1103509461987557396) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8560172040397571784730) (lf 974899) (lf 974899))) (node (node (lf 5704491029) (lf 102260353220619) (lf 5704491029) (lf 5704491029)) (node (lf 1107989973884518550) (lf 1035922479141126188) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 936849888703545382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128799) (lf 136348770959460) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8486484164185122619456) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005191840) (lf 882806691430170636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522845))) (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 7046832165) (lf 123152013983768) (lf 7046832165) (lf 7046832165)) (node (lf 128107668906181) (lf 1144037459110920278) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040878283) (lf 5903651740395191353366) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 1116978477548732444) (lf 4362477613) (lf 4362477613)) (node (lf 16040714439) (lf 1103489671851704356) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 972874287273082912) (lf 1859763) (lf 1859763))) (node (node (lf 153933305790484) (lf 1116998268757737483) (lf 153933305790484) (lf 153933305790484)) (node (lf 105015911211163) (lf 8486403096093294919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 7453160222693544607756) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067201) (lf 882806693846089776) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966579351) (lf 1035913683047514136) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 9150503904843137646664) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 972888579582279692) (lf 59930430971973) (lf 59930430971973)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1035951066443448416) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 1044936278686892054) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 9328951320) (lf 5436088337) (lf 5436088337)) (node (lf 417827) (lf 8265006130714777223212) (lf 417827) (lf 417827)) (node (lf 123709085556881) (lf 134703463465030) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023655) (lf 7231916400593078714404) (lf 2023655) (lf 2023655))) (node (node (lf 120409073868947) (lf 119852807913483) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 981886980059775034) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 6125039685380314759180) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 999906881764573252) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 918836583665713176) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 1008916274405441608) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 972862191839690772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723))) (node (node (node (lf 106507) (lf 3260783) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 7527172387765978988572) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531337228) (lf 909804098797781004) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976881) (lf 972865490777276442) (lf 7449976881) (lf 7449976881))) (node (node (lf 1812127763) (lf 837764092583575563) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 918828888695078956) (lf 12819308711) (lf 12819308711)) (node (lf 186922681647172) (lf 118760544362566) (lf 186922681647172) (lf 186922681647172)) (node (lf 1007725) (lf 972886382169604132) (lf 1007725) (lf 1007725))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325179) (lf 8043699256020504772672) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530023070) (lf 7453232280287582666764) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277079) (lf 8560172060188781084734) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1035933474257109016) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 9150566957436944203852) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 7674584206371291693076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 11544076450) (lf 123151745450008) (lf 11544076450) (lf 11544076450)) (node (lf 119310502125765) (lf 1144037459110920276) (lf 119310502125765) (lf 119310502125765)) (node (lf 991337) (lf 8560172037099036901396) (lf 991337) (lf 991337))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1035913683047989276) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 134704671146006) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 8781559990880253329434) (lf 811091) (lf 811091))) (node (node (lf 10470203538) (lf 1116994970222805003) (lf 10470203538) (lf 10470203538)) (node (lf 34638576115755) (lf 9372062976718496792620) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844702937114) (lf 828743704692031500) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358887615) (lf 1071957877524906022) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596059) (lf 1144040757645852683) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 9150593972437638709312) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683)) (lf 3277089))) (node (node (node (lf 873787397950750852) (lf 3391835) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 25841543503907) (lf 136347495727128) (lf 25841543503907) (lf 25841543503907)) (node (lf 14564335817) (lf 1117019159478976598) (lf 14564335817) (lf 14564335817)) (node (lf 130857723248842) (lf 7010483406417541988374) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302667) (lf 3506559) (lf 1302667) (lf 1302667)) (node (lf 532529) (lf 7084387488397454164012) (lf 532529) (lf 532529)) (node (lf 6510223439) (lf 1103503965503078436) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 936849888300892192) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 109957874253835) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 918836585276473402) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 6125012663782550487052) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1157564758855778496) (lf 1044936280431722544) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 35736342732825) (lf 864785690750451736) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 109957874352200) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 8560226075896518934540) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8043618171436002656284) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 9371981940512506298464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 7674737329858134196246) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 864776894657298443) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 9371810775139363586092) (lf 1532083) (lf 1532083)) (node (lf 941365585509941392) (lf 16443441336) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233924214) (lf 8191147092427720228900) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043618172539877081226) (lf 9328951380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719620923834398) (lf 1008908577824047162) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195727) (lf 7453205258689818394636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454609) (lf 1008908577555300376) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 1117002666804543560) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 6493974571253223391252) (lf 131407277777095) (lf 131407277777095)) (lf 3244351))) (node (node (node (lf 1155211) (lf 3408241) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 900805694092541980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1103478675661520916) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 6272640667264605274138) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161191059) (lf 981879282806915083) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 981879282807242796) (lf 16577405095) (lf 16577405095)) (node (lf 47834326425623) (lf 118761215451216) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105565) (lf 8560226089090658467876) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230797) (lf 1035947767908483083) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 9371864829330008408128) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818464) (lf 828755799320117260) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522841) (lf 8560199085085080240196) (lf 3522841) (lf 3522841))) (node (node (lf 11476983971) (lf 109956800512024) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1035940071327170636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 6494019607249497178132) (lf 7047274597) (lf 7047274597)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 139646433132568) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1117019159478976596) (lf 128107132035271) (lf 128107132035271)) (node (lf 16644907238) (lf 7674755343157132083220) (lf 16644907238) (lf 16644907238))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 981870487385358364) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 134704671178778) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 828752502127362080) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 105558753935367) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 864793389747929146) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 7453151215494289850380) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 828759099868315690) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829787) (lf 837755296490422296) (lf 10805829787) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 1144019866924908608) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13060754226330580041762) (lf 7674728317161321299980) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 7084324429206577840156) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 8486511200076538052698) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 8560027923010472411158) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695903) (lf 102258473893899) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 8043618180232095678508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 134702523793446) (lf 6510223433) (lf 6510223433)) (node (lf 8523800679) (lf 8560226086891635212320) (lf 8523800679) (lf 8523800679))) (node (node (lf 102815008792731) (lf 1008918473160097803) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 981886979388637242) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 7231817308207136849932) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 7674737344151785357360) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 94563771711512) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 981894675970048072) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7305586274501646270484) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 7379562406379015110684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551710789) (lf 1144050653250650212) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 1044953870872936470) (lf 16040911055) (lf 16040911055))) (node (node (lf 1712273) (lf 85767678558219) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 8043681230626878980140) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 134705745166440) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 936849888569327652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 119852807929867) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 9372062984415078187066) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862815) (lf 6493992581253686394892) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 999913478834339920) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453079184) (lf 1144016568389681176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 112156897607756) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567)) (lf 3375425))) (node (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1103486372243030036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 7010528444612839030810) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 12013756563) (lf 12013756563)) (node (lf 12819161239) (lf 1144008871808499756) (lf 12819161239) (lf 12819161239)) (node (lf 12618104422856248672278) (lf 127557845344360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 828755801064947750) (lf 2007229) (lf 2007229))) (node (node (lf 8117288054694580748428) (lf 123152013983751) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028272) (lf 105559827841088) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 7674611223571009454092) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 8560289157077627813956) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 109957874253848) (lf 15235113123) (lf 15235113123)) (node (lf 113263121064130) (lf 9372062994310682837068) (lf 113263121064130) (lf 113263121064130)) (node (lf 8121032807) (lf 7674638249566820237332) (lf 8121032807) (lf 8121032807)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 136347495612440) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638012103) (lf 1117012562409111638) (lf 15638012103) (lf 15638012103)) (node (lf 16040960227) (lf 8560226080294565445652) (lf 16040960227) (lf 16040960227))) (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1008892085149630492) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1103509462792863776) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 981890281211904064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 900822185693216826) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 8559955859918876213260) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708313116862) (lf 999900283755282474) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10671579287) (lf 85767678558232) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 918844280918343752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859779) (lf 7674737324360576057356) (lf 1859779) (lf 1859779)) (lf 3457321))) (node (node (node (lf 1155205) (lf 3277151) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 8043555121041219354652) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 1144034160576069722) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 892973) (lf 891813891356016662) (lf 892973) (lf 892973))) (node (node (lf 2214731789) (lf 5637341195) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 7527136367765052981292) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 134702523875376) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7674593222366639472676) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073885339) (lf 1117004865827602443) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 1116994970223018042) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 972862191302819852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 8560289146082511536176) (lf 3449251) (lf 3449251))) (node (node (lf 87046201075363972919820304) (lf 1116987273641295896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 6125012668180596998164) (lf 56631493189671) (lf 56631493189671)) (lf 3522869))) (node (node (node (lf 13422952580) (lf 3408231) (lf 13422952580) (lf 13422952580)) (node (lf 11068532859376786243596) (lf 864776897073512476) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 7010483408616565243930) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 85768618082315) (lf 1204243) (lf 1204243)) (node (lf 20669825044) (lf 9150485875051465343020) (lf 20669825044) (lf 20669825044)) (node (lf 14698569923) (lf 134704671522884) (lf 14698569923) (lf 14698569923)) (node (lf 9187586568371679461560) (lf 7674728330355460833316) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279039888305635340) (lf 126450683002891) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117039) (lf 8043681241621995257920) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708908190) (lf 8560027917512914272268) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 127557845844072) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 105558888153112) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 112156897624140) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805189808295) (lf 8781370836397368541204) (lf 135805189808295) (lf 135805189808295)) (lf 3506497))) (node (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1008892084881096732) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898083468) (lf 936830094608564244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657384043480219696) (lf 7453277323980437848090) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5704425491) (lf 918836583665713159) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974287270054) (lf 981879283478380588) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16644833497) (lf 1103512766159634536) (lf 16644833497) (lf 16644833497)) (node (lf 1153055660864929980) (lf 855785095410728998) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8117414157133615890572) (lf 1117015860944044043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 981890277923536960) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490641) (lf 8781415867995595816972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391773) (lf 1044953874765250640) (lf 3391773) (lf 3391773))) (node (node (lf 6778298403) (lf 112155958018072) (lf 6778298403) (lf 6778298403)) (node (lf 126457663250626) (lf 1008926169741606996) (lf 126457663250626) (lf 126457663250626)) (node (lf 7047274569) (lf 891813891221798932) (lf 7047274569) (lf 7047274569)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 6778363941) (lf 1144026463994478616) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874309) (lf 123152013983828) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 7453367392674450538516) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 981870486714236956) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1044916485665652756) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 7453376403172240179226) (lf 1007715) (lf 1007715))) (node (node (lf 5704425477) (lf 981886979388424203) (lf 5704425477) (lf 5704425477)) (node (lf 16711688377) (lf 1116987273641754668) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 118759605190694) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612447) (lf 139646433263623) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 9150566950839874437184) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005126304) (lf 909828289194442764) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 162734700625958) (lf 1117015860944044056) (lf 162734700625958) (lf 162734700625958)) (node (lf 14564270277) (lf 126450683117654) (lf 14564270277) (lf 14564270277)) (node (lf 16040878251) (lf 6125012669280108625942) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (node (lf 401453) (lf 1144000075715608604) (lf 401453) (lf 401453)) (node (lf 16040845519) (lf 882795695173042212) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 153933775577108) (lf 1144019866924613643) (lf 153933775577108) (lf 153933775577108)) (node (lf 102816351084699) (lf 9150485882748046737466) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 8191029985643268849676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018081) (lf 936849889374634032) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966841503) (lf 1116978477548142616) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 109956934828104) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 8191264172823892541452) (lf 57731139018789) (lf 57731139018789)) (lf 3375405))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 7379535384781250838556) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698520779) (lf 1117015860944076896) (lf 14698520779) (lf 14698520779)) (node (lf 1941677) (lf 7305793441184017317910) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 136347495104523) (lf 5436219409) (lf 5436219409)) (node (lf 417811) (lf 864785693166534700) (lf 417811) (lf 417811)) (node (lf 123709085524113) (lf 108864000188486) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 123151745449995) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956079) (lf 8486484160886587736122) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418639) (lf 6272613637970259607564) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 1071964475802632260) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893777) (lf 102260219002904) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 8486511190180933402696) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 6051252713483388846100) (lf 131407277777123) (lf 131407277777123)) (lf 3506491))) (node (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 900805693018800156) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 720657312494387220) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 6125057707475405668378) (lf 7449944145) (lf 7449944145))) (node (node (lf 10134659219) (lf 864785690750451723) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 9150503889449974857772) (lf 12819308695) (lf 12819308695)) (node (lf 186922681647124) (lf 1103509465343000646) (lf 186922681647124) (lf 186922681647124)) (node (lf 25502367852) (lf 8560181053094384680996) (lf 25502367852) (lf 25502367852))) (node (node (lf 121506840682651) (lf 1008926172627337306) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200551866543) (lf 8265060184905422045248) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 8560036924712169029644) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 1044953873557291070) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1116998268757737496) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1008918473428697164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3539277) (lf 548875) (lf 548875)) (node (lf 11074289796) (lf 6711574552) (lf 11074289796) (lf 11074289796)) (node (lf 128106595147973) (lf 126450683117652) (lf 128106595147973) (lf 128106595147973)) (node (lf 860233) (lf 7674737328758622568468) (lf 860233) (lf 860233))) (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1116978477548617756) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 1103509462121775126) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1044953871141371930) (lf 811059) (lf 811059))) (node (node (lf 10000416900) (lf 1144016568389681163) (lf 10000416900) (lf 10000416900)) (node (lf 34638576115739) (lf 7527136375461634375738) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388194831515674) (lf 7010429357724455305228) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388959) (lf 8560172046994641551398) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112407) (lf 1144050653250650123) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 8191210129628363997196) (lf 6913040483) (lf 6913040483)) (lf 3326241))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 139646433263640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638077641) (lf 1144040757645852758) (lf 15638077641) (lf 15638077641)) (node (lf 130857723248810) (lf 6125057705276382412822) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433739) (lf 3539327) (lf 1433739) (lf 1433739)) (node (lf 401425) (lf 7379535393577343860780) (lf 401425) (lf 401425)) (node (lf 5436448841) (lf 1103509463061299236) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 118759605141536) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590831888008332066826) (lf 1117002668079775816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 9150503897146556252218) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 900814488306286616) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 1035937872303784008) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 1044953870201847820) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506477))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 837755299309240348) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 9372063005305799114848) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 8560181045397803286550) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 900805696709787676) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 7527172396562072010796) (lf 1466531) (lf 1466531)) (node (lf 1008921229322190992) (lf 14497022075) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924200) (lf 8560081973902582349860) (lf 25233924200) (lf 25233924200))) (node (node (lf 1286173) (lf 126450682986507) (lf 1286173) (lf 1286173)) (node (lf 11732696719070832476190) (lf 1116994970223149114) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862875) (lf 7674566187574735667212) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 864779649745649808) (lf 102261292744728) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 1144024264971419720) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 828750302298767380) (lf 131407277777063) (lf 131407277777063)) (lf 3277119))) (node (node (node (lf 1269899) (lf 3441009) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 8486403079600620503068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 792714906532446228) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726385) (lf 828753601236353050) (lf 7315726385) (lf 7315726385))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 10403111059) (lf 10403111059)) (node (lf 16577405079) (lf 1008900880974118956) (lf 16577405079) (lf 16577405079)) (node (lf 52232641372183) (lf 1103509466014089296) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 1044953871812460580) (lf 2105533) (lf 2105533))) (node (node (lf 121506840682637) (lf 1117012562409111563) (lf 121506840682637) (lf 121506840682637)) (node (lf 9371810785588751483038) (lf 105558888316992) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585320401457250336) (lf 7010528436916257636364) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162395) (lf 972891881875308612) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 109956934729752) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 1117004865827799116) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 828755799856988180) (lf 66527500755045) (lf 66527500755045)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 123151745466392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399367) (lf 1144050653250650196) (lf 14027399367) (lf 14027399367)) (node (lf 15638249672) (lf 972888580119150612) (lf 15638249672) (lf 15638249672))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1103509462390210586) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 8191093047033168429088) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 105558753935371) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909018) (lf 8486367067296275890234) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 7674512144379207122956) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708850118878) (lf 8560081977201117233194) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10805829783) (lf 864776894657298456) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 9150620994035402981440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892579) (lf 8191237151226128269324) (lf 1892579) (lf 1892579)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 7379472334386467536924) (lf 11745468587) (lf 11745468587)) (node (lf 50033081294923) (lf 9150593986731289870426) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 828753600967917590) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 105557411430411) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 837764095402262572) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436416017) (lf 101166210834470) (lf 5436416017) (lf 5436416017)) (node (lf 8523800663) (lf 1044953871544025120) (lf 8523800663) (lf 8523800663))) (node (node (lf 120407194837147) (lf 112156897542155) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 1008908577555513402) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 7305604284502109274124) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 972886382974910512) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293649) (lf 1008900880973791256) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 109957874368584) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 7674521155976508391444) (lf 61029942616135) (lf 61029942616135)) (lf 3424565))) (node (node (node (lf 13490069637) (lf 3506533) (lf 13490069637) (lf 13490069637)) (node (lf 11068532859376786292772) (lf 864776895999770652) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 9372063008604333998182) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 6051252716781923729434) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 981870486713761803) (lf 11879587985) (lf 11879587985)) (node (lf 20669939748) (lf 8265042159511796252716) (lf 20669939748) (lf 20669939748)) (node (lf 5839167571) (lf 134706147819630) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 118759605174308) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888187405) (lf 123151745466379) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 7527172407557188288576) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 828752500785184780) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 1044949475108126800) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453062800) (lf 900825483422728216) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112163609419970) (lf 1117004865827668044) (lf 112163609419970) (lf 112163609419970)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631)) (lf 3408193))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 918820092602056732) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 1103489670777962516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479536) (lf 7305676349792728727578) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14161240211) (lf 1116987273641295883) (lf 14161240211) (lf 14161240211)) (node (lf 16577454247) (lf 94564711579692) (lf 16577454247) (lf 16577454247)) (node (lf 136904298930377) (lf 134706148081774) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 828759099599880230) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615939732) (lf 123152013983755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028256) (lf 1035933474257272896) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179345) (lf 972870987395973132) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293467) (lf 8781695121958818873412) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 1117002666804314136) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278210) (lf 6711590996) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7047274569) (lf 972874286467776532) (lf 7047274569) (lf 7047274569)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 3288653861) (lf 139646433148952) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013061) (lf 123152013983830) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960203) (lf 8781587009179482718228) (lf 16040960203) (lf 16040960203))) (node (node (lf 385031) (lf 3506557) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 792723702625468452) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 8560036935707285307424) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 1008911876090232843) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 900822185827434554) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148553160883421374) (lf 8560172049193664806954) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095707) (lf 981870486713761816) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 8043699260418551283784) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859747) (lf 8191246158425383026700) (lf 1859747) (lf 1859747)) (lf 3162411))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 8264916049926136627228) (lf 12550791339) (lf 12550791339)) (node (lf 120410416455883) (lf 9150621008329054142554) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 936849887629803542) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 119852807421963) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 864785692092792876) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 134704671359024) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 828755800930730020) (lf 2040055) (lf 2040055))) (node (node (lf 102815008776339) (lf 1144026463994478599) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 1144016568389894202) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 8191048000041778364428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3482023) (lf 936853188446388286) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919787536) (lf 1144008871808172056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734143692867) (lf 981894676641169480) (lf 46734143692867) (lf 46734143692867)) (node (lf 65428391780423) (lf 7231817312605183361044) (lf 65428391780423) (lf 65428391780423)) (lf 3359035))) (node (node (node (lf 1638532) (lf 3424615) (lf 1638532) (lf 1638532)) (node (lf 97318390292645) (lf 8486367050803601473564) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 666609718919331852) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1144045712428351662) (lf 7231844337501482516506) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1543675923) (lf 1035913683047514123) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 918828887621337132) (lf 12819308723) (lf 12819308723)) (node (lf 14698569875) (lf 118760410144836) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 972885282657959972) (lf 1040507) (lf 1040507))) (node (node (lf 1279038238836817932) (lf 136347495612427) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117023) (lf 900825485301841984) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 6272640659568023879692) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162391) (lf 130856380727406) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 981890277923356696) (lf 2886000675) (lf 2886000675)) (node (lf 112163609419908) (lf 1117004865827684428) (lf 112163609419908) (lf 112163609419908)) (node (lf 9076870068535266394310) (lf 6272631656766815633428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881))) (node (node (node (lf 81000834017453136398098442) (lf 3539315) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 85768618541084) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 134704671129620) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 909828290133966874) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 918836583665713163) (lf 1946361877) (lf 1946361877)) (node (lf 1107989974287270038) (lf 9150566939844758159404) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16644776136) (lf 5534689831825006821388) (lf 16644776136) (lf 16644776136)) (node (lf 2089087) (lf 882806693175001126) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1144037459110920203) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 105559827857472) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 828759097855049740) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440925) (lf 1044957173837004894) (lf 3440925) (lf 3440925))) (node (node (lf 368677) (lf 1008918473160097816) (lf 368677) (lf 368677)) (node (lf 1646665) (lf 119853479051348) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 936849887495585812) (lf 8121032805) (lf 8121032805)) (lf 3195211))))) (node (node (node (node (node (lf 548871) (lf 3440973) (lf 548871) (lf 548871)) (node (lf 6778298373) (lf 5772050456) (lf 6778298373) (lf 6778298373)) (node (lf 1477237857751474244) (lf 1035951066443415636) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7047258185) (lf 7674728321559367811092) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1008892084881113116) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1103512760522489876) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 972888580521803802) (lf 1007699) (lf 1007699))) (node (node (lf 83418980732527781374738436) (lf 102261292744715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 1144008871808630828) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844703002698) (lf 6272559594774731063308) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544365527102) (lf 999900283486847014) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080595991) (lf 139646433263627) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 1008911876358930496) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397715736690848) (lf 936849886958714892) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 162734700625956) (lf 1144037459110920216) (lf 162734700625956) (lf 162734700625956)) (node (lf 15638012101) (lf 136347495727190) (lf 15638012101) (lf 15638012101)) (node (lf 16040681643) (lf 7010456384819777716246) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 9150620974244193681436) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 1103496268921569316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1108019663920054450) (lf 882806692772347936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 109956800512011) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 918836584202731578) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 8781325796003048243212) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249018049) (lf 118759605272624) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 1144000075715018776) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 981894675970031688) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 8560199054298754662412) (lf 59930162274341) (lf 59930162274341)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7527109337371195686940) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 1144037459110953056) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 7674728322658879438870) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 774704900767711243) (lf 1187981) (lf 1187981)) (node (lf 3959840803) (lf 8486367059599694495788) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322191048) (lf 134704134553680) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161192) (lf 7674638258362913259556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8043492070650799079562) (lf 123154631229524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956063) (lf 9150566947541339553850) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 7231844329804901122060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 118760544862278) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 102260353220632) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 9150593976835685220424) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 6125039689778361270292) (lf 128108608643239) (lf 128108608643239)) (lf 3522875))) (node (node (node (lf 352267) (lf 3309935) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 900805693153017884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301387) (lf 1103472078591655956) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449944113) (lf 6493992588950267789338) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403094675) (lf 918828887084204043) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 9371864818334892130348) (lf 16577454265) (lf 16577454265)) (node (lf 1531270608053633044) (lf 1103509465611436106) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 8560199067492894195748) (lf 2105589) (lf 2105589))) (node (node (lf 86322065875085) (lf 119853479051275) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 918839883811356736) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 8781397853597086302220) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408153) (lf 972886384317087812) (lf 3408153) (lf 3408153))) (node (node (lf 12013838499) (lf 1144019866924613656) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 9150593979034708475980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 828753600833699860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 126450682986520) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 136347495727188) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 972886381095862292) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1144000075715493916) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 765696607303057434) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 6125057710773940551712) (lf 679987) (lf 679987))) (node (node (lf 85771907383428) (lf 918839882200645639) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 864793388674187322) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825607806998102042) (lf 7231790286609372577804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388927) (lf 8560226090190170095654) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596055) (lf 1144050654123114616) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 1035933474257403968) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 7305793435686459179020) (lf 6913024067) (lf 6913024067)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 1117019159478976536) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15638143177) (lf 1144050653250650198) (lf 15638143177) (lf 15638143177)) (node (lf 130857723052202) (lf 6493992586751244533782) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695883) (lf 85763786211339) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 7527109346167288709164) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 1044925281758674980) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 1044936279357980704) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 112155823800331) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 9371864826031473524794) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853197) (lf 828747003226963980) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 7674728336952530599984) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 918828887084204056) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 1117002666804412488) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 8781695091172493295628) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522861))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 59926672416781) (lf 9150422815860589019164) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 1117019159478976612) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 972891878788300822) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1319057) (lf 918820090991050763) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 900814489111822380) (lf 1466515) (lf 1466515)) (node (lf 1008921229322158224) (lf 134705074077790) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 8781442902787499622436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236565) (lf 136347495596043) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 1144016568390025274) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 972865489837752332) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 999910180299456586) (lf 3211535) (lf 3211535))) (node (node (lf 1008894837821505680) (lf 1035930175722176536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 7010483405318030360596) (lf 135805324288199) (lf 135805324288199)) (lf 3309887))) (node (node (node (lf 1400971) (lf 3457393) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 9150485866255372320796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 134702523645972) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315529777) (lf 7453232287984164061210) (lf 7315529777) (lf 7315529777))) (node (node (lf 12013723795) (lf 94564711235591) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 94564711563308) (lf 12819259559) (lf 12819259559)) (node (lf 65426780905495) (lf 134705074339934) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007277) (lf 8560289139485441769508) (lf 2007277) (lf 2007277))) (node (node (lf 103914386137229) (lf 1117012563684425818) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 981890277923520576) (lf 1581121) (lf 1581121)) (node (lf 193520556703776) (lf 7305676342096147333132) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195163) (lf 8560226106682844512324) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 981894675969933336) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 1144026463994675276) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 828759098391920660) (lf 57731273498697) (lf 57731273498697)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 6711590936) (lf 11745419427) (lf 11745419427)) (node (lf 128107668906183) (lf 119853479051350) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093896) (lf 972891878654083092) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 792721503602212896) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 8560027928508030550048) (lf 2007251) (lf 2007251))) (node (node (lf 84023517438318590189256710) (lf 105558888153099) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751532957843482) (lf 9150449853951027707962) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439179) (lf 972858892767887372) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061708850118846) (lf 909828291207708714) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12819112095) (lf 900805692213133336) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 9372062987713613070400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007363) (lf 8560172032700990390284) (lf 15504007363) (lf 15504007363)) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 7527046286976412385308) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 1035947767908565082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893029) (lf 972874286601994262) (lf 893029) (lf 893029))) (node (node (lf 927837191354318986) (lf 112155286503435) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 97318457409680) (lf 9150422824656682041388) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 1103509463195516966) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 8560289137286418513952) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 112159514984524) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 102261292957754) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 7453178237092054122508) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 8560181059691454447664) (lf 3326211) (lf 3326211))) (node (node (lf 87045020344130017658339344) (lf 94564711235608) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 1117002666804428872) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 5903651739295679725588) (lf 61029942616103) (lf 61029942616103)) (lf 3473717))) (node (node (node (lf 1179780) (lf 3539301) (lf 1179780) (lf 1179780)) (node (lf 11068532859376786292748) (lf 864776896133988380) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551710733) (lf 134701583917098) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718415) (lf 6125039693076896153626) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 1008892084880637959) (lf 14027071633) (lf 14027071633)) (node (lf 20669939732) (lf 900814490185564204) (lf 20669939732) (lf 20669939732)) (node (lf 6107603027) (lf 118760007491646) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 1044936279626416164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10477894764999764770828) (lf 6711590919) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575583) (lf 900825484228100160) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 7453223273088327909388) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 1071971072872398928) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 918839882200645656) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1144026463994544204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941351) (lf 972865490374623252) (lf 135805726941351) (lf 135805726941351)) (lf 3440961))) (node (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 9371864809538799108124) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 1103492969312894996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260282928) (lf 7453250302382673575962) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7748434236364146507923) (lf 1144008871808172043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 1116987273641639980) (lf 16577454231) (lf 16577454231)) (node (lf 136354476007624) (lf 130856380227694) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 7674638259462424887334) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615939724) (lf 1035951066443415563) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441187619047604256) (lf 1116998268757901376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490649) (lf 8191120057635816423436) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326235) (lf 972891882009526342) (lf 3326235) (lf 3326235))) (node (node (lf 303139) (lf 1144024264971190296) (lf 303139) (lf 303139)) (node (lf 126457260597442) (lf 126450683002964) (lf 126457260597442) (lf 126457260597442)) (node (lf 860263) (lf 8560081965106489327636) (lf 860263) (lf 860263)) (lf 3408201)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 119853479051288) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035269) (lf 1035951066443415638) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960171) (lf 999917874464931860) (lf 16040960171) (lf 16040960171))) (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (node (lf 35737416622125) (lf 9371954881531346681884) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 134702523777060) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 828755800662294560) (lf 2023603) (lf 2023603))) (node (node (lf 10604437650) (lf 105559827677195) (lf 10604437650) (lf 10604437650)) (node (lf 103916399648923) (lf 8043681238323460374586) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067257) (lf 7674755355251759988778) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966579355) (lf 1008892084880637976) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 918844281857867848) (lf 1597507) (lf 1597507)) (node (lf 59930430972003) (lf 8560181039900245147660) (lf 59930430972003) (lf 59930430972003)) (lf 3195179))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 774704904525938716) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 9371981937213971415130) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 118759605059606) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 123151744958475) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 864785692227010604) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1103509463866605616) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 8560054952304818077732) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820755) (lf 1144026463994478603) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244527) (lf 102261292974138) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701911) (lf 8781343810401557757964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910173) (lf 864793387331960856) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412128323) (lf 8486484168583169130568) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (lf 3391803))) (node (node (node (lf 1638544) (lf 3457383) (lf 1638544) (lf 1638544)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 1103472078054785036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976937) (lf 7305631313796454940698) (lf 7449976937) (lf 7449976937))) (node (node (lf 1812111379) (lf 1116978477548142603) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 918828887755554860) (lf 12416606375) (lf 12416606375)) (node (lf 119860928987282) (lf 1103509465208782916) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007707) (lf 8560172045895129923620) (lf 1007707) (lf 1007707))) (node (node (lf 1279039888305586188) (lf 139646433148939) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 9150485886046581620800) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 828753600296828940) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 1044957171689521246) (lf 3211543) (lf 3211543))) (node (node (lf 3422871587) (lf 1008911876090232856) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1144026463994560588) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 6493992585651732906004) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567))) (node (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 1035913683047972892) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 118757188919316) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 936849887898239002) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 102260219002891) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 1008900881242652716) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007624) (lf 5682263784414951669772) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 891813892429758502) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 126450683117579) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 8265123235300205346880) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 7453277316283856453644) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473693) (lf 1071984269159415912) (lf 3473693) (lf 3473693))) (node (node (lf 6778363941) (lf 112156897542168) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 1035947767908483156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 999900282278887444) (lf 7047258185) (lf 7047258185)) (lf 3244363))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 119852807913496) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 1117015860944044116) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 972885281584218132) (lf 8121032777) (lf 8121032777))) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 85768618557468) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 134702523662358) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 8560199061995336056858) (lf 1007667) (lf 1007667))) (node (node (lf 85771907383428) (lf 1035930175722176523) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 6493920523659648335884) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358887647) (lf 1044936279760633894) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112411) (lf 1117019159478976523) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 8486511185782886891584) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746396616225063072) (lf 7305766414088694906892) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 126450683117592) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 139646433263702) (lf 128107668971721) (lf 128107668971721)) (node (lf 15235375275) (lf 6125039690877872898070) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 9372062967922403770396) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 134704671260708) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 891813892027105312) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 109957874253831) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 8043699252721969889338) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 6051225687487578062860) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17248821441) (lf 999900284157935664) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293663) (lf 837764092583575576) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 1008916274136907848) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 8781559983183671934988) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3440941))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 837755298235498524) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 9150621011627589025888) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 8560172038198548529174) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 837755296490422283) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 9150449846254446313516) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 114361558327376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307161192) (lf 972874287541518372) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8043618172539944263818) (lf 6711574539) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893935505438) (lf 9371927876426256826426) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105785658228184424664121374) (lf 7305631306099873546252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 999907981276201030) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454621) (lf 981886979388424216) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734143692805) (lf 1035937872303915080) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726957799) (lf 6272613642368306118676) (lf 135805726957799) (lf 135805726957799)) (lf 3162431))) (node (node (node (lf 614411) (lf 3375473) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 8043681221830785957916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1103475377126588436) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 7453223280784909303834) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013707411) (lf 94563637493771) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 94563772039212) (lf 12416508055) (lf 12416508055)) (node (lf 186922681532436) (lf 134704671621200) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105581) (lf 972891879727824932) (lf 2105581) (lf 2105581))) (node (node (lf 103914386186381) (lf 119856096378970) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 8486421113790339317824) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 6494019602851450667020) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424537) (lf 8560181070686570725444) (lf 3424537) (lf 3424537))) (node (node (lf 15235063971) (lf 918844280247222296) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 9371954907919625748556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 7674593213570546450452) (lf 1908841) (lf 1908841)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 11544076420) (lf 136347495596056) (lf 11544076420) (lf 11544076420)) (node (lf 119311039013063) (lf 139646433263700) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093896) (lf 8560181044298291658772) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 8265123215508996046876) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 909811795379175450) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 6493992592248802672672) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10470203524) (lf 918839882200645643) (lf 10470203524) (lf 10470203524)) (node (lf 32439015923739) (lf 8043645209526441345082) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350227) (lf 7305577262904345001996) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204310257855) (lf 8560289140584953397286) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375858207) (lf 774704900767711256) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 1116998268758032448) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024035) (lf 7453367388276404027404) (lf 6913024035) (lf 6913024035)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 1144050653250650136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560262142083443769540) (lf 1008926170010091610) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 129757540335786) (lf 828752501456273430) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433759) (lf 94560952975371) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 837764094328520748) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 1103512761596231716) (lf 5436448785) (lf 5436448785)) (node (lf 8121147479) (lf 1071957877122252832) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421711769747) (lf 981896874993221643) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 102260353433658) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 7010456379322219577356) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 8560172052492199690288) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 94563637493784) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1144024264971288648) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422339960868) (lf 5903633724897170210836) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3375413))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 59926403915789) (lf 9371783744745506291740) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 1144040757645852772) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 8560226081394077073430) (lf 17114718439) (lf 17114718439))) (node (node (lf 1450129) (lf 85767544340491) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 900814489246040108) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229187940496) (lf 122058139721822) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956054201) (lf 882806693040783396) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888236557) (lf 139646433132555) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 9150620990736868098106) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862863) (lf 6272631652368769122316) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 118761215950928) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453079196) (lf 1116994970222805016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342723) (lf 112155958083660) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608413863) (lf 7231844334202947633172) (lf 128108608413863) (lf 128108608413863)) (lf 3350935))) (node (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 918820091528314908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 101165002874900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 6494019610548032061466) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161207443) (lf 94564711235595) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 1116987273641623596) (lf 12819259543) (lf 12819259543)) (node (lf 12618104422856248672326) (lf 134705745428584) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 8781695104366632828964) (lf 2007261) (lf 2007261))) (node (node (lf 6936696433977169445004) (lf 1144034160575987723) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356162593) (lf 1008911876090396736) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212121) (lf 7453250294686092181516) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244315) (lf 1044953873959944260) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 1008916274136809496) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 9150621000632472748108) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 7010555462912068419604) (lf 7047274597) (lf 7047274597)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 126450683002904) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 1035947767908483158) (lf 14564270279) (lf 14564270279)) (node (lf 16644907208) (lf 8191291198819703324692) (lf 16644907208) (lf 16644907208))) (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 9371927859933582409756) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 134704671227936) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 6494001599448057430048) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 981890277923356683) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104749883086422042) (lf 7527172404258653405242) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439131) (lf 8191020978444014092300) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061708849987774) (lf 936849888971980842) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966595743) (lf 85767544340504) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 918844280784126024) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007331) (lf 7453376395475658784780) (lf 15504007331) (lf 15504007331)) (lf 3408169))) (node (node (node (lf 4630814725) (lf 3244383) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 774704903452196892) (lf 11611234467) (lf 11611234467)) (node (lf 12175202411205714526218) (lf 1117012562409193562) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 893005) (lf 882806692101259286) (lf 893005) (lf 893005))) (node (node (lf 1187857) (lf 5637341191) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 7379562415175108132908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 909820591472197674) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114800375) (lf 828753601907441700) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407060603027) (lf 1035940071326973963) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 1035930175722389562) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 7674539165976971395084) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8560226095687728234544) (lf 3350935) (lf 3350935))) (node (node (lf 87046200935750735069642768) (lf 1035922479140667416) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 1144024264971305032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 6051225691885624573972) (lf 57731273252903) (lf 57731273252903)) (lf 3506485))) (node (node (node (lf 13422952580) (lf 3359079) (lf 13422952580) (lf 13422952580)) (node (lf 11068532857727317475340) (lf 8043645193033766928412) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 134703731400778) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 6272613645666841002010) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 1008892084880637963) (lf 14027202705) (lf 14027202705)) (node (lf 169328146415636) (lf 8486403088396713525292) (lf 169328146415636) (lf 169328146415636)) (node (lf 6107619411) (lf 1103509464806129726) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812229816) (lf 7305793448880598712356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1279039888305635348) (lf 6711590923) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17114341567) (lf 900825484362317888) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479630) (lf 972867688861040652) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178773) (lf 122060287705182) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 105558753935384) (lf 2617548835) (lf 2617548835)) (node (lf 109964384813188) (lf 1008918473160179788) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 8560009907512451268628) (lf 131407143297191) (lf 131407143297191)) (lf 3473729))) (node (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 981870486714220572) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 1103496267847827476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385142991847472) (lf 8781415875692177211418) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1220629) (lf 864793387331960843) (lf 1220629) (lf 1220629)) (node (lf 855785096216887446) (lf 8265123224305089069100) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15034163400) (lf 1103509466953613406) (lf 15034163400) (lf 15034163400)) (node (lf 1810621) (lf 972874287675736102) (lf 1810621) (lf 1810621))) (node (node (lf 8117414155484147122316) (lf 1117015860944044039) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926222913568) (lf 1144019866924777536) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179297) (lf 8560054939110678544396) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 1044953874094161990) (lf 3375389) (lf 3375389))) (node (node (lf 3020202019) (lf 112155823800344) (lf 3020202019) (lf 3020202019)) (node (lf 126457663258823) (lf 136347495612500) (lf 126457663258823) (lf 126457663258823)) (node (lf 8121032807) (lf 882806691967041556) (lf 8121032807) (lf 8121032807)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 7046832167) (lf 1117012562409111576) (lf 7046832167) (lf 7046832167)) (node (lf 14027399365) (lf 1117015860944044118) (lf 14027399365) (lf 14027399365)) (node (lf 15906463915) (lf 1044953870738718740) (lf 15906463915) (lf 15906463915))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 1035913683048103964) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 1103486373316771876) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 828759099197227040) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 1035933474257109003) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 900822186766958650) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 7010438364923710062604) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067233) (lf 1044953872215113770) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095703) (lf 85768618082328) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 8486421118188385828936) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264581) (lf 8781541968785162420236) (lf 57731139264581) (lf 57731139264581)) (lf 3260715))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 9150359765465805717532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 9372063002007264231514) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 999900282413105174) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 6711083019) (lf 3288604689) (lf 3288604689)) (node (lf 483379) (lf 8043645201829859950636) (lf 483379) (lf 483379)) (node (lf 114912724066449) (lf 134703329247300) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089207) (lf 828759099465662500) (lf 2089207) (lf 2089207))) (node (node (lf 120409073901723) (lf 5772050443) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244511) (lf 1116994970223034426) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451415) (lf 6051252709085342334988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 118760410644548) (lf 3383707) (lf 3383707))) (node (node (lf 123705863954589) (lf 900822184887795736) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021443) (lf 9150566955237920948296) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 7674539170375017906196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955))) (node (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9371810766343270563868) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 1103475376589717516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976913) (lf 7674566195271317061658) (lf 7449976913) (lf 7449976913))) (node (node (lf 5570207763) (lf 1144000075715018763) (lf 5570207763) (lf 5570207763)) (node (lf 12416606359) (lf 8265060173910305767468) (lf 12416606359) (lf 12416606359)) (node (lf 46734814781461) (lf 134704671539270) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 7674737337554715590692) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397525) (lf 1008926169741606919) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 918839882737614912) (lf 12819325087) (lf 12819325087)) (node (lf 1144037465621381278) (lf 7305658327697637818380) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227927) (lf 1071978769453793374) (lf 3227927) (lf 3227927))) (node (node (lf 6644097059) (lf 105559827677208) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 981896875664425036) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 828752501322055700) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1116978477548601372) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 1103503964429336596) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 1044936278955327514) (lf 974931) (lf 974931))) (node (node (lf 5704458261) (lf 102263910203450) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974287171734) (lf 9150593961442522431532) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354476007624) (lf 5903624713299868942348) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529118) (lf 909828290939273254) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846487) (lf 136347495727115) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 981890278594658368) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 8560081960708442816524) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490077)) (node (node (lf 303109) (lf 1035940071326973976) (lf 303109) (lf 303109)) (node (lf 57729259987013) (lf 1117012562409111636) (lf 57729259987013) (lf 57729259987013)) (node (lf 860261) (lf 1044936278552674324) (lf 860261) (lf 860261)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p33714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf47dd4fc181a23f0202bc03f00ad43de38f86f8a1eb0a6484250f38b3200a23d4c7b502e321bc3d4416f82e21bdc0b750f18c8a11ba877c039018a0152876c57b039d08be031822ea1d7065c2bb81cc8ee315dc0e7422f825a1dc411750a78aee065c2af47cd9fbe157a3b8d0a70ee10e6641d87cc87230e6437583908fff1f3c3ff50e9807a3fb23b5c88d0ed5044e06d811f0225439e13690e581920ae2871c06b033a4362870c1930169437e05180a70ac11e763ce822e8ea300f402c409f8ea2027a86ec03d1f85436e06b84930169436606b90d7892a02d2833d06700f1435608e80171f85434e14682b8a1530dbc0da487390e61f743ed8376837742a40dd50d1874610e2867c0d721991fee44787faa19b01b414380b4a0b7027c82d8114a1970a2405a50c9814e02cc15a50c7814e0ae23aac755013d431605180af05691f2e04f875110c61f2c1a3474b8e96027a861c30d069521de44a88770d1d430605782b8a0a30a2c17c472d8026027c828872c8f4320ec3d050bf823a067c17c50bd81c642ee0d0811c86ff0dfc1824773830e018c3b947e390fa1f8a85cc1e304d51fce3e787f28ee70d1c09487cd10761dca833d067013d081e0f182068e9b1d3404f5053861a027c829812885630324158422b861a08aa85bc4d70a72141a85ac539188942ce0cd90b185160daa852c0af214942be0728178a15b0a841bb50ab86820dc23dec8950f7942a63af8786a14f218c3cf50a581460ae2851c0d30571428640a87cf0e91427e023810aa13b0a2415c509b91061f5284cc25f05691b1e36390978dc6220444a8892a12b1ed43ccc86f0f31424e0519060a123135481f473d8e7a207a847c6ab0d8d42364518829912a20a2845c2a906e1220e44288828ea71d4c04f5089904a21144544819912a2062812c2bf05a91eee81287ba8e071acc29e8702a10f0afc1694f9b8bd63e6a842c4970169420e251855ca0cb0314832508186fe03340e55079857e41e23cec09f20a21e723cdc88d0f353fae01e8feaa0ff076c2de82128f1f21f43c7507d809a044a83dc04d013e416c08c507985a6405c189507791421eea83ac0d50af60742839c2d3206a1b1a3a1c88f0e853e7e34786e31f3e21d2838c73f0e0541be7c7884aa0db16a43c9c68f0f26212a835c88f0f3941a60be814f013e01dc833c74b111a1d02832c0690072023239bc7f3013e1cdc3aa474f8e9e027a3f6c87d0fd9418e1d184eb07d13f0601e8fc0a0c300ec02a505f80de417624880b4a0b3416404f475f90fa1d7a82dc75f10fa1d3a82cc7511fb6044a3adc88d0eb5415e4318770a0ab080460d476d911e1db23f4c88d0fd1414e3b69051911e1d32827c38106d51e463c181b6828f01ac0a347618ec2218c3c84793914221d2399c7330f25083e01c80548413082400c820e829301ac0758148a09b0a54825c1e1043121b6339873b8e7621b2824cf910d89411e1d283f49f6300fc7d8489f8e021cfe44f873f112322443715045819e0ad2821c06b02913e4e3558f92a02f405c3dd504183d607b43524fff866e14d47ff503f89c640f640f86c90e7b1cf4444503b835615a281cc08108f140de0938156a00f401c3dd503591021ec644a87b08e73220c39c87d506e140ce14d8370a063134c271502f8166157a80dc6e30ad6406c449502d8d761a9c39283030dad40ae421873d0fb20dca814c1e50051409e0d88568a04b1cfc3e848418ad2134c42090239036138a810c1b106e5407e2b3901d9032406e44a883ea0331b6c38147b38f660dcc39c87d4a02f22843d7501585aa079e37181e70f65404e2588566a0231dec40dc8851035209e41388a10eed403e35b8714a01b20bc42287c2a017205c804c8a1104d401e450887ea00b1dec801c8850f65400629a8081038a05d27ffc1c3010205d27d3c6931f4d3ff619b86f89ff70a4411f4ff98c823fde296844308dd219e36d86ff0ce2227c45088669feb159c267c883110a2102262c4c5014e133a7f9c71d0da93fc626984e09fdf0d4c1934fed819e01527f5c42d00b515e61d685789fd317a42fd8bee9fcf0cc41954fe58146029c2ac47c7911a1f1a7f1c7211fc30cd437c4fdf814e02c40e64fdd8fde3f6e43187609fb302b40144fd78c6a3f562d78fd38dc6213c0f3c885112d07960f281e70d493f4624c83f09f9f1adc2ab4fcd894602d27e5c0e909b93f2629884749f8f065c2ac4fc58d721b627e1c0cd00a9015e066842300ad20ce446883283a714c423c41cf83a6028c0e74fc1885601627dfc6a70d6e1b5a7dec49509993eee06780589f73109402c4fb781a60e2c15c4fb58d6e1af43074faf851a196a2bcc06f093211222b8c5790ae21be22adc06f074e3eba2abc55b0162155a7d9c49308260fca7d8c0d1083e015a7d7c463092211227d6c6e306e2224c44a87d29f57191434a8fa98a6a0ce437c4fa7866e3e9629a86f89f4714147d0c6e3104e3e7e45088909f3b07a411f4f9b8d8e16a47ccc881109b22544264f9784a63e5637187a910de22622a0c0870dd61ba437384c1038a11e4024817889871b742a0850d09121bfa25dc4bb098602d27c9c6c70e023e4643f8f8f9142227a7c6c6af0d913e2e07981449f131b247c3c68105a53e1631c82a70cf13e0e36e853909ae14127c0c63708b53dfe153863904a5) (ReplayFast.packedGroup 6 0x200c18a8c55191a241c18d86f8a2ef18dc03380610d521adc4c386c911021fe48bb845ea34314444ba854b2342468e2218522a343110c28889750a96017c293869b0e2e066c38982990d2a190432a86f9016a0c6c260914f038a160a8cfc31b120d464603180672321465e03180670a5646444b4519582b604044a54511992214428c4d0770eed45f611c862a992318d44be4c57862e241a288d1890ac6018c288919512d2315c48f9197120e45f437c86a7130e46748bf88db027213e4648519d8ef61e04441919b8dc619ec364517d80c201948be83310efa23c40b881fb04ad465e36f806300ca465a62bc06300ca315c48391998dbe465e44882bf20ee0c5a62bd1890a2246544b486bf00ce0cbc1a986f90e2e1a9c34b89871fde25f44ac851f0d5e17ec62b86c6a32b1b7403180671f4246468b8894aa31f08e4192518d80c601941998315120d1446288919111b51446288891f22fe1df43c08807231e25a436e86e28a231afc0318067231a241c1a987170a6e46544b4852d0a26144449b8c8f112a46028cac06300ce1b748c9cfa10a11464603180670a5e14d44a58969126e45c48c088071059463636f86bf00c6019c032918d062a0cec38b8879112214dc40390090a1225a48c7d1810a5a24da8c6c7c50dc5462e15f8316a31318cc8c391810c8224da8c0c06700c246028c3c97d10161eb4319806100ca190c478918583fa095a8c1d0970d914606256845c8e1f1c3c193517f80c601848bd517d80c6018419988db22f706bc0ac5179903613848bbc3c912f945d60d28394a2e7220c364517189aa142a8b7c06709121d2a8b6c069018e02d28b5c5351ffe0cdc05a806902e945a62968528a2cf0e9420483f0a2cb011c10550d78e861faa7eec19701aa435a432c04d09d621947ee8118a2c700b402680b900ea044c8b0c75b0e8101d60a98074a2bf164c31447cb84ee0dbc3e5515d8a6605e28adcda70b7a365a8acc039011d455e0cc80eb028545563228476a1ff14747c54585814e164c87f457f8b0a1ba42bf515385160ad23c2c0750f0a06da7dcc03f1f71454605e803108b201e28a7c143028e03cc291514d8082042a8a5c42900b9452606b82b4a1e7166c87951478a0215628a2c4950abd430635f8712876343040e542df85be0bac1d7c3b1075e1a92829c06504fa414a3cec06504fa0c343ce51438af613128a0c4950852133289fc4d50a0944f60c9811ca277035c15c513989021d2a1c3c3870df144de320862ea26b19543895133819e4182898c01700a91e463ad8790a25f0dac1999128a25b0e0414590a2a2570c340c38128a2530b24195435186a202d2893c28b03464362892c1a31f99448e32d91218b2618ba88fc39f07c543d60cf90f4a23b06dc03b87858e861e1288dc3ab07ad444e2519112a233127c1fc4fcd85323f3288bc49f07ed445624f83f0a2271c4487f51118046042a887c2bf0621443622c8076a217108c02d51099b2e16dc6d2510789260fc2882c6d109f5440e2758118a2031d2c3c850ff8532196a87ec1a30ab143ee01e8054a1a316dc849c39f07c909a6321826684cb09a437a8264a0ff18d440150798c821be2838cfd30b5941a6011810ca0cf0e941eb50638c8609aa7dfc6e31f271f6c1b943ab87560ea43524f8183121d2a450c71d1f7d1cfe39f86fe913b0334830489b912622664218566912f424c08e48959012224a447c0e3023918561fd84f685ff1b4430a42f785ee1a7417f488d80c2419a442c6db20e121f605c906884570194115487b80ce4342437c05120fd21962439062822705fc089420f819e083a431c6df20f1217636d8f928a1b1b7428645098dba1422282c6dd0a0904a6031812880f3018403c422d80ca08b2095c063025504b6031812c87cb01441f2407580c201d221bc067086d0f8e02883e287d301441f443e780a20f9a109c04f042504660268118822b013408a4117809a045a21ac067086901de030807680f7018403d485b895a3e0221cc06708711bfe36d86fe86231b7c188450b8dba142a283c6dd0a0d0c5e36f8316862b1b7c18a43138dbe0c4a380c6db0e011c1636d8704909f221442d4823910a208a3b3c8850ecd2116442884e9007225443d47f9912a200a3d2c8950f491de644a87788e5f21f4397475990fa1d623a5c88d0e951cae446872a8fbb22343fc47db8fba1f6a3e2c7dd0f891ee63ee87b88f5b1f743d647818fba1e023b4c7dd0ed1210e4228842905f21144174825908a209240fc845103d202642288088eff21143bf485790de2172403c86f100d1fde43787f690a321bc428473591421cd23e7c8a110ad16463e78590902b1f3c40a47e78f9e1f9a41dc83b10c920e643188388f13218c3c447e1911e1f82371c89d0dc5224e44d86e290f7224c371487991321b8a43ac8970dc51a3e43d868e909321e4347473590ea1a3a2c8c8490b21004e39a80128e631cc4009472f8e5e004a395c72b002543e6186818704fa0d1a85bc6dd216d1c0e36d8702a10306548404ffb80da3fea7f9c6a71fe53f163538fc4889301bc224409580d20252048c069012108fe036823e9f3b01b47ce46d38d4e1b4a047c069011d0236034808c812701a404946d58d4e1b5236cc6a70db11b5e35386d69f1701ac7c5414580d605120a1c06b02853f461d68fd09f77)) (q (ReplayFast.packedGroup 6 0x2082922c069003a0054035810b02dd490e39087168b87170c352524190f21cec338523f866a01a400a806d003e48f6105826c90db21b443c523b90f248e642885a6a46f005400f820aa46b21e439d8674926b18dc31a8934a4671b7c4015231857e4052917c53b0a0d1cf639e84e2a45b054c0a68d36a45702ac05082b4a047408c43a5229a3b21382913c6c51102489642688030d0616a26a6c1511a99488e14781e904314886144904a849f1ec4401824f05b1487e0f781f10d494876064825d0121486e3588700a433034c90bc195016948560699213832e02d2908c4a107ed483e14382b4a41b0a1c12d81e3047d482e31a8968a41313542835207a3f202d4035832aa40b113c2268d0ca4070a9c7d652018ce61cec443508da11a141a8ffc6310c8211228fec503086947ee4218892a3f301b414880b4a3ef190431551f581e2410a82dc04d20b547ce0258028a3e31c7c38951ed819a01628f4c5950d821a928e5c2af066a1914041826aa34b09cc0ec82430459468624685b307c946561908ffaa2eb0cec113832484c7098c15dc0c901210ace15d80a5056541b680187d499230d341648324931314d40458178930f19242fa8672902f205c4becf8f0dfd25d619d917492d3162c2d4494b8b161cd249bc58b20d923c6381856911b7210c45445118e4a1be2087c0e502850426087801702110c6e18d877f00c2144446d806323290c6e18d89890db63242288c511126e18cc18d89890db6224a288c8f10a2225a249bc97d234a261c31a831b131224dc4ba85330e461a9c36d86f910f205c48d0493792fa019c031831b131223c44b491b72012247e36d89078c6a2242478c97d0c6a46944c3852f11e21a9c4a586f90e4a247c18d89890db6018c0328937120e467e1a083158dc61f1418a4937a34a261c29788f10d4e252c37c897d0c6a1c9448f831b13121b6c030806510f224dc0b8919e926f04e48d289870a5e23c4353894b0df21c8c4ba893700c6018403291ed230f08e469548f180c6019419c833311e2241c15f83170f8205c431c91a0926f14bc8d289870d4e0c6c4c4806300ca252c37c8725126e247c0bb8179027206944838341062a1ef43e982a906e9252e8c3863300ce0184320894b12f924de29791a5130e0c6c4c4806300ca1c8c3928975123e47c4478808b126e18dc8c0880120ee47a409c91caa3e346944c38725123e0c6c4c486db23df01840328639054e3e5412a51ed8a5e05948f4c31b00c6019c03291e90886190429485271cea1a7c314829323d7128c32d51e98636262436d806700c224dc8f3c637095a479644a845ca3c7032c26551e18f02056a1edc6430df10f4e1e9801b07b5477e43c873b0cf147760658090a3b70e9c1ea51d9903e224a8ebc53b0ad146968d2897d0c6a0c6c4c486db1005475640c884d0b4e1a24270494b926e252c8e9c3c908bd474629f850ca39f134c40c84e0a39b0ee47fc51cb920e47261a08314a38f01840329196a38b18dc8c051c38f7e400c81251c184723f9a8d1c52d234546ee29791baa37f1dfc44951bd907e159a8ddc1390a4946e633186fea36f14ec28451b180c6019c8b891a989aa408c41551918d1a0c5a8bcc6ab0d91315e148836a98ab06c42b64959895a18dc22e431b863625f2288c82f23210c6e18d8721123e1c7c4ba85110f861dfc8bf88db0f82201c83b806300ce18d444891810dba1b7c49b8969120e110c09c8c8e8a2325f418d871f12ea3154440888910861fe442688830e3a261c288895912d214dc31a85fb0ace21d48c084a70d0624dc7fc83b90b4d315618d871d18aa261a4acc5110a6e018c03386dd23621422288c51112d225644408c5692b30c6c38f897500c620a485b895898af14444b4917906361c744c386eb0dca1afc62b86a52352241c1b0871b0c460c928d4c06300ca0c5c34086c898af018c03282bd0592315a8bcc31b0e3e25d436e8721123e1bac37486e700c6019c268850b105620c4417882910361e04449883f22fe18dc31c88db126e23c40459173129545de2538566a2e7138c27080f7077205e423c81a5094e15b2288c31b0e3a261c38f89750e42247c37486e700be019c030851109a21a7c4ac894b0d5e45dc49b84430a4e18bc31482930caa45cc3bd917f11b604cc05a808108ea368425f84f4a2e70c6c38e9173130d45de18d871f12ea019c03084ad0c6e45e4402845c8a230c6c38f89750e42247c374806700c2148c2928443126e12b431b845d1016201c3c0887922fe1b7c8d4431b8a2225d48bb89690a560c6a8dac69b0a4546ce31b8892a2ef1b748bb91b1905e32466488892a35f0cc437c51ada1360dca8d5c1c5037e02d28d4c9070272236a8d0c06100ca0cdc19c891f233f23c48cbc2a704a946360b887c0a2ef14444ba9197232225a418dc54b234224dc18d85270a461a5434d869f0e2e1c4c0cd82990a2225d402f806700c2019432a80b522ee18746b780cb22da160a8bbc33b0c6e14444ba862f0df20c6448386df23190c6e8d089370c6e252c28889750a9645dc38b87130676186c312831b130e1a9c37c919f2319469e080815aa33f018c03286df233e32328c6c06300ce018444986e30efe20243e2845d231a129c46d8583034a056218dc637063646964408c558c121b14357895886370cec03180650f7a) (q (ReplayFast.packedGroup 6 0x201c44187ad0c864e749cf871323c71874033806100ca186c32a8f1d23c635ba9cfc63300c201943219395a70e095412b82a7040624724abd37d0c66255c4a191811016201c3d69394a73b18cc9cdc8790db64e429cbc643272d4e6636f8878a72f18cc43c86df27194e5637a86e70c6621e436d86df0c864e349c883530e321c5c30e93938d3a0c929c8c06100ca23d48c28984a71b01840328905230a23829c5c29b072d255e9be86f30dce255c2be858101aa071c9c5844b0212190c049903d01fe0404456503d80ce01840328d050c3e34424abd37d0c664e2c9c688bf80ce018445f892909560f0422e880510363fc44ab48bf89e625fc45f89570d5e40f4976538f8c8623ba9c6d37d0c66019c03083c908be2014403881b09c21a1443c538ba6fa1bcc373863300c6019c03080650c86239c4a3820304ae1eac3bf880908ba129c2c181a5038e05644674943a6fa18cc033806100ca190c47589730406095c3d5880908be0f244a153898a9623a29c3c6a90d7a1adc18d88f30be21b129c2c8830d894e0e0e392aaa6ff4dfc4b9492589e624a41e48924a3cb019c03080651f2a095433391e4a703201c22e537da6fa1904499537f8a9625929bed37f0c864df29bfc63300ca018410182570f4e400c3d682d30d0e1b8a9bec64111c9494e1009252a6f70d4c38a537986ae4b629bbc5ef03fa18f44b453758046005c10553738c6a169a964c4a303461c442ae4e6183b64b226a6c71f0e2d34e669c8d4d1cc1181e35a86af0d66314a2f9c5fd0be6181c6265371819e0ae29b7cba9020229a29b6c60b0c122f229b5cc1107922fba9b4c5e90bfa17ec5e65367979217c45e3536590d619ca96bc0f325ad3f360628fcca6c710a49635159818a45629b0c25b040d043e0ce810ea0931aac82486fea6bf0e842268434a5bf172496f535d81e61484821535b819a4baa9acc49b0a3e15729abc6410b321104314535583f6080451e53538472099a9a8c28904314d3e022808ca69b033c975534b80ba016c053934980360fc29a3c63b0b4d4aee356858b25761b129a2c53502f14d0e36184faa6831354270533f8dfe3e44364511d805a447239cc7390d9547ee8fd856ca67b15cc8a3533b8a3e051269cc153029a34e299cc8430ad94cde1bb856d266b210c3ec53338d361a8c1805331874610da997c18d09d60452996c6350dc54cae2968474a653054c05c8076a23b054c88e4079849201e2993c7fb086d0e1e1c68386a64b19242df53238f720b62990c6c5206a0b5298fc63d04060b6498ed2610b5d4c6e35b86d2a633193c38a531782720b2419341df8d020b520eec1df03ba1cd23f7c7ef0fda3f6c3a78007022921f6031887c9cbb1fec3c645e38f620b622efc5e30d32177a6a3c17f1ca934ce6998e5d02a2351a699c153029a34ca98ac6ab0dfd4c4e2218628a62319140458478a61f0ccc1b5530d874610d2985c8810f620b4a984c201210d49b693686ca8f671ecc8124ff38d6e3fca97bc33325ed4a0e31e9282a60f18d493b528b8d760c0c94553058fa64c0e1548376a603482c93082d28233084c3b0811892fb25f441e52ff9132406297ec6490dfd226644c88a8a5f70dc497cc7db1155262619c8988a5ef14bc09c8172a5eb1ec416a52f38a5e1be2978c0ff25da4bbe9239024a5474a8c8de52ed81fe40c291ec6f124794bae216805ca5d3189431385daa5cf0b24972c331064d4b8e0cc811ca58f00e4963510b807e442a970c7e30ff94b7e25083f2a5bb19442c985daa5b70e9c22452d98d7e1c5296bc51d20854b5604680911f4b0ccc7d252d38a0604b2968c18501c20462967c3b50d494b3605083a7009200a2965c51f0af14b2613d8212a58f031402c51ada35a1b2a962c81b0fa94b0e0e484c10b054b0619c817522ba4afe072904299230cbc64852bda57a267c07f8a7aa57b03ec0808a0aa577220442685a6904f209c0ac52b9865e1be295bc6bd0e254ad635686c4a56717ec8474fe18e4e3f82958c03b00b54abe34582d6a55b19fc340924aa55714cc2c152438d7e0d5c92152a98bf64aa442885a90cfa1a2c362903505ad4aa63da888705ae1a0436252a7832a47e2952c63504020b5c3da87b710a2207c2d4868909c54a8e31a85fd25430f148ea529f90d219e294ec44308ed4a6e31f8073253321e44038460a52f1ba4373843d08e94a5629d850490b7225442d529386721914045826aa52318f40fe82a104b14486037806d22414a3e1c9829b0ce521ae422886aa51b1ae4945c7250da94a2643a900305a54a1e19d8714a50b09246b4528383fa16ba93cc52d24f14a062558670a4ff162c7cf527d80de01ac2978526a4f714d493cc06f00d249e4213842108e149e605680a100de01a40108015099a0f5c2385277a3f615a293ac4bd0b0d49a603780690042005432092689093212440f84e0a4e701a400e801500d6042c0bb52718406421a937c53508e9495e2959256a4db2204935c7b1204949a623b8475097a0f5a933c2d50f72222c364526580d201b491b8264a4c716a4930c8510f69495619b806900d6495292fc2031a4d49766e1814f1a0147868f086e2a4b7079c843525991021ec4843525780de01ac2a58526a4ab14cc0e38174a4a717fc2d4525181fe0b54927d247249b1354271524b89c6492616a92478f72) (ReplayFast.packedGroup 6 0x4b4a9fbc29127eb066c1b553f38d6a3e7a99ad33506ed46f641491bca31704948c553c98c6a4f229f8c0250036042a8b9d1730d954fbe0119042a7db12fc05a53eb834a0dca9f4c6a70e461be29f3c0ff21214f9607b812502ed4f8e0988174a2e714d444088891032210c8b953e18e421c4a9efc6df0c6a48c29eec6df2461401e1a0908f200e443a9edc81f10a540d68129035211d4f6635e85e4a7af0bec9eac19901d605129e9c6c927a322043d8881925814f3e34684e2a48f491c271530ba6161b2a980c35326014f362fd8672a797220c36553c98bf64aca9e3c8810d95077e40188751102400c0ef86c4a78b06bc0ae53c38b1617a431a923aa7834c6c27153bf82020b629ded1d909c94bf635892fca77732dc33993b9843617029dbd00305b14ed67918e9f0aca3c9a9d9c10101fe26929d8c5e311014ebe26a9294a01713548b8900b09c1307629f8c1ca75b040407f8992a75741b41bb509b86ee426c362503f89a640fa9d4d00910794e9e801882aa74b006c10553a38d221be29d0c191072d4e7e157826ea6031c8498045118d4e14429cec0af03a1133e26786caa02f462c80b9086a7370f7c2df53998d6a1cd29cbc341169523c629e8341035e23c29cac10120614e462f285dd0c1a0fc29c7c4bd09e615f281fc101207d252e35a894aa07f1abc81f538d809611e29c4c4bf190b0f4423c4c7f8402378a638cc7f18e21bf464253878c92486a9c0c19101694dfe10085ff1fad4df60f982d8933b03fc080899ca6f30d04431535f8db6200c440908ea6b30aa48ef5353850e0ae2994c1ab13bd4c96273931ba48e0b62988c1af02ad4c063128718a5af04040d78dd4a5a71adc38b52c189c64aee34682d4a3c304048f052b3a12e1b2a954c53d20914a763579182a4d3325c2b28ceca4a717a4980523d8a664b023c2c0b90f09414e0c390528f3b061c3ce52198bd64aea88ec0b92239482e376923ca3ff1ac499251e5819a0172432c18d10c9430e13e90c2a3c718d49294fcd80d23f328e8c64326a501e60178078a38f0624969519d8a5a4a72886c0bd2219464e145921880eb00b403a518d89ae4742115c27d04554606242887a90df09fc43748bf8a5e22fa860c47d26bd40f60ce9358a01f067499d4fef805a4ca27cec53526213c7629892689d1303ac9714cb78bd2482a089c04d0225323e1978fee991b1c849bc4c61833a4b5a4c2c71d2635255e0ce90fe92871c748074925851e3e7245fc1390a4d225609c85250d460caa405c06300ca462a22ec4a3052602d20e2c4ad0acd024e9be863300ce0184032864308ba1b7404988e912ca250410183c904ae202c22f4093838a117464686df0db6190c4ab937d08961bd4373806700c2019428f8895196e31844c280932182031c0648321072d202e3d6880a912b4df43198139191e43048c0894288bb071429b863300c6019c8c98633112a190c0e289570a6e4df437986e70c66019c030918108be11744a184a7095626140e38587117e24944a388e7128225348f2854b0bf641244a749858c661b9c379937d038a255c030806708be46044a1845d094e12ac321844b021226142c381c9012640f495e83c9119e03ec45c4985917e2494467894711ce22e44a6820301f64aa24abd37d0c66019c03089570c86261437188790f5a201c8e3845f233a4e3a4c2c63326fa255c78e8643231a250c03380610db61b748f1845f1d1226141e4894e9d13152c744937ea3c7202c40387ad2736471c9c4518da302202c3c087ad22fe471c4624f1d8c86255c9be863300ce018478e91c7271e463443c880708be46761e488e6a31b18cc36e86df191a23a409c938c9e3b14dc9be863300c6019c03087a30f561eb40b8900910121b8c9cc85092302117c36d8943191a323c4b28e8987922502647c54b0272242a646c06300ce0194647861f1919255e29b937d0c66018c03386431d121e8c3d58171201220242849181122e250c2a58923056f1b6c43c41c592ae0adc0e2863300c6019478e88f70c860afc744918d062d3c7686086431e39430640588070f5a4e5a78ed37d0de61b9c319806700c2460422f845d1286129c2be88bf11fa239c9cc8171238d0ade9be86f30dce18cc031806700c20adc78e845f08ba129c25585830afa069445f8925119e25348ce81589e3b190c373863300ce0194402880b100e220c3d68e8910f24e6c8e393870e26186c30e8cb69d13018403288e3123b461448e42b78c864df422586e70c6601840328943095a4604402880b100e220c3d6939b23c64e5438941c58dea1bcc0e281390a4a149c351861f065507169be844b0c66019c030939d1286190c0e28d6710f24e0431982b710f1359e36d86dd12dd0ade4a186f30dce129c2be937d095618cc033806102e2201c22f8925117e4e4436d887511060ada45fc3c9117d0ade4a392b31299071637986e700c6019c03080651e3a129c2c181c50c3618746b781611ce9071637986e71e3a129c2c181c50c861bd403080650e261c6434e869906c60adc744832b23fe35e43338d669d13018c03383210c3e3a243338e789e3b1b9c78e90c0a3ff18c432186f30dce05842c1849123ba006c8ff4f1d80be018c033806100ca186c30e86570caa3c746b78e75019604c405a539da6fa112c37386330ac612b48c088051016)))) (q (q (ReplayFast.packedGroup 6 0x18dc371559f80fe05d291ed1ab016a01fc91e559d89b614922f1c5e310d1566e31b91deab3318dc3635597896212b45cd5595855221b2ac9c23919210d461a78350ab23190c2998fe0ab1f0ce403f82af04d556361468714a63b4c74169541ba8360152ac5c1390a5156267928f4f0cce3d6aac3c6b1185156161018b06ab0707f457155818a6e4aaaabfc36125b155f635786c6aaf713542698b78aae70f24ab95521aa422242844c6b321121bfaabcc6b90e4613ccabbc60d0da54236359853f09ae423437f52758e4613cc93a557586660d940988326aae70f145d0557187920f145cd547789aa51daa38c4d528e153461b194d1064912e626084b9016955be8ba8370aadb04e41935089a11213c2ab1c63d2ac5541629b9504aad71b04a3c5569827250caab3c7a50fa5428685084b4aacb466c40194a90b464f1aab1c2032335558629b86470e35557ea9087aeaabb530c05a5263a4c62612a94c855109a1f6c43483712a5219caaadc6b309ae14fc8469018aab31c74969953d0ab1555e0439344aaab211465b5553824a05ca952c5ff2549554693091e2aa9f19fc28351fb895a47eaaa6c0ff279f21d480a881b279d55261549548aa9703fc99155498bfe19caa5ac7d3215925f64be856884af080ca5a8256aa8f080c94182570f5a2152439c5e7034a21cc33c554590d619e2a4fc803067621a4a4f8942a54712c4951533983624ce2aa1c0cd02f155061498942aa7f41b416a553d8e3a250c25192d2a2230064888553b893615629f6c4b727d917b62f68968a4c70b4c2f39262aa7306c44da55378272539aa9ac4ad23bd54ce29c8568aa630f249a093db0b5d4e9e9d382d488b712ac22d514d82e645340ba532581fe4c92924c0ff249152ce19994b29f231b247c88700aa5f1cec3eb552d8c8e14dca1d5235854e48d2a95c6bd0e2948d691a8fad2a53191c19d8942aa4f51343715525854619caa91c2a710d948d61539234aa434024283551f9056206c9a0551d89622e5aa8dc53d25f954661538ae8aa2f01140bb5515878248a2a89c2e1064954461538672aa1f008c01384dca87f03fca1f42a5854a0a7404f550d85460aa4560550b814e157aa84c3c11fe1541e44388570b8154163238712a9630494a58550381fe4932a80c72b0fbe0f32a7fc5370e2d53f60d88376a9f714dca644ff59fea1b227d0cfa12411466e8cd87b905a61a1c3409182a45f135491754f98d0e0b4aa7bc2a304a553d62699228a9e701aca7254f1a9be0c92a77c0d5207153b608e82f6a9d742dc29c91bca9d3126c24e943a8a13159c9d48508a9cf0ccca6b8327032a05caa72c327065201b4a6f54e380d601b419454e189463f1aa6fc2cf05a200a2a6ed0c9072d536e1a98394a9b312c47c254d782e605dc06381d0a337222c8cd54d588ee032c26654d3854e0dc2a68c2930e29533e3738714a99b0c94a65c6230d49532639083530e2d531e3559266a5774aec28354c58a7a226498a54c383860e5a433c64910cd530619d94bfa5f61c02a3cc34d059251e2a5ec1fb05a5517ea2f82d2a9774804847537d81ee4df2a5cc4a107e152de092850aa96b4edc3d354b3827252b2a58c1a502e552be09294ad85920d8419354ab85920d8419254818406489ea409226a9531b74a3254a7900652963e98376a94706bca50d49102b9527e3238672a93b080c7ea549b8a7a40eaa4cc24905b147fe1ef91fea92f1c74a105457835649daa1dc71d28754c0619793010e42515aa4ac82f0c76224aa49c1ab02ad52463bd878120061b8c34382d4a91f49844b453ff8a764ffaa46d003255d522e2cb86a4a913135c61454878a7e14ec60f548581ee501284dc1af2135520e3508324a9031a04985547f85920d74192547d8d4e0b24a3dc6bb0d4951e608e8300a8ef135c57354759fea423aa39c2c9065950f614d943ca8e3135c5fb546f8c7a200a81cc5352071402e1e4900aa8db20ec3f8546b81fe138a2cfc59f1f3d3e1e3dc8f86a8d30f14270546780960f5aa32c4d52451518e1e491d4a8c314fc60d545f857a0c92a2ec0ff22f5516e1e493bca8b31a4434985daa8af0d4c9c95249a492139aa2ac21b1a05514e29e86fea48f134c9234f9b8b161ab47cd5033867640caa28c4a723f5513e93082d8a89b1f6c85647678faa1d9c091544b8a421a92a24c0af03955106a208892a8730ccc09c9438a88f41b416c5445a006206c9e782d6a88701c40ae5441903e4bb2a1fd24925d950f60d28376a8771adc38948958a5e0ccc44a52cf87664b3a991d3230dc550e629294378d2a1be2a1ac7b905ad50ce19782c9069a0c9aa18c10122f550be021808ea85b06bc7df542b90a621543dc881f284e0b5aa14c29b04cd4f4e2f592b4a2f74ab49e943758f021f6c0d783311fce0c94092833b22f60dd4038829b04d5509e34684e4a84b08044b454238f6e1ee440f86e30d0a1392a10c3610d7e1c5aa0fd2bb09c9210629e8840a83b14f493b541b807e10ba7c9cf93115544a60a29128a7274e4c38b54198592505e1af8324a82b1aac3588c4ca8270c940cd8144a8233f4c2d4540f811209aaa06d0112061502e24884cca8131ae42f25407835e06a45105405a7621b22a01c6ff0cbe159aa00c6b30a7e2212994d32914b14ffe29e8c14a7fb0cd428853fb835e12c42b653f98e3a) (ReplayFast.packedGroup 6 0x536ab56c64f0c555aae36f8facad5312ac8ef56a786d20472b52d5b300515a8e17c82fd033e572c08e56a186a60e4a087d169021e148a943c3710c8e4a1ab4fc6a505da1792b4ec64724815a6e32785daa4e3400c93856998402489ab4bc64f19195a5636e8874ad2703340e65691895619e2b47c6471919581e2519606ad1b193ca1d5545aa8a16bab45c443117d5a26251849b22bd578e0ce95e2ad0f1af432785dcad0b15940dc56838de61bd40ba5681804e007c00c833329e1449ea1d9127128559fe29d9314acfb14ac2998144acf71bcc37b826aa5c30e8421b92e10799024601c8090acf308045594f398c2259bc79c544ba8960caab3bc64304720ca419286a101e2403c317560f80da0a4cb074d2982a605346945675830203043aa567389260fdaaa7d54f1daa3ca410d8f06aa9f553c110821d1de5553e75f821f1d6d1bfe29d8f8f2012553c37f4e5b8e420d6438b4d4587864d1a698cd3102a205346a24d319a62054c72d4dbd9b7a343a6dccdb91a0559c68838dcf803601626e0cd151b82053c6ea4dbb9b76053c6e74dbd9ba2053c6de4db99b72053c6e2566f8c1217fc2fa8c4cacdb18e48ef42e984320ba4820566b866e05d2b34d21f047d599e0cd8321229d59960f485cb0431598e90f8ffaacc31b0c30b4e2583023892b2fc3a3090a0f92b2ec6390c6a2b52b2dc0a301621322b2cc19d028541f603280631a5506ee0bf87e7037641f23f3c11f1a111d263f38748a29703448a55657807a082ab2ac3390c8656d2b29c0cd03260742b28c0d10856133496384c5092211dab27c7230b0d4276067909cac9b535c0c98172ac9700ec08552fb819a074297ac499075a0fe25c5d38705524bea52ac53d13b327640d881af133127664ec81ab14a9297e97a8b8b13ca06ac52f52f5a5ea2a740d48a24a5eb06c40d789a4a00b0a348638fae891f123c3264adf888645a256ec0ff25e92ae68029036908321043048ae290832b7456d85e72c961aec9459641157226b456f81b101fe4bc49768841155a2064572883f0e3a508429b8568ac97182c56556498d761b52b23c63515c14a3e2fd906f8c6a489a41ac54502561db441a45118c8214424b4c64912d241bc426833b10d24a3ab22c4470a4541be9c3906f196d590e02595daa37320fc45191b90acd590639184f30da558fe31986289f4b19047d2505d832201ac06a905c806f0e8401b8730a09f0654827563d82ca0512b1dc0cd0b0d58e6036828f016958de24283a307c507c611f81f10c51440e0c69102a2c33fbc8b08112ac3f587c3e9563590321fd2923d247204953fe19d94feac6708049295631867a0dc2b17c59322f9216e31b885aac5b04e43518326ac574be4aea470f8d3a1a6c09c91bb06661c3ab14c7db2605589e0618376aa6f14bca9b56258272588e1998326ac4310c4314561f8f7a5862b0ec127216d586e9808522ac330afc18953bb9fa64d1a39ac6df057e1cd239ec73d0d89463e198918e914f162c31a88a3114a229c426884f0e764eeaaced17d0472520aac5c609054618e4a5d517d8c8645f29c7c531271d430e0c390c2822b047c08a54db8e42536a8aac08b22a949d62989274a94b14bcac553838e4e4e0a7e6c1a31f99474619891d080f302ec03c519d8c82467203ac0b900e94b4e38e92d2a93314bcace4b478db62d1a82cc0e322791fbe02690588f9706043e54473809a1fba238c4730de611c208ac17f022940a601e9028a7570934a4c424fa7564092126c6e1049a093ca525499900621d43e9900329320ddab0bc2af055a02d2b02c71f0a565812b0ac63310e94b4e35b871305324b4a32cc6bd0cb21c52b09c101204958462a88582ac1f0354842560da06e582e8029024a4cf0afc07d9266ab3317c4acc501189aa03f42719011206d58261c99607851a48521acc35b06b202d2b02c54b0b05536e19794daaa7f54fcaea5603835e15a29cfc07f273d580601f805aabff01a40378476abfb01ac0378528abf71a6c34e80f4a9e70ccc035806d015202ac89794f28123031404846078d56181a2eac5d50d4957e619b81c722b957de36085e0abeb315c0ca819b02e957ce052939cabe305e40ba80e5213d57be014813529c9547e29e889aa75f547c9d742eb85d61a92af6c2bf2bc157ae0ce816e83ff07fc8434b478dba1b7c5a355e9844e443aaf3c1952b8e0742af2c06b00da0caa942c6eb02f13c4678892851d754fbe9f7823eabb701bcaed455d8aba40f4af1c1a3064d57861a08312ab3b04dcace55df850e0a34315510d80624432aeec19b2085576e1d38028822b036c08a4033806604121d9c3b3089142fe85f82fcab0f521c60c853d1865181e3039586abb30a5410c55d7893e0fcaaeac34106e5574e7ab86fd1eb557460998524ab9f1b047be86a4ab9b07ec80b55cb85fa572607786a4ab8f0294051836a9efb0b2cae34f7b9efa3d8c37e8f7aab8f0b3401444c7892a131aae2c29704313e463558f90ab873c7c7b1830d1d154cfe355933eab83067c1b5509181fe1ab484855bf811649baadec341062156ee29c8a1aab73012408555b78d7656b2adac53327d156ce07380e90d4956c607f8840ab5f029c05881d0ab5b0b3417c55ab832a0daa8aac53522a956a62978522ab4f4964847479d83b61e72ad2c341270d568e255959aab43)) (q (ReplayFast.packedGroup 6 0x5d0c67f80c1001213ac68b81a3033a342c67e828100c61d3c3f6976b07cf0fec21684231a3243446864009aeb6344cba18cff018211fcb9c8d03009e05ec05180091a16066c67e80632eda5dbc3a787ed07ce5dc61fd805caedf5db4bad8d132e8633fc0048d0b0346345c2b2847f01823454b9c8d03050609ec13a8d1b1a0a341cb8383fb08460f9c68687ed102212d43128e10aedb3454b9c8d0301465db2004d75b1a265d0c67f847f01823454b9c8d0301460a04004976d8b6e4bac68c576b81460172207c40f2ce55da605f9767ae8633fabb2cd071a2a452cb99573f8162028c20b934900b15ce6b9c973f01465d9cbb2805caecf085c0888d19085e341c11096571a015cfe05180af2e7e0862bb2c42d1a295d8e15a8d06aec3103c7e8575f89d60f9abaed0c31a090fa60058d0507d216c4911425b84b60ad2b9ec5d72e315b8eb9a8d0aa34307a4b9b842ea1c309cc13f8d071a36035c24b90ca885f033c144821900aa1b0467d974319fe0bc468c802b007a00fcb718d0905c2342cbad8d0d1a32344c201974319fe030402680cf00ba10bc20b8d0f08fe0e7c8d087eb0fda1f84ba783cd1a0a4ba4708442f9a26346421785d72e7911f606990e0874311f41d08436aeb7452c68a4fb38826373c7d9574b8cc6344aba3c6651a0d5d0e68a974b1a32452cba18d12823302cc05786fb0dfa345cba8855e801b0a2468382972e8d00260c5804d000e1d3c83d878f001a084a003c00700120462968c2130ec24b42178c17f05e15d06ba08d12ab9303b4ae442f199f606041788d0aaeb3198c68c57579a224bd4687575585c63422ba9c0cf01695d462b98d14ae9f019413e874ea19f09d413d8d07219e34128f9c3ab23e55ce6b9c8d08a3430f948d085b10b6e346c68195c52e7f006402a47fd8cde34622e7d73b018206941d1805108fa019c7dc8d072cca173c3fe874f02f606040c1817f02fa342c68b8cfb19fa11f43338d1b087214049ea814925925156199915c9f734d3468a45cf88fa0e8c3f683e50b6258dc060805100ce59942e78d1703061594275874b013e33ec40688391f723a2433380a5014e33f468d865b0a061bec2a345cf8b9e05fc0be8cfb1d1233f22e7d66500a2019c23e80c10e9a1fec3a58d15085a3fac68085cf1a1e5cfc2b1910b00ba343405180a7228e43022e7d1170b9e5152b9fc47d101a442c686920507fa12d2b32c27104e609d413c8d051a06599468d573b87fa343401f83fb00b53ee623f84b51f724812115c6671a0d07ae0f481e104ca344c23f805104823464b9f8cff01825d3c19a826d0dce1bcc0bc81eb06fa34220f5c1e91a0a01940f581d50046342c19283952e7609f40a1874d045633f2ba7c1e903c24274132574d9a020884683574ba6b63452ba4c42b00b95d1e3338d1aae8b199c68950d583264352ba1d73f2e8319bc683573f9a125cf41468fb6ae7b198c68d573b83165ce61738cfaae6f0b9c684573585c234227e0c21f0436346468086671f82344ab99c66f1a255cc68748d008b8f470cb0c431986320ce47fd45c38b8e170ab97c40b25bd5cb619c807f02f15caea69906d29793a762b28e9ca72f18f431d8ae4994b4e5c5c74ca196e20d0459a4c5d994a328422c8c5c9fcf0cc47f3572996ea040452e5727a7662842b92d72501f603fc51b5725935e04044c755d18a5e5742b91c53508dd38169028e049c235c8c70884531a255c8e22c844d1a215c8607f89fcae3f0e7c8d047ef81b61fba115d06b04555c76020810c87b301141ec571b809204321ecc3a707b15c6625083f8ae2f0e9c1eb5715a0b611ccb89c00f07c53f9e7f3819b064929f64d080ff14f95c460ce8513028d5c3e078814295bb0afc56e570d97664dbc818570b8c76200a99ac1b1266a15a2b84c03f00b13dd62018f74ae0f033c02e57058032009c1eb54278202509c80a570386825aaaa50c07329415c06256856c865b01bc036806b06520cb437b86a30a515bfe0809014adfb06a4449877f02ad370626a80fd09c534e669c8dc0adf714cc87b51d9a3b240c2b7cc4dd28f95bde12382451bb95bd619795e4ade7190c8904fa98c8a3ea2b78d00d0a155bbe34e86a10bb55bb631c9202aa7f0afca9f525d85724992729c1a901f637226dbd25d1b6d34fe69f8e5302a2370ab75d1230c595ba626b8506adcf1b7c0d794a6adcb0b24af24dbd80da01ac1648fe69a8305446a04d339a6636f2b71cd010b463432b70c0a1002a0152b6fc0ad0152157ab6ec06d00d65b6e1978328ad371af42c9969aa763180c10093b1211d522e35e948aadb3009426c91692cb2148ab6bc33104ba0a2c195819b01695a663019698aabb0ce4aae56d588b245829e6c63527993e667cc8cb6ada7147c7e356d1a196177208bc0db022d5b3e24d84a30c51551631a82a92a895b3610081fb15f95b2e1008fd6ad931a2c16956c78d4e185a7ebc6350b5e21543dc94f91fad5576b0b955ca12f425c9e954818c7a5202b62c1c70b011e4e3c985a6ad871fa43ef43d988d20f62b60c6350b1648eab5fcbad020229b2833c03f20cd5af61018a28ad7703fc53f56b98bd2304294cc63b253157f63778695015a57f42ac56b78c865ad62c9862aad670804ad356b1a486581c646560986a654f49fc8943065e1c84b0456af8646255ca665609ac12) (q (ReplayFast.packedGroup 6 0x3467e80f318b25da4683828905d216c408c4007825a341c2088d0f035a346c2de81dd013233ec0c684eb013a036408c800720f507762088d0f013233ec06c82871a0a102c88141ad825a341c04c8cfb031a104468784eb013a036414681ad002241ea096c09919f606342088d0f009a027400b97691f82346c00887550fe6345407ac3e700b5004603280671a0a1894688400d801a340c0088d070436340410f8d151fd63462008c0111a360074004828d035a5d4c0088d1b013233ec0c280630822343c026809d08f6127425184970eaa344468b8d130fe60e8c275973b07c5004607a8d072ed2004207ac0f501661044687800d1a06026467d818501b20024143828b1a0a342c0ed830d25a221bc0088d171a2a1e34bae876d1a264cf409640118822343c246809919f6061404e8063009a1d543f987530e66003468185bd04263f0400881d71a0e0f9468083fb1f7503d62088d0f091a003468185bd0132049467d818500c6013404e80d9003a002462d82cd01ea134408c87530eaa41ec39987f309d613b47e082131a2e341c00881d703ba43641f287951a26100411241198822343c04c8cfb01b2007400480b72eba02d468984950922345c4328d10801b008c00681192ed24d446834119891e170c14782950512341468581191a0d170e0068774891f1044687801d001211ec246847f1a36344c14b848981a202d2006d735001906ee38890de801b0034bae8129aeb6344a006c1bb1a323454006934d1a0d003604c8cfb0b62342c0dd8d190b96346c02684111a1e12340c2809d00c61d4c1cc80d920f6003468a84eb1a2e20ec01181191a0a04a4183823f0c865a2432680090df6199c2af85731a2504a62088d0f013233ec031818501b2027483d8d1509d6345c026875307321d343b687cb068e04a467f836d02961dc208cc4111a1e026467d8063030a036404e907b1a2a13ac68b804d0ea60e643a6876d22560c3487c814b0f960db43b88cfe801b0a3c0068d051a26046486141bb9a1604942088d0f0132007400485e709120a5c247847b08fe06ec05a448f8132104409285e709120a5c0d685d10b6233ec0c280631a1e013404e80d9004a005c00e800918b21d4c3aa809f07321fcc7ed91031a2e128c05a81bb08020f941d18d11220a1bec8838560891357ecb7785db0d3e03d221cc0a707e110460128411092612846898d1b1a2a10e41fa84152eb110e620884931a2634542508d1b07de342433190d088230094b9c83f088171d847304099813203b600b80a500a9026604c97551a150266b9b8d03009e03ac67e8063013a061c04c81ad01da11ec25084a3093a1d546878d171a221ffc281887a81db0264b9b8d0301de03b400e8c590816170c68c8009043e5db2205c099035a03ac67e97371a0603bc0768025081610442478d108823009404c84112e32343c0d680eb19fa018c04e81872e6e340c02780ed01de102c3aa87ff0746013c0048c59087214042e986a50c4612222e9c70b0ac1104604c81ad01d633f4031809d030e5cdc681804f004a03b4077840b0eaa1ffc68b85d31a22140c21c83a30821174e67e848f809e1894244c79d1a09102e2058d1709161046b8c8d0e88173164b8c8d0f08161214688440b8cb6188438586a4835b007400480b72eba02d424b8d12813303ac67e81872e6e340c04e80d9003a002468d840b016e5d7405a8d13092612546878d170b7a1bf404c8861091d0266bae8d13092a345c2488d110a06026482b88390256151c0a58563035a3f7c67f440b9a36174c0758cfd00c602740c397371a06013c24487550ffe1d4c41d80250baa345c2ec85bd0b6a343c68c92f507ea1044688840b1a26140c8608d0c8bb31bf404e848e8bab122401291191a1e5cdc68185bd009e03ac67e8063013a061c3a98733002e39841098d0503ae3f0468093611a0d122624684892ead174e36080ef01da31642c986a485eb174c2ec86a483770344689409d85ea346c2ea8d0f0376027406c801d00123164166904f0b62172c327865104f6346407784db19f6158468b910310ca1d8c68887f30c4a5d7c682840121c2344a827c1bb04e21dd6011821885eb0a1417a8d0a8bab06ecb7181bb004a0a14b9e8d1a85eb5cd40dd4283843209ee2e885d48377340c13a8d070012007413897531a06433c689827b1a0a09d468382811a160a0c68d809704e203640048c590946345ca658775209e0dac1668cff06da0df431185652b960bd40dd8cfa8eeb0a0c68d849d1a22128468783a30946345c13d8d050502342c04e80d9060e0c8467e8503238e1dd43ff8438a9970a0c32a8d1aa19f0a0c68d8009092e433a870d0e104f6340a386c70d2995441e26d95ce8823104488352d1850613ac2de92d0aef70a3405a82b90946490abbcc483050a1d3abbbc00902390bae16680ef05d55dd62508009051a5b84ba942ff8b6216dc68c842d05fd42161469084aee709fc116447388e60f8abb7c00904e209e4bb6d7531a0d5dae10e821f1a023eec683573f882e3f42004c0091a1e5cfc68a575d81825d9ab9cc4171a294416312975ca1a3441468c400980125daa0bdc3fd223d0026bad8d1308fe002467d819919fa018c0bd97391a06013c0c98cff0182067c68582810e9e1fb41f38d1480135d6c689847f2e72340c027817b1a2a) (ReplayFast.packedGroup 6 0x17cc115454d8a9a5742686c6412625342e013823f05264d5a41dc20110760b6239bc59b085d1236b8f848d0e6d34261908c609a0f00f402d4d058bfe18e4324936526ed340e3218239066209b2680c4ad0ce133fe42687b1255e16a267ec63726bd33eea198c91069a03ac911830098b70f249a34c598dd211e260bc1a901f6093a43dc6af10723052437c1a91f7d219633f867b2045218619c8172907749842d548398c6a5a623fec64504ca09bc37b862508e91fc631b95148fcf19ec95947a981fa408a3cec0ff01f629da3cacaff095a2b8a3c7c06f0936484a147c28f1afe35641218d768f1b01340288db08eeb12f40e947718c6e18d45ef47618c6a3112399cc170a7a30c22efc19d2a7517660ce90428bab1a6c35182fa8ba7571431545d18d76173e74482fa8b8b191426445c38c6a17a42c5867110d6169a2cac10125de139a276c2510f520b4a247c4d30792138223dc1a30abd11ce32182390c5d10be2219136882353bc06a964308e9102e37486e708de11dc1f4c0cb01190f9e36e8fa087cb1914adf43499d1251ca17fc299242d0bce072963c85e30cdc1cb428f851e3c4c1238eca851f09241228ebc85071ba4942425b818244e2115d36926cd084e32d849d0c5d075e034833303ad0776064825d241d076e2758e1683af021caf741ad887a04a6320915e823315dc0d6404f8ae63ef2005c7ed01e900268208218800f00242d881db0016001c683400b8252002c3fe4009801634640eb804f1a1e002c68c81dd1a0616dcbb28007809e343c0038d1b00163464b70974319fe0024006828d0232344c05a8d112eba11fc20084a30746345c1f285650fda204425a920503d700fc02a41dd809e343c0038d1b00163464b708009052e57140ed80b5092e344c0f5866f2ec5076e0058d1903af033c0689740809f002c68c80071a365dd4683804f01a25cca027c0071a365dd468384a100163464b708009016a0a5c10f8d02800f002c68c80070b6216cc687974b01a23eca003c1d71a26013c687848d001634647d88d0d07fe0e7c1f287f10e66001c68180d100163464730821f043a34146838d01050e096a003c0070636013c687848d001634640eb8d131f6234341ff839f07ca1fcc028974319fe488c682827f05e21d54bb48d072442076a003c04f0016191cb7080070bbe077401e81e10052165436085da83bb191c005804f0bbe34640ed91a12e8d076e0058d1903ae344c7d88d01009e343c2468d0d07fe0e7c1f287eb20d60344682974d03b20a2415a82412ee5013e02784931a26075e0059758809f002c68c804f2ec904b60f09656809f002c68c96e12ede5d0c67f8009019e4334ba990cb1a0a0a2c681806503b6342c027976b0302104c68982132eba1e3cbbc400b825a346c0058d0f083203b696f80998036016a005c12d1a363ee468396652eb6344cbae974319fe026467d817f009a11fc68a842d00161f9cb008feb1a1a34040eb874f0fda03b407a82ff1a05075e0328d050436340c2e59222801704b468d975b1a265d0c67f85cf1a22127404c8cfb000e002400584eb1a2e075c0318cfd201e147c2ac94552085075eba18cff013233ecbad8d132eba3ee468396651a2a10b423f817f009a1d3c3f680ed1fd6340c10d8d0080175d0c67f809919f65d6c689975d1f72341cb328d15085a11fc0bf800b03ae5c52005cfb91a0e599404c8cfb2eb6344c23f974319fe05fcbae8d15085a002c23981d787fa5804686412d9f72341cbad974482331274146975281eb11fc1fe909281db11fc02e910b00b60294686801907fa0e7c10c85b107c902761d2972e8133001cbbb40118c8609ba006c0d72109001e62c84111a1e003467e80f101e6001c246848b090a11fc68d8d171a22344c31086a50e165d4481e4007825a340c0038d170822343c0048d1500225d74bb481191a26341c0598573051a0a1c2ac8d1b1a0a16f47308e5d0455004604c8cfb002205fcbb34011813233ec68a804d013a03b468d80110e9e1fb40968d030822343c00b80f481db03b40968d030822343c04c8cfb009a02742de81dd0e9e1e3c7e082131a0e075cb9841dd8822343c0968d030b7a191c0038d17001a33f400e800900ca019c18d8d051a22126c28f80b521be189c9ec412d800e345c096828f1a0a019404e82891a0e5da404c8cfb009a0a54685818b0eaa1ffc1158753073202cc00481dd19fe0dbc0c585610df60d22115c00d19fa104468785010a3e460468841dd825a0a3c6828065013a0a246839769013233ec02682951a16062c3aa87ff0166001c68b800d19fa10446878d150aee06b47e38d110a024602096c12d0456077468d422b801a33f407980f10046316414141dd801a33f40798099004a005c00e802318b20864ae785c5085e08aa0d6c49b2da504b60038d17003a002468984950911046600e8009016e5d7405a84951a25001e0038d03025a0a5404c8cfb031a104468784eb001a33f407980f1013a036462c811920f601940338d051a22189c17986a48233008c08c412d800e340c011812d2ed2341c1448119823216c410c412d9a1604b42088d0f01b2026467d818d09d6003467e80f1013a41ec0088d1b05f61afc37e895c825b104468780d9013233ec88187630fe61d7c0038d03031a13ac026809d025a41ecba783e8825b))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc7bb83fd1ef13a7e756866f1d3d5b0e22c803107fa0e7c07a96c3079934d603080671a695d9e28d849b07655d96093955a8fc31d743f083ccaec717fc5f5575f80ca01840338d6ea5330f2494c575d89ae2db2b60d6c10ab15d6e352975789b65d5abacc53310c15d5e26c8028aeab3d6c3338f24aea319143ba47cb80ce1f2ab60c5610e3e1c5244bc0e3112d44ae31b84ad0cea191ca1d8537038915f62c381970af9396638f8d4d0b0244ac2be4e298dba5b02713c473093a45f2712c0430415388e0418d029c431b6c36f8b509a8f18ec8cc41859a8e05f40c28e269a8f351c711418b8c86166c11b862a830f061c0c2817f031639620c3ce2102fa061c7144e219c4a3882ba7c3310472418aba6c10126451176036845c9f03018c7c0570f83360c7cb87574b814602c42665461a8c23112ba4c3532e8f0cbc1925745a1760c02b52c03b2d495d0e101925aadef5bdc003574198a617a4628573d8a561524293573b8e2a581c38b573985663c8ab9bc0d7099935b603280611ad94c46390835305e1425684a8224a37f46fc9884f939f264e1a9a7c475269e11bab9ad73517d618fc58157358c7a18ec571548f96462f3410093090bde523ab99c3390662293436f8aa12e6318d4b77572f840217fc7ef57278c6e2242b8fc6bf0a963532b8ac443025119661b38658ac3f0494b0f56ef8bfe415ab71c63524fd40460d59010adb306740a3500da01a46dab69c0ff25dd5b162568678ad7710c4b59c64f22bd59467d89650ad4320fc3e981b12d424082b53ced31e4a086c78156a1a9fe15a2b0fd61f06e55a2624e8448ad0f01a4132567b85320daab3bc6370c6a2fb2b32c21924460a2413253b3a7665c9c07d8a80a4d749ac3e9563d8c6a18dc594560b8c6a415aa98c127020254c2b04c65322bd557e093955f2049293e5278101167557f63ce8101140d57ee0689748957340940d48ab8abe3031c0e552efa5de4932af7d5ef01f65aeaaf7ca0f0202268aae8c6df2565572e1548b949c5f390471785a31c6d56fe2fd9226ab3706bcaea55998d420a52ab2c1012461554e1a08b8a8b2b0f142ca5547a29611e253aca7528622f52a98d60b22095486a8a8a4701fe2642a8ac10101f6270aa88c63513f9541631386a4a9ef0a0413e8ef0a6f307cc9bc54f3829a5752a65cc0f28622a8aa61c4d70a7e13baa39d587187d518e31c9510821f164c08754558c76518a895c0d5225533ee1668cfaa8a71acca29443f887e5b62a27c3312ced512619b94c2a873180cb59539f866e4e7a986c48526190e8622683a0a81f035c87051958e4e46520bdc47f02f541d60c99074a71f164cb435351815257f2303c6fb0c0d00860109350a58714c49614d0f8e464e3a0afc15f1a1d41f6030907c829306640a4455d893615729c8c3332bdd4e2636e9564a6d31ae49c847cb817e1f2a9b3c63b2a614d8631e9546a30b18f48c242578c7a095a9a8c01529e54d1e2979438a5871c9c961407d80fa4e22891c2090416078cb3d45df8a3e177a1c1c19b23f10de61bc83830df140ee1ff971e8bd7162c2f59122899f133c81d445189aa224ca54882f08a2141299ec4a708625c8a99bc6ad2b314cd60d79336a63b0a6c2538678a627162c24785e927b6316a97fc53d25fd4c3e1549334a5f30aa4a5352df900612c441f92412a0a159a28ec6a30d36532428e8c8ea5a3162c2c79500a55f192492043938e420e4a942c6450646503ca6f52618bd618f43635123a2463fc292cc60d25191f360cb87cc9a0318dc680521786065822909c649114e4bf2907c6b3068242ac97c9018a40b14c487b5201824e54828fed2010d89471e07b9552a34357c413751958a665b128c0c645235d44e631c8874a257125c17f5123a7b6169a88dc54b2875441e31c94f6a20b04040ab51038406494a87cc5a924c24212870c49709993e562a9865527c134160398f9504b10be61518d04821f193c8af86310c862492083c6bf05f25a9c17e40418886043c26d8107009201048ce50d18c5e18a4867c2930cb5170e32485c2a19701241eb50c381a60742849c7d32155421615f82d6a107513c65b507b8402513c8f1429585f60bf414a800887270e4c38b506b86a60e4ca645069895a566a82bc201206d1d26390832f2d410f2e01883cb0e9201da81bc8790dc621443dc9036a09f18f41019224a06f5b242d44ee5885e1a7c56f4d59a4b245e2246c05109191c0e1a087028b0b378c74a8d591c623b94774844f22c1042e2c286ed206e0a640d18711209e415c834833702f2039425190df0a3e448c085909f00324e7c8ca4585a06e0a640d18711209e415c834833709460d34630847b0e4e444c36085850d4a0b6c067839aa0d30a640d18711209e415c251836b0272158282bc1752cd64c3a827c52f0a664b2281bc71103460a64251912523f201ac897966b24aa14bc8414a5381f603fc5294fdf857e4c721c9c721072a0e4cb0387149f8301249f883d69f7301c41228f109f670ebc1f84f13803241a253ec0a52891283653e810101f6283275ec0452235398639392b89cbb03349534db189221122228c44d08a2226a6bfc48723f9346e0ba804102e53466023804302ed345e43a86830b4d345632193fc9a2746fc81b4d1181ca0512687c0e5032205124bec53b12f917ceac38c4a8457) (ReplayFast.packedGroup 6 0x2c7631a86c68e13002c67886370c1e08ac1e9800b19b6388c1e48f1b14863a043888f61061a2ee218ac227062a3dc438486a70e3a1adc4a193f9243e195c30e86230a6e08fc37c86a506720af44a5c94b17362c5c5ce976914c1252e0058cf10c6e2c744a58baf09aa0f2466e800b24022c8266ec00b2785252e0058a6514c629acb9384d312952c7658e8a688e130c547b8800b0e1233745d08acb173a2e7c356926099bb0c543848cdd1ee31af432794cf2d65337631b800b0456339466e8e23975a2eac67ac6ad0d8d33761e48ad68c9b51b43264ad780164f0c7ea820315ad2ee67148b208e13089c66e8bb919ba190cb59800b19e2190cb5982270e11337632196b304563374649cba1173a2e7c31a8c9299bb190cb59800b19ba33c65dd8ba5177a55c49e14cdd8c865acc67886370c1e08ac1e98cdd19c933c6005973306724cdc5354cdd8c865acc0058cdd19d32eb46498baa99bb190c1e48cdd14861be438386290b123f4c62d4ce58c6e336e1158bc9178e324e3568318976f1134b4e431980161b1a18ac22706760c6418a86a70d6e598c32196b3176e2ee65cd8b172ed22e725dbc63717722eec5db8ba4977318dc58e8baf176f0f240058891278641dc8878b20963b18dc9c08b1e862b0c64148833b044e002c18a8bb9047e07bc6498b1d176d324ea4586ed2d652c76148823f0b3607bc115860f192618a43768b1c99271c443868c9319ca140c67b4bb986760c5400586432d661c245dbcbbb174a2ef41e493c28e1318dc3848bafa7022c62384c63700161354080945b04562f245e386ad0e110c560058b9b162e2e74093863506290c6614883190dda190c58ec6bf2cd1290e7b88f690a063a02384c73d17910c6614883d3063208fc0f881ef0e22193c38686a716390c6619d8227001608dc38486a70e3a1be418c8a4314c2443c83b97268e130f4c38486930c521c443278b1d8456183c6728c9319ee33742818bbb2ae22e92384c2370676089c5d7870922be002c58e8b9b17422c5c5cb8b9f173a135415f86ad2dc52c760058637112241dc8878b1f16322c749c48b22975f002c37c83192e6629a45328635253927d611c948308e5232e199962d29490ac6aef82b0917f22fc1908ade917f1904221842f0c5a164c8894749a3465a2c34f8cda80171b6c0058687175e2edca1f89f48e17128c2af400b91962ee42a5853700161c2cbcf86e119d21d244a1944f0c9e22fc5aa8a6317522e9c5668bab2c0617a41019225107d22fe00587491286193c465979f19d22ee42aa85530d6e1c747da88be99ab21a4a3148bf8d0e1a1466a88bf14d533a65dc94b32f3d336e2968443085e599c29348cb8016525cbcf48bfaf3e1a1c4658a6514d222fc05a9253262628cc0f98e2314c13356080924a917f1a1c53494db24a5217e5d695731791002e45f84f517721b6c67885b10d7a164c3278d0d19ea0f4c2628cdb19d2120c3a4871519aa1b9c142915f0c9a3f4442f800b19c133c6115860f19e1565ebab964500514d1e295854b0d3e1a64291862120d522fe5dc871f0a965084bcf47198c3a1c6244ac8bf268e187c44a552f840627c2a6dc20314d14e2e2a592571cb241aa8f8c64f2c5d41ae2a591f09f8f14b483c4fb586c6195c38a4c8fa15a54bca314bb98dba1a1c5d88ba5287e27b23a4c3612f3d1c2ebcf867b0dc21b74390832f06a65b74bd2870b0a9615442a797ad177e1afc38a86470c9e195c5de80b50be247f40e4938a8e171b743a497ad177e2ee4bd285372f3e19ec7da869d0d321c2c64785df0c523fd432095969f6b1b743a497ad177e5e94bcf8353065e1c8433d86e10e2a191c32784a3177a17c48fe829b1f8e0e5a3a4d7a52f3e154c3a483031f691d261a996dd20d61d24a6d869d242a08ecba44fb5af3e0d4cbd5872109fa33c43078fb526315eb6bcf921786a65b7490b57abaf3e0d4cbd587210d7a4c62bd5c22b0bce13dc4c257a98bea17fc5e357a782022982bd2d79f0e425082b0dd4c90d3614acb0d52b78c9e4adabd1c4f711415e862a5871f0b015e7e36f8687137e2c6ca1f8b18a05740ac2b651bb912a46ec11a9756af3b164c327862b0dce4ada7d1c6dd1f455e6e19081469fcf190cba7823908e618b43508fe700194d4e0699352ab93572408e57998b26190c3188925281125a62f48968af2f3d1478185bd1eb55e56321862aaf271824936579189e640b2bc7d3db26e54c5e1999316af170384bc543e388fe0f8abc6c50108915e2e280812aaf131aecb2056c9909a1ec4b6491e2af0f0ce404597858c8a09ba91cc81d0c6a17a491c552b8e3e54aabc1c58b2a5216a22cfc59f24514eee31d858b277548e62c59238aa0f162ca83578187725dfe2538ff8aefb164c32793d8aef3162c2f485a6ab3f070cacf5777847a0caaa8bc0492a2d5dd616491c086471a941919668a0d70cbc1a994e320d55dce314862f052659a2bb7cebf0da23b1aa11d42305aa1a1c34693bca50318dc9404db7a68a14d437a84789a4f349c6db4d4b9a9605440a78dd29a97001c0a68d4aaedb2a3c542853f15395dae3758172aed318d49c0c127233134fe03593809a4f34fc0a9814d1a4d3ac67588da922c638629b6cd5319a13de637386289aa717fc9b6443980e6001a206c2431aa50e961d2840d08713dd61ff8f749eef)) (q (ReplayFast.packedGroup 6 0x15dc9a683908b7f26ac4ca952f0202493c84245bb858a0c0c18845a993e24bc45d94253acba2c7c5558641137e03fc101907b05b2420c2c487b516420a8c0b8864f04a6089c315458f86220b1404a86a70c8a0cd490283032f450ed6005899501fe408a188c311067b1c245d4431186220cf42ff83b4887303fc4f8433d8bfe2c7a188c2c5012a0c6421c833d17762d6456882030c6a002ca9188790c8e1904188433d89aa0cf4b2e800b0dc61ee4984458d8c825aca19ed65d00162d6c56a85bb2a462244218864720ee250c19d833d221d10e6353871d00163ea421c8bbb14ce18d4ab244398d4e1c747d4870916b629a44f881a92a610cf611386410c590c660059731163d0c4e19d96ec858b0bb46a982c50016582a162c2c517762f24646864f178e42444f842c5858a0bb61768ba8862305c442886351efe16a411385890c550bb641c8bac858f1914045826c858b025416282c7061e2efa163c095058a18d426a8095058a0b1c320800b0d7e1b8c3e282ed061e2f342c996b30c9e18ac21882271f4614dc38d833b221d0c3e00593c885db16c4176948e858f002c9e48b22858b2eec58f8bc916b60b145e382c72cba354c32096b30862135418785370a0a4f2c415430f8c9e1afc38d833b057e0c4436542c78c825acc21e84310c9e164c31586bf09aa002c1878fa3204652a409281270a6e03dc1dc8a69256e1c6c29a86eb06d247e4a778172858b2eec58f86bf1792135449489270896002c2f886ad058e1cf436286c701ee2204b2e8639103220a416293410c9600d497085050a1614dc09281270e2629a437486eb011605da163cbc90d5a2c7c5dd8929124e112c0058647063218e4162c6ad09aa1cf43628881110e1ef440c8857268200d4162868b0b1e16341e692d10fca03743d08313062e0cf411642c590ee16fc16382c5073e5402188c88111161ef43ed831306220dc4093822705364a4c53442ed8016425a04ac09505da10e42f58b9d173e18d42f4800b20ad17ae3188637012a0bb421c8865079217ac5de977910a6207c2478bb08bd717ac432c637012a0bb421c81251776002c4488fa12952402429b917128765ea45db44398d6e1a9cb46859318c206748fa86a485db2194176430f8c9e164c4488fa1201214dc8b892b708623de2176c22b192608ac31b8ce90c6e33941e4800b19ba51945de4095812a1a5434d869f0d460bb438e830f08725a3432796b3021e5e641d7849f26d118c65d486370c610bb617688658c2e21924a5d455278d2196b4d938f0af2043a176c00b04562ebc115863705da33a2187c69b07665d9c89a42ed812a18dc2688ce50792002c9144095812a1bcc18784390b265acc2bc82ec887310e45ce87098c6a18c221cc63708722ea4318c00b2ddd10e621c83c90c6e18c45de977910a6207c7f88bb08c6310e42f5c3c90c6e52a221ccb1f076b2eecb6989f0862b0d5c1c9430f812a1bbc37486f3061e1af42c9864f2d661c542bc969e861f002c1158baf0456025431b8ce90c6e183c11583d3001633941e48e81062a0f242f5812719ba0c3a18ad3c317790c3e5358533098a2f0c2568f6c812b002c18784310af20c54353871d0d6e53a422483b50d4a0af4176809517362c5c5cb8b9d173e135431a85e90b1610e456585bb16a62c6c37c833714c2080c08090f88b77548ca968fa288732e745cf858b0c6a2e6c5cb84d50d4e002c32186f9067229847cf810110c90bb635386b70d4a193ca0482ed1285025631b94e908920ed400d80270e3a1a9c4a58439174a2c645d48bab0bd2162c2dd8acd012a186c4a1833b041a32345aa420d80165bb204acacd1752002c31586f90c8e548c5aa833714c602541068073024e497a2ddc6a70c861be419c85ba887318dc005843917762ef4ab88fd32ef110e621c83c909aa18dc38e8ad70d4e190c37c83390c6110e626a863729d2112400d80250e3a1a9c5218ad50e122d6c21c8b1b8c36323221ccad50df20cdc534936f021a025421c4a438d4e002c32186f906724dbc811494ba9d21124013871d0d4e089c312861f128650ec37c8ffb0a6e0ce44a54315861e15e418a8ba1173a17ec31a83190d5a290c5cf4315861e15e418a8a438c2e5a6a326c33507350c560058cf1045618dc0058e230c6e33941e494a8861f0c54219830f0e3a19345218acb173e2e7431c8b98948710cc38e864d001633c431b843314862c6c5668bab1733002c43c885126ed2c6e31b83c90016519256bd7a915ad290e31b8ba909aa002c449881f28d627c23c9c65528751c26bd4800b246a200c4348893103e1354a318647287614dc5d98fa3089a3fc2326c6a70016190c31786f90b120ce42dd8b9b162e2e5c5ce8b9f1732135431a82bf0d6a49fa2ddc6370b762eec5d28bb12ae2134c31845bb8c6e002c2dd864d16322eac5d19727057e135c9cc464d89aa0f24318c00b19ba29ac08093bc8b77002c58f8ba9178e2ecc26a82bf27e50c3e18a843300161c24115830f17422b2c5cf863919e90c3e21983d300160c3c67844338b26193c318430f8c6e002c115860f19ca388c37d800b09aa0f2478d8a431d023da421985eb061a0c3c7b087110c623dcc2c4859904fe1e4caeb8f670b761934b2f45eb87922c8c59085eb16351c2600586432d6618b41158709175f2e845ce8b9f0d5a) (q (ReplayFast.packedGroup 6 0x27ae38f89ea95a318dcb4a4acf8a9211142914acd9d120c0210bc2172bed2b2e251955c8cbb14f48dc865d10052ade36d889e80fb01f47be465d8cd21974a624aab8a7a4cfa536c3312b3929ae1f28f9d00965c5a533c35129e1168629a85a094cb14c42c34a63888e18a2530c33914a3022c29a817494871c9c0e382f0946718d49af42c58a6a0b124f9c6510ca602d224cc65125ba12648af49ed86a60cbc35f9243191a5abc6484827904e142a4f5ce590e25274e1548c168e371af4327871a937f029c05881ca935718dc31a8b9c932b04c4b0b492b8e420e04b9d49298b1641ea493c28d072d2256aee90430aa23532437c71729c21c523d9c33305920d84aba956d2ab11ea698e8f9c8b1b07cc1dac0f706290d6e35b8e5928750c66221858c862b2624a1e9786858f0ce416342eda1ce099a115ce892c990256176822b242e0252187c1ab260d0bb618782ec86230d6c35f9433248633ec2a88144861f02541158311062a002c18c830f176a27cc536863509a61ea218ac353065e1c847d286410d2e1a44ba3957529921c5422e81c32892035c04090391f824d12188c3b509fe0c44187c30f06290ed604a822b06b60ed43d986171aa613ec084886f0202387a437ca6d14ca299c4ca86af27cd1ece3908fa50c2e16fe6a984fb19dd0ed61da80950456185c6a985bf07a613ec0848f6f1c3e0f24bd345bf86a65b740e393110a66071c39084fb232a161c646855100190ed604a822b06b62f245d98bbb0d5e4f9c4f8435b8a96586a19ec63d06b508ae19e800b04562d6c31a83b504562d6c2df871d0d4e02540058fa516a60f249bf422b8e121ecc115809500162f04534936f035e21bc3bd8875220a59740928331295921be40d9031176521960d7930290bf4c6c976422b8b7e1c241154631866218c2115c71d0d4e025411586330c6e59748d785311739214e0d483768f6716fc3d987090d4e025438e8fa500162f045ce86371126200c42188690b391ece2df809506661eccada47e58a9622523d9c361295618744a147a18792279a39ed0f322f9192e31b91fa862313141e98ba110be0c445e24631847252aa2dfc70906310d6e101974c86332f2418ad45d13e1094e8da906a812b025419e420d835203ec3d94095812a0834129831906b60c5429685a90d6e002cb2e85bf1fe6179c3188875108a206c7ca864b0e7a0ee4941473d8c82110c29694d51ff1192e5199395159d18c6106809504a614b418c85a92cba0c54005887510365c322dfc20d06060c6218ac20d012a094c18c833706b61adc18188a11fe649e418a435ba4ae0d6a1dac893103e2944080903116ad0c6618c800b0c6218d437187b90b7e0ed4b098a64876b002c31a86e30f72134cb0983b48c6316fc18c936f248e2eca2dfc20d0e3a1a9c1298fa906320254b2e86310b7e1a9c7d48ab700165d0a2dfc5bf041a0c64129871d0d4e3ea4b2e80950c621cf429b85ff0016200c41f88690c960cec4a186472a4619cc569836f0ad11cf69fc833b0c970aa4b5546318e3a1a9c7d4965d00162d6c56a92351126129c40f8bb3239a3fc22f8c4430a4d16fe106809504a60c642df85ff0c6a1adc2a58d4d0676002c2f8863116ae27ac4378a648c631adc2a58d4d0676446c32384d3001649042539605034a3efc4e987a914a117c635b854b1a9a0cec38e86a700163ea42f88b572dda2b3a2f8c6352236002c269864724825e0491445bf8d6e152c6a6833b0e3a1a9c0058b5b176627c42df84d30f5229a47d48ad5054e0dc456e87d28b7712b431b889a8b3f453c29342538e12094c5d4459d855244aa129cb9d0c6e08ae0058bb3288227c2106c319012a002c11582530b762eb431a820d248614dc2a58bc5176a134c4019229107e0ee4bbf8566861319147f1420d8c6a2eb40058b5d0b3e2f144018875107e206c1068537176a159cbc08ff0841b18d45d68bc50d7e17c456c8bb506121ad45e6864f0e360cec10643098d7e002c106863510ea206c7f884d30dc61eb419d871b0c8e548c2ce85a306123dfa2f8cbb500162eb443a881b20623fc407b83b92d7e26247ce81a528a1168604589891f3a455482e81768b3f152c5ae86351256002c40187d30d7e41ac6a6833b05320da425c93eb2c0916762cf859d0b4221222f5c371044e0a6c94945bb861e08aa129c22b0016094c9e48bac84a708ac187863500162e8443a881b091e2ed2115c5bb17922ea404a85eb178250c453482530c66597419c808b08865acc5d9822b09a645ca2f5c0950b7614b435f84fb271516fe38f854b0a5a597422193472346149c217869b1f56599c6a645bb973a18dc129cbc90016094a2d4c64527f90d6e29686b70a964b4c9fc92c306b6396c25c94e92e7a4e0c8a7458f879218d48ea883f10d20714a968d00862312b47b542c58672022c8aa8177086252da129d29d1765025604a82c50622094c58c8ba913d218d45d2800b0b1e5d0c566458f8e3a1a9c00583350c8a3ea49028a63174e03ec0d58d128a230cdc29a851084a7163c04a82530b5216ec56889ed057e03fc10182d70f6a21440b88cb7177a478c8838589044e1904b5645bb812a0b14188858f04a616a4b2e84d50b7617ac2f885bf076a40446e080fd15a6208415f8203286917c67f988a10d6e0cdc93d83148bd722847f983572486) (ReplayFast.packedGroup 6 0x110c68690d11eca125c9a7545ba44608541765455a446544aa17c6bf285d51469f68478a4bb49748794471a1de57ec238525d81424972a1ad10b286950f605080ab24b950d637b86f521de551a1b3c57309720d9c6a6542f86d2046c180540ba1de43a4135540989f2506aa03ca73099e27f29ebc2a927ad4ffe21e80b4a7e7559c12851fd8c7247f29f5c6570caa02d29f3c5f5188d43f62ff8c0c84bf010c12f410f8d7a193c95b8715021e43f29ecc63717c54f5e1518ac6a79718dc31a8b64a78f17fc5a5410f8c9e164c1f7849b021e4f62383c4430a5a2b7c293869f0e0e34329ddc3c927754f0e8649752a77b310c55081af171d4eb636e86df156147f615191fc8b4f17f42d3531d8c6a4c729ccc6392a454e5e36e86df138d4e3e25c8fc89fb34b3c23b440b8dce102caff8fd8a717555443a4059814201629c1cca518a14e06612903118194dfe4498879103e21442d686890b1613946084dbb8d7e0bec85d87169a6334c46dd8006a68f065438b52138c5618b42cc8448828f051c0cd819d0e2d279e90989e69bb75bdc6ed5217a42e0c9a988d3972621298e8ea806d21e6298c0144a3b836228ea9a0c609256517062c585c0a67f128c86853378c6a18e45595329884e10847fc531d8c722bf238cc71906494c6e3209204947706a451d52838c7218d4561502b8c761b8a54dc1b1205529769418a5d03622a6a988cbed0c7e2c1261fc6db0dba30fa52ec9e325062972968c1a9191d15362a680b48bbb164c8fb89250bb946ae39491ab02e94a760448028a4fb18e431a8b0293d349f44d147a193d21e844f84e478b36391a853cba30b3d3f6696780289eef18e431a89b4975f45145d74f75a81611da723d0f31c8e01b48ea44d9827214bc26c84470a513daead790a69a171664685924e9ecb0294053865a9c8f43cc311861901563f6239fc6db0e7d1cce3998e4698031b6c36e8c0087d73ddc7ba8f6b08023d921d6c3ad07d64342943c641226e08fc31446038c065d02942c4bd0c82074a941c1ab03522e2293fc6370c6a2faa93eca23035e278a93dc7230dad49e631b9510a4c3172c315525f8dba1b7c5a2525b8dba1b7c5a050b5a16a30e244fc649113d3f662cc91d51fb2196a927c441226d48d624d862ca43f02440ba4c3d8dbe2d32615c6390c6e591a399c733187a14e46154e478e6631222f9d5870be651cc29c8c2c9c233cdc786821b1dd1381672383fd1c95380e7088e051c0527be01283d693cf279c25689eea42f3a2417b5213896212ac4fd5207a40e16d42db8f48a40f3bf42d98f08a403084c315423f852608fa8fdd1d51f5e084c2cc8fd8a3ab18ac316806f21e517362e68fb2a39f029405781cca39b309461b853f18a146ee068805c8997286460f81ab1515035606a84caa37314f47ca44e78956139a2d3c87910a20f142d386892451139e1e080fd080a58d4273457d8afa57c28dac3612e3d465635f906aa2fb57b4a799024a2d318ec9af514f895a3e1289ac6c51a2f2204441884d1a2d44ae29597a0a2371a2427251198dbe1b1a889d24d2682441607b82c4a1f301b4034826ca1cf0ee48734f67aaf63d9a873c1f30f51425e19c808b22e542464fe8ad114392b060d58ac0957b0a8c55e5085931241b6bc39353058d408e5688b40a0234af46e54f6d80ba4b1c958954294a74eb452989d69cb33e74aed83e48f531ea4bc3413b9eda501c9948b84803b007409d432d865a39627fed27d23753f4e19a959e9f831acca614f958d623e527b9c0c11ee53ee60cd979a93eb0cc44fa43a987523f2a21fc52d087d2f2e04a8bca976b1c7c5da4d3580c634d27dac3212d5d3e8636f92008ba30c0c2e84d138dbe344a208c081082101062968040863b0c7494248a780d25b5a41ac5ff114d06260c488349f2b17fc9094f7985363ee212dc18304b53dce0c19684806f019c01b4f718dbe496a7b7d4e329e13db652c899f03622a624fbc3c5078627da7b4c88b0fb6221c39d82a7250e518a1b2c36506c6481a7b3d75d16d53d868668324858b0ee41624f1b866605e215dc6e70dd6099a12fc25f05753af626b853f24012eb69ff8bac9d0304d40144e558342067c38b4db9827e36e429386a32bc536e609f852882770cc4012801729e25394118813b01693506af58558983b36e46948d411ca91cce399853b1839396619994df2ad9299e1978a669c4b0f245b44bb99772099a711d0df0b0537060848006827b5d5c09e91689a0b5c6488c8712982f488c60b4cfb810611d267ad61703920cd41cb4cf181de0bea674c043008e05e2672d04b0601337629987271ff9336ebab8522992703a4adc4c1784320a2413345d3a446174a5e2c6df16752f0e97a8470977b066cb3d4bb9a85e09aa5dbc53918912ed635f83690aa21c5a5d8c10120452ebe5d1934e975714ac37c46038c062eaa2eac5d500112eb6a308c2e975717dc6274ba5837a0e520f8c1f10c592e8e051950a97431b0c27e4b9f85362d725ced1cf11452e6e29186ef0d4912961f784a485eb0fb426e82f497330d9c05a4b9786ba0d7c05a4b5d84ce38941354b598a7a2bca5abc46f1d7a11d2591d11d04b12c860d180b49637490c2518c8c9633128c14680b4962f0b241a693d728652b760f9948495b3135caaf43cf879e11ba56bc63f1a092b4e843906d2155)))) (q (q (ReplayFast.packedGroup 6 0x5a1aa45c03f07ad432e1eb90cb2aad4e3629a8087271951b604583390a6a2624a458174990b14d40438c84a86f27cc0d64fc98c823f2431491370102117299fc135065541b699f86289f57022c19c86410a6a41b41639787131205d411982372276039415c926f259a11e2385c7070e153e9e09a91d48e170ccca0f869f0e151c1e320853506661c1ca1b941e8e0f04e438348bf8a5e526445f44bf897e40e21f6c875291a50421d6c3ed07592b2e29a8645247e0cdc39093a306121a5c5658fa71f56022c4c4966b01ca530ca368396a9875774686871123452b2e390833706a655d4a6894c915961c52a45c0e52b7151b69d187170e2a067414690d92086147c23a4995932a5d3aa17d35723ee08f401453ff93e64ffaa0fc44329494ffe32091f70c5208ec9ff470b8a6a110c686968b1b721c2aa0bc0e322994e9601393a4a723563c1a851c7a04a471cb0c4cfb99f64e4295ac20906213e667cc92b4a80f049c91745ab877216aa6b1cd630b7a36727b7c63d04063e5a1b2c641066208e46818089010633d403494df1ede505c1b293eb087a18b29d6c1f323fd4e7e04483d699f708f47b7443f8b2619042968749249e110c21f9609025210bc11b8029027a27cc9f68cfaa70b1b74a3651198c8a14c478e8fe10d2e1a4c88c53219006489410193aca52b08c405a524f81120f448ce51b58c8e58ba8a7d67f29864a523a4c44308e627d434f8748a23308e48c78e2723960d4281fc6db20fd3da6a408aae9a03191c11391f6973314f45414ae584720dd2519cae5146653c45394ae5862228cc57286090c6e3da43ea8d010d5e1b1436386df110e1cec88c903f1732300a88cca9914963fd48a78a3c9ed3182488c4d0194662a1ca188bf295cb28cc92786090c6e1f549c293210d5e1b1436386dd0dbe340438f86bf15ca496c7fa8f6915f12b963048a33236a2b92990c60926414e16304935f150e2a8c35786c70dba1b7c54891b514954c860ef92ff82022fca927c609062228cc88cca5927a22dc261ec6db18793fd616491fe9a034d7c6808c0e95b71c7c56d4b99835e538256dcbb50d7e4fac38992d90a9e2e6253ac3c909c91f563e987d5270a200a519d1190c1228cc53a8ff505920d848c78ada9feb44649274adb98563fd4a4081df02022b6a927c6090c6a493c0ef8101164a1b7c36386af179d493eae88a44a3ff463c81991d0a2db040416c85a5283d28ce3048a32a26b164cae751198c765a6233ed1350cfa19ec91d50918db621d27fad48114693ed62c591fe93ef27f450583c113e11e864fb87a09a0304040efc1df0cf61a1c990485f81fe217a67fc71f2c2104f600b813c8b430ce42d04cfd859a50ba67ac599249d1976359865c92d318d44b440a1814233d2246c3ff0919104629a8410827b02a409e49ed93da50ca45fc5272b2d1d2645f8748926b18d4b9747e78d664bfa2a6c14b2bf90c76035831c8623153464687e7051a2c6c3048311066e24d43218cfd2d6206f48b6806d04d933f6646828d0e420d5c58d9243248a55740ce820f226605ba49ac54d0fce323414690448fcf1534304831106ae1c84a248c8d05e206f4b7093ea862320e42a68c8d0c8e0c4449a959319fa1f9c36286c7110e1b7c39d8b491a022ca267ed2430a6e4f6431b9406926b490c29b8b1b191a0d5c3908bb52e3e33f449a925b0d8e19fc357887b167a3e845434935926a522a67ecdbd192233d422e4a898472513c9c94311862230acb4c43118a9a0c446468cff1856191c67e867b151221e47b8873b2d9a07ec6808ae099fb1b0c67e864f0c2133f6615911919f933fe9218c8d0d7e1b0c1978c9128663ed408492bd09f231ea544cab310db0a8c43643118a9a0c445444cfd956607ec6569182951330ac1ab971f163a496c54443118a9a0d4c1888b1d8c9e54aa572ca4b27a22cd22a6c60910721532555c6df279115362a68ae52cee2aac45394ca955757445a6454d8d561b6c58e854d0d561b6c67f8cfd26be2f64355853d1556197c7fa4cffa7b2460a453c64323a2340c9cf8069010a26541a88e270d4243cc09a91c08a9b229c2a6863522d2538c84788812872080467f89c08a9b53bc847888315ca190cac8939f0d2a536c156854d26be424431b8acfa8ba2f422a6d2550a662b3c2a654db8c86536a453cae529de4954ac886970d26229aa77ca3329dd53ce2398e27089153c6a188bd0a9df33f453993d117a15396b098bd0a9c750e459248a78c864e7c8e88d031c4e229c4ca54e18d9622244219700932b08e44fa96db14da12744ca54db866a533e877826ea623185c6684ae5a99e4c44304948115c94c46a679311160a07ec8cd54d58d0221a43d894bca99f1824a674ae595ca252c5784cff81fe33faa67cc2b26bd51be95e972528de2202a62c299072d149e035806f0a4d516e19b92f2a5030ccca554cdbabb6336a7f2cfe508b92b361648acd064d305ea2d8c1688b74a0422d94c38c8e5882a42c3051eb12a2636386af0d5a2a24a428bf4a96f1a7cacc5497992250cc91193d505ed523ead690bb05ed085610a9200a9171c9c1ab8c8d16362ed467a93ea87270d5c35f8392a7a3040495693d10d89521608081dea90718dcb625473819e09baa36c6df1491167e2218d0d0a5a11cc86884a30162167aa32c6f704dd4e1633d9384a8c3) (ReplayFast.packedGroup 6 0x75c0e18fcb26890e36648862505925bd4a19834d065e174437c878d21be0e323c6c0a701465d4ca24438d8412028c688838d0c121e346578ca9193e319437e93b28f1b0e349aa85190db6423ca378c708a3308049e88c0e871b0824af7838c827f164c36082c92b2650cc2e89569027e110c29086a5041228cc252d5ef02120e3663281cd8402588209fc6c12866050409f851928f20b24b7a8c912ad2255c34a85930a2e08ecac9834d065e174418381092b92173c0e686e70e4e0e341c7915f09f2175c25295ef2a565a6495e44a59c3a384c6ea8e011be61e34706848b0f95073637c861d0f2a0334b1c81cd00ba12ec2524795a7860e5a28cd433027e1b0416485932ad2145c648823b2dea564c1a6832f0ba2148c35286ed0dca08248af89f3021203341cb81dd21b211d451995ef18ca31d463b80072c42113cac14517a8660b2482285130a2e14643ca86c10b262e6a3cac6ef2b264114ab489ed0a560cbc3748fc70ba21844b378209021228ccaf78de319061e54b1050458dd20d3419794332c56058c1cb8c910476564c822562bab26324411d9045065e0d34a1995930dd24e840a280171f860e5a9d0d0c5274158860fd8b02a31346248d355258c7254927c3c6e31f0e1b1aad8c1b12b61586e07f96a128ab1ec440c945487270c0c1c95611ac561c0a8b6c8190f6245b4401560b865e2b32b04c0fb03565832a2ac2d50d1a51aa566c2c928aa2b32b01c33b29e12ece0059731176553ce9d294f2abfb080456954d58c7a17fca924cd5a09e33528fec63923fa5354a925175adda45d47cb55f18402441c3d3c7a720062114a5e95ed8d16478aaf5c2a905462b0a02cc01500b1578e3ed87b90f8a45f2aefc331047244a2637c6bb06090ba636d93b318dd0b7629e920e83cb1a940f280f12c8509ee14b82e905ba09ea62cc6e718b1575e2ff813aab7356e40bc55d1ad9a06c4ae7c20103f62b0aadcc175284f0394b25541f8dee1bcc136826f050e4dc29c5d35503565b328a8c4252c0142d637586e705664294866826c9f9307ec5764db980d201bc23a4bada16a2eb46134d018c6a4e2a544c3310e420d4c4ca8a888b3f14b4320859f28c121b64368d011f2d2e768e086a108e52b4e1548ad28fe322ac38147e5834a57523f0c71f0fc915c6199852f0c82110ca0f968b1b721a5434f85711f9113be26987f087c30f24a13411389a61ac429e9453173a422445188a5115220644118843206213bc2b4803502260f843f050478c165a422e9cfd12ce6411c2374215a44608542e947eb81ea1fac3a1915103fa5b0aad6c31f23e91d6e3ad87e909d6122cb89932eab3f543c0f250b5975a42d2acec2a3055226a2accc195032e4fe29ced5af1eca4e7432d559785520a8c55d4d05875e3412ac7c9d91425561e119826c957b0aa455e50c78166431aabec05d2bf60334b27554382f2550c0bb557ba18602bc85149ef802e27ba647c649191d55d69678448a8e743bca39805caae70174ab8c0d12c75373e145894287eb0fdc1fa80a71b9d49ee35d927aaadb1bac374828302ee064497d5539958654e457e55678d7e0d5ca479242aacb5af44dc55599dfa122c78255559bf637dc1fe8df8aa8f4ecc3248a0ca8eb315c858826aa45b31449c197651695219e4338c50a343310c6268c51184a49f4a774e5f84da4d4c1374dbf867246826a5c5370b7534ceb8483ea9a6334c469983fd1a96397c6a5922d1b7d4aa6aec95c51285493691195d906492e6629d8b98a03f14ec80f924c8cbf1b6cabe92a90cbe51d28ebc52d0b51407680e91d6aa870644861501da03a4932433c86718855056353954299e333c43524867a82a2fac612927f189a12b429e8866a8db51b47ce55438e3a3ea236ac6bb0e461b52a99c6dd0a7216eaa98c51b0ab14cf626a86dd2952226c7d183b926790e4e19b839290db18e4436552f8a7a236e2b388db25f954b636d86dd18712a160d48a84aa5718e4b9245cf8592173c19352618b2624949305497a92e08629d7d3af1545525ea878008a75f040460751fbabbe47ea9d4cc1102022a929bfd0b7275254ca58bd4970d822c5a957cf9d07ca0ee421893ae9f4314dc7d0523ba4521a2491d504d866a0e4a4bac53d0d661b6ca0e89751109412e85f904d20960bec057811c9eeb3dd42624fe982a609622eac6bb0d4e175417b4de9800e5bdc1248de89b77008c1658dba8457223c11547958c6a3fa4ac285e90f2a080c9578b089fd318d41f6937f2d720f247f45523941e301c0d58a7e8ba30b241a685d12865547e57f89b9035628faa89c6e70dea0e6aa88c60720312e9658d855924850d5619b83551749169e2d383c528d1542e35d86a70d3e1a8cb5145a78c6a169a5e2c6db1789540636d951e973b2e74a2954f18592463a957c6db255d53be35a864929dd51a63418685001651a42fe978ea9df14f439f479583fa1e52a71cbf10792304aa70d1a31a1a10bc56f8ba3033a1172a4ec6db195a080c584506d8aa602d27fcc6412346110c83643e988863fe48ce928700320fa2868c63d293912de32084431ff212dc868869f15be468c0ce9144a9b727cc8fb42618c8a098451948bf846e22faa68c0d108f108d611a968086cf2ed435f8366a99302241e89750883b107423b54c3ad6e18bc32883b2913f1b6c44f548d80da)) (q (ReplayFast.packedGroup 6 0x2a9432d8b4f0a922e4c11c874918760b241ba91c110621cca30fc327154a2c1c60893a9065a0cf4626432d8d0a1a1c92543278cb62d3c193861f113230ec26c81390a5e2c845f78b07189a311c199820318ea0cec465832d08624dac68c95171946216a44cc327188e2c845f784ad0c3e15245c98b07054e313431a88989643196c5a783270c3e15245c98b07054e313431a83330e1630ecac286dd1ede3eb4371822706761ee4a2f461f8cb62d3c30f86dd187628b609c977491331b74b3791de8fc34b242ae862c864f2c8432d8b4f0fc20cec1998a2d18a60b241938125187e30ec36e88912012522444c8506945b1f8461f8c3b0cb62d3c199871f1852135ca569421024a14dc283882b103630449768a2c987f0cec32d9317169d1f862a48b930a66196c5a7833318e230ec09c87e12dda2c1c61f8bef0c6e3efc0d292f71a3603dc7fe90150d0214dc2a5888518a51f8632d8b4f0db61f846294c758cb62d3c2a48b93160e5bb436d94ad18a531c636e8549172630fc5f78c4d0c7631961548fac987f15245c996ed160e2c847df8fad0dc6069414d87b913124df4bc349ed8dbe18dcb938fbf0dc641dc0d289ec876b07cc3ed83b497730cec38b87150a6e191c80d836f0ce917ae5dc80f7204a1ebc3d890770fa617ac8874bb98a6a022c19c898902ee0694b0f4b218c6a313258bc33904d12b8e0d291c693eb0d0404589f50fa61ec43de902527ca58624fad5d52156069414d8a512f0e04949bc49ed8f72471a44cc53f18510c7619a918f047229b44fa944f19ea1a7419491cb093a396c7d7831c90cf0cd4321823914da27d4a279301093a3d947d78bb88f9b19149f68c851cb11f2e0d5901c85af0b5ca1587b70b5a1e5640f911a8e670494917465b8dbe187eb988c4c8a93313409f8b4f0a3318d41008f7088ab1ec441492ba86b713cc1ad42a589aa3e344408819105240c48828ff08453185c9b641f78a7a2264a2941b5940612b451240758e8e11542438067017201d404f81b503ee08a41528f96892b125459045178a2e14647028e4e8a330ffc2008e448a2f392c72484031c851266356950727a5102e6f48dda82173f34085438f8a02155a0c4c50303110dee39386f706f6160a1c6c00d0946160a1c3d27d0e7d05965f792fd17e104fe0b28609065e04fc28b9593069a17443088209062219041c38cab1daa41e47308721159a182434d86990d523fe4362855711023bb44268733196e2eb21c3c1652b26082418886410ba204fc3088609065e324411e82c9249a145c11d96f528660d341c390791cc21c841c682f706024ccc1c786991ff2155c2058017026a4d5430880551eca13e424c440b9ff2155c308840b028a4d5405180b10cb650bc877803f00ba316421484999ef61462205c40b010e56e2205d42f1eca01521c6ce8928650e1e0b28609065e324411e82c9027e493411d96f52b2650cc1a686e5196a4e8410d93c31979059609f95930ba20594b37861103bb08240e68caa82cb0cbc648823d059204fc92685172b260d342e881652c161a6435f838d0df239841c3838f03ba55a42ab85f32cde18441048f391e1e086c77641ddacde1844104840b28c2155c2f98eb503ba3bb2205d7352cde184410491a1293a415a1c6c34d027e0cbc648823d059249340b2960b0d7e1a6ca19851704765bd4ac985d10dce187430f86412742102c24c838d0a461f34a6e855e89334e8424c85230a9202d40e4c1c92ea60e5a24cc2090c2259bc68881cd1dde551c6f1440b869a1744ab48795071b0824308966f10ce155c2f982011dd907769c5956482cb0d3419782c9242d04fe28b8c9105925bd4ac99433069a0cbc1c68165027e1bb4372915f274208244f9831103ba03341cb41dd83ba0bd606b8474827f564c360859302ca0e3409f8517192208f416496f528660d3419786a501e60824188864120f239842e7838f05ea0514051934f2e96102c1e8906508ed102e01483ab08150bd6094864101e604c417a89f3005202049f8934485eb555c0438c9308ed05962e89697027e30fc1c685930d82145c164959328660bd437386e50d4a126407b8c930212059423b9735039a4c8a24cd4330592164c36082f50dca1a9439385d12d2e04fc61f8c91044e564c1a68499162e255c1c7820924fa1b8c3d685f3039a3a4c883951e893350cc164838d0dce457c28b96f5065e04c44f981c321de05e217ac13f0b261b0428b8c910592564ca19834d065e17449d084990bce354c3e586a5257203cc30e956b05ea176a3e5c5d12b260e340e68209065e0d34a1993a10a2e0b24b7a8c910dda457c4f9942718ca57bca2481c303ba05e224cc32f069a50ccac993a1071a04fc2c986c10592174424c93d51a223e2c18086a50dda57bc8af85cb19011e5652181c7056a035c7114499865e0d34a19959327420e342c982c92dea1264320812927fe5124040800d24dd1266b4b85d1027e324411395930f290e3609f96970d82324411d822705925bd4ac99433069a0cbc2e8861f071a1f2c9d080b5041250dc24c83110bce1e523e5d4330592164c36086e50d4a03cc967813f09b91e5661f9735039a1e345818aef15c64d9c57d478d85463e5a1c6cc912d2e187c09f85930d82145c11d823d0592564ca19834d065e028c053838d0dca1a9496783b31f16) (q (ReplayFast.packedGroup 6 0x1d7c7ed85630e861e1c7f7844b08a63bec01f841f07aa131c1ce8f0500ea1cc2122c491000210a426440bf817e42a20ddc4eb17dd053e78181438002105c02e4005800a3c0405bd14b1e0501e6963803188523c0a002d0ef000200140f58efa800b0004bb88d5d016e005400b803d1d6e050c78385a3000a553c0dc8459006201e474c83dd073e5b0c1e692070fbe581c3f48f0502f613ac89e8e328287000402e842d1e0504363b2812280f3000403c8e33023e41846f240b78002015204ec459079501e67448001000601e4781407b800201e6898910b1df639ac6f2814d21763c1400283fb0852105c7809559018215940c2802fa1de3572002c00100b9000e83080018fba043478280cd1d3203447808565090201e405b8061028612d4407880d10261d0c3c480031ee601dc000802f04b63adc8748ef3053a01ea001c0051bca033474c80030146052c0a7809c828703446148f00800b0344780810d1e0a033474c8565090201e405b802d02a6061477d8005214201da002c00301a23c04053844b089e4b6c77f40038a0200140a18e6b000635740a784368007000c28081431cd600140a580c71d3205346f280e72e39050e002814b0006028c07882c90285001621b80c51aba0344780810d1e0a12040018079016e15940c180051df20bbc71981851df606ec2a288370ebe04546f284351e0506ee0868f05014e13ac6298efc830b1164850910c800b043478280d11e0203146ae80051ee60dbc6384005821a3c140c180d11e021594030848100f202dc3c1878b106620542a384b50dfa113c7848eff0c4a53dc002874b00a23bf2086c185019a3a6400180c51aba06ec0a781531cd63794078803b021906ee1918efb01a23c040628d5d019e3bcc0c28003019a3a64122910d0e821dac3338f0909520bbcb8781bb1c665e2c73544a980061a74a47418586463bec0668e9900f2034478081851cd6033c0628ef31aba5a0c01884592072199c784810b1df20e441b78277121a2d4c43e847f03733c0c20b8efc830b052c1918efb0006033474c82450d421a740688f01016e028c65880cf018a3bcc6ae803108b244340c287470f12199c784810b1df20dbc13b81b909525724626888c886b108c9584323a2163c0a122c18102fe3be41778e32830b000c350869d0d4602946588241048a0c8c778400380063c0a04ecd111cd5000e04e80d11e0210d477e80c51aba033c77981851df6000c2168c3a80070344780845900f2025400141858846033c77980d11e0210d477e86671e1219bc3cd8f068007033474c80d11e0211fc03c80b701462e8c86f85630a0212d4407876d0ff61d0c2e6930d1fde000c77f8de50a3e30fc85e8e6b030a04aa2e6c0b701463fbc03b930d188d10d6638809d01a23c0465880a7187610542e69116813b10d404e4c3b8cde3c1a21acf0501a23c042b28436813b3c1404e8efd018a357421b806100a20344780848100f202dc21a825b101a12d4614c44b089e11640678eff1df63bcc01f866f1e0e10948ed443598520344780848100f2033c779827704e63be47788c3b1022203c3f687fb0c4a3bfc1d1844f2c6e35fc21a84eb1cd614047198321029130ee03c80d11e0202dc25a844f0c4a3bfa4bbc6671e110e963128f08813b3c144bb809d1dfe033c779827904e630ec784409d81a23c04240809d101e1fec3a183a518e3033c77943a581a23c0413b82731df23bc40628d5d18e20e9477d4c71a1824434280850302963ee4735409d80f2034478080b7096a113c2268d5d1df603247798279013925de00287dd818a3572002c005086f033474c409d8cde3c2404e8f06800b01840688f011e0a12040d28c710fba096c00289771dfe113c21b497781a23f4497a8417083215fc7838fc50c1225da638c07901a23c0405b80a7101a12d422c8efb18a7459c781407980f23c0a626c04d1c65311e6f28c3f1dfd01e60688f01014e01e46268f070806311a626c07907f603b4614cc291e11311e8b38efa8f23054c3c881149853034478080cf0cce3bca03cc3fb01a23c0405b8efd019e0314066805108fe0ff42008ef31aba3a6477d8f0700c201e43a1879b1e1209e4614874c8f37033c77980d11e0211fc0628d5d00f21d043ee803f189a1e6c9988efe8f37033c77986251de2311c3cd91a4989b03446268f0080f300fc03c8c4d8896113c8ed8efe80f301e4623cfeb1d6d30fe0a5814f1cd6039499d4c3b8c4a3bc2614c17d02fe30467358bef9d1238ca5e6ca09035e265a5c9cc810df12d3e2f48cd495bf1ac4a604aa58d7e5d149fc45498116467455284430c8a34340c5862d0d3e1a84349869904662b7c2a491f300212b2e3228acb061248fc0e181bd0d264fac6864b2182ee089c8c54a518d2634321dac2bf0d9649b498583b511150c5e81287af20ee0afc19c82c72f0e089c14d8317049e04940d28a50960f1b447994aa5826e136c56f48bfaaa20b4a44cc643067209bc1348085117d196e10482b31d95187e8fc845d2d81152629a83e521c6148a193c327154a304430f865b169e31342a4863527525244a1183b9078a4dac5e6975100e2056c09297748a933134623889918a62c1c2a48bee960f226462986db064e2a94608863b10ea206c1f048998c3e196c3188b4e8e670cec09292e68a93187c3228c11064e) (ReplayFast.packedGroup 6 0x8e44c49293034a0a6c1bb813f01b90546a2e917b145603dc95e874922f2287444084d5103220a416284e0829b18d4bc980f7257a045c0a182bf0c6a05340f982d30f72222c0a7c6090d9505364c481a50a6a0ce493981192f0e1efc3de829b11061f4c1bb86c901ba1aa449541438c6a18e47bb945d15d9046629a833901162c8416341178c6e18d45679278822b272ca2e8b3481bb2dc4a2e89de813b0214135409b8a624fa203acc03013a026c06e830324b201d206ec09d16de037405dc5ff0175041636d973081372e9c302809b16de027405d80ddae621b6c604409b81362bac04e8945060617448268bc52e61036e6839472817718d415497312a521a0c8f14075928a0274181809b15d6413403a8c02816f0d047c8409d980618d460396991805026e04d8b6f027e025c599409b8136025c599809d016e1b6c36e8c0917f20d844a194b31412191c9688a78816f18e4b778c02813b17fc601409b980e1824a408c02812f18e4046c1fb1ee101ee31a82012dde1a1c9294075980a302431a86490bd20be45758075180e3e6ca5d821b093101d619a82010e4a30141818968806f01ec03a803720de00d203dc20100e901e60fd89b480eb57ac01b82b3060a3ca4792804f885a185a01bc609006b4f5c10481cd05660c1475f40318d0e52f2017c68724c500b62a5906b0532353200ec721056a0d64ac6400f86ae0e5a002c72126f5000e052828d2da100067818143001e3a6486a8efd001e3a640008e33000613ac7828f0321d6052c87781151ab9000e016801d1dfe3bf41d18485005e38cc0018de5000a045a017d3270eb900b600e8eff005a3c040178efb08a6013a017c02d1e02112c0078e991e06106c8a1402d803a3bfc22683231df5003e0168031001d00b60dc83fb005e00b477d402f803a3bfc1d1802f00623c042b280c1090e113425a8811006e1fb41f140319e0610a400280031bca007477f802f03063ec477d80310ac600d4027c0791ab900d6229911c80633c0c018801d1dfe000c6f2802f090e060c0338001098a133422584931dfa0144046874d0e863fbc9b18d5c8063000401a8031006e59c477e4037805e000c0dd84eb00f63c0a01ac031006a38cc0018de5006e036406e92e31cd500de01a8e33009e3bcc7dd8eb70136025c7d88efb005e060c00e8eff00063794002800100ea3bc4a7b827f03b23be4784803721ea503c3c4806b00d2158c69481b680eb00d4719804f1de609c47d88efb003a3bfc0018de500da01d478482851df2067c86d8efd1e064d8c6ae934d08a63c1c7f790d7207501d600e8eff005e121c0018de5001a503c0cc85631cd605340c4404f800209dc13982791df23bc4784806d21e900d600e8eff1f623bec01780751aba4b1c0018de501b6007477f8487000a0fec209825b1df900be7818f05005e013c007c00f0069013e782802f0002013a007c0031bca054c007408d817200d69638d5c805f108c214814f085a3bec78083fb1dfa3c1c0178e6b033a5b84000866f0cc63bcc58c8f08805f007477f8f01089a000c6f28035090a05340078d5d005e3adc2d192e0805f000433786631de63c241469098803b00746ae802f1d32000c6f28153016e003a00ec01d1dfa5cfc781401d800637940178e99003a39ac0be80dd00c6046405d809d08ce3c0422581051df601bc0008cb3011a09c405a81a31df20a141d294f6811b0ff423f839f00a2030401a874b0e9e1cb43ef87ed079a03d40fc8d00803b046404e846d08d63c0c658801d02ce1be42ba85de803b02ec000806f0232067405a851f201e5b6400b808d003a0d8c2b04119813a119c78081051df60ff423f802f1d32030422580031bca00147828119030615940db84b5029a204473587ed037605ea05dc09d08ce3c040828efb07fa11fc0178e990182112c0018de5000a126c21d8f050232060c2b281b7096a052c0a6880d1cd61d6c9ea8e32813b00bc74c800501763c04060809d0936054204ecf0305de09147818cb122b2024419c809d0aea15bc1ed409d812245640a5803901763c0423f8051048a00bc74c80c1000637942ef8e6b10c20374297855903463be48298ef10c4a487404e4245805e3a6405d8f01018200140a8cf050306159408c81b70296456208ccf0305de1e0c08c8005020a3bec3c387ed1e0a00bc74c8f03000605ec0dd875b00f701ec7194119820a3bec1fd83fd1fa23bf205dc2451e0500be0178f030006379405d8e6b02a204568a5800e817701840828efb1e06000c6f28005022a38cc06d81191e0a063414e905d04e20e7477e9559265e13ac3b1905b0fe602ec88f8ef307fe4d34783439daec23c0a14ecf03022a38cc08c8f050006379406d81051df60014780829d05df5cfc77e429d87fa11fc12dd32f09d61d8c3f9911e820b3c0c0018de507b23574082800f02a6015c74c411581d644f2082c1151e0502764bb8ef2801f0c8c007402d88463c0a007cf011df6003c1fe825a801f3c0477d8005000637940168cb3001e137c04e810504b7053c77e4105a21a1d143f187ed0e8211640308051073e05ec07a83cd0e561ad40fc85e90c6a0b0449b409d8006379406d80dd1821003e88687450eb202f4016809d001e041208ac463048901d60bf80031bca036c0268153017200b40338005000232cc08a87910eba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x526c0cf8bd28b1f14f436d865d0cbd116e1fd86492372044c5e843df9396010408289d0821f1ae4abb40738eb201ccbc8875900e655e44e689cb0b1626f402089d10eb618d432491e305524d92039c9cb00e61c2402089d10db61d6c08782030c7a3f541e289c2821f131c3ac407393821c244e583c30c7601044e886db0eb621e4868845b0c86269a020c04108a6272c01693972e6101064e589c3138a043c4c8863500824e5ca8a91d880831d6c3ac80731386163c4e08635138a134c0878991008254546418bb080e7272c3ac80730c1a27341ef89c3262627121efc75900e618344e6810f132227041ef939726520104a8a8c7c87bf080468040738c6a1d6438e86b70eb61c2403989c125be19043848759272e0c6429689c50ba627341ef8ce10da2330a039c7090c6a043c4c8875b078601cc4d3864308b621e4a3489c2821f271408789cd0eb21d6c3ae89c10a2250544de89cb134e3ddc15382032f051d7608789cd13864c4c4e5410f8ac61d6438e875b0b26193c95b89cb0a6e270c9518709021e34342c789c08eb717fc4e54759939e20e44e5448f8552520a152c9cb139e271435789c309a61b244408819272a123c4c889c10c1252044d38339011619141529173138e00b422945ed8bd24ddc4359524898f131c29886a70e46460431a87090b523ea41ec89bd13261b7c15f96ff13ad131e10087090bfa3ddc26385af078a26ba263c4c7136e08047bb8855108a17b484889ba8bdb1ee484389a70fb62c7419d8353211626a2263c2010e1217f47bb87230b1617b442588550f9e1ee44d884c7210e3ed432389a72afe26ea3a7c20105b220ec3ca87b68e9b0824bb7865a84cf3eb47b886e3053607cc3e295e904cd1c26384800a8e974af41fd83c3078a1e843a3c0fb14dd1d1619c83da86e7580c1b94743896254ba398c0791ee10a0e3738e5f0505139e30584e6817f060405f4231adea08c204ec33901391cae07e87ca8e33190cac345f98d3217e2238d15108e1028639380a08b2f00b444a42178b2e085a2b8c5710e1504f6011813c8ca3066cad641ad8ca206b2365d5ff28a11b1e37a87188d531b7475e46058bd238a22fcc693296d149e2938cda8b3318e48cb43ad8b320eb22f8c5931c8d028605180a08b9b040426a81272abe53fc2e345618c8a00da125c2490496528a21cc0fb29250d3631b8f86841b44e40fd93b6801708345ad834d1792174458f82bf1752002c21c901525de59742e689aa887310e45d4434d8ac20d3458f456197961aac30486c511021ef4ad39035246607cc07b856126dd17368eb8bba8ac3597408c89aa841b08342b04575a14a42c22b0cbcb17821584b2e89ab0aea2c7c1a085eb14d206bc9b7953e8aeb2f2c164874929e247045dd833b024a556c5d945619782002c2b082c9112615d441785cd035e29a498b96231776049485b8bb28b9b002c97c4561963e0d3c5e5420d9796002c10688030ac217343e987e5163d0836319965d1356083458f834d0662026c5e4420d935659745e583410bd629a410689f08b9b2f2c005887510061b8c80187d30f8a158458f82bf068245f4af090252dda29a409280f72eb22b522b0c5610aeb0cec0058c648ac327c4164800b0ac22ecca208ba8869b2f2c164800b0d5618241a685610d8d0d365e586090d561b1443f8f8f00160cec1a6885d270e2d6c3238bc72dda58bc56a4561a31e59722a5d3d100e90c7618e88668a8f0c0c826445b8c6e1cec40388511a8a0f0c2c4845a8a8b049cb7891c88a3f2e5ca784115903220a408a44f18fa6422a26fc63108a5131e35a85f9273512ee3208ff701964672254c3610592533487f94ac893718d49ec44998c72224a0f3c7a70c7a080c153825903ce0b640a9952689132e5c7b04487a18e429406b913b219a51fa242d2c700ba5804a68446d854611ae0fd90952979114e229807501fe2722229cb49089f41ec3419730886f50fc3439440886b134c9e0441f8c6e411a20dcdfb0da238521f1c2a9208d0f6630283d584020aa411296c90f2d0f3608080748797217c03a43a5880237420edce0b03b636ca0c2c28f081617f495e402d8a5600b42a583a52c0a061492b92d3225613cc9fc8489033617c4b2d402d874a58148959257176a1afc01684bb09f5094e6b18dac830b152c2958491092e094a05ec0bd03090e968ca8bb524ae0e8e06693ea80e701cc31b85fd09560f0c94d84610d0620144228d44873f06aca50439da75605721b1d47d06c20b2499980ef15490d3e15497028647501c29d91bc85f31b8c8ef87db094e0ddc0d2964e85df0c0c163cc8d2d2e1c741ab95671b765712162c53123010a76af186e284ff0404a1142718d6252fa12dc63f10e9091610081fb160901e6100807884630d44ba341bb8de21a5c19541b993e658ba0cfc6b30a7a134c36d941d23b25404449873f110a0604060882509060a143f784f0831357bc6e0417ba58e56e20a8c5211f1505360d996270ad9050e1978231069e0ca208bc10115310076864801c822b135488940dd8c6a050c06e814d0c62045206ec1430c6a045c06e81152f2603dc95e81511456517460741519ab245e40f988810f7a046206ec143047218d408b8151181e1aac8bc888b0fb603741638add02f5037695e9405027e0b240f991ff01b905ee31a81170286) (ReplayFast.packedGroup 6 0x1366033806122123582197c32f11ba056c4c589790db6017c40684d9027215c449c91c5101212644798239114e470483e804329bd20364bf815b1212202c83b891f13151c3e40491b2887358bc18d432f82b6262c36d806300c20cbc21c91e1129910e631c88f2865f056c4c586db129a018c03091a723c21ddc83b880b12121d2449c863b12fd056e0318061101e056c197890910161f0c3bf843911ba14768d3894c88730cbc484880b0f82201c0b8806100ca14bc4bf918511e62b2c8e28938865f1c8419783530a3a256c21c88dd0272529438783290c4a1c5221cc06300c22534080940d234d056e0ad8241101a20cc21c81090ba20194a8a83032ace24946f548378b96571221cc15b101a20cc031806110161f0c3bf91a7087222e2419c823104b1744463482390160afc3df90032979056e049815a902723348eb88c482b71a9c390805f28b6056c2a388c482b7018c030882302b6204c3bd482381f6040445c48139036400c02f82d50d1a138c2a388e6902340c4480480f80be25e4407854711d5203e40688d703f6018c03080750202469ca22877a901b1a9c3908337100b024c97947fb8d8600da3f7c899046601fc2aa906c8fd319c4ab085668fcb3dc44e780ff16711f8e29683088fbf40941ef40ab80da01bc05580ad2dd5035e06b84c50c8a3dd23eed0b904dd1e9e01386430b3608dc3d347cf9d4a3ab42d18e908f971bcc10590f88f4f18acb44862e895312a438a479b94ba27a23cac6e3202a1ee415f82d903f62ad23c8d2bd03fa5c923c5cc6d0df11e1e2b88139243d1e0e2fa85ff144d1dd620c934a80fb5db429e807c8edb5b3403c81ab26a91dae0cb96928ec73f7c1ef475f8d4e1adc682475d821243bc44e95b8808b0f4c1eb80452f091d6e7708edb07fa3b9a3a1c20113f90b5e100863b07920b5a14cc20105311c4e7b686f301b50fd6b0083f507d51c0e87790fb04dd1aa6137803d22451a669ba909e8bc7178ca9241138a7a19243a188db095a46e4089465f8c7210da32ecc27167a0d045bd45d3984a48b461b43898d7e353214cc1fb15e5072635f8331295a0d84a559421033a3f9438a407d8a722a5a026c6bf0a6212f41fd844b0e3e00b42b1869903921a5c35095c900fa1c5c3898d0f0b06194489682db053259bc3088e7f1e5239047a98f5d292e030c0268481000212d413a8f81101901f625e807d0e3e29941c490ef22a24a121c4d0ef019a07ac5e1941a80fb14c425e869903921a5c35095c9057a13cc2bb966f0c220e2418282db0612582c6858f1d0c8201f456d43899bfe174ca368a0d2c664af20e4c4bd03921bd41c4865f24e90e2629884bd0e3e072437a966f0c22197435483b90e0637fc1828389286a161a381d5ef141a4af406e92188d5343bc3ba465d8de21bd419c8cdd006d07260e4931a8ba708247208ead1daa37fc1bfc11f00f107262e984bd0a621c7c0e4854f2cde184438b858306fe33420e4c531097a1bb46dc85d30cba1a6435480a50e3e59bc3088cd1060a0d5c0e446a98e3e02d4b37861119a20c149218357191a15dc49346998e3e15449a38cfe8cbb12f438f8a650cba1bb432fd0ef019a07ac0e9465d897a1c7c5328d050c220334a0d45d38d4e4c6a2cfc2a913bd163e1548a58899b172488a943a896f3b1477a821d1c2111961468dce88b71b7c24c443f895a123c99c8870880f566497d43e99d4238d408f8df2870f0e1c1f443f187e2101c74b82211d35101e10e821b1d450fc67478e8d043e3a521f4c98f135206bc4d9438794762b045184323979a275a187c3c52649095607f9422827b0f247eb4127a10e114a005c53d0db616ec2e9845b02960e1c005812711e204f42c7883f29361974513413d8c821bec36d85630a5a110c25b859f07720f4434f85f1234604f45d791d7171a2dcc31a94f4824f23c41c3800b0c1a1ae422d86412242164c0a583070db6049c221843f2e2a10bc49283e90c8e089c2f08409080e514c369932b11461c9403887a520fe4a0c56195eb04a9049e1c3800b0c1a1ae42c9830f024e5874846882b0c8e208c2ed83dd1f810c3e306853d0db64a2c5bf830f13b5002e36d9731070e133419186b908b606b42c986fb0ac6155c32083070a7a002c25887e703ee159c1a08647107e4d5c8fb862926d220a41f892e924c258745bf83031a2a11947a843238ba6163c41f949b0cba30d40058c0b09620c8a32ec31b0c6a1aa40cf8bfc8b1f174c36d882920fe587461a44cd870e1a9c22d864102960c1c37d85630a5a110c266859f0d3e1a8434c91a317463ef45ab44cd888614b435386410b2606b435c94e10d462d5c266974b214d0e1e22d86410ba6163c37d8563064e164c1c3865d0a5a110cb8a94e10c8e1a5434d86a316ae129c0fb465d8b1e14f432e883f293628a431a86a920262efa1c3c45b0ba6163c193814b0a7a1acc36d83870cba20fca4d9731145119762c786db105241fcb0e8c36870f19048909715087e191c1c345d38c92546c8dc87431152210ca4d81131415116e2e9865d08b6197c29e86db0eb606ac983870317d11d6e4ff87038c1a4a2a32fc6db0cbe1c0c5b2907f107e526c4ea465f8db6228c455907f0fb6566c5b2465d8db61974b98800a8cbb14f436d84b10ace20fc3d8907f29c9174e2c789390db62fac93f907f107e)) (q (ReplayFast.packedGroup 6 0x746030806700ca433c6b7417580c2019c0328d6f0bae17246b08da50b463554906821f1af904ce06a80490f82011c06b879300c2019c0598d35029234846d193f51b1204cc25082351b2d04ce03380611b4604dc6d34047809203543538047016602c4a74849d06d605d409991f526ba189ca3d404781ae012406a87c10d4e011c83e817503a21adca0a93f90ca255d20e8c33920fa07440308065177a35ac1419293214a08aa141c06500c241f40a48d1d1aea15e46b6823589d6219a115d043004a0394851898908910746146906282eb1f0483e80d700920ce4a1d81752166418a0bac0610f8201946bc80d7287635d402480d5026e35aa023c6bb01ae012406a862528761a9c0238c57026647d49ae95048267035ca1d804901aa1f0403180611a7634f409b8d2e808f035c024862528761f0419c806300c205d429a95f5008e34ec69e81771a5e1bf407b8132808f0ce49ab818b0f82017c0c8812f268a00a40238faa82eb035ca1d804901aa1f0435380610af24b6c2249575004a05d40a495dd03a2219c11a8d231b36364c27482830456246a141c067104a20f42b38801127a25bc22b8fa2846b219c03081371b3e13ac69241d180c2362c6c38d1f09d6254c4ae853b12a105d606b943b009203543e0806300c234ec69e81371a5e0b6c69641378dfa219c4bd853912dd035e06a87c100c6018403280d7033a068c69a8d2b0c4a250c2ab40d781aa01243e0953b1f9e1a9c69a904323ea318401186a50ab2018403380b30946127c2c98175063501263e0804900c601840328131230d01263e0806300c201948c381370d4e3e943e0806100ca01241908d690d9e35ca024c235026e012411d9293051a29b2024c1350f8204dc19c86a71f4a190406b8f9d1cb24e34024828281af017c09a87cd03a214d423180d72e9d0746320805f1fce49ba09bc0d50f821a9c0e881370d6e53a4aba8239100a0c7c83e413783a204dc06a87c10d4e018403287a7101e08e483e8d750ca2124435d957489231f04030800700ca1244ad78d711a86159403a80ff1179203e3e080d503a220166818a6d0c4253ca3d3c06300c2019481e918683a31f04030806700ca08e46b74175a2b608646b0413781aa1f0468187a722c9035651680d48267202448540d581aa1f040ba8133026e191419c805f00ce01840328443233a15249378d6f0526583c00682370f9a09bc9d290ca82eb110c69a40d586721a9c06a871d1009035629787c10672018c03080651076203c0e881751a5657d4697884b1a6a018c03084ad088a035469b480f80c60194407422b92f60d0422941d183a22e8c053852f0c8604dc3e0805f045656a4223826d046e00a401d87c10a5e1a9cab6874484db0ce4136826b213e550a115c3390f8204cc32194750a5e019c030869b0d4614846c48da310ce08ac353806700c234842758d971b42105c7d94867922a25741a0890083a304dc099852f0f820ce40e88179213e190c1378719057121860318065125a351c47e4833901623da400c06300ce0184032882510022564419890e90bb14fc4a9484b927a0d0447d483b80c6019448788f70c6e4662419c8fb125e40348e4482580c6019483b8825122e25bc8e48902904b41dc804806300ce01948db850b2322242a409c5f108e5203e4bd849b08a61b6c8cf480d80fe02140458a2d026204d411c91d103721e9c2f891fa8f8301fc0428054850f024c37c41bbacaa056c0dd880c84af0184032859883770ccc0dd833304ad06ee14380ff101206ec470428780c2019445988af1162202c3e081710b31095e031806511ce573447e41bb80c2019407f8257101224120adc15b03760a1c45c8813119e03ec404880e850f0a1c41288131159209614380ff10122094409c337101b024cada428784a21dec801881b02024b02128c06300c2469a0ddc1bb11e60184032894d12fe0a1c3d591848377094446e815b0e4e018403283350c86253414387c31016242411c880d175606ec62f81412e3a0404633480d91ba018c033806112d614368b888310f02469a143c25111ba018c030877f234d09460ad805f00c6019412882872b2225fc34986350a1a4664484450d9c4e1366321823927210a1e479897f00ca57c2128c15b09b2242412895910d2e463a128c4d91212056c521829b038e1c9c031806700c2019447981fb04a213b43d1868d057a4024ba39625050e25ac8a495810a1913660328063202e08044bf432fa2e225320adc15b065e1364461832f02b613644b5894d0b6b03fc8d844d98b6a203426c88310f8a202c407c5d111f92036033806322e220c43e2882d100e20ac40d91b10e4a1a9c03095030202202c45888ad1f4a256445a45b58b6a2542404d1c3101516d645d894125e2174448144d980c6019c8b88f83127d0cbe0ad897912c2254c26b806300ce142c41887c510161744229415b82b60cbc2e887250d4e136448586db0b6a23f4031806123c2024ca2d88c68b6b18e431b88e123ae23ea26cc7250d4e1364049945b00c60184032880b0f821f0c403877f234e235c8e291990c72204a26cc07510161f0440391c5101641dc36f806300ca24b48cc890723ae18e447742538636018403282530b6a356c6af86250b663592129c31b09b201840328d770c4a094a2dac0610b6a16dc6cf86251ad9) (q (ReplayFast.packedGroup 6 0x169446c41338266018c0308149005a055403a414980e6018c0308155129d04ce099917f0eee41dc4054133808e056c031806102662322039c04702b601cc0a488c902c21d2447b800b122905860a4815b00e61b6c487870f238905568c4880a8293018c0328073029245fc3bb907723921df440387810db6019c0308959265a24cc3a48904829301cc36d804700ce01840a4874923ce23320a4c04700e6231c06388d10f8a1fc2039c64300921a9c023815b00c6018403988c912361c8c29591af11ee04ce40587c30efe03568d3891280e7190c36d804900e60cc43a480d5126225cc31d806700c221e4403845f079201d206ac52b27d101ce023806300c20354463845300e6035e0d480fb02aa1dfc3ec930281ab018c03291c90f7a1f4c1a0908a818f011c0ad806300ca231c8e488c880bf14ac04993e8809301240ad8921008e2374030806500be23cc31c85990f5605c43bf917f12f200b415b898a80bf017c31a897e80bf0124033806100be1df43bb8781100e41dc371880b0db624244c58749005a24e44ac897880bf011c46e806300c21472024c96b129a011c46e806300c2469c03180670eee40241974047808e019c03180c70f464024024832f12d501260638171008e017c4798049005a262c36d863910f1031e023805f11e6056c12b892080bf0354516804700be24e4033806112d6031c416880712fe18ec22f83c91299017e06a804702965ccc024815b1242022c4bf805f12d6031c415882d108a1cec68181f30c6a32dcaa491b50635017e045805f027240045308d3520fa06fc21d929481ab011c0a597330092056c490805f00ce0184484880b0f8620bc063896b005a262c1a080d51272022c22185491b122ef469a40d5901641dc36f9726818f011c0318067065d01260238979018e25ac06a88310f8a012440589088093011c4bc80c712d61b7402488f301aa20bc449809302965ccc03080650592035c4c5853b047253c44bf87e10c7635d4045893881af011c024863111e5035603190b712b5031e023804911e6031c5168908818f056c0238921009223cc03180650dbe202c40490170f7a41dc07b81f30fa60c54b9389388093011c024896b0dba056c8f789208093011c0318065009257344844049808e056c490870b29664c5c49c898b067618fc36d9202808f056c0dd813300921a9c35d82c9018e035402392cf02c1011e063804902ce0c8404980d7008e0ccc353806700c243bc6c18d89029235240b186f90d9e36820a4c06700c205220b3c16721de34d20b3c0d50d4e012416486bb259e04cc06381618c4e5be206ac09301aa0124063823b05921aec099804706661a9c02f8017004a33ec1af813500be539c374853502c255d405a80c51a69058609a8017014e56bc96a816e82bf1aec56640d5808e0124063813301aa035c033806121de34d4190815f1b1235240a4c36f056635f206ac049018e0b2435d81330d4e4b3c313947d2b661372063c04905921aec099804706661a9c03080650656506419280c705c20354179975f1ae61b3c3688fa52aea15e496e825281ab011c104804906660b2419280470266031c171941900c201948778d1d1a9e4bec030800700ca0dfc6a140c785920ccc19592810d761a9c033806100ca3c546b492cf0aba058478c81491d76031c0438db101a9031e0328ebb00ce3c540308d69018e035606a81fb11d5052603280671e2a01846b48043018e03544bd885d12c104de07f807482670124023931706be14bc19992fb0f0d035e02388e3009201940fd80d7122e1b7431c878c81af0b24a5985712a6e248c48780f70db64edc12d404981ae0124023806300ca04cc09b91c906821ef43e983712baa0a8447581b1115d04de03180652b9a23d2099c04708a62384030806507be06c415081fb27e642b206bc04711c6208c47b40d59d3a3c5a063c46723b9012602494e901aa031c9fc943b25a618941b4805f016a031483e40c781aa0124023806300ca035c83e8133026e395c06395f30f1d04de03280631ce2018c03282b31cde0dbc15188e28267012402380d501ae1c4403280631cee04cc049862a8267018c03285930b360c6c97a8e730b7a576473440d7a9d21adc35386251286068ca98966281ab012435b80470d4e0354312943b12863424b3140d58092035c2ef86b70d4e018403293f92876066c9ae8d6905b6188435240498e3a011c353804901aa04cc023806300ce019473a8291026e024c0f8413780ce018c0328e75008e04cc7fd81ef124a39b43278e7b1d0a0c6c38e86b70d4e018c0338d050da23a0c2db8e868267011c024806300ce01944a181331cea249411f861d0c4639b40f182b11cce086c73c4133808e012406bc71d0d4e03560b38169050d012635b86a700ce01840328d6f1a6a01249fc894318c21874311977280931c7435b806100ce01946b78d350d4e3fecb3181ef1a12368cb468d831a0a0b8c6cb82b31a4213ac55e8d7c808f1a9c033806100ca1f0406a804901ae011c6b78d3502664fe4a1d95dd0ca203cc386413382661f040238d3500c2019c0328d6f009204dc6c495c7070504de033804700c21f040a48da701aa012406b81371b4505263e0806100ce011c0248d35177a362409980d50292348406b8da310ce13ac6cb8da122ce363c0e881751759) (ReplayFast.packedGroup 6 0xc9c8f8925e827b080409e425782321eec18a40d7846a035c05d803681af08d405d823504ae2bec61b95f1044e324406b8b4484af20e457c86092d1e47f205dc257029202ec1418c1510be4bc40fd8b410c622be2143cc352af230ba141c0bb1439095e04a825b012a276c12b957909e640b45c08b6d16fe03fc494425784ae096c5bc42578292095c12dc35725160c0c306825284af4bc438e8b0f0392197c55f42538e3a1adc38b8dbb2552523a128c2a305522afa123cc2f2a6a2f7a11ac1ef187105a68f28168842b07b410a422b866656d20f8c0ff28a907beb9881d18d061a1c10088be837f1a348b941bb8c7206bca9341a39e223de41238ebe82eb1f74b2b4169a1de0cd4b838d072a2609ba0b3cf5d0b6e3d1a0b0c3190c21056e5b88b771f2a2dca0acc51916e105560d8807482932fec0a48519166105265fd82010bfe18d40a4922717fd05265fd85d116da02ec6009730826731440168c4281ab3dc4919924110d2088433a403594520414517803513c603541ef80d7857e5a5cb19832681ab00d409f89e2818f0d4c19b8721151208e49c98a6d00fe0ca40ce93ea8137421c1ef4035806a28a2049c5ef284900d601a8a1f0dba5cc2039d6ff0d1a2ec201aca29006a28bc0398a010c76283c1e494232bde52cc10087e480e700d4517802d14460db45078319143213e419384d30b161ad403982a50e0e268c0e7810925ad01ce36f82bf0e6a21247cf87af0b4a421a033c0f7023100d636d8a29006a268c0f389b90c6a019c3ac8749140221d440d83e1141d00d6033875906da28b401a406786820afcb9589b900ce28042f589a321161f4c3d89613141d019e31b834e80cb0a8c436406390d2123a030c115255e20fc8bb4049a39e3f72023c047009222040a7404980c6012402380650c6245e403086c880cb01243de80470d921abc405890080c7018c03281fb11cd01963fc87a50266031c06b406380921ec47c4804680c31abc4ae40498f7a03540998061125a202c47e874900c20354099888b0fb6250441487b100c6019c02481f305a61a34285406181aa04cc44587db10521ec43bc806300ce01840329171029207cc0aa80730126469c16c82390662234c07b947f01164a4c4c48fb71ad101ce0f9874908861ef43d8884d008e0b4c039809b0d16455430485aa82ab019c031882922e21ef43bc8061125e202c8d388fb145a23320a4c06700c620a48b887bd008e0524519892f145a202c47d4149829201260248ff501250526024836d08861d24039808b2f0e0ce41f28719227504ce3d2804900c204cc0a4929111cd052609987a50092018494888e500ce018c414917111d21ef43bc80611016469c4708571118904ce3d280d780920184032813281ab1e94024806100ca035406b81338b3223ba06bc06700c620a44a3917108961ef409981f301ad04ce0238a3312ca28b404d40d7808e18243d882d30d0e0d3206ac7f9018e112c023860901aa253ca4088610c62239a06ac0470c1245a2024c0470092053a063c06700c218ec8e940738f7a1de40318061101601ca04dc80b1209024e41487bd00c6019c04d880b0125026e3de880b11f9024e8b8890280e7469c4634049809201cc31a9699008d01ce44087bd101604fc482404980e6238c31c806100ca012444087a5123901ce03980470c6253c4491833b1f22191c324843880e7012444087bd1065012602386090d8a1abc48a40478092026c0ad8049008e1dec40d8913272a2452024c073008e0124031806101ae22ba039c1fb054e01840328092808f0124023815b00c2019446288c900e607ec049c4ed0d0e47ba039c04702b6232402482a11189017e38e81c88093018c03380930eee402483b80730092017c40586311205024e02f804700c6018404d809311a6469c4a0409b808e056c031806101aa2322049c04700c60184049815904a206a445c4093919e16d44564073a2e2142c26b893e8093017c023806300ce0184024896f11be14344a7404980e60124049805f00ea2584031806700c21432024c09300be056c031806700c2012448b850d02b6244a024c09300be359c0248133127e0124099806300ce01948b884d5106240242a28781018e5c9c04d40498092190c391805f00c601844a081490a6224bc31b91e08293017c02486a7235e240c08088088267018c03384d700c201942a2955b211a209c19d8647035229b41ef409b80c601848d386430092026c49640c786622402049c04700e6235c02f804711a6031c4178092818f018c033918d11a1024e02380490c86017c469806300ce1f0c063833101362334467900b11b101ce02f804702b6018c03380731192237c46991b710621f6c3e280c70592463c19d9021115901ce0ad805f00c6019c030807312de248c0d7882709ae2572039c05f02b601cc8bf87770efe1f6441281af06e501ce02f815b00c6019c0308917236e20c43c080d480bf01cc049815b1246055402f897b22fe1dec4a7881b020240c44ae405f826601cc485833100be0122049c133005a137c0aa813302b6024c47b88fd22fe04043bd881b1021024e04980490e3a1a9c198814882ab04cc03980490d4e011c46f88c70e3a0cc40498149a35e52b428994208267011c36f813310161f1446786e310161efc40d804700c6019480b88d11fe2)))) (q (q (ReplayFast.packedGroup 6 0x220440c864303a62ed4052938f074e068c19d87150e2e18943108b1d014e485413582910de2012cae48f7d19c9068e1dc825d034a46b40d1425d89822994211948a8347056c7b384e0833b13eca4241978a661d120b0c0d715f62e0c54a84b1054e4cd20a3d2391fe104569198b28817f3c440d1840d1af502a66469243032e5b841d14081866e070c7ff8081257e4d12024cc2f022a01d2020c71709461c5200ed3750621003e007833702c21c8435f8b1b06ae490c646804124aa071c521813f176a02a4b0b801d2569010600783370082012400f80150f9649ca024c041001e490c02481bd191a070c22e9607252643ec18840498082003c646924306ae2c6c35f833702c21c8492282f1015255740ce8a6106224dd484f825f017d01060a78889108622043d892430a6e003c646835716361afc19b81610e424ad409f8535009249cc02082f10152007629a8337218a00748b58081215e1762020c1a50ad1003eb4b86c30c22003c14682f5029e22043d88883027e058437d83fb01ae01040249695266e3ddcb049355210d01069218161174a068435f872106ae21bc2258537028e1824361836d066a0e5c08484f90082394470f8eb304ba45846d542f5ad2e0132146c14f110204fc0b086fb001e0fec06b86dd04c328cc0f987b110060286843963c80935b34093400f991a47940074045a8ce0112007c261009219540508a33001e48dcb0b400f80920cd4390800e81431954024864304c202843908335051a585c007428d866a007c00a87cb1b71098605096972cc2025436180a324222ed427a8d3281431c840248335014202a614694c48143125c02480a100920cd4b9b926506b10126b3086092486098405482f500922e841048eb30eda3baa1ccc3ab1fb10d6692183570e4201241cb42f581320254b3096971636098436183f32c0213f41f540a984c205840548ba484c35b84b4b8bb5191a598404a92b526860fd432b84b881430d5c5da80a1016a4994130923e855f585c15782f4808318247b18e511d16570c78f80e108a6010413e84cf0ee50bd62a88e5a82c300b436183590c120bd4296830909f2058467742f586ae0d6419a82f5248615542a9802d0e4228cc91b96170ed60e5a1acc13f256a490c2aa8c8d06b24fac25d83b901ba053c44088190c12200c68b86df0d0a138459a435980d601b4772434781ba460a17ac52f066e490c2aa8553068e0bd43908643247e4e8c9f583590e290bd692182f525690d1e92182f5068e190c95a4347a4861c840e182f5068e0bc4388852f005a516c34986290bbe3f4c95a4347855e4ad217ac52f066e15542a9802d0e420ed4221864120f2195c2199351016a512404082f484db2c8c991407d80fa5db45cc8a8c844b308c5fa8a1703fb03fc227415b96e2024c41c8b7482b318d483790e70cf9024e5b8809314a6113a049c15b01262dcc0fe9579044a056458686450a6a022c7d5823926ea09b2112cb5f01262dcc0fe957900ea12b431b8b6b0a1a54045bb41fd82b607f4318850a83fb13a45bb86db16aa182c82b8b7082b72dc455d82a30bfe07f482787970449024e5b8809316ee056c5ba9563157618d40a788810c6248cc586415b81262ddc0ad864712860d84289415b81262ddc2f685130c622aea049c5b10df60d1c049815a868f1ac432488352435024e32485e90c6a0d1c0498670868f19242f48635068e19cc049c09310d10d1e240818f0d6219242f48635122209dc061845707320d1c2a287b50a92170442c8093909a024a2a4c21b210d151635886490bd2162c4288857277232da28ec33319f50d36101834c8a272c3415f96328a1b13b43d9850b82b22c32276ca53089e2dc2274c63516e102fe38b886f1a81027e0c08277017e1e2404f436986d233f455244df8d820d8498c44a1964a4f44522449f829e2204304880326be1b7411a44918732115a247cf691669067e7c3867b0d0e41ca023c047033d1236023910088f7011c2464467808e59d2231c0470e59004e023801288bf011c3aa409f808e027a22bc0470ea510e6023872e8867128c388847a87cb0a8c1548ac887c3153c30f43b594a23f1a16bc3c9040218ec16b868b0d1a16b49ed8a7481ab18dc25680d487075cc410094f883cf309457a86390dc61f6c85681a510f205c415381e704062a2c7b8932304b22cfc07b80710666457457a82a70c72307c1c1857118321b7437187db29fa00d21c1cc1f06662bd45ed84ad184a0e0c61683b50dba52cc60c43b584060a9c31c91df1ede5bb468085e7044e0cec193969b2f3a10cc965832887070a9c31c86db0bfe477a1bfd6b5064d0dce5c88e2516ed0d4e151966c869b18f481b432f8df60a920cdc19b033a4fe2192c6d12afa1bdc06d431dab462f7a18dc00d224d0c565838f3485e706a4541425386060d5c12942a58292035c1e286350bfa0feca34923a805f1b84017404d82120132141cbfb28622a4206bc23501ae0a9414142b7814a029c91e42a5854a0adc5bf863124b62d045fd943115220bcc5ef863726810bce30483b4856f0a9431a85fb155618c4587906f0faa077c0f980f71662252ca188b2727920c549c242a5827e0a9430486df0563037495942a5968217ec1008f992d2e2d0a148c7fd1465031e1a980c723e20c72141c2350176035c61b807b2e62) (ReplayFast.packedGroup 6 0x1bb4852800d03120df4304814f19ae221c3cc873b003a04245c992bd2766046c0d08cf70dfa4f3208dc29b0d221a5c08d401d829e221c3cc8609214a0df414d86ef0d221a5c378801d229a066408dc3010422088a00ec6091932429400e9375025e046c5308cab19160e5c03c41898c123342006c0b1015e1a4434b818880071a4434b800d015e02c4852800303130e2c1c0847d05f5000e00682ad019e000c37786f10eba1a9c87e803501fe1bbc3788c7b041e01540f5914b2b7213e40c494c918e631dc22c80b2855b1a9c01a86ef0de21b943768c99072e322c0cc811b229a0424af78b92801b1a9c06786ef0dca0ad40e682ad016a0ae41ab8b1b06b259bc1da800d19ee0eac2c185f286b3033c37786e50d4e0fbca2c8497071a50221abc6a7006a1bbc34886970de21b94376838b0702334487e80ff0f16416417d42b58d4e00d406786ef0de21b9437682b5055a0ae41ab838b19a2327487e937507250d5e15a8357055b1a9c14482ad060a0d621abc0cf016a43ec37786e50d4e32ac653966f09f20fbc1c69458856b033c001c6930d221a9c86290c9056a0774001966e81671a9cbb1400d8162029c05986930dda00341ab43b58d261bb4b6743ab8d261a4434b8695088a2e6a1d3c60919dd0e8e3f9845e872f1bbc37886e50dda047c8998b928727427c07f878a86b31a4434b905083bb1a9c0ee4357a0be18a21a3c3411f7d0c6629e930e80c314ec03042f58862191c8af425781ee095a178c1b103e24c1215bd30320fe1f4a148c85303e21f4a146d49f1f5909aead295e3115509a603f808529e20b245cb91c11c4e04d4879425b8e3e0d84a108bb50d7e12a2129c4d90b26389a0a6c33913e904560848ecf0e96377a04ac115005a2fec36e804d181a1afc12d8aed029a02542799641205a179c0498253257a0832129c63905461b74129414d84b62bb431c82a304123f2408a802d17f61b740268c0d0c160534299826901260acc32d8ebf0da20be2134c14d009a30344a48392829b182c12d82091f920454016804d181a05340ad902d02124af46ef86d11bc505363058aed0c720a8c1048fc906da0534159865b0da23afa12dc04d181a25242a38093022a282c3188b3513a6097453d42538a660be20a6cbfb0dba5aa417c853117a104565058075009a303438e8253022a024c15494fd0fae1f6439d88430b3a137c5e88b35029a025c5764115809a0454606425380ea0134606825b04a6056a12dcc0b141606c41b682a90bea4c0c21f87db17a205345768fc904120acc31c8c9b0dc505360268c0d0c62505459a89d314f50456816861504b60252050c20129f2415a026c115014201340078839029a01d40ad8a7b181617dc35682a92135053641c80a1029a09a4a188a4a84d3053c44087b11072028408a86df2c262a7c3568346840b1ec41c1414d801e1b0c0a641f98a962a620d1cffb124a4cca08ac115012a18240a78881109a20640d181f9078a1384344937283f3003c026815b00ea053c4448843110e1cec4408609014218d4258826b246615b41b081af148d068e0a788891086045404a81a3001e0134050807502b64fec53d41a3829e220441487bd0f6202843278593022a02548bd8101034628f432186312f2a5acc52582270862421c88781f3067628cc38d83190a6e44fc14141a38142003c52c804d1532053c443873b0c12536208ac0a103f228cc104814f110202840fc8a3303e618c408a86e104c104560a788812b7e068c08a41f9829e22041fd86fb0632035c36e80dd1005077e036806f226d074e1679776837f114c24d923282b3443c22940a1801e1b0c050814d8c6200da050c0a1001e053c44587db110e1cec4408609029a056c0df81d302b22cd20e9c7b1210e163481241bf829e2204304848f0dbe200c83f863915d90536007804d014219040a681f30a6a45ec07b81d30672022caa19786833f182484b414d829e22043d88609024e067c0a788810f62421c304933705a60ce404581be8143053c44087b1029a07cc050919a834718240d1414d851a01340a686df029e2204401945d24f10536007845305220ce432190f903be09a414d82b7029a4a3c59441df829e220c30481df1296408a0efcb29164e58f49c4414d829e222c3ed88891086221c39d8609056e2c2c47c8b292c7a19cc0a6873906ee077c0fc82050cfa0efc33c8483050a060407c8462856f053c443873b0c12520a148c453029e221c39d88810c1230ac4018683056e2ca41489482856f053c440884d0c12558c62d8aac85232acc1538b10851b01340a788870e7622043d8860900ea0a3436e86df0d0e2cc447f8b2505a6520c0f9829b091e09a619c82690fde0042146c14f1102200c31b863517a109ae31a86bf254201d412fc4b10fd1013602681d306720974299927284bb18c45da802d056e2b6a0e9c00f0ff5013606e814f110200b402688030dba0a0a026c04d0c12053c440871f005a074c32392d906c24c820e9c00f1102221c39d86fb1006345c36e80d7078a19cca8c815a809b18240a788810c62013451981f30f62421c25081a38c6e067a026cf1d0c862ed456d80a501064e3c26081d3074e003c38f802d029e220440c86090d86068c19d8b1d04ba130438f8a65009a13ea12ec02d0e3e18240078f1d15b6130404186bf029e)) (q (ReplayFast.packedGroup 6 0x531c8bc9267280a0af4440888b03e61f6c0e9860122da413c0ad8b3123fe2ba20e9c1d303990776a2e8bfa83a718249e88bfa821b1e748bd8a7680af027c02b8a5707b22a4202bc10900ae00c439183fb258e016c02e91e52ae634e400b80a32cf9015e0188723013e1e7402b810d039a06a40498f6728d64bc44108b0f0f720b640fd84e7157e02cc5b041cd94ee013c548410d813e0bcc5bc405f83e2043202bc09f02121e7402b86d107f647948dd934b1bae0e946e9405787f6372c4df90ed00ae47b49a49554806300c404f805f14ae2c3c2768101248e2de202fc031039a074c524805f15060aa416e405f806207340e9805f0469074e0e981dd01ae12c4154933483bb06bc5a096111829074e1978b472e610736018809f16fa114c61795fd054900c601882350db60734b988a90839b000c01882350db6027c0e682c903a6077448c8abf29e20cec1af91c12bbe3e2c5bf8017004a41fc89a88a3270e2e020eec1cd0062074c0ee8af729e2000c0ee8c2f0c6a073401881d315ee258c11a82c906760d7c8e095df1f16005c012913518621ac444f41dd839a00c40e982350db60774b988af883bb000c6de8331035e08d436d82c929e2470411c864306760d7c1ba91291f263e2c9968017004a44d461a41d3846a027c36d81d3170606ec61941d38c7205840dd807300e9058604f8073012500c637d80d706c207340188c33151e250c323860b02c218c457b416183f60f342f14031839a00c437d8361013e017c0d781d329e205820e9c6fb01ae12c41b0809f27f214dc2b588470fb60ddc318825080bf0cbc54840318df6035c1b0809f17062df44a184b10c8e182c01888690cee017c1284031813e1ec4a788abf00620d4a0e6c1cd0c6207341b083070df6035c0a788891086027c0e98abf15ee4fec51c41d38df6035c35f814f1112210c443873b0c1218e40e9825f16f9074e06b814f11161f6c443873b0c123e14a3190ad29a6536424184b3050a06041a5895f092107360a78883110208d436d81cd20fe44e457c41cd829e220411a86db039a222c164849f0c66027c83f8b7f15ca30ba0e6d07f15210706a1c8ab0833304fc36085310e4e182432091210bba191c8248537258627cc0e084fb0b0102ce00182c4813f0664059809f029e2204007903f046906660598283013d046e0f8883e816702cc08485d106060bbc5a3855701a21e746fe973117590346b988a1c81675e4438485d125160c0c05983df140e266c2ca8a1c816704243ce877522a257ecaaa409f986e2a545ff807d8202113a027c201061d007e2cd8023047a0b3c0e9842f282500762e98aa080071a9c00186170006013c00e86930d221a9c21684190c2217941738cc880070074001807d003e027c679401f8852007408d801d082e007a03ec6a70b7d013e353804f00fa02cc6a98cee81675b1c03ec01d009e33cc0018cbb016610ac03e40b3809e00746798003013f32ec3328cee809f013c00e86a7013e02cca2c80d12cde007408dc0030235063640a845e823733e465e866719d503460688573228102ce21696c6813f1a9c20b84fa809f013c8a5809f009e03446448ced0166104cb3840b399de00746798cdf28b2063204fd5fb009f1a9c059809f009e066400e86a7082e338ca2c966e816700741ee80b328b2046c6798c8919da33bc0c6c4eb0b66089208dc6a709f20f740cc8423003a02cca2c80030dca1bb437786f10d4e160c066818d21ba2274b37811b0e062e4c3c88caa831b00740018cd3190e33346628cd1197e32e413c818d018611ea0ccc6a709f502ce353804f013f00740018cf3197601f63338ce6803b1bc4376801d007a082410581e32815007603e801d00061bbc37886a70dda027c2148423085a43bc137847903ba073462e80b282371a9c87795f90609027e00e80030de21a9c3768ca7299e073203ed1e5003a000c37786f10d4e1bb468392c702f609bc252401d8236007406680030dde1bc435386ed00fa182438190ef03d60c1495a8479085610a4677407da3ca0076026864700fa14dc04f8609209200749d9409f813e1bbc37886ed1a0e05ec2428a32813f027c00e8198813f10a4216809f003a042204fc0030dca1bb437786f118d231dc3378b9280fb01f400ec6ef0de2007203ec07d013e10ac21483a6813f083c35384f9013d07e64ce8074813f083c02686470006066465d8c9719da339c061848124d201d407f810111aa2a7404f8f908333042463d407d841e01343778709033208446768ce703f249a466c8075007e27bc1eb971b004e31ec293810100f9084635384fe83f3339c934840300ea0f140fc420f8dde1b942c1914b0b01066606890e082370664662811b0e12083c2018401197e419c660420f82361a9c988411b841e046c668420f800632e40cc866f198906660cc8429199106663538228831304fc01b401f8d261a4435385db2cdd000eb838003002a01b400f8069241648aa097cf7108a5046e2168cc8801b034c1d84003801a000c9a6811b0716332208dc6a7060a3322006c6ef0de2003400ed0ef2b71003600181090d4e0074af786ef0dda003200ec0cf25d631ea006c0cf21d243bc0f595fb08f228ca001c0030312003400186a7060a0df4304814f110e1e6408d811d002e3fb2006c003009a0a6c37786f10dca) (q (ReplayFast.packedGroup 6 0xd7e98b803086b303fc80f4357aaf208921aac02d0061000e001839884b7000c12d41978006065a1a8c0030fc50cf6001874484f7000c13d432f8006567a18ec00319e100260018008862f000ca4b430f800644d2184c00307b50c16001945a85e7000c98d42ef80064b3a175c00320f10b7e00196fa859f000c17542c58006572215ac00324090ab60018308854b000cbad429580065a92143c0031f490a1600191808507000c14a427980060b7a12fc00306f109760018fb284af000c7304251800643da123c003289508f600196628477000cb34423580063ea2118c003205108a600195b28423000c8d7420f80063f82103c003257107f6001904083d7000c1d741e5800647a20f1c0031fc5075e00186f883a7000c35241cd95424ef4b068b4a8393141ca58856881af190c6de94f10472147c892923481771c2c01840818a5a00c202bc0032b21012e20f8708806300c402580572516179c2e880bb24b62d0415f8081034a071c617864b08da2f7c0498af8810300c4025805706061c941aa85d1066e0e541cd829b01ae14d42d4808122a5035e02b804b0176035c2e8925b2516179c18e8708812714d42d4405780ae024c5bf41c386721c4a049c0d700ae1c2402589db04020c3c04940d783860fec08280d68387015c0258b7f182a28745fd92f10ba22d020e0c4f324f5067e31a81618bfe0814154929e829309a468141298bfe0f5202bc057017702ec0fe814881a30f6438440bb81a208d41978a1c810f0d04133405780ae012c01880872caa2be202bc087009600c457c8057282a1c7405d8bdf0392305492d84ef0129015e0018031010e2be419c896700961aec1b682352a5a015c31987710a6a022c4fa8b411f565d3c11c94f126ea121c86390a505160ae489796eb1f3a4e348c9925d2e5a0ea40f240578552021c57c8fad069e015a043c1290c7208d436d803103f62b4c5a083330592021a094c6fb054e035c120836d03f6182c159874d0095021e0fd82a122e9012e018808702c250f4094804b029e222c3ed88810f6218245bf82a906e20ceca78925b16820d04843823503e609740e98771048d0586043803682530804947804a810f04a40258087001e08d409f9563038104a609f80030096021c0a78881109a003c11a86db0062478ca1c86890c86564422981492e16067c5934087810e04fc5a040878096003c11a808715f207ec6ac40878096003c11a8609009600c484790352b4e220407b81f30f7a04643b89232809730dc100804b17c230dc09483c3010d04a60258be1186e18ec06b86db20561ee4169868b20e20f245ff40878bfa3f5a025cc37040a17fc4348635039a1b6c018804b010e19143d48f9d03e6129c33881dd0466168407b83ec810f073436d834d15f5012e1dc804b126a2d12025c869039a1bec4b6803106660584373804b03ae04a40388087011611a457d81c319ea44dca6f933f0be1070e1dc822726c104a60eb812902c21b9c0188333039a1bec29a896d24de070c94b81e3047602d409881bd2355078e0e681610dce00c429a81d702524a5c93781c31a062bec220863512da0774a31867317060a6c0de823114ce0a3c05a86a107a2183c329862a8387340c57d844102c21b9c0e686fb12da00c40e1823d03ba53520e1c33303861ca42a08e812001070e1998fff038604d4966934482530ee431a81cd094e156c33885c30c8e04a419341d7806218d40e687a915f6078c11e81eb0c8e19249ab8327035a075c25382a30cf106f619981bd27c5075e0b086e712da00c462c9039172e075a0f5c1610dce25b4018867128c6129c5c18c5920725c8c0438441087a0d4428e41e382c21b9c0e6896d006233d40ee867128c6129c5c18c5920725c8c043843d14cd0776323864906fd012e0b086e700620ccc4348635039a14d40ee8019002e4e3467480871a32012c2538411026211dc338905f0c8e192411d837e83bb05843738031066621a44b681dd15f6081c67a94df065604d48ea864729a907760b086e70c6a25b4018808b04725d3c67a829b29be19cc8e086471f4d074e12b8316839b2ffc06b83fb0b4e30da0b0c0031f4a00c2086c4ab0e1100c60188a1d00620cbc11a80d18db6034204fc3c50e11015eb018b408063015c0ee803080af00c4086803100ae035c07d93b08063027c0f18b7f03a6027c0f180fb02c22afc02b870900620734abc8b810406420a0f1c1e30c6a015c0e981a902c21c2401881cd013e1aecb20820104a2179c1bb92250fa5078e02b80d703a606a40b081cd0e1200c42b197890bce0a1c6478af883a705840e68a3900ae035c38480312af22a4c04f8a570c922d3c548416180ae1c2401881cd2af2035c04f81611522295c54986350d6219240e98a4906822ada0e9c1cd02c200c402b870901ae55e45498a910bd21c8c36d80b314e24eec53b4161813e00c402b87090e46035c2b181e3050e05845bf826b0c6e2d040598bde82c3015c0f180fb01ae1b6c0b081a92a7e074c5a0416180ae035c36d816083c718d401880570e12035c36d86bb2c82179c82b41cd80ae035c36d809f152a2e0c0d480fb2a7e2d1461b81cd0c6a074e0d48fbf0e665bf20e6cc37152a015c06b86db15f60cf45ff4057839a153402b809f03a62e0c5ff81a900bd074e0e6854d013e21ec02682350db6) (ReplayFast.packedGroup 6 0x1841a88aa124fe5bfc60640d596961c8401880d502af2a84090cc0d0d7e173206acb4b0dbe1c8411a8beb0d7e03543238d4b27c103360668c50816b3efca48833b02ae057409293ab25ce2c0a030c061015a52cc628406180c203345c740618286018405a410782422d2a030c107015a14bc1568c510286310c0308a28820f00d493f8c0d01fe28b408340b5988602d401a40fd849a4f143bd877f20061f6416c824b06ed032e5148c0d01fa032c0a2d27d0e9249fa07ecaa10c6628a401880fd169649f493f8331223214c41288b8f003a314207ecc0d154203ec97740ad969602b481280fd0f6d050e1b68b8f00ae2e3c581813f012e2d2a090d7352c423dc208ad2f7006103b609a8239102611cc316809d0b264012046cb0324fa03b45508099011a2d2a076cb03181a158c0a5810101da4ef409f8b4b08b603f640f938081db3034080927d01da21d440d938081db2c0c36f8b4b027e2e3c9c092c5215902d66068563016a2a840d580fd24fa03b408481cf18c65532076c13f020d032e5a592f1184902d6606927d016a2d2c05dc6df01fe48c205ac0cb0ac602d405d40cb981a5cd40658c5101fe03b404c8107a7ba2d2a076cc0d160603fcb9a8beb073e2a82065c0cb0db616ec5f540cb8a7a309205ac09918a214ec606927d016a2fac320933c816b12b41ac4061850e14d44c08061011600c40de813902863f4c53080b5070a10ec4654061981a1cac0308aa0803b0db4280814b003a2d2c19886450472007c0ee9603173e032ca5f40cd819a0db401b96030db6422c3ed95a10e922faa066c36d16963294066836d194a422a066c6df0fa21f6c7c795a5064e164c066844324fe1b8a066cc250d661c04323963f0dc5032e3598c24803b1bec183801c817b04042e340b1a8023092056ca2901fe303204cc099296600c204cc631160604fc5c78c2506661b7404c86e90e3e18e462186e3112614e43ed881f105e5ba48568125034a05cc07b938081331b7409f8b8f062630941438beb0dba0cccb93900901320b7c0568537295e5ba2056cd4d0d3a1b1a04ccc252a66310a048c33128fe0bb202cc6450a62083a027c4f30e12004402783c107760f1c5ee8a030c1603fc49d943f03e24bc416182c10eca1e5c3e98b2d0ba210e4091812116d21f240bf82a906e20d2c1408222809f13cc3848011009e280c50d860b0956542431b881d100e1cec230807100b203dc9d995f907c6279202cc74f1455013e02c80ff0d1a139440e87f7009d016692484f30e1200443918bd50c1612ac236840515e21fd43d882d5032e4eca027c4f30e120044305804f080a12ac5f640118132153c2a8809109e6016400884652ea5004604884f3258e041c05e80990ade15dc2a880cb0e12004401680ad0da23fac3ba80b100ba4ac405f80a52aaa03343c88114819b4b1c0bd816f06664fba058c091015a1b4404884f3258e041c04c857701961c24008805b2562555400b80cd2e4902b604884f3258e041c05e80990aee153c0658709002200b47f98d0701da02c402d92b1002e006c056844902de34c4b928e03146903b604884f3269502c607680b108060ff46ce8ee304920c52058c37f016210046ca82491db903b6076814507fe3cb476c82491b21051679b8ee9049236a2076cd991e62092476f40cd815a05ba05ec091286a0bca04cd43b0d6e3534065809109e61c24008872301da026431180bd0da2041c96392b12e0e341c02d91e5002e4aac0568d31030a03344c7804f146d041e8858090817b4b4ca1d802d0d6e3fcc05e80990d422ed404884f30d6e0bf4083888f13de08a204cc09122161adc04884f3028a3534016809904520b6c0e9805b002e1372114c09109e6032c38486b71a9a50ec07692c700221c8ca108ff32aaa3fac9a6820b017e5c949ad92aa84172494a85823c81330244279809881db1adc07694b91fe60b6c0f541458452592a066c9b515e6025497894211565032e8a58090817b172c18b4091812245444c240b19dae09246c6409181221dd44c2409181220334b708ada81232614afd8090815b00b435b819b2cfa165c78d814481231c8c532964f0dee14cc2bf80ad00220244084825b2e2234e2056c01126aa004404880ad0ac61d6c9aa8edb1aae3b84773847f0179004600880ad805a1adc01e832f0415004600880cf00221194056902d057102b600880ad0de61bdc2b790f92876032c058977a81971bcc37b90f908ca1adc72d90a5016902b615786b70e4602b4058854f00820c6c065858306f60ce44df42af89e6016423286b7016a0abc85240cba5a650ec35b8d4d0e46075c27980cb016a0bfc2e28cfe819750ec35b8d4d0e4602c4896838c80231adc065826500220e2c3c9948d01960dd435b826500220e2c4f58d4d06b60df49538cff06ce13221c5c02d0aa20f82008c0cb06ea1c8cab884f30e12029c05180cb06ea090401692b12c0246ec02d934b23ca5cb400c8017003604741c0844900225accb32860b0c26145c758858507160ff43a58e0e87170dfc10d8f0a8023032c37a801087031914242437f9e5e100479540cb819614c4299915886fb02d48fc954086f313cc26392bc8197032c27992c681971c8c0cb948d0e4640b41bc80cb15b50de62be858686eb1bcca3241d196f60744b988b7a80cf421c81281f300cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1a60348268862f004420343138e3a1d7a0dcd6f303710c4600887b2812b025460740c586660312183cacd0b9d0c16af2848885d3042417442ff859a0c72179d6dd13290b7e31a801c800b193c35e800485a346fc399942c858717f43844087810e053a160c6bb22961b4a050cb35166e2abc9bb88550f72028215ac3c30e110ac608481cf02764af46ea42afa4a2586c15f8b10855b114cb668f708557102c701884084ab191415a40c585a24cfa060c0c50d5102361a18345067613540a59623024a0f9c8b884c30dfa0dbc33a846701821ffc24683a104a9000e001808c803b000c00e41e78006079a01ac00300690a960018794853f000c3cd428180060c9a0b2c00302c909de00194e284c3000ca91425d80064f9a12dc003278d095e001927e84a3000c93e424d8006132a125c0031c41092600195ca848f000caf7423f80065cca11bc0032e5108ce00194708453000ca43422780062632111c00317ed085e0018b3e841f000c60f41ff80062c520fac003171107960018bd283bf000c5ed41dd80062f920e6c003147d07260018aee838b000c57f41bf80062b1a0dec003161106b60018b948347000c5f8419d80062d420ccc0031859063e0018c4a8317000c609418580062caa0bac0031569055e0018b38829f000c526414380062a9a090c00315e903f60018a8a81f3000c53f40dd90ea2244801907700cd03561018f70809b0c849fb400fa93200c2001c04d001e01340de8333000604fcb7280d50c8628b411c814904d251fc9ba974f24024014863913b0be24e3490940d5827e1fea05bd2c71f7605d205ac459000d018697f8a8680930a8c1548ac4802714c412b400380060134164800f8c1220e461e82b08007000c00786c3256a00da007c00f009a190400185930d82074c0a7887f1f1e221c39d860910721b0c03081210092191c00980b5262901262c991f72e2a543c26e80ef01e601240d140b5801e01842b1804d10720fec001814f110e1cec30480131f22063c225814f110e1cec30488392b1603744768af30ce619c42a182ab04ee055a030c04d1072000c0a7887f1f1e221c39d86090b260184686864700264c54ac58b5915f9018602680030b261b040e984d1029e220441488390d8600c4a878bad0a0a141c2188125250e0126a198036801f003c36184f50b2606b40018185009a0824360825d0c82074c268814f10fe3e3c44088290c1200dc30b813f0bba085c775823f016a0912007c003029e221c39d86c10c1220e436180370c2e003c09f85dd0332191c009d5251609000e001801300b2182436180490c2e0672024c04d10725bcc2c986c10c120124a9682b08093035407e40138b261b04009804583a6389c23980f90765004e41c80030c86164c36081d309a2053c440804d009230f400980312986089c3048839009a30f4959963d029e220c30488390d862b44ad3900700c22d92009c643029e22043de86090b2614ac10792b300265e54323963d016e4f2a009c52b041e089cb1e82bf2b7a4f2a001c6430b261b040e984d1029e2204001804d0286011407c8013037d03e619884730472091a009c5930d82074c268814f110220643d8887f0c1216c441c80490d5614f45f98955167a2f6427184e103fe1cd407c95a7077a004a024c04d107230f440c87b10b62260c6078bed169a309c27184e1057e07fc35780f9210e0ef443b801383ea164400940458006053c2c986c103a61344321804d0286136c02485210a2a470444081bf1072470461e86431112210c43f8f8f110215a40d28045262a191c0c58a6304c20ce468d40499112210c43f8f8f107201220a1c889108621fc7c78881105220e40188bad0a0a10c4024d15f0c8e4c546228045838a2fb2001c6430b261b040e984d1029e22244218881105220e402681bd067214d40458003008a00c45d680491f960722022c643000606b4b79859301aa110c8ce80fd02865cdc02241bd9072013430494cb0db60ac20c6c59303be0294057823329b506160a788810f6220e403a96cd05b203fc510417bae9e40cca78415d83ca0c3a0abc18d0969051689994ce8287191423a939f08dd04ce11c813f0121048625e853108820f3a07ed24f0549035611b8736819b199c79340cb860a00c205ac42f229e00c2058c523006102b614f963081330f04384408da7ba2ce2030c1f30622080400ec0ad003a04fc5c7401d86da007401b402d835203ec1ce401d80c200b4628808d15420334018801d24fd0186030802d18a2580c06680b100610236046836d006d02360309603005a314461286b3019a473480c88ab0fb60dc414d8061130209a4ba74061805a03341b68c5116964e0c15f8c25239a1acc90790190536228c45587b10f7a578c84395bd154207cc1138243162e2c0a016cc25015a00b40188035028a10dc606402d80c200b46218035154203ec0468b8f03521b740e6937f01aa0b241b0812525ca2c0a016c03500c22a8407d808d171e06a401680cb0062344c36e80b51695018604c8035057e018401892511819026604c8b4a81ab03f49d594a2811b03540468aa1020f1c84063c535066e0baa046c13f16961bec046813300621c84090408d818e023206ac0c7027e041a063c0d51302031a06ac7210df62d2c06a8c430266050c0ab803081ab2d2c15f86df01aa) (ReplayFast.packedGroup 6 0xd5438f804d046a1b7403f408f8e3e031a016c013006a00b4047806901fe00749ef82168123041c026408f8156024401a802d01fe004c02680d70dba1a1c04082d5050a1ec432081210fa6023c12690ad03a1035e01a802d01fe0b7c9e740ab8122042401a802d01fe1c840e7829f18c6553431882508123007401a802d0026085c07f93de811f1c84103402d8446004e01a801d002618d421b4013802613e401a86bf00ea18d401682470212098407c93dd18fa3754a2b815729f6073a016c635009a01a40ab86df27ba3dc448380f703e6080c83b81190391004e1aa86dd009a1c7c01a8013046a0a1c00e8251086e21d40e4927102ad004e38f804d0a62023c04884bd0b0614dc1aa86dd048e00b402c8013054a001600283a4805b091c047809106aa1b7401a80ab01ae03e40ad81c9005a1dfc24c40d786aa1b7412891d881571c7c0268531097a160c29b835504660a1412a823f2abe055c0ff81a90155024602685310e3e13ecab9408f806a023c026871f046a094421b8090811f069401a8247011e02ae97688210ed2048a047c1a505be023a048c1a5038e08d40ad81c9215a1f4c3d8801d00d2080c8438156811f0d5436e871f009a023c9ee8157016608340e4408f86aa1b7438f804d017e091c0ad82350dc651340e4408387060072026c04d00c71b7cb98801c809b01340c4804d030a05d40fd801d04b63f5c1e48156809b18c40c28257009a5a5440d815709aa018c229871f032e056453a801c80c7055c02681850c86007436e83c901da216cb5d8280809b190c318801d06aa095c0c2845304b601340f1831d02b2113a026c20103fe4894031402986b200a2020d14700820e3a022cb5d03c20aea021c2250a7e2eda01cc631003d009632280810d95007e00f974f04720cc4a3f9370803f00e4010801f0592470411c833128fe190c055802501e603ac0ae85f92401009616491c104720cc4a3f94190c8602ac8798813240205440ae401f8592470411c833128fe190c0558021003e005c01281410086023c053804c8087190c055801f004a0b248e080f3002e0c3c0a094f1024a0cec11c83310042020c5cb80d7087a18b424b80430a6208cc1148507105620bc40d88a92a22062c0cc82b52061010e18490f107ae1ca484084230afd007e11c80210662010c00f8cf52539010e164823929e20b94321804521e6010c0484159829e04040ab413584663e82098c6bf1efa074a093c2df026a14cc18e86dd024e05640c7813108a207d2098c31d0a661b74093813502b2063c1f38069026206e4228845283731b741858399251104c636e86e30fb61bdc379813106e2067415082670379063e0938069063a055c0ad818b068204c20acc533063a1b7437187db10f21cec37486bf02b2063c0ad80751772422a0c7c533063a1b7409a81591122402409386f3227e10c4b59818f03ea09749ac418f8dba11420acc533063a1b744489009024e04d40ac8165895a01d20acd13f089a52a209ac31d0dba1b8c3dc80690a6a0614984801c8263221430386dd11223e3c442867f0261049e09a8533063a14d409381dd0a72077a093c6370dd214dc35f8717067614cc18e86dd0de601a437b812702b214e40fa826708a5056618e86dd0de601a437b821704ce0742093c6dd0dc61ee4448907702ca14e40fa8159024e07141218fac82cb07449018120826b14cc114831c82631bcc7d182f50e0900c618e8030818b0b2415387db0f5a0312076c3c90c0901962c98064818b55bc7bf409d893a5e3203fc1e703a101a60108188809b5e34b7540218c620ccc03f80570a660084bba8139026a53c4026831f0c8603b404e835d00d25d3c8518ce921e64804360815d05de0df204ec64300422034681407f80fe0c7409c833304722e7419e832900de0d9c26c872880ff5dd403f8125013a0074114820f1f2a42348da8280813b007404e80c500fe1b6ca4a40c5824a01fc8db84310c8604fc076409d824a01fc12f82c90a760794904882f115205943608593008901fe04e831d00fe1ca419e407f80fe50ca04ec6dd00fe007412f81a30c76027419986430472470419482bd0676094c94481ad03e650a47d6407f84be027409881390472164c32181b91c4e18bc03f978d274a340a04ec01d04be068c31d82810b16063c11383a70c060274434884d04ee4dca04ec239018a190c33894830c8e0a6c04e873c84bf08e4321808b0a6a0a1c949872904be0bca1d3c4ad031d0e761ce8f4a874b0a0400e80bf1251004e05f8633002618e40e6817515b204821c8c7a113ed0ad60808142817f0e9405f9791048d02fe8f280be8417027c3d082b50e8d02fe1d282470ba25c1c1d282470e4e0c0c35d83910c9a082cb9292c71a0e02fa1d2c0f721de57e21d0c1fb03910e7e71d811f1d510e767a885031cf90e66100801c872f0ccc09c832a845308a40c7853903310e4e1fe8708871b100c384438b87fe1c221c2c4b10e110dfe305870886fb140426e437b8a02410a018c52500610dbe294803086db110c0184367888a00c21adc51b00610d66223803086a31554018432f8aa600c2193c50f006105060a08030827304e4018432189b600c218ec52f0061053629a814c858b06841624253ade6094a18dc60d09990c16164830484d3328404a406d80da0df20a4cdbd0291)) (q (ReplayFast.packedGroup 6 0x15cace97388173042429983390eb900ae001805709e61c8c0158f230566429406380b901a608d40e5402b8ac60a8c96391e500b601746c28ea9002e00ac05181530f0a04740bf8e3a818f015c00180f709ee0acc12080c701730f4c05c40c793120de205fc20906fe3b2a057c057041209141f282b3193502b602b8209048a0f941598ec68157192c50140a9813e0b0cb65409780ae000c0ad8109012e01d40e78039015203ec6318dcb1baa1b446eb82a910ca4cd43e98669100502a602b815b10ca1f4c1028a0a812f000c008809714220414505402186fe18dc010409780ae056c0d480fb0ece4c0a048c05702b60814982408389d63bb202bc0030606015a02cc44f0129015e00180ab0006015c0848059205a13dc05f96012296017402d8df71bf6029c00d839307e637e2030c09f0e9d016600192590106015c04880590152025c9d78061015a0e14768800324b21c94104833512ea18cc05b40ad817e045c03a4097815204fc0418057020a293c36f80968153000c02c9259015205a410440a980ae04246ef40598006496409f80910106015c0fd8201187a02a405680af070a031c08680cb00b22ca45ec92f113f9032e4da8af325e259e2063c003187a4f3c22996cd09364bbc0408d14815f000c94680570212106a056c095166a29ec7e490250f7256845e8805900ea002c5f940a980ae080495e40978106015cb9893ae8123000c8a5902c81070b1c001405780ae02a400185d10105001609b86490009020e0018057034a020c056809101ba1b6c3258511020a2f42048c0ad01061b6c02b81a50c96025c0578003066e1c944ba89f88107000c0568057034a020c1ef86df0c9614445014083800602b402b81a50e4a020c59d81f1107e5c040638b2c810702b402b81a50106000c36f928b0bce024400182bf0dbe1c9407f9251204a032c80196148107000c15f8725012a02ec9288082815b015c0e3807508a60afc0568a25287e3082056c6df00ae071c0569731144102b600180750e4a03fc05690250196400c319909081bb000c36d872501fe407404193ce81230d343258af101222f5206bc4ad2a3902be001851124f102b609b92ef00e9015e00180ad205a02bc02b84f6815f02bc00140b987223cf2057c337248a1c941ca839b051643149e140ad800602ae816842d2515025e28880028127000c368934b2296024c707838d1c15024e1c583931c3102460498002811b5e341ce40879e863d541c98f4880e7000c03987250ba2114c97793dd010718cc0654073970a01cc22993dd0682126c2f5931c80e72e1436d8971059201cc98e8afd10f21b8c4489015054e5bb439d87db1f1e402434083770676023403bc1392c4501ce1648b850db601cc37193230fb64eb2039cb850936022c0a4817b03e6511a038c6db020201cc5c2826b00e2114c45188ab05921ec440187db05b24eb498e40738006174422993cf25de18cc24d931d01024ff2038d38706761b6cad2845329e24c74b66974c80d357b49524063a9e2114a02fc0ff00bd00d601a95bb144900d629f8034809b0aa44f2403982b605541914037875a5c6201ac53b142500b6332873e804304349ac401f870a0d4a00ec38f1ea1004e057902e800b1acc40b90308007018c009801d02b200140014013827e004a00ec0130122018c00f801d004200d40ab401f803a0084001c2df0006092c9e7401d80d2020c04b81bc8027004c00f802d046e056c0df81d1003a080c21a401f805a004c11b82df27ba00e40ff4013806e004c01682df003e190c125804d028608fc043404d85be004c00f824b00e601c2009c04d0c8200b405580130dba1a1c1b696b3050201dc929801c80ef013436f814f03e60d940fd81cc802700b4055804d08961bec03882df0dc61f6c00981cd054e5bb485681fb0dc61ee48438076802718c401682df0dc61ee41cc8012815701c416f8101279e0404196407180e202ac0f980ad009a0d941d040ad815601c400f83a081570aa4038802d01f20b7c055818b003e1b6c0e486e326463eb40dd8ad70fb61eb407d834504da0dda055c2df0c62072405586e326461f6c3d68fe906ed02ae36e868706aa0b4c03a87b1035e52d2038c02d01f2055c36f807103160aa436f82df1f5a5b9c19d8075071204d41aa407182b600b407c82df053900b6016804d01060b7c0c581a300e206f40348097812e0672038c249003e06749ee80f71ee202ec0d68339024e27b419f824b0dc61f6c0568377034a05e40b98071024a46640ec801f04960904093814b067a08b4394801d0f3e158c94c8789095e06da041c2df0db61b8c3dc8082806b03fc01a408f86821b6c37183470f721f14571402d803a01a4016824b2e6100b6034814b011e07fc2b080ab003a5cc400e8069005a055a055c1570df60b7c0ba80ab0dba1a1c1b696b30502440c00e40ab854e112c40196ed0fa642b40fd8077830221e40b893231f2e0964081827d017201dc1a587c70e81023e16f80370dbe037203fc36d08e900b636e836d042e5acc8aa82810772051a009d08702b20b62002c08f005a01fc00283550e3e004c35f821701ae088a03fc02d06aa1b7438f8013009a02ac059807e8157023c123802d06aa004c01a86bf0156085c1aa871f01af173407e40ab82ae056c55c80f8811f00b4009804d011e) (q (ReplayFast.packedGroup 6 0xa0e02b95f28503015caa1427d8636000a13cc057062e000a13bc313000509b602b859e821f043c001426b80ae1972134c0570b1d099e02b83e484c7131c001426180ae121a12fc057070d09761b1800284b70be4001425980ae507a12bc05721690956552800284a7015c637425180ae579a126c0572af5092e02b865a8493015c863424780ae4e72121c0572b2d08fe02b95388473015cace423780ae4292119c0572ad908b602b958e8453015c84242278daa000a111c5d50005087602b90c2842f015c7d5420f80ae4f2a103c05714a504ee02b813a83ff0c4400141f780ae56aa0fad76f0005079e02b8a7c83cb015c86941e380ae09a20f0c05720e9077e02b95ce83bb015c80241dbacaa000a0ecc05714bd075e02b965283a3015c97d41cf80ae27620e6c8a10005072eb2080028393015cae341c780ae56ba0e2d27500050706ada8002837f55e400141bdaa7a000a0ddc05729ad06e69fc8002836f3fcc00141b3930a000a0d6c9430005069e7e28002834713cc001419d8da6000a0ccc6cd0005065e38e8002832b1c8c001418f8d72000a0c5c05716d1062602b8b86830b015c52d418180ae2c2a0adc05702b505fe02b8b6282f7015c5b3417980ae2d920bac05714b105ce02b8a3082e3015c1b5416980ae2e120aec0570571056602b81ce82af015c4ef415580ae264a0a9c05713b9054602b89e4829f015c4f0414980ae2e320a3c60d0005050e02b82b282831b44001413f8db2000a09ac6d70005049e02b8ac28243015c4d4411980ae2e4208bc6cf0005043602b8a40820f015c58840fd80ae2aa2042c0571625002e001841b001500ce02b82a92b9d002e02b800b1c320acc08c400b9c32046402b800300161c74093865926e100b602b95d68017015c001800b024e55e4090802d020e3864004810d022e37c4852855f1c2e03f470a86cf00660c7419c823502f2075c0428262824f015c70c8135021a37c48528003024e048400597890abd04d60018057024e14dc008813f026a37c209fc1071c3231e433591d9113601d209cc00300ae04d62329370824f04840168e19001204d40938e1b027204fc70585b30bfe313a09fc27907f104e6083800b03b6105c70a41358006041c00493f902460b6c18981da824f048470c8faf0231048e00182e327f1048602b8e19218e04660868df08067015c0e78a5f1ba500b6001800b2f1200cc0838e19005a385c29e81171ba617fc02b8073027500b602b86fb020e1acc70c853700262e8c15c8df10cd600b2083c0571c32002c0838563022e374c0e881b10bfe285208bc057021a55ec6f841078bfe306c2fa8106821b087c1108de7025a3782083c357000503f629f85390bfe3112005c00b000503b602b95ea801b015c006403381da00cc04b863514f500ce076803300ea18d400185330e4618e419e8aec81db03b401980750206015c001800918de14cc391815b055203f436988732c9d03f600184f3038603f2081c0ed01d503f602b815b04123f2457682a12e0e3b1207cc0030bce590416140ed80ae05840ad40eb812e29ea06fc097132d00ce02b80330676056c3f38a9b140900ce02b856302b603b445b80eb034e06bc0d9803900661f9c502403386820d0c1ef82c92c46049409c853b0a12159c41f883d0f6220a422a86ff0a0e45bc34680df0eae00cc16940eb80ae056c075856c81db015c0ad81b118aa03aeb14884681a7015c7b540c78592588c092922f027100960128e4c811b015c0e8406b843e3ae201ac0351e1a088489984b6806b087410d91331e6d009608f8e1480170dfc20d8e188013000c02b808d198e034c004812500d63b4406385e70c1a00d4100859f00163c8c00888a103361194510842121ca2854a759069004a1d0a063cf5300ae01ac7688221043a3c8c84e800080d7000c06980c70c1a3f1420b812d0006034c30693a526ea1ae4004806b0bc21a7c11840c780061aec9d29375001201ac026d04b0d4608c2015c057182d007635d80028017015c0468a2b0b3e289c7918649200a3d52004c0090592023406391c10013000c02b802b011a034c00586bb01d60b340048f23009a03b400e80ef0642004caf982831ea2003c75480e314aa07e46fd40ef8006015c16680230d76086417e95c12b6d03b600180d30c1a3d4c9ba82211da1002602b80030d760b3485290b105f60bfcadb80ef0512164c004402b8006034c7f9842d1141002e06980eb003a015c06980eb011a031c1ef8e7d00563aa406e958f14be002c15483411e4615d479d400b80ae264c00589dc8057015c06980eb2bce00ac79d40eb8382000a015c08d07be0c340158f1681bb0ce418e914c8057015c04683df26a63c8c026834103a2015c046802b02b62774023866103ed00fe6db9345007e27bcb8286f52bb649ba05bc0b70411034e7a784f7011a00aa01ac08d018d00760468035003902367a7800301ba03ac87780d3221610b47f980ed073e37ec01d964b27e2042402a80e52d06029c25f8ba3011a003a076c05701d643bc0698ea9112e3a246fd816f026e06c452940dd81a60372075c00301a6032c27980dda562016c02e8dfb002e028c08e839e81a7000c8f281c100ae000c8f2889d21de073caf992fb2ca655b40ca96490c1a1752065d27b000500ae00180c7017237ec015927a818f) (ReplayFast.packedGroup 6 0x8dc124814304a6004c93c827f27ba0f7c227833104c20c144fe800b019202d2007c0010022025c084825318d6003c00b8019034a004c93c88032e9a09fc4348201072228ac0df8987144d004e00881950a620a140e283df0fbe004c3d89093145500660ca824f06ee0f7c3e980b324f2200a00bc00f0212025c0d48dc903ce005c0d4944706ed005e0d48c6b03e60ddc3ed87d30dc61de4a2183751b9200440ca863304220ddc0fb87d31bde2064818863504d5003e08480970412377403c81a906ee1f4c40c9031053100161208005001e0a84084814318d60832009c0f900c1003e002815b0482002604681df0869001615182410286001495e87910bfe07d4125400584820822000c02b000206dc2168004800f01040dc40058002004406540018002089c01581a3000e03dc0098775269a4bac002910b229647940518019001204742e58087001e039c0b8839300a1003e01581a323ca442c11392eb1fd64d3496380f704820dd400783812e5a082c95e4013800200ac0d1801700b5001e0008013017200ac0d182270c2616c46838ddf258e1dd4885914b000e37e46fb87eb0011004e00080130412080401581a32562377a01bc287263e080c07f87628063025c54040138056068c0a180ed256237b2000c00100620114963802b00764d34885914b23ca4ac40048db713ce004c6fb8ded01e602b401b4045828e00ee08d82b28063000401580cb028e10a4211815905d200240188635007600e40ec8043008a4f3c07f8046808b07e49e74043811a08b40e78a8480773a7c87487ce806304240ac8182802704dc262800901fe035a007ce371bee36048b18ea48003007400093a5246e4dd402640018056032c000805d001e004c21682b31c5e1f3c018811f023600ec067403184021e0c76a4013803a0a0c00780f102b217e410c92230046009c16582fb03a609441be8396801f01c4061800f071e004c85d90bd022a03ba007c02b01963a2403880c300e60acc21380a50062010c007811d01ba08dc0ae8049276900c601580cb1d1201c406180730566109c00480a5044a044466780d300620112039c6e90dd6505c03940d38056198c2168f5c81870294038802b01a6091c0f0913d03260024007821d0086030a052c07b000101ce374976a80e30004174973080bb00ac21180ca8033007485f82c901460724a764005803a017402d80a50146006400b8219023a42fc09f82f680030624000808d142a306c5f98c27036203fc36d8f93279e0cec135863929e22bca000c0010056062429b80d302ca00145158c45023203d404a4005800a546c32488a31d5e20640388113141501c697680b68003062400081670a7a01d4510813700e201cc54c4167945602c6622811905e20252002c075000a2882000c0cb005610b400040319c7e3a2484484d109ae00c2000c189019606847a382b302ce3d7437380010b6602c47af41a18056105497a840f08120acc7ae8f4d00123d0437386e9089a11bc5f68be30cd253ba0c4c225188205246278a272b62302a0c1c13b202105fe41f8179a9fa19b462a41719c723a9c08f8df882bb050c10496cd05723afa056c4c5015904d65358208823743bc01d823281eb046c81340e7841201e411c8ebe819f05646ff802d1b95033604f8fd6819713dc01540c3819a3d7a05bc1b102b500ae065802a815b0e1400440518cce3c8201bc2a902fd00ae015818f034e04d437386e9006e0144baa96510011014601581a7028e063c09a8249019e3eec9638256806f00dc06781e4806f00ac0d385cb0002063c09a86eb0dce051c79280b704363b4a015c1cd00563d5c5d1801302ca0574ac481cd1746004cb6f9145092a0684111402b805600dc11281cd0a6e332c02881891882312410295d309e1014629e8045ae62313a01bc1cd005608940ee8f651e4a02b401b8f4500a2122c2758e3d0162000413a821f008a3d64215842503ae002479f8eab01ea030c0c183a281630854ae240458ea25a9a01bc037242100ae0738f59005607340228f6503ba43ecb5340ad8a6e073437386f30c86186c09a80ad05361a6c29f80b0808b07349118837052e00740f682130dce04d2015cf5b02e25e5c324802b0dce0112015c1cd0056011600e813480571bac91180ad00564884022417181ce3d640b88249092656220b8c41907ed039e2f380e682cb004c8f5413f859205c2079c09902c903c617e82f7059207da074c0f301e2074a073c01d027d020698e82ac80ff020403f40e386720702035c15b013e02640bc403b8dd21bac3ae4035806a00ec005889d226604248778699066656e41ba8533006500d601d800b0d3243bc8999061113a0074084964b01c603940739683060207240088033067209ba019c00922661a64035889d01d20b0401a82a50066050475042c180123ba40a08ee680d7179c25b803500d503a611c80791d8900ee005906100765b84052964b27e24444074830f04310aee152807880af045c19e403980ae00e215cc0572a190ad602b82ec80070b0400142af80ae0aba158c057056101b6036800280230044001404980ae0122027c04f00050aceb248002854b015cae8422b8456000a14fc36900050a3614680028337066c001402f805e000a0afc15f00050a7602b83728537015c55e428b864a000a144c3150005)))) (q (q (ReplayFast.packedGroup 6 0x22740e8819102ed00a60ad8013294d00960018028802f000c040815b004a005a014c6db015d006600d815900320b240148163238100a600080070036015c0ac4027863a0cf200cc001000e006c0ac8117046a006c00181a50032056c5e28025056e2f42012c003178a192c03a40198002001c00d8159022e093419c81a5004a009c36d864b08a6126c097801903e605ac1ba40278006009c1ef8a250dbe02aa013c0ff05ae02c2012c003004a2f9c50182f1031500960129279093603fc19e901d0639009636d93cf01fe27ec02389f88037063c0e591e4803302ec0478152802f004c5ea8b2505ba2f3a00ac0110062025c0ad8ad3148d004e154815a800f063c0ce819502360562001c013000e5df40008003000e06cc00e827d0b9207ac16d81ac800f009c00c80030366179c0088007002a0f7c36f82bf22a243bcafd8279002e36dc11c846b135a41a44d9401584f2001c00a801b0272005c00181b30bce017c0ad8243192a0a3200dc019000606cc8a890ef2bf6005c6db8c2a802b001c00c80030366454487795fb02de36dc74480151856005e021813921de0ce43548dbe802b000c00c81b32bf6009c008801508a606c40c084ad004900569ee80bb016e04da003c001000e0b8c001801102b2006400a8139036657ec013801701f600d41f4866d003606ac6ea401ba7ba114a00bc001000e0b8c001801102b2006400a8139004e0fa400b82bf05520614b198268802f0aa4086401581be000409c8003036643bc00382db04ee009c1ef82bf0dbe0cec00881590032004c2f38015133226840aa801709a61ad415487db0d1e0a242dc8ef6802b02f40928d38800f009c009801d037a06b40dc80070526188c312802d0c3a596485d9333047600541a8836f00da1bdc09c80c0802b06e40d680070c4600b485d80272cb200440ac80190026000c0cb801d0082028c11b801521de43ec1f4801b1a4e086c60e401b835a001c311802d0006006400a81b30c4a11c4afd90ef22a2004c12a82bd005649447018a6e802b06b40038623005a004c12a82bd0022009c0018197003a037c1ef85cd134258cc15840078372000c0d98613035a00a400a800706a2014c9f540078052006c00a8013000e00b412a82bd037242ec99985370022065c00e8041046e00bc89b843100660224118826480670014a3b9725274e1412017c1b9002200740cb8041046e1b74014801b0026001c0168255057a06b404e91590c5e00f41328633000a5c9480a40298026001c0168255059606e485d9333004e59640088197003a00a402080a300a900a6017806f005100be31786f306dd00b60008013003a0b341678300800f06b40088159004e0064009801d0d3e1a841809157000e09549ba80050cae1864310836f0dee0ad40a1972504be37246e2821b1b8500ae506807b2579009e009801d05920d8412e81ad0602188c1a44019821207fc00c40238d0600ba00cc02300064ac40cb810f0212004407b81b30bce00740408019004e30ac9ee83df0142113cb0d8106804f0c74175816d004d006601180f70dba00649ee932303f659e200cc023002202040cb86fb003a18d400c8f76804f19041b6841d00fd008e08486990c860ce40a24019855e025200bd08b02a9004e000800303660b840d688372222000400e800303660b840d6883703fa06e400981ff18c207b40f48027004600441be835b06a20c9c31786f50375004e00082e105ce007400181b3035a20dc0fe81b912ae00440ac81871e2607b40f481d5004e008c1be800506b618bc321814304be5c946da8dc71b9236bc6e680e1061a09cc1174003a216000a003c001032e00741718e55000d000e00c8209000200440a080170032050c01681ff000609e420b801307e2010c0158123057600cc1608eb9043e3b12019c01104f2050c1f882bb21de00e47608d511c5a5b540194039853619bc77180831c6100ce7608ddd1aa23b0c7168ec920c21164275856520722f5a015c0010282005c0088019028600b40018279008607fc20b801307e243bc0a5801d0a6e00ec34f85890d420a7c01c802b0066225c830964b0602029c81c80d901ca08f40859147185601141478cad282208fa022c04502fa04ac3b787ed0cde3b04761903b1d990116731821f1cc900ae0008141003a36dc0b781251d12177c180833b047a161401582aa808743bc37986f52b7100ae1f88585008600aa01dc0010a6e050400b80030032050c13c8011005a07fc20b801307e243bcb70801d2bee0b1401c803b1b6e05bc0cd85df18c203a42c283b706f61e0c098832f00a601b41558043823e38b410f8e2a80775b8400e803a8027000413c90ef2dc2007400982e10d3e06e4630816f007744449f882948073004403c81df261e5b32016c1590212001412f97251bae372402682211b8500663188011003200b40f980450072010c01d8434808b00b400c90e900020424008815902820114026cdd71b9204b410f8dc4805b000400c8109002205640a08045027200b46e48dc30442375a016c011005a31fc09d4045aa42146495e403b82761464a90402b90c60f7a00cc33921de09e4adc8259007a43a48914003800205040cb8002802f004427b40078022065c003401380020b8413d81ac801f1b6c010400dae6203aa005c0970212003c00682910002) (ReplayFast.packedGroup 6 0xaa4003801d035e002c510401d81d60404000801b0212375200cc015002e0064000801b0012001c53284a7003a18d4081401d840200042f3809f2a89006600085e7001208040668075070a067a006c003015204140184009802e0004004801902b60014100800d013e051c00e8535067a050c104804903e90076000800902b6003404f8147000a01f40c2400d802e002410080010bce18d400c815b000a24d42d788550f7200340a38085050e4efc0c2400d8012006431a80010bce08042d788550f720054003800d04020b6407b8989040d003600b80090c6a00042f382010b5e21543dc89350032056c0a1820905b2040400680fd050e05ca006c00d0001006600480010bce056c00c809f2d95006600085e702b600140a3813d02f500260ab80050292056c07f80010bce051c00492b10039002600b815b000a05240a3801b01fe001c95892c72376375401f8a650275001600b800902b601ec002801902ae03fc11a820f0075007603583d31c12006c70340198002006c03d80090b6200540ad817502020014158803b041e0714a648fc28013001403d8003003200740048025012a0bc462240258d6219240158075036225f4012402b8c921b6c0f887d31146486c19d8341008e018a004c01d0032000c004807b153203ac55195b1150d007600e8009000a01ec0ed8003154616c45c5833b068200cc525402597160cec1af81e2803301ec004899f0b6200140018a2b0c921b6c00b87832b2a08d493c40098552000c0a58109012e040403d85b10016056409d8dc903ba376432480411455001600480050012006403d8a3d0202049c0768143021226d400581591ca50026001800900f62c14001800904ce050c00081fb041207d2004c0250012192436d807b00560cec1a080ed006a03fc01740358002179c03d9399136900be00085e70286082436d81f503f659e401e804d045618ccaca402b8c921ac413887010542228c45289b50f62213c07f82d505b21a2c11093b8804b0024324807b024e077c0ab80ff0002179c2f1400982b6192403d85b1004a2bb459a82a115be0022014c017050d0096aa9815a802f00ac00040158c260002009c1470001003615181f48003000c000800d02a204140ab400d804a0054006801700261a6410b4025802e003400180011eee1cc41ef8333005200bc51580252e6100be15386db0dc6529c15d80c4805326d408289ba802f005400680030002065400b8035005228ac143802f07be03544dd4035832a056c0ab828707be0afc01781212206053c0df809f058600da017c1950a6a090419c864504c64e8c0e54029832a00540068001005e0534014402f8002003400a8195005e0a1cafe83de805f00044da82a7003a072c0a18079017d00a605983de802f076c7bb4015800249e4001801502a2055c36d96ee802b000400e9279001a000c1548017002a28ac0da8160802f000400e81cb06fe0f4c1c897071e5d005636d82a91f5a21e4448834f2e620cec39d900907be27f4505804b018e072c51040138c8a022c19c8535131208a40bb82810506071c9ba87dd082234fa006c00101be003408080130212000c002844f136a28ac0ab826d11821b6c00581590276375c6e494a706fe1e0c11b8669031a4fb401a4013800249e406f8003003a0014006810104fe4f741c883df089e072c5158157144226d436d82d0801b000400180168003000407f801d0052072c009801d005206540ce81cb002a1b6c00080ff01ee00e4017800c807300740e586db02b65cc40108bd0805f2624114857b026900a600080ff02b604dc0d880150db603dc014800d05525cc498194a70fa618dc3d887bd17a226240458067049a5d3c59a4029800203fc0ad81370362005436d80290c7218d45764015800203fc0ad8015026e06c40488094802b000407f804502b50026199802e800300e40ca801d033a072c004837f2c02070c08480011c11002600a800902b500f616480772352031a01cc01502b600e401e803b03e24ab441f88a3280614f40464039802a00e401e86db00aa056a01cc63502d100560298015009e00f436d804d0db600e4b988c1a80730f2c97881f30072114a02ad54b086e4152029c01d03964ac4154837f2e0e37d2028c1a900bd00560278075003a072c009864300a2013c03a80e3002901460278075003a072c02883310c86036a028c01d0396004e009805104020b0c125405180263f241bf824a809f00f4027803d0db607c43e98046809f06c4a9f93050f620b640f986db03624c14401863906322cbc01c8ae6809b5b3498e9322808f55340f8817e807b00f402c4045803a072c021c0d1012900f601e800300820654001801d03960674154837f009e14c41c082450495010602082f1184101060f8883f0fa610dc0bc8760807b000c0ad808d206220744288069023100ee19693ce8073190c099403386620c1a000c093000100be0af8000805b0a2c000402b8332000200dc1410001001e003814723c9005607582010029006604b8a36802f267c08289a4800f006c0ac8007063a1b7400c853518560694001802b0102005c93b853b09aa48a497c829c8057006c003815902c61bdc0e382c92c4639741954007800e006c00c802b004a056419981a5286a30ac00b887520064be40ef954b013500ae00d815921de)) (q (ReplayFast.packedGroup 3 0x3fcb9080010bce3ddc4da807900c9006e07b89892e410036b988003001e002c00482a90042083400d801d001a2fb200ec00d03b6005c5f18385203d006e5828ae100522acc93590aa8033006c10080232e61003e00580090002179c02186db020a003c03a8021003e2f440068aec801f041436d800b0a66006431c800f15d90066000801b0a66002415485e704b5005e00b8026801f005c19e400d802e08d2005c00d001603ac95e8003001e29cc04c86372845003e00580eb001201444fe800f1455002e000801900360024154800b003a191401682b0803b00040a1820926aa07d2005c009003203ac00a80510202) (q (ReplayFast.packedGroup 2 0x76c580400d801e310403a8007026e0032000c00f00220004620400f83de003c00482f1000600140098a26801f0054002800f18150056094815a801f004c001400d8c6a00ea000c0190001002e0948c4e800f04a451340038016000c00386db0dba005c0574007801a5cc400a800f000e002c00480210036) (ReplayFast.packedGroup 0 0x4800300260014000800b000e003436d8129181603fc028820d153e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33714 : (runProg 6 (evenMask 217) (s33714,get4 s33714 0) p33714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4857 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1824,(R Z5767 u106 106),Z1824,Z1824⟩,⟨Z2680,(R Z7141 u44 44),Z2680,Z2680⟩⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5020 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6162,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7375,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4387 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1393 91),(R Z5298 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z6887,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z7592 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4688 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5627,Z1640,Z1640⟩,⟨Z2503,(R Z6993 u28 28),Z2503,Z2503⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z983 20),(R (R Z4883 u76 76) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1858,(R Z5801 u107 107),Z1858,Z1858⟩,⟨(R u117 Z2757 117),Z7173,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R Z5045 u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2022 71),Z6370,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z7440 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),Z4463,(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨Z2339,Z6911,Z2339,Z2339⟩,⟨(R u126 Z3294 126),(R Z7689 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4746 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5661,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,(R Z7023 u44 44),Z2572,Z2572⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z4966,Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5838 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7255 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4028 u76 76) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5240,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2071,(R Z6542 u28 28),Z2071,Z2071⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7514,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z644,(R Z4559 u106 106),Z644,Z644⟩,⟨Z1557,(R Z5560 u114 114),Z1557,Z1557⟩,⟨Z2415,Z6933,Z2415,Z2415⟩,⟨Z3372,(R Z7745 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z794,(R Z4815 u76 76),Z794,Z794⟩,⟨Z1723,(R Z5687 u114 114),Z1723,Z1723⟩,⟨Z2635,(R Z7064 u44 44),Z2635,Z2635⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3822,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z4991,Z1115,Z1115⟩,⟨(R Z1950 u46 46),Z6079,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2882 56),(R Z7303 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4199,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),(R Z5262 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6639 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u62 Z3181 62),(R Z7548 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨(R u91 Z1592 91),Z5600,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2453 u107 107),Z6965,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3427,Z7774,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z4833 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z5730,Z1779,Z1779⟩,⟨Z2663,Z7090,Z2663,Z2663⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4861 u76 76) u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1846,(R Z5773 u106 106),Z1846,Z1846⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7150,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5024 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z6218 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7387,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4415,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1458,Z5312,Z1458,Z1458⟩,⟨(R Z2319 u46 46),(R Z6891 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3246,(R Z7596 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z720 7),Z4707,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,Z5636,Z1644,Z1644⟩,⟨Z2507,Z7003,Z2507,Z2507⟩,Z3472⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3735,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1024,(R (R Z4892 u76 76) u114 114),Z1024,Z1024⟩,⟨(R u68 Z1862 68),(R Z5809 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7193,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5222,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2038 56),Z6390,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3018,(R Z7448 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z620,(R Z4491 u114 114),Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z5536 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z6919,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3315 u120 120),(R Z7695 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z770,(R Z4771 u76 76),Z770,Z770⟩,⟨(R u65 Z1694 65),(R (R Z5666 u106 106) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),Z7029,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z4971,Z1088,Z1088⟩,⟨Z1919,Z5846,Z1919,Z1919⟩,⟨(R u56 Z2830 56),Z7273,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5246,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2079 u120 120),(R (R Z6554 u28 28) u44 44),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7519,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z651,(R (R Z4568 u106 106) u114 114),Z651,Z651⟩,⟨(R Z1578 u27 27),(R Z5566 u114 114),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2429,Z6940,Z2429,Z2429⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z804,(R Z4819 u76 76),Z804,Z804⟩,⟨Z1729,(R Z5696 u114 114),Z1729,Z1729⟩,⟨Z2645,Z7071,Z2645,Z2645⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3827,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z4996 u114 114),Z1125,Z1125⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R u56 Z2890 56),Z7320,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4223,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R Z5269 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2204,(R Z6675 u44 44),Z2204,Z2204⟩,⟨(R u126 Z3202 126),Z7559,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z687,Z4631,Z687,Z687⟩,⟨(R u91 Z1598 91),Z5607,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6972 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3439,Z7806,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4839 u76 76) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5738 u114 114),Z1791,Z1791⟩,⟨(R u56 Z2667 56),Z7107,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z4867 u76 76) u106 106),Z917,Z917⟩,⟨Z1850,(R Z5781 u106 106),Z1850,Z1850⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7158,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5030 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z6278 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z7401 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4429 u106 106),Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5515 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,Z6895,Z2323,Z2323⟩,⟨Z3257,(R Z7633 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z733 71),(R Z4737 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1653,(R Z5642 u114 114),Z1653,Z1653⟩,⟨(R Z2530 u53 53),Z7011,(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,Z4924,Z1051,Z1051⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),Z7213,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3995 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z5227,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),(R Z6410 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3029 57),Z7481,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z628,Z4527,Z628,Z628⟩,⟨(R u126 Z1535 126),(R Z5543 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),Z6924,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3323,Z7713,Z3323,Z3323⟩⟩,⟨⟨Z777,(R (R Z4775 u76 76) u107 107),Z777,Z777⟩,⟨(R u65 Z1701 65),(R Z5672 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7046,Z2613,Z2613⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),Z4979,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1930,(R Z5862 u114 114),Z1930,Z1930⟩,⟨(R u117 Z2863 117),(R Z7288 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4087 u107 107),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z6562 u28 28),Z2083,Z2083⟩,⟨Z3117,(R Z7526 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z657,(R Z4591 u107 107),Z657,Z657⟩,⟨Z1582,Z5586,Z1582,Z1582⟩,⟨Z2437,Z6948,Z2437,Z2437⟩,⟨Z3386,(R Z7760 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z809 u76 76),(R Z4825 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1751,(R (R Z5711 u106 106) u114 114),Z1751,Z1751⟩,⟨Z2652,Z7075,Z2652,Z2652⟩,Z3614⟩⟩,⟨⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1129,Z5004,Z1129,Z1129⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨(R (R u56 Z2899 56) u64 64),Z7334,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4235,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1384 91),(R Z5276 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2212 u44 44),(R Z6695 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),(R Z7568 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z700,(R Z4649 u114 114),Z700,Z700⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5611 u106 106) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6977,Z2482,Z2482⟩,⟨Z3446,Z7815,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4843 u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5752,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u56 Z2671 56),Z7123,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4874 u76 76) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1854 68),(R Z5794 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2746 117),Z7165,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5036 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6342,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4440,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1475,(R Z5522 u106 106),Z1475,Z1475⟩,⟨Z2330,Z6899,Z2330,Z2330⟩,⟨(R Z3261 u125 125),(R Z7649 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4742 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1657,(R Z5654 u107 107),Z1657,Z1657⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7017,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3754,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z4929,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),(R Z5827 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7250 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4011 u76 76) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5236,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2058,(R Z6494 u28 28),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z7496,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z635,Z4547,Z635,Z635⟩,⟨(R u126 Z1546 126),(R Z5549 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,(R Z6928 u44 44),Z2402,Z2402⟩,⟨Z3333,Z7730,Z3333,Z3333⟩⟩,⟨⟨Z782,(R Z4782 u76 76),Z782,Z782⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨Z2629,Z7055,Z2629,Z2629⟩,Z3570⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3786,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1102 u30 30),(R Z4985 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨Z2869,Z7298,Z2869,Z2869⟩⟩,⟨⟨Z387,(R Z4099 u114 114),Z387,Z387⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5256,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6614 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3121,Z7541,Z3121,Z3121⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4603 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1588,Z5590,Z1588,Z1588⟩,⟨(R Z2449 u107 107),Z6957,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3415,(R (R Z7764 u28 28) u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4829 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5719 u107 107) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2659,Z7081,Z2659,Z2659⟩,Z3618⟩⟩,⟨⟨⟨Z270,Z3840,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5014 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1976,Z6151,Z1976,Z1976⟩,⟨(R (R u56 Z2904 56) u64 64),Z7347,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4377,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 Z1389 91),(R Z5286 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6710,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7588 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z704,Z4667,Z704,Z704⟩,⟨Z1634,(R Z5617 u107 107),Z1634,Z1634⟩,⟨Z2488,Z6981,Z2488,Z2488⟩,⟨Z3452,(R Z7844 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4850 u76 76) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5761 u106 106),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u20 Z2676 20),(R Z7130 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z882 26),(R Z4858 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1830,(R (R Z5768 u106 106) u114 114),Z1830,Z1830⟩,⟨(R u20 Z2681 20),Z7146,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5021 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6163,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z7377,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4391,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u91 Z1427 91),(R Z5301 u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R (R Z7593 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4689 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,Z5630,Z1641,Z1641⟩,⟨Z2504,(R Z6995 u28 28),Z2504,Z2504⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z4887 u76 76),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u68 Z1859 68),(R (R Z5802 u107 107) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2758 117),Z7175,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5046 u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2023 71),Z6371,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7442,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4467,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1490,Z5530,Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6914,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7692 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4749 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z7024,Z2576,Z2576⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z4967,Z1077,Z1077⟩,⟨(R u117 Z1905 117),(R Z5841 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7265,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4043 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5241 u114 114),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2074,(R Z6543 u28 28),Z2074,Z2074⟩,⟨Z3071,Z7515,Z3071,Z3071⟩⟩,⟨⟨Z646,(R Z4563 u106 106),Z646,Z646⟩,⟨Z1562,Z5561,Z1562,Z1562⟩,⟨Z2418,Z6934,Z2418,Z2418⟩,⟨Z3373,(R Z7747 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z798,(R (R Z4816 u76 76) u106 106),Z798,Z798⟩,⟨Z1724,Z5688,Z1724,Z1724⟩,⟨Z2640,Z7068,Z2640,Z2640⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z4992 u106 106),Z1118,Z1118⟩,⟨Z1951,Z6111,Z1951,Z1951⟩,⟨(R u56 Z2884 56),Z7307,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4203,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),Z5266,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6646,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7550,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z682,Z4624,Z682,Z682⟩,⟨Z1594,Z5601,Z1594,Z1594⟩,⟨Z2454,Z6969,Z2454,Z2454⟩,⟨Z3430,(R Z7792 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R Z4836 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5732 u114 114),Z1787,Z1787⟩,⟨Z2664,Z7093,Z2664,Z2664⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4862 u76 76) u106 106) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1847,(R (R Z5774 u106 106) u114 114),Z1847,Z1847⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7153,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z293,Z3864,Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z5027 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6226,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7393 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4419,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1459,Z5510,Z1459,Z1459⟩,⟨(R Z2320 u46 46),Z6892,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3254,Z7610,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z722 7),Z4731,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5637,Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z7006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z1044,(R (R Z4893 u76 76) u114 114),Z1044,Z1044⟩,⟨(R u68 Z1863 68),(R Z5810 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7202,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5223,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2042 56),Z6394,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3019 57),(R (R Z7449 u28 28) u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨(R Z1498 u125 125),Z5540,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩,⟨⟨Z771,(R Z4772 u76 76),Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z5667 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),(R Z7032 u44 44),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1089,(R Z4973 u114 114),Z1089,Z1089⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,⟨(R u56 Z2831 56),Z7276,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4076,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5247,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2080 u120 120),(R (R Z6555 u28 28) u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7520,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4571 u106 106),Z652,Z652⟩,⟨(R Z1579 u27 27),(R Z5575 u114 114),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2430,Z6941,Z2430,Z2430⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4820 u76 76) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,(R Z5697 u114 114),Z1734,Z1734⟩,⟨Z2646,(R Z7072 u28 28),Z2646,Z2646⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3828,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z4997,Z1126,Z1126⟩,⟨Z1959,Z6127,Z1959,Z1959⟩,⟨(R u56 Z2891 56),(R Z7322 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),(R Z5270 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,⟨(R u126 Z3203 126),(R Z7562 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z693,Z4643,Z693,Z693⟩,⟨Z1603,(R (R Z5608 u106 106) u107 107),Z1603,Z1603⟩,⟨(R (R Z2478 u46 46) u64 64),Z6973,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3441,(R Z7808 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4840 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R Z5741 u114 114),Z1792,Z1792⟩,⟨Z2668,(R Z7108 u28 28),Z2668,Z2668⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z943 u27 27),(R (R Z4869 u76 76) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5788 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7159 u44 44),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6286,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7408,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4431 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1470 u30 30),Z5516,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,Z6896,Z2325,Z2325⟩,⟨(R Z3258 u125 125),Z7641,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4738 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,Z5645,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7013,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1053 117),Z4925,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1873,Z5821,Z1873,Z1873⟩,⟨Z2772,(R Z7217 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),(R Z3999 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5229 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),(R Z6411 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3030 57),(R Z7484 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z629,(R Z4531 u114 114),Z629,Z629⟩,⟨(R u126 Z1536 126),(R Z5544 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),Z6925,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,(R Z7714 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z778,(R Z4777 u76 76),Z778,Z778⟩,⟨(R u65 Z1703 65),(R (R Z5674 u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z7048,Z2619,Z2619⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3782,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1098 u30 30),(R Z4981 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z5868,Z1931,Z1931⟩,⟨(R u117 Z2864 117),Z7293,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5251,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z6566 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,(R (R Z7527 u28 28) u44 44),Z3118,Z3118⟩⟩,⟨⟨Z663,(R Z4595 u107 107),Z663,Z663⟩,⟨Z1583,Z5587,Z1583,Z1583⟩,⟨Z2441,(R Z6949 u28 28),Z2441,Z2441⟩,⟨Z3388,(R Z7761 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z810 u76 76),(R Z4826 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5715 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2655,Z7077,Z2655,Z2655⟩,Z3615⟩⟩,⟨⟨⟨Z267,Z3832,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5006 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z6138,Z1973,Z1973⟩,⟨(R (R u56 Z2900 56) u64 64),Z7336,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4247,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1385 91),(R (R Z5279 u107 107) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2285,(R Z6698 u44 44),Z2285,Z2285⟩,⟨(R u126 Z3207 126),(R Z7578 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z701,(R Z4651 u114 114),Z701,Z701⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5612 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z6978 u44 44),Z2485,Z2485⟩,⟨Z3447,Z7817,Z3447,Z3447⟩⟩,⟨⟨Z864,(R Z4847 u76 76),Z864,Z864⟩,⟨(R Z1814 u67 67),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u56 Z2672 56),(R Z7124 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R Z4875 u76 76) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1855,(R (R Z5796 u107 107) u114 114),Z1855,Z1855⟩,⟨(R u117 Z2748 117),Z7166,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z312 7),Z3878,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6359,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7421,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4443,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1476,(R Z5523 u107 107),Z1476,Z1476⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,⟨(R Z3263 u125 125),Z7665,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4743 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,Z5655,Z1658,Z1658⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7019,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z4930,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨(R u62 Z2789 62),(R Z7252 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4019 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5237 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2061,(R Z6518 u44 44),Z2061,Z2061⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7502 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z637,Z4549,Z637,Z637⟩,⟨Z1553,(R Z5550 u106 106),Z1553,Z1553⟩,⟨Z2404,Z6929,Z2404,Z2404⟩,⟨Z3335,(R Z7736 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z783,(R Z4783 u76 76),Z783,Z783⟩,⟨Z1714,(R Z5681 u114 114),Z1714,Z1714⟩,⟨Z2630,Z7060,Z2630,Z2630⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3787,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1103,Z4986,Z1103,Z1103⟩,⟨(R Z1945 u46 46),Z6031,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2876 u120 120),Z7299,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4103,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),(R Z5258 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2128 121),(R Z6615 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7542 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4615 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1589,(R Z5592 u114 114),Z1589,Z1589⟩,⟨(R Z2450 u107 107),Z6959,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3422,(R (R Z7765 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R Z4830 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5723 u107 107),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2660,Z7083,Z2660,Z2660⟩,Z3619⟩⟩,⟨⟨⟨Z271,Z3841,Z271,Z271⟩,⟨(R u7 Z1141 7),(R (R Z5015 u106 106) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z6154 u44 44),Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R Z7356 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u26 Z452 26),Z4379,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u91 Z1390 91),Z5290,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6884,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3211,(R Z7589 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z705,Z4671,Z705,Z705⟩,⟨Z1635,(R (R Z5619 u107 107) u114 114),Z1635,Z1635⟩,⟨Z2498,(R Z6982 u28 28),Z2498,Z2498⟩,⟨Z3454,(R Z7849 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4852 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1818,(R (R Z5762 u106 106) u114 114),Z1818,Z1818⟩,⟨(R u56 Z2677 56),(R Z7132 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3674,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z884 26),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5769 u106 106),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u20 Z2682 20),Z7147,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5022 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6166,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7384 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z462,(R Z4399 u114 114),Z462,Z462⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5302 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2316 u46 46),Z6889,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7594 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4691 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5632 u114 114),Z1642,Z1642⟩,⟨Z2505,(R Z6996 u28 28),Z2505,Z2505⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4888 u76 76),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u68 Z1860 68),(R (R Z5805 u107 107) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2761 117),Z7179,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5049,Z1196,Z1196⟩,⟨Z2024,Z6382,Z2024,Z2024⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7445 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R Z4475 u106 106),Z599,Z599⟩,⟨(R Z1495 u125 125),(R Z5532 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z6916,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3303 126),(R (R Z7693 u28 28) u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z758,(R Z4750 u76 76),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5664 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,Z7025,Z2579,Z2579⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z4968,Z1079,Z1079⟩,⟨(R u117 Z1911 117),(R Z5842 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2818 126),Z7267,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4055,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1253 57),Z5242,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2077 u120 120),(R Z6550 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7517,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4564 u106 106),Z647,Z647⟩,⟨Z1563,Z5564,Z1563,Z1563⟩,⟨Z2423,Z6938,Z2423,Z2423⟩,⟨Z3375,(R (R Z7750 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z799,(R (R Z4817 u76 76) u107 107),Z799,Z799⟩,⟨Z1726,Z5691,Z1726,Z1726⟩,⟨Z2643,Z7069,Z2643,Z2643⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z4993 u107 107),Z1123,Z1123⟩,⟨Z1952,Z6114,Z1952,Z1952⟩,⟨(R u56 Z2885 56),Z7309,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4211,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),Z5267,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6666,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z7555,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z683,(R Z4627 u114 114),Z683,Z683⟩,⟨Z1595,(R Z5602 u114 114),Z1595,Z1595⟩,⟨Z2463,Z6970,Z2463,Z2463⟩,⟨Z3433,(R Z7799 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z845 65),(R Z4837 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨Z2665,(R Z7097 u28 28),Z2665,Z2665⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4863 u76 76) u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1848 68),(R (R Z5777 u106 106) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,(R Z7154 u44 44),Z2700,Z2700⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5028 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6247,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7398,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4425,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1461,(R Z5511 u106 106),Z1461,Z1461⟩,⟨Z2321,Z6893,Z2321,Z2321⟩,⟨Z3255,Z7625,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z723 7),Z4732,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R Z5638 u114 114),Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z7009,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),(R Z4896 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u68 Z1864 68),(R Z5816 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7204,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3975 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z5224,Z1210,Z1210⟩,⟨(R u56 Z2044 56),Z6395,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3020 57),(R Z7451 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4515 u106 106),Z625,Z625⟩,⟨(R Z1499 u125 125),Z5541,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2382 126),(R Z6922 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3319,Z7707,Z3319,Z3319⟩⟩,⟨⟨Z773,(R Z4773 u76 76),Z773,Z773⟩,⟨(R u65 Z1698 65),(R Z5670 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),Z7036,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,Z4977,Z1092,Z1092⟩,⟨Z1925,(R Z5855 u114 114),Z1925,Z1925⟩,⟨(R Z2851 u53 53),(R Z7283 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4079,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5248 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2081 u120 120),(R Z6558 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,Z7521,Z3115,Z3115⟩⟩,⟨⟨Z653,(R Z4583 u106 106),Z653,Z653⟩,⟨(R u91 Z1580 91),(R Z5576 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,(R Z6942 u44 44),Z2431,Z2431⟩,⟨Z3384,(R Z7756 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z806 u76 76),(R Z4821 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨Z2647,Z7073,Z2647,Z2647⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3829,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,Z5000,Z1127,Z1127⟩,⟨Z1960,(R Z6130 u28 28),Z1960,Z1960⟩,⟨(R u56 Z2894 56),Z7326,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4229 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R (R Z5271 u106 106) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2209,(R Z6690 u44 44),Z2209,Z2209⟩,⟨(R u126 Z3204 126),Z7564,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z695,Z4644,Z695,Z695⟩,⟨Z1606,(R Z5609 u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6975,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3443,Z7810,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),(R Z4841 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,(R Z5742 u114 114),Z1794,Z1794⟩,⟨Z2669,(R Z7118 u28 28),Z2669,Z2669⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1852,(R (R Z5790 u107 107) u114 114),Z1852,Z1852⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7163 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6307,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7409,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z515,(R Z4435 u107 107),Z515,Z515⟩,⟨(R Z1471 u30 30),Z5519,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2326,(R Z6897 u44 44),Z2326,Z2326⟩,⟨(R Z3259 u125 125),(R Z7646 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4739 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,Z5652,Z1655,Z1655⟩,⟨(R u121 Z2547 121),Z7014,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,Z4926,Z1054,Z1054⟩,⟨Z1893,(R Z5823 u114 114),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7244 u44 44),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4007 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5233,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2052,Z6442,Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z7486,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,(R Z4532 u114 114),Z631,Z631⟩,⟨(R u126 Z1541 126),(R (R Z5545 u106 106) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),Z6926,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3327,Z7716,Z3327,Z3327⟩⟩,⟨⟨Z779,(R (R Z4778 u76 76) u114 114),Z779,Z779⟩,⟨(R u65 Z1704 65),(R Z5678 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z7053,Z2620,Z2620⟩,Z3568⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3783,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1100 u30 30),(R Z4982 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1934,Z5907,Z1934,Z1934⟩,⟨(R u117 Z2865 117),Z7294,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5252 u114 114),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z6587 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,(R Z7529 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4597 u107 107) u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u91 Z1585 91),(R Z5588 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,Z6953,Z2443,Z2443⟩,⟨Z3390,(R Z7762 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z811,(R Z4827 u76 76),Z811,Z811⟩,⟨(R Z1760 u106 106),(R Z5716 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2657,(R Z7078 u44 44),Z2657,Z2657⟩,Z3616⟩⟩,⟨⟨⟨Z268,Z3833,Z268,Z268⟩,⟨(R u7 Z1135 7),Z5011,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z6146,Z1974,Z1974⟩,⟨(R (R u56 Z2902 56) u64 64),Z7337,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z436,Z4251,Z436,Z436⟩,⟨(R u91 Z1386 91),(R Z5283 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6699 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z7583,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z702,Z4655,Z702,Z702⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5615 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2486,Z6979,Z2486,Z2486⟩,⟨Z3449,(R Z7823 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4848 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5756 u106 106) u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7126,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R (R Z4877 u76 76) u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1856,(R Z5797 u107 107),Z1856,Z1856⟩,⟨(R u117 Z2749 117),(R Z7167 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z316 7),Z3879,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1184,Z5041,Z1184,Z1184⟩,⟨(R u71 Z2019 71),(R Z6362 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7424 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4447 u114 114),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1479,Z5524,Z1479,Z1479⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,⟨(R u126 Z3291 126),Z7673,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4744 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5657 u114 114),Z1659,Z1659⟩,⟨Z2561,Z7020,Z2561,Z2561⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4931 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5831,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 Z2790 62),(R (R Z7253 u28 28) u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4023 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5238 u107 107),Z1235,Z1235⟩,⟨Z2067,Z6526,Z2067,Z2067⟩,⟨(R u121 Z3055 121),Z7510,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z638,Z4551,Z638,Z638⟩,⟨Z1555,(R (R Z5553 u107 107) u114 114),Z1555,Z1555⟩,⟨Z2407,Z6931,Z2407,Z2407⟩,⟨Z3337,(R Z7743 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z787,(R Z4813 u76 76),Z787,Z787⟩,⟨Z1717,Z5682,Z1717,Z1717⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3789,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z6046,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2879 56),Z7300,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),(R Z5259 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6622,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7544,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4619 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),Z5596,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2451,(R Z6961 u28 28),Z2451,Z2451⟩,⟨Z3424,(R Z7766 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z825 1),(R Z4831 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5724 u107 107),Z1765,Z1765⟩,⟨Z2661,Z7084,Z2661,Z2661⟩,Z3620⟩⟩,⟨⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R u7 Z1143 7),(R Z5016 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z6155 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z7357 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,(R Z4383 u106 106),Z453,Z453⟩,⟨(R u91 Z1391 91),(R Z5292 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6885,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3231,(R Z7590 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),(R Z4675 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5625,Z1637,Z1637⟩,⟨Z2501,Z6986,Z2501,Z2501⟩,⟨Z3455,(R Z7851 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4853 u76 76) u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,(R Z5763 u106 106),Z1819,Z1819⟩,⟨(R u56 Z2678 56),(R Z7134 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4860 u76 76) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R Z5772 u106 106),Z1845,Z1845⟩,⟨(R u56 Z2683 56),(R Z7148 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5023 u107 107) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z6194 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z7386,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4403,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R Z2318 u46 46),Z6890,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3245,(R Z7595 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z719 7),Z4703,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,Z5633,Z1643,Z1643⟩,⟨Z2506,Z7002,Z2506,Z2506⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4889 u76 76) u114 114),Z1023,Z1023⟩,⟨Z1861,(R (R Z5806 u107 107) u114 114),Z1861,Z1861⟩,⟨(R u117 Z2764 117),Z7189,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),Z5056,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2030,(R Z6386 u44 44),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,(R Z4489 u114 114),Z609,Z609⟩,⟨(R Z1496 u125 125),Z5534,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),Z6918,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3306 126),(R Z7694 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z768,(R Z4770 u76 76),Z768,Z768⟩,⟨(R u65 Z1692 65),(R Z5665 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),Z7026,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z4969 u106 106),Z1082,Z1082⟩,⟨(R u117 Z1914 117),Z5845,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2825,Z7270,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4067,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1254 57),Z5245,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,(R Z6551 u28 28),Z2078,Z2078⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7518 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4567 u106 106) u114 114),Z649,Z649⟩,⟨(R Z1574 u27 27),Z5565,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2425,Z6939,Z2425,Z2425⟩,⟨Z3376,(R Z7751 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z800,(R Z4818 u76 76),Z800,Z800⟩,⟨Z1727,(R Z5693 u114 114),Z1727,Z1727⟩,⟨Z2644,Z7070,Z2644,Z2644⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z4994,Z1124,Z1124⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R u56 Z2888 56),Z7314,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4215 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5268 u106 106) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6674 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3201 126),(R Z7557 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z686,(R Z4628 u114 114),Z686,Z686⟩,⟨(R u91 Z1597 91),Z5603,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6971,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3434,Z7801,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z847 65),(R Z4838 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z5737,Z1790,Z1790⟩,⟨Z2666,Z7102,Z2666,Z2666⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4866 u76 76) u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1849,(R (R Z5778 u106 106) u114 114),Z1849,Z1849⟩,⟨(R (R Z2713 u114 114) u120 120),Z7156,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨(R u71 Z1167 71),Z5029,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6271,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7400,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4427,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1464,Z5513,Z1464,Z1464⟩,⟨Z2322,Z6894,Z2322,Z2322⟩,⟨Z3256,Z7630,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z725 7),(R Z4734 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R Z5641 u114 114),Z1651,Z1651⟩,⟨(R u57 Z2522 57),Z7010,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R Z4903 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1865,(R Z5817 u114 114),Z1865,Z1865⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7205 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3983 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5225 u106 106),Z1222,Z1222⟩,⟨(R u56 Z2046 56),Z6398,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3021 57),(R Z7452 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z626,Z4523,Z626,Z626⟩,⟨(R u126 Z1530 126),(R (R Z5542 u106 106) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2384 126),Z6923,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z7710,Z3321,Z3321⟩⟩,⟨⟨Z774,(R (R Z4774 u76 76) u106 106),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5671 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u58 58),Z7038,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,Z4978,Z1095,Z1095⟩,⟨Z1928,(R Z5856 u114 114),Z1928,Z1928⟩,⟨(R u117 Z2862 117),Z7285,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4083 u106 106),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1279 121),(R Z5249 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u120 120),(R Z6559 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3116,(R Z7523 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z654,(R Z4587 u106 106),Z654,Z654⟩,⟨Z1581,Z5579,Z1581,Z1581⟩,⟨Z2435,Z6947,Z2435,Z2435⟩,⟨Z3385,(R (R Z7759 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z807 u76 76),(R Z4824 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1739,(R (R Z5708 u106 106) u107 107),Z1739,Z1739⟩,⟨Z2649,Z7074,Z2649,Z2649⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5002 u106 106),Z1128,Z1128⟩,⟨Z1971,(R Z6131 u28 28),Z1971,Z1971⟩,⟨(R u56 Z2897 56),Z7332,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4231 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R Z5275 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2210 u44 44),(R Z6694 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),Z7566,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z699,Z4647,Z699,Z699⟩,⟨Z1614,(R Z5610 u106 106),Z1614,Z1614⟩,⟨Z2481,Z6976,Z2481,Z2481⟩,⟨Z3445,(R Z7813 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),(R Z4842 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z5745,Z1797,Z1797⟩,⟨(R u20 Z2670 20),Z7119,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z4871 u76 76) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),(R Z5791 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7164,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z3876,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5035,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z6334 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7412,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4439,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1472 u30 30),Z5521,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2328,Z6898,Z2328,Z2328⟩,⟨(R Z3260 u125 125),(R Z7647 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4741 u76 76) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,(R Z5653 u106 106),Z1656,Z1656⟩,⟨(R u121 Z2548 121),Z7016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1056 117),(R Z4927 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1894 u53 53),(R Z5826 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7249 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z334,(R (R Z4009 u76 76) u106 106),Z334,Z334⟩,⟨(R Z1232 u120 120),Z5235,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2057,Z6471,Z2057,Z2057⟩,⟨(R u121 Z3045 121),(R Z7491 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z632,Z4535,Z632,Z632⟩,⟨(R u126 Z1542 126),(R Z5546 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6927,Z2401,Z2401⟩,⟨Z3328,Z7725,Z3328,Z3328⟩⟩,⟨⟨Z780,(R Z4779 u76 76),Z780,Z780⟩,⟨Z1706,(R Z5679 u107 107),Z1706,Z1706⟩,⟨Z2623,Z7054,Z2623,Z2623⟩,Z3569⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3784,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1101 u30 30),Z4983,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1936,Z5931,Z1936,Z1936⟩,⟨(R u117 Z2866 117),Z7295,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4095,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5253,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2095 57),Z6594,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3120,Z7539,Z3120,Z3120⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4599 u107 107) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1586 91),(R Z5589 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2448 u107 107),(R Z6955 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3412,(R (R Z7763 u28 28) u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4828 u76 76) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5718 u107 107),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2658,Z7080,Z2658,Z2658⟩,Z3617⟩⟩,⟨⟨⟨Z269,Z3835,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5013 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R (R u56 Z2903 56) u64 64),Z7342,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z440,Z4371,Z440,Z440⟩,⟨(R u91 Z1388 91),Z5285,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6702,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7584 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z703,Z4665,Z703,Z703⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5616 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6980,Z2487,Z2487⟩,⟨Z3451,(R Z7828 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z4849 u76 76) u106 106),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5759 u106 106) u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u20 Z2675 20),(R Z7129 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R Z4881 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u68 Z1857 68),(R Z5800 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2755 117),(R Z7168 u44 44),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R Z5042 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2021 71),Z6366,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7434 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1485,(R Z5526 u114 114),Z1485,Z1485⟩,⟨Z2336,Z6908,Z2336,Z2336⟩,⟨(R u126 Z3293 126),(R Z7683 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4745 u76 76) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2563,Z7021,Z2563,Z2563⟩,Z3522⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,Z4935,Z1070,Z1070⟩,⟨Z1902,Z5837,Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z7254 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4027 u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5239,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2069,(R Z6538 u28 28),Z2069,Z2069⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7512 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z641,(R (R Z4555 u106 106) u107 107),Z641,Z641⟩,⟨Z1556,(R Z5557 u107 107),Z1556,Z1556⟩,⟨Z2413,Z6932,Z2413,Z2413⟩,⟨Z3341,(R (R Z7744 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨Z788,(R Z4814 u76 76),Z788,Z788⟩,⟨Z1720,Z5685,Z1720,Z1720⟩,⟨Z2634,Z7063,Z2634,Z2634⟩,Z3593⟩⟩,⟨⟨⟨Z194,Z3821,Z194,Z194⟩,⟨Z1114,Z4990,Z1114,Z1114⟩,⟨(R Z1949 u46 46),Z6054,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2881 56),Z7302,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4119,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1370 91),Z5261,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2145,(R Z6638 u44 44),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7547,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z679,Z4621,Z679,Z679⟩,⟨(R u91 Z1591 91),(R Z5598 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2452 u107 107),Z6964,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3425,(R Z7767 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4832 u76 76) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R Z5726 u114 114),Z1773,Z1773⟩,⟨Z2662,(R Z7085 u28 28),Z2662,Z2662⟩,Z3632⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5019 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6158,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7360 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4384 u106 106),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u91 Z1392 91),Z5296,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6886,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3232 u64 64),(R Z7591 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4687 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5626 u114 114),Z1638,Z1638⟩,⟨Z2502,Z6990,Z2502,Z2502⟩,Z3456⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z4854 u76 76),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1821,(R Z5766 u106 106),Z1821,Z1821⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7135 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33714 ok33714)
