import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 6272640659568023879692) (lf 57349)) (node (lf 123708011454609) (lf 1053942377691824182) (lf 972867685774458916) (lf 123708011454609)) (node (lf 15369576643) (lf 8633977032190565351452) (lf 15369576643) (lf 15369576643)) (node (lf 13208400242012121219142) (lf 1116998268757917760) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 109960357789828) (lf 3260783) (lf 720657310548230164) (lf 109960357789828)) (node (lf 90067113590792198824411146) (lf 1026940570868416602) (lf 972891881070067792) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 1026930672914726952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 8634103170363527299168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 12886007872) (lf 7305649325995941199894) (lf 14026940557)) (node (lf 12550856883) (lf 16643981356) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 1026940568519524396) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315055288) (lf 1044912088490803208) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043618171440365453450) (lf 9060401192) (lf 101165405290522) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 128657491050586) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 8633913996089433210934) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 7969786148149640167432) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3457357) (lf 7453277316283856453644) (lf 1335429)) (node (lf 15235063971) (lf 105562176667712) (lf 101166210596902) (lf 15235063971)) (node (lf 56630151028807) (lf 8412724189696705167388) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 1026930672914841672) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 7305703368091958116372) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 1117015862219309152) (lf 972888576495386698) (lf 11068262641749675245580)) (node (lf 51132727140365) (lf 1026943867054456872) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007735) (lf 738667312957390860) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 15033524320) (lf 7969786155846221561878) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 12214517814) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 981884780365135924) (lf 14698569875) (lf 14698569875)) (node (lf 16510730430) (lf 6272568599774962565128) (lf 16510730430) (lf 16510730430))) (node (node (lf 88521223397517) (lf 109960223064108) (lf 7305658338692754096160) (lf 88521223397517)) (node (lf 12953575583) (lf 981870486713860124) (lf 12953575583) (lf 12953575583)) (node (lf 53332555735073) (lf 8633995060882726027318) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 972852292611670024) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 972854491634925580) (lf 1409392645)) (node (lf 125355399856260) (lf 1035937874518523976) (lf 7969786166841337839658) (lf 125355399856260)) (node (lf 44535120453641) (lf 128649974349864) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 9150639012831959007304) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385055) (lf 3539325) (lf 1044943975133790228) (lf 385055)) (node (lf 11879702695) (lf 112160655638556) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 981884780365135916) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 101166210785318) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 85771235524636) (lf 936831192174034966) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1026930672914726964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 6051252706886319079432) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 100064618266676) (lf 6494001601647080685604) (lf 2214846487)) (node (lf 106115691389089) (lf 1053928081825562652) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 9150639002936354357302) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 7969660049559096819724) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3375461) (lf 8781325800401094754324) (lf 319495)) (node (lf 819750800901554310) (lf 1035940071326973963) (lf 7969930285327948841008) (lf 819750800901554310)) (node (lf 14027399305) (lf 1035927976698888232) (lf 14027399305) (lf 14027399305)) (node (lf 129207851638955) (lf 1053965465221333078) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 327691) (lf 7674539171474529533974) (lf 1695919)) (node (lf 3288703017) (lf 15033172008) (lf 3288703017) (lf 3288703017)) (node (lf 16040714439) (lf 1116998268757737516) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 972886379418288198) (lf 2023607) (lf 2023607))) (node (node (lf 50031738707987) (lf 1053928081825431563) (lf 1044925283838492698) (lf 50031738707987)) (node (lf 11585104751532957843482) (lf 13690912844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398212635) (lf 1035947767908483124) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 738665111987978248) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749213) (lf 128649974415371) (lf 7305703376888051138596) (lf 35736342749213)) (node (lf 1597507) (lf 7379535384781250838556) (lf 1597507) (lf 1597507)) (node (lf 195720855199842) (lf 9150566947541339553850) (lf 195720855199842) (lf 195720855199842)) (node (lf 3473723) (lf 6125012663782550487052) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 1044926382410612748) (lf 548869)) (node (lf 1008911880453079184) (lf 981886982677020730) (lf 828759099599880230) (lf 1008911880453079184)) (node (lf 15369609417) (lf 8265060165114212745244) (lf 15369609417) (lf 15369609417)) (node (lf 131407277777123) (lf 8634058116775067467840) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 221195) (lf 3375473) (lf 7674584206371291693076) (lf 221195)) (node (lf 129205167022243) (lf 1053962168901124186) (lf 127557845844056) (lf 129205167022243)) (node (lf 129207314784459) (lf 1008918473160097832) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 9150639028225121796196) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 13690830855) (lf 6494001593950499291158) (lf 11879587985)) (node (lf 12550824083) (lf 13422362676) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1026943867054456876) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007709) (lf 6493920521460625080328) (lf 1007709) (lf 1007709))) (node (node (lf 18143888236557) (lf 123151745089547) (lf 1044943975536443418) (lf 18143888236557)) (node (lf 35738356211759) (lf 128657893703776) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 8043645207327418089526) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 909828288926007304) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3211601) (lf 909828289194442764) (lf 1597575)) (node (lf 12013887651) (lf 1008911876090232843) (lf 7453376409769309945894) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8634103132980131954716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 8265123239698251857992) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 792714904586289172) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 1117018061242564708) (lf 127557845106776) (lf 1433647)) (node (lf 1495245659191222284) (lf 105557411659820) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1007715) (lf 101165137092630) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 15436144742) (lf 972878684648833046) (lf 10403111059)) (node (lf 105015777091751) (lf 128655075131446) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777813) (lf 981886979388424244) (lf 1777813) (lf 1777813)) (node (lf 17249018081) (lf 7453160220494521352200) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 9060401196) (lf 828759099197227040) (lf 103914386186381)) (node (lf 12819292335) (lf 1053928081825529884) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600452128) (lf 1026920777310191670) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424553) (lf 5534689831825006821388) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 6051207677487115059220) (lf 10000343173)) (node (lf 25841275035683) (lf 1117002667811340360) (lf 127555698245674) (lf 25841275035683)) (node (lf 1477229061188665352) (lf 105557411659816) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 58830516477995) (lf 8265123241897275113548) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 9060057099) (lf 7969930269934786052116) (lf 1187975)) (node (lf 12819226795) (lf 126454307012636) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1116992771199516716) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 891809491497566256) (lf 958517) (lf 958517))) (node (node (lf 10256777031044682629126) (lf 837755301926486044) (lf 6051252716781923729434) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 981896874993221684) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 7969714090555602108424) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 109960223064116) (lf 7453232293481722200100) (lf 4228112411)) (node (lf 106115557171361) (lf 900805692213329948) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181459523) (lf 8265042167208377647162) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 5682272791614206427148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3506533) (lf 6493947549655459119124) (lf 1368199)) (node (lf 8486322024707295297670) (lf 119856096297046) (lf 1071984266475061296) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 900825483422728232) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071985919098699946) (lf 1117018059967332438) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 1138732) (lf 6125039690877872898070) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 16643981352) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 1008916274136809516) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161204) (lf 127557308473424) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85232590957989897410068490) (lf 9060057128) (lf 7453232287984164061210) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 126457528238156) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 1035951066443415604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 7305658325498614562824) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293649) (lf 837769595577647158) (lf 1044931881579446308) (lf 53330676293649)) (node (lf 6644392003) (lf 8412553052910864777244) (lf 6644392003) (lf 6644392003)) (node (lf 15906676963) (lf 8634103149472806371386) (lf 15906676963) (lf 15906676963)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 7453250294686092181516) (lf 548875)) (node (lf 2885984291) (lf 1026922978950807610) (lf 7969786164642314584102) (lf 2885984291)) (node (lf 1876173) (lf 981870486714236956) (lf 1876173) (lf 1876173)) (node (lf 131407277777095) (lf 8634085138372831739968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 3482023) (lf 7305658332095684329492) (lf 1269899)) (node (lf 1053944578863022218) (lf 1026943867054456843) (lf 7969930293024530235454) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 1117004865827602472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 666607519493423112) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 704523) (lf 7969741119849947774998) (lf 1204243)) (node (lf 11363716796102272647188) (lf 15033172020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 1035953265466703916) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7674512142180183867400) (lf 1941693) (lf 1941693))) (node (node (lf 51129505521685) (lf 128649974317067) (lf 1044946174559731738) (lf 51129505521685)) (node (lf 96111964126363120197550110) (lf 136354743648356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 900819986804178998) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 127555697967112) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7305766414088694906892) (lf 1335443)) (node (lf 29140078370853) (lf 1116998268757737483) (lf 1044943976341749798) (lf 29140078370853)) (node (lf 127007486189767) (lf 105557411594280) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835916005) (lf 8412724213885960978504) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918813498284261508) (lf 3187075) (lf 7305766418486741418004) (lf 918813498284261508)) (node (lf 7449485359) (lf 1117021359777448042) (lf 7449485359) (lf 7449485359)) (node (lf 15906480331) (lf 119852807651372) (lf 15906480331) (lf 15906480331)) (node (lf 811059) (lf 792721503602212896) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 15704612970) (lf 7453376400973216923670) (lf 14161240211)) (node (lf 105015642841255) (lf 112162668904506) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 1008911876090232884) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 1044917586049024008) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 123151745122315) (lf 101165807943712) (lf 103914386137229)) (node (lf 35738356162593) (lf 864776894657429532) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 8265123229802647207990) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 828744804740546580) (lf 11074117765)) (node (lf 30239724199971) (lf 112159514869836) (lf 936849889374634032) (lf 30239724199971)) (node (lf 15638012103) (lf 123151745187880) (lf 15638012103) (lf 15638012103)) (node (lf 13355992207350703931434) (lf 9150566957436944203852) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1302667) (lf 126452897726475) (lf 127553281703956) (lf 1302667)) (node (lf 16040583343) (lf 426024) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1008908577555300396) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 104465953677374) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003734659206) (lf 918820090991050763) (lf 7010483408616565243930) (lf 819742003734659206)) (node (lf 136352328261814) (lf 112163608428616) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248956297302) (lf 1117004865827602484) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3178765) (lf 6272631650169745866760) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 119852807651335) (lf 828755800930730020) (lf 6375858207)) (node (lf 141300197695649) (lf 1008892084880834588) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 8265060181606887161914) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 6493929530858903093260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 7453178241490100633620) (lf 40134926016521)) (node (lf 26940786647049) (lf 126450683002891) (lf 909835988728627270) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 1008911876090232872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307833233612) (lf 8634085152666482901082) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3288473609) (lf 1138740) (lf 7305631311597431685142) (lf 3288473609)) (node (lf 105564995960976) (lf 12885426220) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436416017) (lf 981896874993221676) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456441) (lf 5903588682303826657288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102814874558611) (lf 100059182333963) (lf 7453250302382673575962) (lf 102814874558611)) (node (lf 102816351084699) (lf 15033172054) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698496154) (lf 1117018059967332404) (lf 14698496154) (lf 14698496154)) (node (lf 3162391) (lf 747672311242735624) (lf 3162391) (lf 3162391))) (node (node (lf 10625756967207516225552) (lf 100064886964278) (lf 972878685588357156) (lf 10625756967207516225552)) (node (lf 1728707) (lf 8265006121918684200988) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8412616123096857378880) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 6272613637970259607564) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 1044928581433901068) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1053944576715079738) (lf 891813892429758502) (lf 6644097059)) (node (lf 1630279) (lf 8412697168098940895260) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8265060189303468556360) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 3391859) (lf 1044926382947483668) (lf 24740957921293)) (node (lf 24741897609229) (lf 1053965465221333003) (lf 1044949476047454278) (lf 24741897609229)) (node (lf 1679437) (lf 1026940568519524392) (lf 1679437) (lf 1679437)) (node (lf 202317522141232) (lf 127552476585992) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1812127763) (lf 14630469643) (lf 7453250300183650320406) (lf 1812127763)) (node (lf 30239992635415) (lf 16643981364) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794259) (lf 837769590141796404) (lf 1794259) (lf 1794259)) (node (lf 17181884654) (lf 5682272789415183171592) (lf 17181884654) (lf 17181884654))) (node (node (lf 10478164982626875817996) (lf 100059182366731) (lf 6493992592248802672672) (lf 10478164982626875817996)) (node (lf 12953575611) (lf 85764860084252) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 918834385313693750) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 891787499318853640) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3277145) (lf 891789698342109196) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 981894679258415176) (lf 1044953871946547238) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 119852807585832) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117020816129425608) (lf 8486529204579442917448) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 253969) (lf 3416479) (lf 7453376399873705295892) (lf 253969)) (node (lf 4228243495) (lf 100066027552796) (lf 4228243495) (lf 4228243495)) (node (lf 14027432077) (lf 128649974415404) (lf 14027432077) (lf 14027432077)) (node (lf 2023635) (lf 792723702625468452) (lf 2023635) (lf 2023635))) (node (node (lf 1243022085866012676) (lf 85764591550475) (lf 1044943975268007958) (lf 1243022085866012676)) (node (lf 135802505322663) (lf 125356808634426) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 918844280247222324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 828747002958528520) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 128649974349835) (lf 7969885240535582031904) (lf 846763051944411276)) (node (lf 175926222913568) (lf 981870486713892892) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709555343520) (lf 8412724203990356328502) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375405) (lf 7010429357724455305228) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3440993) (lf 7674521155976508391444) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 1008918473160097803) (lf 7674737344151785357360) (lf 88859811120685952419553286)) (node (lf 128107668906183) (lf 900819985864507432) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900137643) (lf 1026940568519524438) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433735) (lf 10469212171) (lf 6272586621870053474326) (lf 1433735)) (node (lf 35737416622121) (lf 13422362664) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 900825483422728236) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 12349038686) (lf 2040055) (lf 2040055))) (node (node (lf 819742003734659206) (lf 1008892084880637963) (lf 6493992588950267789338) (lf 819742003734659206)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 126450683002932) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 7305649318299359805448) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 125351036878855) (lf 7969759141945038684196) (lf 10671579287)) (node (lf 9445602264933595545760) (lf 7527091322972686172188) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772442819) (lf 1035930175722405946) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 7674521151578461880332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152083120300038) (lf 3441003) (lf 6125039689778361270292) (lf 9740205152083120300038)) (node (lf 32438747504683) (lf 136347495612427) (lf 127556637884486) (lf 32438747504683)) (node (lf 58829979623499) (lf 918844280247222312) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960495) (lf 9150612001129799385178) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436219409) (lf 12214951990) (lf 1044923084546768918) (lf 5436219409)) (node (lf 3691421747) (lf 15033172012) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 126450683002924) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956054201) (lf 6493884492663606050824) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073868947) (lf 105562444922920) (lf 7453277323980437848090) (lf 120409073868947)) (node (lf 846779546229620890) (lf 16643981398) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869901) (lf 837769592020877366) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 828759097586614280) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454623) (lf 1008906381418037302) (lf 7674737337554715590692) (lf 123708011454623)) (node (lf 15235342531) (lf 900805693153017884) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 8265060184905422045248) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 828752500785184780) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 828753600296828940) (lf 90117)) (node (lf 864779649745649808) (lf 1116992771199516683) (lf 1044953871812329508) (lf 864779649745649808)) (node (lf 1679555) (lf 9150485866255372320796) (lf 1679555) (lf 1679555)) (node (lf 13208400242012121219110) (lf 8265123235300205346880) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 109960827576454) (lf 3285391) (lf 6125057704176870785044) (lf 109960827576454)) (node (lf 90068884478223274941366282) (lf 1026940571136852058) (lf 114361558089808) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 1053952271081603112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 9150612004428334268512) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715081) (lf 12885426187) (lf 7674584207470803320854) (lf 10805715081)) (node (lf 12282388643) (lf 12214255668) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 1035947767908483116) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007723) (lf 5534689829625983565832) (lf 1007723) (lf 1007723))) (node (node (lf 8043618172539877081226) (lf 5771689995) (lf 127555698114586) (lf 8043618172539877081226)) (node (lf 105565801365660) (lf 136354072559706) (lf 105565801365660) (lf 105565801365660)) (node (lf 12839366271999406604316) (lf 7379562420672666271798) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3277083) (lf 792708307516522504) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3490125) (lf 7969786150348663422988) (lf 1597573)) (node (lf 11476983971) (lf 105558888153099) (lf 127555698212902) (lf 11476983971)) (node (lf 56630687899719) (lf 8486511165991677591580) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 1035937872303800392) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 7453277320681902964756) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 1035953265466703883) (lf 1044953874362466378) (lf 1351106279510458380)) (node (lf 1495245659191222346) (lf 1117018059967332392) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 974947) (lf 765688910319009804) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 15301927012) (lf 792716004097916950) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 119858981978166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777875) (lf 1008906378532012084) (lf 1777875) (lf 1777875)) (node (lf 2105593) (lf 6493929528659879837704) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638235) (lf 109955994976267) (lf 7969741125347505913888) (lf 103914654638235)) (node (lf 12819325111) (lf 1008892084880736284) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 9150503894947532996662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 1044953869933281288) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 1044953870201716748) (lf 2483134469)) (node (lf 125355399856260) (lf 1035937872303685643) (lf 1044931881982099498) (lf 125355399856260)) (node (lf 48933166964745) (lf 136347495268392) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 981896874993303628) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647215) (lf 3383707) (lf 7674755343157132083220) (lf 647215)) (node (lf 12819243183) (lf 10469687324) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 1008906378532012076) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 101166210834470) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832446984211) (lf 819740897712504843) (lf 1044949472826228758) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 12885606464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1035937872303685684) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 6125039683181291503624) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 100064886702132) (lf 828753601907441700) (lf 4228128799)) (node (lf 106115691323553) (lf 819740897712701468) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 8043645209526441345082) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 666609716973174796) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3391845) (lf 6051225691885624573972) (lf 581639)) (node (lf 1035923583015338118) (lf 1053954470104891403) (lf 1044949474571059248) (lf 1035923583015338118)) (node (lf 15638143177) (lf 864793387331960872) (lf 15638143177) (lf 15638143177)) (node (lf 1071986469458690250) (lf 1117015860944044118) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7600842271574581133446) (lf 1138728) (lf 693636812295585814) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 15301640232) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 918844280247222316) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 127556637384774) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 1053928084040663068) (lf 6272640667264605274138) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 119860458373196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1053962166686400564) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 1044925282630533128) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732817) (lf 128652189450292) (lf 7453277329477995986980) (lf 35736342732817)) (node (lf 5033746499) (lf 7527109337371195686940) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245797105700) (lf 8412724206189379584058) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506491) (lf 6272586616372495335436) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3424585) (lf 6494019602851450667020) (lf 548871)) (node (lf 1008911880453062800) (lf 1008908580172857402) (lf 7305703377987562766374) (lf 1008911880453062800)) (node (lf 1876169) (lf 8412634117704157593628) (lf 1876169) (lf 1876169)) (node (lf 128108608643271) (lf 9150566950839874437184) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 3408241) (lf 738671709057744916) (lf 352267)) (node (lf 837765199679471754) (lf 1117012562409111563) (lf 15570763870) (lf 837765199679471754)) (node (lf 120410416439491) (lf 1026932871938015272) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 9150639029324633423974) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 13691314252) (lf 828753600967917590) (lf 14027071633)) (node (lf 837769598262853778) (lf 13690830900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322190992) (lf 1035951066443415596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 208915397509212) (lf 828743704423596040) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 51129505521691) (lf 123154631229480) (lf 7674755346455666966554) (lf 51129505521691)) (node (lf 35738356211743) (lf 136354475212896) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 8265006136212335362102) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 936849886690279432) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3244369) (lf 936849886958714892) (lf 1204363)) (node (lf 15235113123) (lf 1026926274868150283) (lf 7674737338654227218470) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 3490021416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 8412697192288196706376) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 3473785) (lf 1044931880505704468) (lf 112710479126669)) (node (lf 3288719403) (lf 1053968763756265483) (lf 3288719403) (lf 3288719403)) (node (lf 14027432139) (lf 109955995041836) (lf 14027432139) (lf 14027432139)) (node (lf 1007699) (lf 765696606900404250) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 15436177510) (lf 101165136855062) (lf 12013723795)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 14497235092) (lf 1026922976333217844) (lf 14497235092) (lf 14497235092)) (node (lf 17249018049) (lf 7674521149379438624776) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 5771722763) (lf 7305703374689027883040) (lf 88521223348365)) (node (lf 12819292319) (lf 1116978477548240924) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738332016672) (lf 1035927976699150390) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457321) (lf 5682263784414951669772) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3342685) (lf 6124994653782087483412) (lf 11074084997)) (node (lf 30239321546787) (lf 1117002666804314123) (lf 7674755355251759988778) (lf 30239321546787)) (node (lf 1477229061658451976) (lf 109955995041832) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 13355992209000575549514) (lf 8412697194487219961932) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1302673) (lf 100064618266635) (lf 936830092662407188) (lf 1302673)) (node (lf 16040452267) (lf 128653330300956) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 900822184887795756) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 936845487368699952) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965446) (lf 864776894657298443) (lf 6125039693076896153626) (lf 10256777044239291965446)) (node (lf 12886417590) (lf 126456722931776) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 1008918473160097844) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 720650713478463496) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 109955995041803) (lf 7674593222366639472676) (lf 6375596059)) (node (lf 106115557105825) (lf 918820090991247388) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 8412616119798322495546) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 5903633720499123699724) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3539301) (lf 828747003763834900) (lf 1630343)) (node (lf 26940786663461) (lf 123154362794070) (lf 891817192172601406) (lf 26940786663461)) (node (lf 119311039013001) (lf 918839882200645672) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726117) (lf 1053968763756265558) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 425991) (lf 6493974572352735019030) (lf 3288473613)) (node (lf 105564995960976) (lf 426028) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 1026930672914726956) (lf 5436448841) (lf 5436448841)) (node (lf 1693419988264583256) (lf 5460866824533992112136) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87421711769747) (lf 2953117707) (lf 7969741122048971030554) (lf 87421711769747)) (node (lf 105015911276715) (lf 128656551526476) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1053965465221333044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 7453232278088559411208) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796176) (lf 900819990092513334) (lf 891813892295540772) (lf 10625612834976808796176)) (node (lf 11880144581317376917571) (lf 8486340029205837201436) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 15369789605) (lf 7527172407557188288576) (lf 15369789605) (lf 15369789605)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7674611223571009454092) (lf 286739)) (node (lf 6644080675) (lf 1035930175722176523) (lf 1044931881713664038) (lf 6644080675)) (node (lf 1679493) (lf 1026906483659030556) (lf 1679493) (lf 1679493)) (node (lf 131407277777063) (lf 9150593972437638709312) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 3506545) (lf 7674593213570546450452) (lf 1400971)) (node (lf 8633913991695749628042) (lf 1035951068658057312) (lf 1044946177512521798) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 119852807929896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 24696963152) (lf 738665113934135304) (lf 24696963152) (lf 24696963152))) (node (node (lf 1543675923) (lf 1138774) (lf 747680007824130070) (lf 1543675923)) (node (lf 1387172460461588500) (lf 15301640244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107619411) (lf 1117018059967332396) (lf 6107619411) (lf 6107619411)) (node (lf 17181802684) (lf 7969660047360073564168) (lf 17181802684) (lf 17181802684))) (node (node (lf 51129505521677) (lf 136347495235595) (lf 8781559990880253329434) (lf 51129505521677)) (node (lf 11732417495893667069982) (lf 128658296356966) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690051153) (lf 8043681236124437119030) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211553) (lf 7969849198544423469064) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7453376395475658784780) (lf 1597587)) (node (lf 55528357437477) (lf 109956934729735) (lf 7969930279830390702118) (lf 55528357437477)) (node (lf 927851487757353094) (lf 109955994976296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608659657) (lf 8486511190180933402696) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918820095555379338) (lf 3219847) (lf 7453340371076686266388) (lf 918820095555379338)) (node (lf 3154468903) (lf 10469310492) (lf 3154468903) (lf 3154468903)) (node (lf 13758980237) (lf 123151745187884) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 891800695404544032) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 12482953274) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 1026926274868150324) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 5903651732698609958920) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 123154631229484) (lf 127555698163744) (lf 720662262378037388)) (node (lf 175926223028272) (lf 900805692213264412) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441441) (lf 8412697182392592056374) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244331) (lf 6272559594774731063308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3318163) (lf 7010438369321756573716) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 981896874993221643) (lf 972878686393663536) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 125351036878888) (lf 13490512009) (lf 13490512009)) (node (lf 131407546245323) (lf 8412724216084984234060) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433739) (lf 136348770959367) (lf 5903651740395191353366) (lf 1433739)) (node (lf 1450033) (lf 12214255656) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1026922976333217836) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 108864000188486) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871553228934) (lf 918820095219302428) (lf 7305631313796454940698) (lf 86871553228934)) (node (lf 16644571321) (lf 13422477384) (lf 16644571321) (lf 16644571321)) (node (lf 1549304248956297288) (lf 119852807929908) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195149) (lf 6493992579054663139336) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 119852807651339) (lf 7010528450110397169700) (lf 10805829787)) (node (lf 141300197630113) (lf 1026906483658752028) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 8412634134196832010298) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 828744804203675660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 693635712783958036) (lf 9740061023700435124228)) (node (lf 1333091880732508196) (lf 128649974693899) (lf 936857586492899398) (lf 1333091880732508196)) (node (lf 1663051) (lf 1026926274868150312) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9150593986731289870426) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 12214255623) (lf 7674566193072293806102) (lf 5435957257)) (node (lf 105564995960976) (lf 13422362668) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510223377) (lf 1008918473160097836) (lf 6510223377) (lf 6510223377)) (node (lf 136905775325369) (lf 6051162634893771505672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407060603027) (lf 102258474024971) (lf 7674611231267590848538) (lf 120407060603027)) (node (lf 855787295844221098) (lf 15301640278) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410617757850) (lf 1117021358502264884) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 1044926382142177288) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516209168) (lf 981884783653765174) (lf 127555698196516) (lf 10625756967207516209168)) (node (lf 1859779) (lf 8412580074508629049372) (lf 1859779) (lf 1859779)) (node (lf 15906676901) (lf 8486403099391829803072) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 828750301761896460) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 8781415867995595816972) (lf 1106053)) (node (lf 11208532131) (lf 1116994970222805003) (lf 909828290939273254) (lf 11208532131)) (node (lf 47833655337027) (lf 8486484144393913319452) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 8412634141893413404744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217707533) (lf 3424627) (lf 6494019607249497178132) (lf 42334217707533)) (node (lf 26941055082509) (lf 1053965467436007520) (lf 972886377472131142) (lf 26941055082509)) (node (lf 51132727140427) (lf 1035947767908483112) (lf 51132727140427) (lf 51132727140427)) (node (lf 24696717360) (lf 127552476635144) (lf 24696717360) (lf 24696717360))) (node (node (lf 3422740499) (lf 14630871130) (lf 828759098526138390) (lf 3422740499)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 864791188308672564) (lf 1728707) (lf 1728707)) (node (lf 140753999085758) (lf 5903633718300100444168) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10478164980977407000588) (lf 102258474057739) (lf 1044925284241145888) (lf 10478164980977407000588)) (node (lf 106115691372719) (lf 85765396955164) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 8043699250522946633782) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 1044946173351772168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3342681) (lf 909804096851623948) (lf 872488965)) (node (lf 11074289796) (lf 1008916276754251848) (lf 828759099868315690) (lf 11074289796)) (node (lf 1035941177349128326) (lf 123151745122344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 8634103157169387765832) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385041) (lf 3441021) (lf 7674737328758622568468) (lf 385041)) (node (lf 7449468967) (lf 102265050841116) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 900819985864507436) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 936838890701586468) (lf 2023603) (lf 2023603))) (node (node (lf 1243022086335799300) (lf 85764859985931) (lf 7674755344256643710998) (lf 1243022086335799300)) (node (lf 135802505322647) (lf 126456320278586) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 109956934729780) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 7010456377123196321800) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 136348502523948) (lf 7969930276531855818784) (lf 846764701413179532)) (node (lf 106115691421881) (lf 1008892084880769052) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589619360) (lf 8634085132875273601078) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3473761) (lf 7969669061156398088212) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1008918476045942860) (lf 7969885249331675054128) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 100061329932328) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962059) (lf 1053962166686400598) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 10470121500) (lf 828747003898052630) (lf 1695879)) (node (lf 3288719401) (lf 13690830888) (lf 3288719401) (lf 3288719401)) (node (lf 16040730831) (lf 105558888153132) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 15570763899) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1026906483658555403) (lf 828752501724708890) (lf 1269787)) (node (lf 32439015923739) (lf 126457259802696) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930377) (lf 136347495612468) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 7453223270889304653832) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 125351036878859) (lf 1044928583044513828) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 8043600157037493141532) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772442787) (lf 8265123232001670463546) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 7969669056758351577100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3457387) (lf 828750302298767380) (lf 79174032212100)) (node (lf 32438613270563) (lf 1008926169741606919) (lf 936859785516154954) (lf 32438613270563)) (node (lf 58829174300739) (lf 109956934729768) (lf 58829174300739) (lf 58829174300739)) (node (lf 7449927759) (lf 8634112174264247173210) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940489) (lf 12483354682) (lf 6125057705276382412822) (lf 9731940489)) (node (lf 3959857203) (lf 15301640236) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 128649974693932) (lf 123709085573321) (lf 123709085573321)) (node (lf 136904835801273) (lf 828739306377019400) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6862900449933387776138) (lf 109960223064104) (lf 891813891624452122) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 123159932829786) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 8264979114614571089974) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 7305703361494888349704) (lf 3326231) (lf 3326231))) (node (node (lf 106113677893777) (lf 1026920779659116598) (lf 7969885242734605287460) (lf 106113677893777)) (node (lf 14161633475) (lf 8043681221830785957916) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 9150503900445091135552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3547567) (lf 7674584201973245181964) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7305658327697637818380) (lf 155653)) (node (lf 1008894837821505680) (lf 900822189384204346) (lf 6494019617145101828134) (lf 1008894837821505680)) (node (lf 1876163) (lf 918820091662532636) (lf 1876163) (lf 1876163)) (node (lf 13208400238163494748198) (lf 8412697187890150195264) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1138699) (lf 3309935) (lf 6493992585651732906004) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1035947767908483083) (lf 127557308973136) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1117002666804314152) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994831) (lf 9150621011627589025888) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 13422878792) (lf 7969732112650693017622) (lf 11879456905)) (node (lf 12282388627) (lf 12482723892) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 1053962166686400556) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007707) (lf 5682263782215928414216) (lf 1007707) (lf 1007707))) (node (node (lf 1286173) (lf 119856096297000) (lf 855768597904474138) (lf 1286173)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 7527136373262611120182) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 1044931879700398088) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3539277) (lf 1044931879968833548) (lf 1204359)) (node (lf 12013854883) (lf 981890281211904064) (lf 1071957877524906022) (lf 12013854883)) (node (lf 56630687883331) (lf 8634085118581622439964) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 1053952271081717832) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 7674638249566820237332) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1053967664244621323) (lf 972891875030270032) (lf 1351104630041640972)) (node (lf 12249052440094493458444) (lf 100059182432300) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 974931) (lf 891789699885613068) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 15301640203) (lf 891813891356016662) (lf 12013707411)) (node (lf 105015777091763) (lf 123157516910646) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352149) (lf 1026920777309929524) (lf 14564352149) (lf 14564352149)) (node (lf 2105569) (lf 828744803935240200) (lf 2105569) (lf 2105569))) (node (node (lf 86322065875085) (lf 109960491499564) (lf 1044926383752790048) (lf 86322065875085)) (node (lf 12819325103) (lf 1026906483658653724) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517712) (lf 981884780365398070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 127552476397576) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 5682272796012252938260) (lf 2483200005)) (node (lf 15302172804) (lf 1053952273028038728) (lf 909828291207708714) (lf 15302172804)) (node (lf 48933703852041) (lf 100059182432296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 1035940071327055948) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 1105931) (lf 909808494898135060) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 119857237147676) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1026920777309929516) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 101166479269930) (lf 991349) (lf 991349))) (node (node (lf 47832447049751) (lf 819740903416971292) (lf 1044953870872805398) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 119859653066816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1117002666804314164) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 6493974564656153624584) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 102263909990452) (lf 7010510435711887654948) (lf 6375612447)) (node (lf 141300197744817) (lf 837755296490618908) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 900822185827434554) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 1044916486805815308) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3424613) (lf 6125012668180596998164) (lf 1122439)) (node (lf 1035927981061849222) (lf 1117004865827602443) (lf 972874282844225584) (lf 1035927981061849222)) (node (lf 14564270217) (lf 900822184887795752) (lf 14564270217) (lf 14564270217)) (node (lf 1071986469458690218) (lf 1035953265466703958) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187857) (lf 1105964) (lf 1044919786011836438) (lf 1187857)) (node (lf 4362477609) (lf 15435874344) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 109956934729772) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 972891876976427088) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142603) (lf 828753601236353050) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 123158993305676) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 1117012562409111604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 6494001586253917896712) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777233) (lf 136347495333899) (lf 7674638258362913259556) (lf 53328528777233)) (node (lf 5570617411) (lf 8043618171436002656284) (lf 5570617411) (lf 5570617411)) (node (lf 195720855199780) (lf 8486511182484352008250) (lf 195720855199780) (lf 195720855199780)) (node (lf 3522875) (lf 828747003226963980) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 828755799320117260) (lf 155659)) (node (lf 1335331) (lf 1008908580441292858) (lf 7453277330577507614758) (lf 1335331)) (node (lf 1646725) (lf 8486421093999130017820) (lf 1646725) (lf 1646725)) (node (lf 128108608643239) (lf 8412724209487914467392) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 3441009) (lf 6494001592850987663380) (lf 614411)) (node (lf 1053937981793255562) (lf 1117012563684425818) (lf 130857454469230) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 1035940071326973992) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 630578722474393608) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 13690830859) (lf 7305658333195195957270) (lf 14027202705)) (node (lf 1387172460461703204) (lf 704564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322158224) (lf 1053965465221333036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105581) (lf 7305577260705321746440) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 125351036780555) (lf 7969903251635556663322) (lf 15944730714125)) (node (lf 34638576148527) (lf 126459138850916) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 8633941017687197483062) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 972878683709308936) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3260753) (lf 972878683977744396) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1035933474257109003) (lf 7969885243834116915238) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 100059182366760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 8634058121173113978952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702640716170477700) (lf 3506553) (lf 891813891221798932) (lf 702640716170477700)) (node (lf 3288719399) (lf 1117019159478976523) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 112155286732844) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007667) (lf 101165405528090) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 15704580202) (lf 127555698081814) (lf 14161207443)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 900825483422728244) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 7969669054559328321544) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638229) (lf 119856096297004) (lf 936849888300892192) (lf 103914654638229)) (node (lf 7084410014100092207262) (lf 85765396987932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944727638820388896) (lf 1053942375477067830) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522857) (lf 5903624713299868942348) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122437) (lf 3162463) (lf 6272568606372032331796) (lf 1122437)) (node (lf 30239724216359) (lf 1117002668079775816) (lf 855785096081817648) (lf 30239724216359)) (node (lf 14027399367) (lf 112155286732840) (lf 14027399367) (lf 14027399367)) (node (lf 13355992209000575549482) (lf 8486484170782192386124) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1433745) (lf 9060401163) (lf 1044949472692011028) (lf 1433745)) (node (lf 12819226791) (lf 136349911810076) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 918836583665713196) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 936845487771353136) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 900805692213133323) (lf 6272613645666841002010) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 128655746220096) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498056) (lf 1026932871938015284) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293449) (lf 1044923083607244808) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 112159514787892) (lf 7969741127546529169444) (lf 4228112407)) (node (lf 106115288670369) (lf 85767678754844) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 9150485882748046737466) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 6124994649384040972300) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3359079) (lf 7010456383720266088468) (lf 1122313)) (node (lf 22542605918217) (lf 125351037157387) (lf 972881985465417790) (lf 22542605918217)) (node (lf 128107132035209) (lf 105558888153128) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 1117021358502264918) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957261) (lf 1105972) (lf 828750302432985110) (lf 5435957261)) (node (lf 12886352046) (lf 12214255660) (lf 12886352046) (lf 12886352046)) (node (lf 6510223437) (lf 1117002666804314156) (lf 6510223437) (lf 6510223437)) (node (lf 206716307144792) (lf 5534653800828964536328) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 102815008792731) (lf 3489988619) (lf 6494019610548032061466) (lf 102815008792731)) (node (lf 105015911276699) (lf 136353133035596) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698561738) (lf 1117015860944044084) (lf 14698561738) (lf 14698561738)) (node (lf 3277077) (lf 7674593206973476683784) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884652048) (lf 918834388870463542) (lf 909828290805055524) (lf 10625756950164884652048)) (node (lf 1630403) (lf 7379562406379015110684) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 900825484362317888) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 6051252709085342334988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 7969759128750899150860) (lf 548883)) (node (lf 2886000675) (lf 1035930178205564986) (lf 8781442903887011250214) (lf 2886000675)) (node (lf 1876101) (lf 1035913683047989276) (lf 1876101) (lf 1876101)) (node (lf 135805324288199) (lf 9150611986836148224064) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1663115) (lf 3539313) (lf 7969741118750436147220) (lf 1663115)) (node (lf 26941055131685) (lf 1035951066443415563) (lf 7969930297422576746566) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 125351037157416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 24696963120) (lf 909801899371872264) (lf 24696963120) (lf 24696963120))) (node (node (lf 1812111379) (lf 14630469639) (lf 1044926383081701398) (lf 1812111379)) (node (lf 1499191) (lf 15435874356) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 1053968763756265516) (lf 5839151171) (lf 5839151171)) (node (lf 17248936127) (lf 666607517949919240) (lf 17248936127) (lf 17248936127))) (node (node (lf 51129237020685) (lf 3490021387) (lf 1044953871141240858) (lf 51129237020685)) (node (lf 11732412989545260630046) (lf 136354877866086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690051105) (lf 8265042165009354391606) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 7674737322161552801800) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3178841) (lf 7674737324360576057356) (lf 1597603)) (node (lf 55528894308389) (lf 109960223178824) (lf 1044949473899970598) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 112155286667304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 8634085142770878251080) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918820095354028164) (lf 3375485) (lf 855765299369590804) (lf 918820095354028164)) (node (lf 4228243499) (lf 10469343260) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 125351036878892) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395718072385586) (lf 936836691678330912) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 16643981323) (lf 7969885235038023893014) (lf 1220629)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1053947873035026484) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 6125012661583527231496) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228692) (lf 125351036813323) (lf 1071957877122252832) (lf 846764701413228692)) (node (lf 175926223028256) (lf 918820090991181852) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 8634058111277509328950) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260715) (lf 6493920523659648335884) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 7305586274501646270484) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 981896878281670732) (lf 127555698294832) (lf 88859811084653856798556166)) (node (lf 119311039013063) (lf 126450682724392) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407546245291) (lf 8634085144969901506636) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695883) (lf 10469212167) (lf 6051225692985136201750) (lf 1695883)) (node (lf 26941189365801) (lf 12482723880) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 1035930175722176556) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 114361558327376) (lf 7986798647) (lf 7986798647))) (node (node (lf 100065692762246) (lf 981870486713761803) (lf 7453205266386399789082) (lf 100065692762246)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 123151745466420) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 828752500516749320) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 123154362794036) (lf 7305676355290286866468) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 1035913683047710748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007363) (lf 8486421110491804434490) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7305586270103599759372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3359083) (lf 1044919785877618708) (lf 9740205138888510980100)) (node (lf 1333091880732491784) (lf 128652189450326) (lf 972886383511928902) (lf 1333091880732491784)) (node (lf 50033081294923) (lf 1053947873035026472) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960551) (lf 8486529214475047567450) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288604689) (lf 12214919222) (lf 7969714098252183502870) (lf 3288604689)) (node (lf 12886352016) (lf 704556) (lf 12886352016) (lf 12886352016)) (node (lf 101553310987325458780586000) (lf 123151745466412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185305) (lf 6124949611188743929864) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120409073885339) (lf 102263909990440) (lf 765696605356900378) (lf 120409073885339)) (node (lf 855787295844221082) (lf 15435874390) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410617757850) (lf 7379535399074901999670) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 6494019600652427411464) (lf 3227927) (lf 3227927))) (node (node (lf 106113677910173) (lf 1008906381149601846) (lf 7305766427282834440228) (lf 106113677910173)) (node (lf 13624729795) (lf 8486367050803601473564) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 9150485886046581620800) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473729) (lf 7010483400919983849484) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 828759097855049740) (lf 1138821)) (node (lf 11476967587) (lf 1116994971498381370) (lf 936849888703545382) (lf 11476967587)) (node (lf 56629748359235) (lf 8634058096983858167836) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008828350631) (lf 9150503904843137646664) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217674757) (lf 3473779) (lf 828755799856988180) (lf 42334217674757)) (node (lf 11068262641749675245580) (lf 1117015861950873696) (lf 1044953874094030918) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 1053962166686400552) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 666609718516678668) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 15033491552) (lf 7305703369191469744150) (lf 5570224147)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728659) (lf 918834384642424884) (lf 1728659) (lf 1728659)) (node (lf 17181884606) (lf 6051207670890045292552) (lf 17181884606) (lf 17181884606))) (node (node (lf 10478164982626875768844) (lf 102263909990444) (lf 6494001599448057430048) (lf 10478164982626875768844)) (node (lf 12953575607) (lf 900805692213231644) (lf 12953575607) (lf 12953575607)) (node (lf 53332555800657) (lf 8265060179407863906358) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162407) (lf 7969930263337716285448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1044946173620207628) (lf 1409359877)) (node (lf 15302172834) (lf 1026930672914726923) (lf 7305703380186586021930) (lf 15302172834)) (node (lf 1646665) (lf 125351036813352) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 9150611991234194735176) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 647185) (lf 3473789) (lf 7969885233938512265236) (lf 647185)) (node (lf 7449600047) (lf 105563585773596) (lf 7449600047) (lf 7449600047)) (node (lf 15906480269) (lf 918834384642424876) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 127554355683364) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 85765396856839) (lf 909809594409762838) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 128655343566906) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 981894675969933364) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 7453178234893030866952) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 136347495268363) (lf 1044953871543894048) (lf 1302559)) (node (lf 106115691421873) (lf 1026906483658686492) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589553824) (lf 9150593966940080570422) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440941) (lf 7453151215494289850380) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3490145) (lf 675621314274443284) (lf 73735)) (node (lf 127005875298467) (lf 1026932874287022156) (lf 891809489551409200) (lf 127005875298467)) (node (lf 14564335817) (lf 981884780365135912) (lf 14564335817) (lf 14564335817)) (node (lf 131407411962027) (lf 1117012562409111638) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 327687) (lf 7010456384819777716246) (lf 1433759)) (node (lf 4362477615) (lf 704552) (lf 4362477615) (lf 4362477615)) (node (lf 13893198023) (lf 981890277923356716) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 936857581996605510) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 1026906486276390940) (lf 7305649328194964455450) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 128656283091016) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354476007624) (lf 1008926169741606964) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211535) (lf 7674584199774221926408) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 125353654517812) (lf 828759099465662500) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 8264961085922410414108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8634112179769926238370) (lf 8412697184591615311930) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 675616916227932172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3506539) (lf 7010483405318030360596) (lf 900799099506311300)) (node (lf 58826892337187) (lf 1008926169741606923) (lf 972888582535184458) (lf 58826892337187)) (node (lf 99739700883462732043010058) (lf 981894675969933352) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 9150621008329054142554) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 12482723851) (lf 6272631657866327261206) (lf 10805715085)) (node (lf 3557187603) (lf 15435874348) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 136347495612460) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315186392) (lf 7010393326728413020168) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8043492070650799079562) (lf 109960491499560) (lf 909828290133966874) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 125358956118106) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 8412553067204515938358) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 7453277314084833198088) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938193) (lf 1026920777309929483) (lf 7969930278730879074340) (lf 123705863938193)) (node (lf 15235375299) (lf 8265042150715703230492) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1008911876090413120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457347) (lf 7969732107153134878732) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 7969741114352389636108) (lf 286725)) (node (lf 1008911880453079196) (lf 918836583665713163) (lf 828755801064947750) (lf 1008911880453079196)) (node (lf 1679561) (lf 8043699236229295472668) (lf 1679561) (lf 1679561)) (node (lf 13208400242012120989734) (lf 8486484164185122619456) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 106507) (lf 3342703) (lf 7305649324896429572116) (lf 106507)) (node (lf 102816082649251) (lf 1053962166686400523) (lf 118759604600920) (lf 102816082649251)) (node (lf 120410282221763) (lf 981896874993221672) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943823) (lf 9150639026026098540640) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 13422911560) (lf 738672808569372694) (lf 14026940553)) (node (lf 12550824099) (lf 12885426228) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 1117012562409111596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007675) (lf 5903624711100845686792) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236565) (lf 123154362794024) (lf 7453376403172240179226) (lf 18143888236565)) (node (lf 35738356244535) (lf 126458870415456) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 864791189785149494) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326235) (lf 891813890416492552) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3178833) (lf 891813890684928012) (lf 1335431)) (node (lf 15235080355) (lf 1008911878707740736) (lf 7305766428382346068006) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 8486529180390187106332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1117002666804428872) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 7969786154746709934100) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 1117018059967332363) (lf 1044953874765119568) (lf 1351106279510409228)) (node (lf 1495245658989871116) (lf 102258474123308) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 974899) (lf 891789700288266252) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 15435874311) (lf 936849887629803542) (lf 14161191059)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728661) (lf 900822184887795764) (lf 1728661) (lf 1728661)) (node (lf 2105537) (lf 7305586267904576503816) (lf 2105537) (lf 2105537))) (node (node (lf 103914386186389) (lf 112155286667275) (lf 7453250305681208459296) (lf 103914386186389)) (node (lf 12819325087) (lf 1035913683047612444) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517664) (lf 1008906378532274230) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408169) (lf 1071984263790706696) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 5903633724897170210836) (lf 9463472261)) (node (lf 1368103) (lf 1053952271081603083) (lf 972878685991010346) (lf 1368103)) (node (lf 1477229061658452038) (lf 102258474123304) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 61030076604459) (lf 1117004865827684428) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 9060024331) (lf 1044946174157078548) (lf 1187979)) (node (lf 11745452199) (lf 125354795368476) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1053942375476805676) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 909820591472197674) (lf 958565) (lf 958565))) (node (node (lf 10256632915856606773254) (lf 837755296490422283) (lf 127553415921686) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 112155958018100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7453205256490795139080) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 105557411659787) (lf 7305658340891777351716) (lf 2080595991)) (node (lf 106115557171377) (lf 864776894657495068) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 8043681238323460374586) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3457381) (lf 6272586620770541846548) (lf 1237127)) (node (lf 1035927981531652230) (lf 1117004867103031372) (lf 1044953872617635888) (lf 1035927981531652230)) (node (lf 15638012041) (lf 1026922976333217832) (lf 15638012041) (lf 15638012041)) (node (lf 1062978719843958954) (lf 1053967664244621398) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 360459) (lf 6051252714582900473878) (lf 1140957193)) (node (lf 3288670225) (lf 15704342568) (lf 3288670225) (lf 3288670225)) (node (lf 6510223439) (lf 981894675969933356) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583256) (lf 127557308424272) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897477251082) (lf 1116978478823964700) (lf 7305658335394219212826) (lf 85232590957989897477251082)) (node (lf 105016045559963) (lf 125358016593996) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 1026943867054456884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 828753600028393480) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293661) (lf 136348770959412) (lf 7969786163542802956324) (lf 53330676293661)) (node (lf 6644359235) (lf 8264979100320919928860) (lf 6644359235) (lf 6644359235)) (node (lf 15638241507) (lf 8634085135074296856634) (lf 15638241507) (lf 15638241507)) (node (lf 3244351) (lf 7010456379322219577356) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3490121) (lf 7305676342096147333132) (lf 286731)) (node (lf 2617548835) (lf 1026922976333217803) (lf 7674638259462424887334) (lf 2617548835)) (node (lf 15369576581) (lf 8633995046589074866204) (lf 15369576581) (lf 15369576581)) (node (lf 135805726957799) (lf 8486511185782886891584) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155211) (lf 3457393) (lf 828753600833699860) (lf 1155211)) (node (lf 1053944579064422538) (lf 1026943869403299936) (lf 7969885257028256448574) (lf 1053944579064422538)) (node (lf 129207314768067) (lf 1053954470104891432) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 630578722877046792) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7674638256168252833928) (lf 1106006) (lf 7674593214670058078230) (lf 7674638256168252833928)) (node (lf 1387172460461703188) (lf 14630469684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229187940496) (lf 1117015860944044076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105533) (lf 7453151213295266594824) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 126450682626059) (lf 909811793433018394) (lf 18143888187405)) (node (lf 34638576148511) (lf 128658162139236) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913148743045081579550) (lf 7527172402059630149686) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 101164197330952) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3342673) (lf 127555697999884) (lf 1597579)) (node (lf 1351717) (lf 1053947873035026443) (lf 891803991993270310) (lf 1351717)) (node (lf 127007083520195) (lf 102258474057768) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 9150566955237920948296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 3539321) (lf 127555698065428) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1117021358502264843) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 5771788332) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 909811795379175450) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 15704342539) (lf 855766398881218582) (lf 12013756563)) (node (lf 135802102669479) (lf 109963645616186) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 981890277923356724) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 675614717204676616) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 123154362794028) (lf 972878685319921696) (lf 103914654638221)) (node (lf 1581121) (lf 819740897712635932) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 1116992771199778870) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162411) (lf 6051198665889813790732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 6493929535256949604372) (lf 10000375941)) (node (lf 56628540153895) (lf 112159246434380) (lf 891813893100847152) (lf 56628540153895)) (node (lf 14564270279) (lf 119852807651368) (lf 14564270279) (lf 14564270279)) (node (lf 13355992209000575352874) (lf 8634058123372137234508) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1695889) (lf 123154362793995) (lf 972858889681436692) (lf 1695889)) (node (lf 16040452263) (lf 360488) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 981886979388424236) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 127555160940592) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 900805696709787676) (lf 828750302701420570) (lf 100615985488019)) (node (lf 16644513974) (lf 136352327729216) (lf 16644513974) (lf 16644513974)) (node (lf 1549291054346977352) (lf 1035940071326974004) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326217) (lf 6125057697579801018376) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 5771788299) (lf 1044926384021225508) (lf 6375596055)) (node (lf 141300197695665) (lf 981870486713958428) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 8043699252721969889338) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 6272568601973985820684) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134925950981) (lf 3408231) (lf 7305604288900155785236) (lf 40134925950981)) (node (lf 26940786663433) (lf 125353654517846) (lf 127556101013566) (lf 26940786663433)) (node (lf 128107668906121) (lf 981890277923356712) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676941) (lf 8412724223781565628506) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 425995) (lf 7010483406417541988374) (lf 2214731785)) (node (lf 11879694480) (lf 12482723884) (lf 11879694480) (lf 11879694480)) (node (lf 6510223433) (lf 112155958018092) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456473) (lf 5682227753418909384712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194837147) (lf 9328558120) (lf 828755800259641370) (lf 120407194837147)) (node (lf 105015911211163) (lf 14630469718) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698561690) (lf 1053967664244621364) (lf 14698561690) (lf 14698561690)) (node (lf 3326229) (lf 7969741112153366380552) (lf 3326229) (lf 3326229))) (node (node (lf 87046201075363972919820304) (lf 100061329932299) (lf 936849888569327652) (lf 87046201075363972919820304)) (node (lf 1663171) (lf 8043645193033766928412) (lf 1663171) (lf 1663171)) (node (lf 130307766132901) (lf 8265042170506912530496) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 6125039685380314759180) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 765688908775505932) (lf 548899)) (node (lf 3422871587) (lf 1053944574500093963) (lf 855785095410728998) (lf 3422871587)) (node (lf 1026932878649868420) (lf 8265123215508996046876) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 135805324288167) (lf 8043699260418551283784) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3359091) (lf 747678908312502292) (lf 1155085)) (node (lf 26941055131661) (lf 1053965467167572064) (lf 936857580453101638) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1008926169741606952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317522141232) (lf 909801899774525448) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3422724115) (lf 14630838362) (lf 828755799991205910) (lf 3422724115)) (node (lf 34638307680279) (lf 15704342580) (lf 34638307680279) (lf 34638307680279)) (node (lf 5839151123) (lf 1117021358502264876) (lf 5839151123) (lf 5839151123)) (node (lf 16577847487) (lf 1044916486537379848) (lf 16577847487) (lf 16577847487))) (node (node (lf 85837127537679366701088780) (lf 9328558124) (lf 6125057710773940551712) (lf 85837127537679366701088780)) (node (lf 106115691405495) (lf 136355146301546) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 9150485880549023481910) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 7969885227341442498568) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7969885229540465754124) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 109956934729739) (lf 972868785286086694) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 5771722792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 9150593976835685220424) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139275) (lf 3391869) (lf 1044939577087213588) (lf 139275)) (node (lf 7449468971) (lf 10469408796) (lf 7449468971) (lf 7449468971)) (node (lf 15906513101) (lf 126450682724396) (lf 15906513101) (lf 15906513101)) (node (lf 2023651) (lf 972865488697360416) (lf 2023651) (lf 2023651))) (node (node (lf 1243008891726479364) (lf 16644137080) (lf 891795195900248086) (lf 1243008891726479364)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 1116998268757737524) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 6272586614173472079880) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228684) (lf 126450682658827) (lf 1044939577892519968) (lf 846764701413228684)) (node (lf 1441187619047604256) (lf 85767678689308) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589619408) (lf 9150566945342316298294) (lf 140752589619408) (lf 140752589619408)) (node (lf 3309867) (lf 828743704692031500) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3408225) (lf 7453160227091591118868) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 1008918475777507404) (lf 7305766433879904206896) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 837769590141796392) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900334283) (lf 9150593979034708475980) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1302663) (lf 10470088732) (lf 6125012669280108625942) (lf 1302663)) (node (lf 35737416622125) (lf 12885426216) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 1053944574500093996) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 118759604838488) (lf 7986667575) (lf 7986667575))) (node (node (lf 100066162565254) (lf 981870490002604060) (lf 6272631660065350516762) (lf 100066162565254)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 125351037157428) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 7010501413119470108680) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 123154631229492) (lf 7453250307880231714852) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 7379517370382741323804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 8633995063081749282874) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 7453160222693544607756) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 6051252713483388846100) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 136348502523990) (lf 108863999950918) (lf 1400875)) (node (lf 50032947060803) (lf 1116998268757737512) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960527) (lf 8634103167064992415834) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436088337) (lf 12214255627) (lf 720658410059857942) (lf 5436088337)) (node (lf 1466419) (lf 14630469676) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 125351037157420) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956185273) (lf 6272523563778688778248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073901723) (lf 105557411561483) (lf 7305703371390492999706) (lf 120409073901723)) (node (lf 855787295844155546) (lf 15704342614) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321755) (lf 7527109351664846848054) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 1044928581165465608) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954589) (lf 1008906378532012043) (lf 7453376408669798318116) (lf 123705863954589)) (node (lf 14161600707) (lf 7527172387765978988572) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8043699256020504772672) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7305631306099873546252) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 7305703363693911605260) (lf 1204357)) (node (lf 12013838499) (lf 918839882200645643) (lf 972878685722574886) (lf 12013838499)) (node (lf 47834058006599) (lf 9150566931048665137180) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941383) (lf 1008916274136924232) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 3506547) (lf 7453250299084138692628) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 1117015860944044043) (lf 127556637147206) (lf 1351106279510458404)) (node (lf 51132458688525) (lf 1117012562409111592) (lf 51132458688525) (lf 51132458688525)) (node (lf 958547) (lf 666609718919331852) (lf 958547) (lf 958547))) (node (node (lf 3422773267) (lf 15033171979) (lf 7674638250666331865110) (lf 3422773267)) (node (lf 11437512784544503578662) (lf 109963377180726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 100061329932340) (lf 14698569923) (lf 14698569923)) (node (lf 17181819070) (lf 6124994647185017716744) (lf 17181819070) (lf 17181819070))) (node (node (lf 88521223397525) (lf 105557411594251) (lf 828753601639006240) (lf 88521223397525)) (node (lf 12953575599) (lf 918820090991149084) (lf 12953575599) (lf 12953575599)) (node (lf 53332555800609) (lf 8412634131997808754742) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211559) (lf 1044949471886704648) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 7969930265536739541004) (lf 2483101701)) (node (lf 125355399856260) (lf 1026930675532202056) (lf 7674638261661448142890) (lf 125355399856260)) (node (lf 48933703852103) (lf 126450682658856) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 9150620998433449492552) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 253963) (lf 3506557) (lf 891794096388620308) (lf 253963)) (node (lf 11879702699) (lf 109961632350236) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697804) (lf 100061329932332) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 792724802137096230) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 85765396856843) (lf 7969930271034297679894) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1008916274136809524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 693629115714191368) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 136348770959404) (lf 6272640672762163413028) (lf 2214846491)) (node (lf 106115691389105) (lf 1035913683047645212) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214162190496) (lf 8486529194683838267446) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3514795) (lf 1044917586854330388) (lf 188423)) (node (lf 127005875364007) (lf 1026932871938015243) (lf 1044943977012838448) (lf 127005875364007)) (node (lf 15638077641) (lf 1026920777309929512) (lf 15638077641) (lf 15638077641)) (node (lf 131407411765419) (lf 1026943867054456918) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 1105960) (lf 7305604289999667413014) (lf 1695903)) (node (lf 35737416605737) (lf 14630469672) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 1026926274868150316) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 936857582399258694) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 1035913683047514123) (lf 7453223280784909303834) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 136352864600136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 1026940568519524404) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7969732104954111623176) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 126450682724363) (lf 7010555471708161441828) (lf 1318945)) (node (lf 9445602263833815416992) (lf 8412535038512355262492) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 8634058113476532584506) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 6051225687487578062860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3539307) (lf 7305631310497920057364) (lf 900799099506311300)) (node (lf 58827831877675) (lf 1008926172627337306) (lf 127556906319946) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1008916274136809512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 9150639022727563657306) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 12483387450) (lf 6493992586751244533782) (lf 11879456909)) (node (lf 3959873587) (lf 15704342572) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1008926169741606956) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315186360) (lf 7453115184498247565320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618172539944263818) (lf 112159246352424) (lf 936849887898239002) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 126458467762266) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 8486340043499488362550) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 7674638242969750470664) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 1035927976698888203) (lf 1044949473765752868) (lf 123708011454621)) (node (lf 1646787) (lf 8412616103305648078876) (lf 1646787) (lf 1646787)) (node (lf 65427854647335) (lf 1026926274868330560) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 1044925282898968588) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x504602e80c50eb622c43a28077000e4d9aa07c15d11b54e3e062938f0291125e04a8496a81b01a416080e2a80b07240449404a817033ca04c0e105dd501e18d87a4a80b046418d93b0a8071b5c96c5401807602929fec4c300ba0f8c9fe53ff80ba4ff62208428a7f34fe406253fb8f3a02829fcc75f0e9201da9fbc5b10a191d963b280c4a7eb228439a53f380ba05229f8c0cb01ba0bba9f7c64709054fb618a8260a7d71d6c0625367a6ce09529f2d3e50189226645c88990d694fa602a8140a7cf0174136803f00e54e669b18078a71b03bc13782ad0f494dce0de80cb01ba0e4c1d782f28f4b01749c688530f4a094c009800726e54e3602e874d0ef24e6212cd38d04b14f963b087e991061fa29bbc0c526ee07c29f1c0dd05e54df600c80c526fa1cca3dbc8530f6d05560338154a7c3038428653df80ce04840ea815290131fb4404479d8f3a03129eec21d04751d763ae80c4a7b74f241dc53d980ba039c050807527af1d243aa428186b20a029eac5770a2616142b3535f80d24d7a9bac0dd26e94f4e0458280a7a30b7c1dc47dd91721f723dac8830f694f3e41787ed0eb110ce03584d907da10ca9e6c0ff05d54f2e16082f2a793229c3f953c7858209829e2c6e927871c2c45288b9116d1eae3e888910f554f06033812102a94d7e160935e907f22e441f531b85ca0eca453c8a9114d1d8e3b180c48fb71b2417d830e8f5f1ebc98d82e88e870ecc3a187daa77f07fc1ed53bd85f60c329ddc4db01c54ebe36493aea773019c0ee832b02a14ebe17d93ae8f6303149be87b0a76f22c43d753b5842a17f412d47a191421e829d9c7950e9322843a453a780c209bc9d353b180be03149c7814ca75f0c349a1835ea75b230c3ed53ab8d920c349a586e8a753012403e53a7807a01ca3a9c8b30ea54b6635a870b25b2225a9cec08b00c208549ce82830f3e4e9645987b0a71b4e343d053a383fe0f7a9d0c06127394e260df8189018a028c3cec75b11621d4239dcbbf17aa08dc61347399012031439d87648e631e743d287310e721d144039388a73f1d7c0625389a71201da401c8a110054e7610a8254a7370f8c29c842ca73301cc0028146a72f012c97c47c781420ba43a988b30f8d01ee024807aa72b025426b80e2a7274e3c062538ba71603129c8c8a10ee94e3e3ba938d91421d7a9c5c7612626051a3e4c7390f914e2600484288ee322c43b8538780be00fc077938580e64d8e06293630e894e0e4418782a6df4dbc3ce5381838e051a9bfc8b10f391dfe459877e8fff22c43ff537d91661d729bdc79103d94de607a81eb018a4dde9b1879082ff02440bf537581960baa3bbc77711061e8a9b9c14700e64dc63b8936f91621d129b6c8b30ed109160498244a6d71ce43d24877917221da9b4c0ff05dd4d9e3d280c50e721d8a122c2c9051d08f611e80210489060e0488182a6cb085412941838252060a3e2c2e9018a1f149b1c8b10eb54d8603482cd26bf086c130408180ca02029aec069059a086c131488f8d2a1cfe39f888ea6b701ac1f68436a6b3008c01a823aa5cf013497348b5916a1c2a9abc10505dd4d5657a854915e51f6604881828e831d043ec5343a6861f6a9a9c225044e1b0a999c38126654d462ac934f8c6a1bf29a6c6cd0dcd4cee99d87daa69722943e6c8b90f991cf6453873d0fe60eca9a4c6d3084614fa9a3c5190a551fbe36e872b06921c023a1c7430fdd4d161da83210fde1f5646187d4a687230c3e55309861e1f3e38593090f9d226e44d86b4a6831b6438d533f825e1b0a99ec055047d20f6461883ca677230c451533983fe16fa418c8c310614cde1ba8377060e0a3299ac8a90f9d177601880330bb94cce0fd80ab036d4cc6164828aa65f0b1c146532d8aae1ca437e532b8dce1694287c8a711522162282c505019e143a994c7230dfd4c9e1ba837901260874164828ca64b0874145532387320dd2990c065020a01ea975c3f525d54c7e04a84dd07ea125a98ec1410062090298dc8b10f894c6606780df04094c5e035843280fb0194081807ca62b2014989c8830eed4c4621a86158c161854361530f81aa036c01b530d8d8e1794985c70b10ca4c2645488baa60f087c11086c2a60b01ac26e8432a60701ac37e86db08754c0608181d504054bfe08181d504094bf608192fb80ca01ea426c10300ca119403e420b91622132103c20b0196081a97cc06508da01fa97bc6d90e014bd6032846700fd4bce08482f0a5e30424977c3cd05e54bb636c86df0c714bae04a84dd092116d62da8712a5d31cb438952e5812a0fbc97252e780ca041c230807ca5cb12ac26b8490a5c71c2c1d988b711721fc2970c3810e254b7e2bc870508f24b762b292db8e1620f496cc8c311694b5e32a92d585960a3a969c22305154b4638284790c9d4b3e36286e90bc64b3645288639172218a965c29f25931c2c3df889111794b1e382857908f215a2962c4fb0a06038a961c13102f91bae36286d10dd54b0628d851d006d4afe171869aa57b1c1c17f838706b94aee11182c704d14ae62bb87050b0a144c2b252b78a8a13a495552b58afa128a959d2b30a8e15246f752b39bda152c6fe4e139c2636442a58da69c27151c2a48d949c03380470985451be94ac6171829ea55f093c13946e78d8a1b9a956c4eb09de395a955c423088d) (ReplayFast.packedGroup 6 0x19ca13548b81ba080aa44c10d0a11521e2af8168a90b0f0c1795483877e520616182f2a87307740339438a8ff07b405187530f250fae1f58848a8fb1734333547ba76607b2a3cc03b00e551de17d835ca8eb4ef49a1835ca8e7119404052f9820e4be2a38c4d9262d51be186946d8f9a1fc41d9546b8b4607b2a34c451262d519e308843aa8cb05243bb825a803305249898018a8c7136428354618be21bec321545fa75a22d2a2ec3ed262d516e1219459806a105aa2bc44500f108863368220a8ab14e40a6545390224dea419c83303d950aea1583aca8a3009c11d544f842a4dfc9db8253050a0c54a26c3550759512e02780aca8930d540b15447a60e090aa22c74900ed510e0c28136a88300f43b4543f8ffa1f2aa15c2d10e31088611d82210ccd4fce336871290674fcc3ca46b590661ad2a12c32b282f07740ab540581424ed69da8754a80317c411e53ff820212e405847af81160a5410887aea7eb1d549f9c76b026d0fce38587f907690fc61f983f10d854fbe02884bd01614fae0e58810a7b301cc9b89380a5ef1c8c97b47b381e20aac01f829504220a0c3d993b58e9201ca9d7c10300924bea9cec89f10ba16929cdc2ad04d61f1e075804305361f1a9c6c823113d4e260908152868b1bec320433d867a1aec1a2475f80d21d7a062c0f901891ebe15587ae8f8f021c3e35387810e50923cec0870f394d9e030936684b3018412c531d81d24e22988c06b26211ce626587388e63018c39852b583824e1a140c08b05014ace04693ee9c030234a0b48c385725012460c063276922fe266939a917b021c9ec48bb80aa4c7245cd2b31c0122de0e0942a916701ac9fa48b183824fca454c1c12719228626293fe913b021ca00489b85664e72448c707275d221e02a823a80ef017403b407380ba01ca03ac05d00e901e602e80788c9f1c0c32746518e061942326c7030c99192e381864a8acb1c142b241638112058a129c06104a5029604380a48153021c054428381160a0a0b2c08902c905a604481688853018c21440a1810e028223fc08d08fd109e0318426885b018c216442b80c610aa0b3c08902cd095e030825684b7018412d425580c209520a6c05f0299052602f81488297017c0a5414780be051a23ec08d08f9120604684808147021c05140a7810e029a442c4ed25690c463648310861f1b2418743138d920c4a186c6c906190a1604582848907023424146e98d8a1ba21aec70706b915a638285688acf1c142b343638e0e0d8a1b0c70706c10d7e383835e8ddb1b1437645e58d8e17922f0c6c70bc1178e36385e280f7019c03d487b9152226a438c8a910e1202e454880a8f5322a43d448659152219242fc8b91139207645c881c8f7722e43dd473591421cd241bc8a1106d1dae450876a902322c49f5472f91621cba3fdc8b110211fe63fd87f88fcb1fec3f247d38ff61f4a3e1c7fb0f851eb63fd87ac8f1f1fec3c7485d90be2172422c85f108920ce42f88329047217c411480f90be203a3c6c85f0f190fae44883ea90eb224443d4873912221ca410c89110412036448880c90cf224443347fd91861ff2436c8c310e91fb6461886c8e6f1fb439b48838fda221a42ac7ed10a920ee3f6883a905f1fb4417485390a62212428c88310a120e644188388f2f220c3cb473391661cca3cdc8b30f351c2e460870a913f22fc385489d916e1c2a44bc8bd0e15212e45d870a8d6b227c35a4849913a1ad23fec8970d69160e42485828e6f212c2c143eb8ffa0faa00cc73700311cd639a80188e671ccc00c472f8e5e0062a1ec35903920ad41c8536580c24d929c0c11900be4e02a0cc4d928314f1e03493c6a77b1b249de53d58e0a4f529a8c6db26a14cbe049932ea663024c998532581264c92248c095092102d604780b48163023c058426180d20982249c0950925125604a849484d301a4134426580d20992131c06904c5099e03482668527024c149428b81260a2a146c09305190a3e049828ea5a7024c969429181260a4296bc09325ad10d6035843482b3019c0ac408380ca020a057c08f015d02ce04780b282a7019c0a9407f80ca01fa961c091258505f6048817c82f702440bd41818122060221bc06b086d10e60358438a60b0fd49825397820e4e5a426c04d10994aee03492baa8771c94389543985a24eea3d7c7af05051da63a388b30ed204daa1bc66f0e2550d625c8508a8671f443dfc8910f7d4e9e07893a6a8630f44389866f047d50be0ea815780ce055aa16c0fd015b023c056415180ce07540a8475b855e03d41d882e8818b03142cd875b11621e4417181f08f0702243c153e5a7ca0e5221dc06b08751fae9c887e68f0705a43c182848f6b1bec2ae47838f6a1e0a1eec8530fd50f561ee870f07a920663f68818a643012c990477d91621df2a15c113028d50a611a92cea84f075407147b18f620a1296ac09325a9509614d80eb0f89031607c84c701891d863b080c4a7eb043426c80e2a7db00649fa87548f3b1e740524775858a0bca3b6c8830ed91d7e02e80c500ba1d7c450877527da051aa11c1010375508629b853325b1507e3ff87448e730174046873927f9507644a87fb0ff20ee2a0dc77f1001506603484570c3210e2a0bc3e327dd096612c80c4a6cb0acc9b254158b024b62409c8b31025504e04982bf01c5)) (q (ReplayFast.packedGroup 6 0x257e0ff83d88fc712242b6478d90ae169234ec1750add0d861b08725152a0234043869d0fc2208452194f914860d843938a2d0e4a2a5434e87e30f1a29c44af93ad0e462ab436288b50112023438287070e062a145098aab091205d47574a438d3a1f7c43288a706c21c8c5568725152a15f45308411080e2a8c521854b0dce1a8c2f054ed90961aa42f045cf8ba2173c01b4a718afe53c24ffc5470dcd1a7634e8a8506c21c8c5568725152a53b445289ff0a8e29c2a76c3610e4a2a54044883f27aa29c24ffc69d150a53b41b08725152a15dc3828723155a1b1438786eb13fe1b84a8486c32a2a284c1d1872106e619cc32e8aab2a22277aa8ac08901160d8c35386e6aa13022404582f706025422a76c3610e4a2a542bb87050e462ab43628089011a144496d85688d3b53b455585192a2a0d843918aad0d8a1c9454a8727145a0234043856d0ade122453084ed094a2094410878f112e53c4383869caa2b0d843928a950afa2984a89c4892a0714642b654ed86c21c9454a8089011653b42bf895f0a3215bc0ba9502a9db0d843818723155a1b143928a950e4e28b4044808d0116227c45a878d10da53c4328895f0d620d8c5098ea382ea26de28c856e931f1ae42b64361936e0d8442187bf010e022c15182e1131d277e046808b0c9d23469e483b48f1707f40fb80e28d3b284c0ba895e86c31a7454a88d1010a0224045878b1d46277c54294ed14c216044af85190ade05d450983610f160214468869d152a3a8c4ef8a8529da298428c856d0b02257c3ef87e1114e1efca8995150e26194c38c55158d961b643748aacaa27021c0458381145a26dca86c2e3054553b6244857129da15b24efc089010e022c2bd857912be298433689deaa0f1efc3f04ea395563a8c53095070d961b6455686e9114a21dca7584111545541e555869d152a0234045871d0e320e1433982d10c9e1a3c43f84db0ff21f942de950703be28b41db82e3136d3a8e044808b0af21604542895f0a3215b42b7817514263a8c1b0c36106c60e1417f871d0dc227fa751c69d152a023404587df0fc2229c43a864f0ca253ac33986a315461c64a8986d90a861b9c556478b8f163a8c54254ed8d721c740ed871905a219b4343871301c60d9c28094cb03fa16f2751c69d152a14642b6856f1d461b2c36c8aad0dd222943ee881d2a1a53b453055138b6e16ec26b810b0822102c28454ed8d8a1224555870329da544643a8896a9db0234045864f0ca253ac33986b115461c7c337871329da0d9c509550d811a021c25284e309d616dc2aa8a429d4714642b7856d0112021c045871d0e320e140ed82d109be1a3c32d86530cbe1b0c389836d025e284c0bd870706c206a43f28ea30e151e2e044808d0ad2144c538469d8d3a0224043808b0f1615fc4af89df8e260dfc4ef89b714260bec1b195110fc154261b18a128f171a74a868a2d2a12284c3c58712a9e71c2c35086e68f17021c04594f30f1626dc4ef95118f7e0a94118898eaa135424383808901165442a86c08901165434509870713be1b24a87551193be543e45a82fb275a0d8aa86c69d2a170df438955098d92277aa83c08901160e141b08399142554164108842aa07284c4ef950185f60d8a43ec21d05191a76a80887d0d3a53fc530866d0cde2aaca758aa2a9ff023404394f68d3b0234045882129fe2a8c3358aab0e06194434e8896a9ff20943e18087011653fc4db54eb811a022ca75487daa020234043887d10ea208ca7c866d0cde2aac55187030d8e225aa80c08d010e022c2be8a610cda19bc4db8aab15461714328887f0f8653fe1528233131d53f64538878a9f74f0c37354f994c253de27684a4a9eb0b4c0ef83daa9e3022404394f0a9e70dfca79857f12bd53ce044808706fe257ca78c1e7033153be9ea8841114e1b9aa76c08901160d8aa75c5c50ca153a626f868ea9cf20843c554e580c2201c401936b273e003c12a54e3811a133c40854e1811e03f407154df803e08ea8c2c3ed089e4c5a424c60310e6212286ed0dd038e537a86ed4e121ba073c8c254e1839a07240e890e2a9bf072c0e4912ea9bb10a4a0f8076a62b017c29c88bf262a0532a6dc18f01410e4615783b1072153662e98662a9af0abc1d8876307ba0e42a6ad41f00e9534e16284db0d1d534608292f5809a4bd23d9c1cd0636051a09cc26f0f660acc10a803d274e044c3a2874726fe4edc9b69365050a0c6c4488138a99f17c420b84630a55533609181d3033e05eaa3ec66b28f9532e0bd817f026215b2a64c04b08de01faa63c2ef01c21422235c46b010553160ee81528c3f0434177461b8c36187c36154c38a3215ca9f1c10927c55306370871887f3156c1a943f787f20fdc36147b181160ad41ac87b0a6df4dbc12a54bf8b621412a5ec31b02264d943bb8146a9770b0c1df94ac87a70bd41e5c3d307961c4aa5cc4d908690f161de83c50e2552de97e81d5003e054aa5ac185015952ce0ea8152a963164428654af841e4f9c9b78252a95b043417954ab82125212a54c4510869529e1df82c305d952963a294a3898e2042a50c06703ba038aa4fc5f10c85527602a8887910e526e0188140a9330f3408482f4a92f0f1c3895495862a055aa49c66d0ccd52463438718a6f71dc49bd548f83ba0b0c1df832b0759523616282eea84f) (q (ReplayFast.packedGroup 6 0x1a4a490c9210702158439586d90e02023c048852903712486ad4856112a6246c2c2892092a702448c0940f123525160698941805a0982110d5430b4d02662b088e90132258c4a089452b5227cc0ae8095011e0074049809122de3f9413f809f053228044f6822122b52506ad1856111d202644b18941139a1b14069802d012215ec0ae82ff0e0e436c38587e506be0c6c1309164928356a44ab86d1128227e42bc89530822257411b955c93f31b444f8c6c50e0e4f124ebc4fd0b7d258e448896313f1270e13f84792489258e36888910702023c04881b9026a275c46dd58d0fb516a639394368133026446d95a90d8a1c1c0478091070206e409a891b0aee1c2c3e987db11e1026636287070afe026445a95a9107a27cc0ae93d513e10266362857f0e0e217c452870b0fca0bfcad4809906be0574375854714d10266ad486c50afe1c1c42f88a50da202640ae85a8813356a4362857f0e0e217c45286d1013216a64ff8a6881330e14ad1856111d202642bf86c50e0e22d441e80d3012a023c049802d01224f54393871d0d6e1b7c33382690cda270c04f8a5081331b142bf8707013222d441e81852b5216a4544896327aa29d22d4c707116a21b417f827f0b8a41f4755864d070a05743398a250e3d0266368857f0d8a1c1c04a808f010a024c048889f10be217445286e70a8e026453a947d14dd026617f857f04fe41f48b79117201a49141c7838d01320624aba84c3099a16a2835d07b20d606247db50d7914a1f343ed50d5897e101c2864fe7861e3f263e988af0dcd3d5e2c0857b14a93cee43387d095370be418749e3811e02440dc48918702023c048889093bb0be49d549cdab52246a4e2d335277911de83b81891f5d11d623a847726f9270e7e48fe106363f9a0cdc19b0e1526ce3e793bc935b22943e693bc931709fc75549858da225be36293c48ac315841a74963aafa258a448c1ff036d1586ad180d3018e025400e8093005a1cac97d826111220e048ac83cd078207fc4e18561138a25bc11d8997130a08cc4ee947d13c609fc38989d701aa031c049866f139a142c27682e1247d2616049898a8ac30e048ac81ff079a1cac04780910d9256a438981b9026a15844ce89ad13661c1c3ed85770f9d158617c86c9003a00b411d830f0fa21f4c99a8867130a1c142b0870a9317455c4c58359238a3d5c13791de9317474c87e831b237d158604a80930af215dc506898b14b608c433691571536158413f91d6930b1b24504898514fe1c1c118884b0afa2954337866d150655645444f3588f215924e1c9e9138627e436482fb1e6a0c3c3e987072b52569c4f94f35811e0244495c13503712246069802d04c2568cad688db11f256a4015801d0282031c97d80d111e223fc471891b02ba244c4958f351e7622442ab82052b3524ae47180c7003a4bec016809121ae3c64127826d12564354872863104813cee063801d25f61cac06a802f01223cd4448916b2b3614c41e0916708764c0c308934091230c6c13688909e6b023c0488f351dde0c6c0c78f3b07823ccaad6c8db2b5200ac00e814101a600b413095a311f223fc17f809111e2246c187815d0f96411483293ad06360d7aad5ca8d2b53025404894c2ab4f15dc3855159811e02440db5157811e024c0488fdf22ae0a5c8ac55a58a264b1aad1c0d100560562ad0c7270e39567e30486c2ab3b1b244f3559b811e02448a59065031e3f82accc89728bf1cfc3494eab8e0e024c04883631d56517a447c88f112d562e44b88670bc15626a88864c8d2f225c39f8696aafb057454451518e0e217a83ec7072af93fd67fa915086431b441904ff5ab1241f40c68ff4a2a3562c8a8558d8fa65632190c3210dce1d063a088aeab2f0bec9844a25870e1c9c512559585a61a5aac9c73f112d564636286e7114a563e431885f0d52178aac6c8af0dd1562e836818f1fcd56260c381891f71561e163822304c556169b88146ab070b04abb558180a602c2abfc6a30d5e14faabec27f116a4eb41ae557b845208ac361557981160aac3b155778436098a397c061041e1cbaa54c3ed295155d608c938eaae702342668810aae3165c2c6556f83b655b61b7817aaad70424ab4c1d701c5559e2588712aacb15bc972556389c210e2ab0c2bf05dd557e26c8508884b04640e3805f0eba4e7c9d887330f42109412d555d8bca556e96686e8aab317142f15557a7861baaaaac2e325c5554e34a95518e7e22aaa6ad4d5084d553e334866d092155361a58700aa97042c07e8fbeaa9300ec24e80a2aa8f158c23e5545838e04640b1554390ba227aaa0c0930592038aa9fd31f25d654f63368664aa77044c08c8faaaa7312ec555538f80be4e3aa9bc0592a6b17c4120553380b200daa98c7250e3154be2ea952d8dc61b0a108c2ab04220a54141552b83b204a40ac539383824e4c0a5552983b60dbc16483acaa4f0dbc9985525870a09dc1b942f581fe02c2176c2f5019a0bb2a91d3350fe554861cb830106e5547e2119298aa3b170c2f1551b8fda2182a8cc8630bc5545e3958712aa2b048c0bd550985964c92a7cc557268d53c6080850a83371e3c0cd4eaf90ca21e2556c8970e7e1a6a555c10101612a8e17c87d306192a56043808b2a192a160ba81b894c31cb42db4a4390da1ee2516c7df266a1f6a509c5cd0cc5) (ReplayFast.packedGroup 6 0x1ac0328eb90db656dc23895212b653ae63f7872b0dfa56dcadc95b294bb48d427180d7019201ac03480650036009c10495b711da11c452e82350c6e090475c91970b46247252ec4e300d601942388637151e13b42038a5c9d7308d406480d905e656ac75c891d0b3a4c32ad5c06b00ce01941378f1d2b563d62a37c2f928dd572e17283b8ab9314c487d55ab8a6256aaae3c06b00d201947b495c5a38e09c490555c380d601a4032843f088a3da2907c06900ca3db48e58271241d56f611a95a6948318c431b8a40ab6b09ac1368f80ab4f5474933cf3b061948d606b95a70192082436c92350e461bf406c890111be499cada95b70c6e18d4179892312520b94363869b1116218ca8e826d123a01a48ce8ebf0b3e217aadad26711be240417295bca4cf237c03292671f3a3e8c03480651ede036400d8027295a56d47c0824104d63d7a933c8df01b20324ae1826d04de499cae282f324c1571606c801b004e52b4ada824123cd499e06c80c905e6499aae1c069246656ecada9238ab831c8c37e55bf870a0d1aadec0db01b2032403295b7080e0bcc2858f7eab4f1b6491a80690e561bf4ad395b3246656ecadac0db019256d2addc8ed11be01a400d80270482248c11a91ccab6701ac03480670036009cadb86370482243c46f88ed124608d487d8531238d569e39592350db21bf4ad383492b6656dcadcc6352a4156de48e89050a8a243aad9c72b246a036c06480650036009cad98f9d11be1b648f286fd1f0209ac7af82412b6b18dc28655b3ab4e48d4ad983490e56006c01388df0db209b437e91fd048218c4a9055b38e5648d436c86fd08be47b2ad8c26d23cd4996a569264ab5f27d4549824f130d548646f952111e956b6035806700ca3e8479785311f3156ae1728a20ab4f48d497b55a380ce01ac06d80c90a1a4a948a09297088614c451a559d8cd6124aacdc0d7019208241c08204aafb0ebca39550984d63e129dfc17503694dbe3e6830ea36f0c6c8db523591be4dbc37d85592a120d2436c80690036009c47a91ed277e090492292352a43093c494550981b6032446f850d01b203240349509246a09bc1759262aa1301947cf547381b20324179544591da4ef447d540f80d2019c1d18301068d4efe03480651f3e48d413691fea6df1b6406c80c900d2019499493bf08d24dba9e2c929120a108c48753bf81b60364064806900ca14349b7d21d1f16237c13782ef24a14d1603480651ece482413891c2a60709bc13691dc948327ac1278a40a49b09bc46f524580d601a491fc5cb0c55485603580651f0e09bc92752058036009c12046b58da61ad49a451ed81b6032428651e581b2032417751d788de020a8e9c74b100a1104213800900e90e460e18390a38b0ab49b347318e6209528dfc1c703924d128c0c1d902a5458615d8254a2b713d4a22882a94a3011c5285157809a51ca21ac4e10869446e30c9576a22f0b1c17750fd896643961f78490a1ab1b8438d507b856203ac9cf4eada6a60982755c37f0e252aa62b181689543071c08c814c951b017c0e7876295130ff43614a758192031c1f78057006d29a6159825a94cf0694a8a4a5181f601fa512c8d10dd9287610085010b7928560db81bb02461f62508c4df0cb60ff42494a0d8f1616f243ac89710ea192a421c8751085282643687ca940b0df4a904a0180d2098c01680e293ff22944f9c8630bc127b636f871893d3012404049cd8dba18f437e49c38b8a17824d9c6e1133b0e74ad0498b8d4e1ba24bac7110e1a4efa4b3c1d72a81258e38881b7036a013c0584663aa12198a4a4c82310d1251604f8921912e208425448f98afa4e34442440f8cea171c32544018802103c01b48d380a602d223ac6c9136509e6903921b0c8e48920b0c8651119027636d809b8e561bfa04cc099013628742b089e90da2568c0b083850dd2027436886c50126024445288a30faa217c38286ad0e063b147548ead063e0acc10a81c702321e0a0b0c0990ac227a44ce95a301a6031c016827912e902760b08a0d112225242bd809c84f74dbc03b427985c20984177911b24120c6c92641618aee0276ad48a08813702644f485610e5625140b086d90dfe026c50a899d01aa034c0638095012625d4177809d05c2093c906947d240a2864347864724290276508899d01a6031c00e802d12ea0bbc11f82e10466093c8e0409b941a267406a80d3018e007401686350c6225d450282ef0a1a284411f82e1046613bc8f240998ac2026c396809d013105862b0872d013b1b642ab87008133026c44888f9013215844df8967013a56ac4df889112ce0bfc0ae857b02c2262c5584161937e0254047801d012600b4048947d0cda2aa425f866709fa174c31c89e7048608dc8b0409d811e0244533809f2b522734546409b91f20bfc04c8561012a024c49089bf2b522a344b18a670136270c558409b813224842b088f905fe258c53395a9151a26fc4698095011e021400e8093005a0244a3e8aa913ce090c11b915b1ff247b48e8815f02c2027404d827904f611d24e6c15d1fc9258e55080d5018e02540478963156219b486a4963ab522a342bb89bf2b3a09fcad48a8d0e0e225c83e8eab0f7e0e14393815d12ce0e0438983d70cde0b4c4f38aa9046e0a7a4aec3850e35255e14d900c92432484489495389d6)))) (q (q (ReplayFast.packedGroup 6 0x4ad2784c0d7019201ac02d85b70b721cb41018185035640dc043829b27f516d6034806708861104919913f2c2a49820d6d1bb207e10f406d80c900ce016c0138f09212e43c42218f0b214e416c8909145035a03c4137960b2bda16d4882850921ea00fc24c84b9038a10847ed50a7a07e43c429c843d23763c2484b84431e164324b0390a69e1701a47859094a1e3425c21e806b00d243c47859090a1e340fc8dd8f09212e10f406d80c900d6019c02d8027242a415488e81ad01e209bc15691392c1657b42da8509220243c4255803f038a44c403995730e8948568dd9097087a01ac90a8f0b214148561568f0904de03c481f81cf242a425ca0395dd251d5836374934b061d4a3e035928f0e4a16ec1e0960d1201588e078826f055a20449c78745000a01ca90acf0900d646ec81f806900ce485493a9129243e494cb0ac5392c0f09bc4c0521580d640fc03480670886449490c92152bbb14bc4c04f09a12e3c24864c43d1e1706b4b05943a835b1c3c0d64f09a37640fc21e806b00ce01947848f0d1e163c0c29c960b1352036c064850d217b1cb438983c90b753c4e0358f13219242f422290baa193110c22090c89e2701ac0328f131e194bbe1e39472a37740fc035806700ca46ecb0a806b00ce4bbc93a91252b5b14bc48752ef80ce110c89492918a72243a7c3c06b1f0e4a44221929788824a02948d275088a49ca7cfc06525224bbc21f8f9ea37740fc8dd83cf28e546ee86785bb237651ca948c443252d46ee21e91ed077e56b48dd95b71e93019c0328f491f3a3cb42cd853914d546ee268806900ce016c2208443237648cc89f929101de14e446695dcab5b10f48f6806b2b6e297494a52ef80ca3e8a94bc441254d433e06c80c925dd40fe8f2903ea10308549b3503fa102433cb0395ad0e4a4a5c81f81ad835a16ea4b4c29b12d1588679d85e4ac3f10f4b01503f8e4a40fc21e961dac161c4a81fc443088210f4014801b004e4a9c93087132bda17b48fe8417097a585c81f561b85664e8294bd5ad219e4204b039296ac17036c064960aac3309b4a57560d85c623929dad29b01e201ac03491c7200a00fc14d93b511394a6e169826f2b8d4a5e392843d01b60324035929b088a4a5c2dd81ad2c19499693292a4ac2f0a6c47241ad804a006c0d681409f0f01ac0328f871f1a10fc7c556159f0e3c94afe8f8c88430ab4107829b0f3a029421087550f420952b09c3c72959584613591c4ab5b581cad6558d81b20194013828b14423bcc14a8ef69ea3563454d4a21852e0a6c7a849a993522882b07c6830e3526a617189a8ab5b56b4487560d8e26582e25b8508ac1305d41808374a81f1b84a07557faafe1802b03c52921013f267e487daac0b10f4321560181ae03240358205041206140d583af273640daaffc6a7061d577e45287cd1535570e0358069245a570c91555d3a3f611148fc55a3a532111494e50cfab462472865c06b00ca3c348608069212210f4014801b082e17c4aef9086a10301ac84090bea12f10f48f65081a1a257fcad1843d210247b42209097240a422284bc069212609b44c35081887a57fc221844100d2019c02d90cf2196425c82e85b10b5e4204b0184b70956580483995d30a4615b2b01c0db01921422b00c119038203bc24c84ab097243147e184cb22a706248a955ff80ca3c521f3c1c10ec21d8c3cb936b0382096c18a8351075e07c210bc219042e1ff21f2c5fd05764e7c401842d002a0f9c1f293b1063a0c6437387fd114557f6298890e9e273c4c21f8f10abf7143478855db900a200c989939f001a0522ad1c59108e2576c23884ef2b4610f406d80c900ca14342ae8f9cabf3172c2fa5509aa123dcaafbc6ed089657d640788ac823b0ab402d875d238a1ccc2ff85fb023604743fe88a30dce24caaf9c38106a5568ead1843d08e21572ad1c4ef087a568aaf8c5c30bc157be15c9406abdb17c499e55eb8a1a4332316c7cd062518a631686b70c5157a606b80c90411579e944844324f14d169819344a40b17c49025153810e00ec05187550ea21d249c8881100e609340a34ff7831e56e27f4cfe922a606347fb4fe9831e061c7f455e58ee2051aaf1c5ed0e2557864638810abbf09b446f55dd86360ae49c955db8a96151453b55d987820822aebc4110c8557561f1847caaeb071caba55d381ae00940be8eab0fb1574645295cf8f9a0c3286bd0d70dd93c1e7998f071dd606247824f33ab9e3bc40c68f32ab9f063c0c38eeeab9b08dc2f255c18bda105aadcd3f5014556ce46f89232b7a24a2ad8c0651e2d537600b800729b956ae03380651e614efe0328f4ca6531b649944fa586fe4efa75cc559120911c623892350ab22974482409b8dba0d2404d497f88823e92238c97f0e5611c4520c6d90df911c675c890512fe1fbc23886370c6a5484add497f92fe27061a592f692ff270475c8471246a1b744bf95c101b2032400d8027120a240431b82f3048256ec17295b093833ae423880d9019201a4032801b004e3dbc97b86d90e461bf44e089050c6e0bcc7c082411ebe27ee13588de9383237c3f7806900ca3dbc0338f2d0036009c52082411ebe09ac7c083bf1f260c6c4e0823513f53ae691a8a5d89de24724bfc97f130d11c691a8471130e26042a2897f92f6101c276897e88e329743f7923509c6) (ReplayFast.packedGroup 6 0x242c9da84b3245140c6033806b00d244347538315028e073c917500580d6019c88091f502261eca753c3c106993a962248139087a01ac21090cf00d248ac92692588b93433c2e488c500d601a402d92312532497c94f82ad01e64e9c0e794a48b9301ac03391388a2b0b8c1dc447b8972568a1f5c0d7019257a410185b3063b06bc389413980d604e418e91e523550c76224813900d601a492691a082730314224803d00d601a403390470272479418e80c10382070c892910d2266447422293a704de44d489c87450e8e1bec9bf936d026e004c08b8253064224ca18ec449018a01ac034806707d648ac8999259063a4e9a1f5c449018a03bc01e806b00d2019c27781ed0f2a1d243b5847b274e0fac886447b80d6019c88e83eb822604da18ec113288104e682380c5019201ac00d8185031e04e40569034827303140c7818500d60324033801b027202b47ea4139830a03140c7806b019201a400d8139015a401209cc1c1018a044c0c280250892424c0c3818f01de00f4035805b20b23a9c75291e5203e42649d3826f1152501c3a28747063a0c6481887712ade22c4807808b02724144408851508f617241f5509980d6009415682b90566495cab7923ca127061c0c280ef00d60324034806700b6006c7f4916722f6437c05781c1096612f48c38f9f011a130c8bb9091a74e0ab49b150898192006c0d480aca08f01ac03390470382071489b5047887a036c06490470a191cd69c88113116e092c39a5085a7ae4e9a841d29b00d6571c82dc26d23c1411e22480c501de00f482387950e9201cc06c80c900d6006c01382ef04764a6cae393e723c1411e2c88449018a03bc06c80d7019201ac01281ed03e206140c783af208e3fa40bd905b06ce40c41d882eb203d416e0629047031e10f4b05806700d63f5438990390b5e56b481b44498892243a7cbc18f1f2d4166064801b0159414604582150e653e5e07480a28893019403580671e4e11247cb4f958e260f241a944498a863e542ab8448a09713ac485444992661b3c22450478192006ca5a503f831e51fa7fbc6b90a553e6602080e91fed3e5e7cc852f1f2d112637395f508913e56032806b087a47b452e8f949f030ab41598f749e93006ca284f17863622a2788d47b00e53c2614d80a4884316c48f641ad91561bb2062c1ad087a1084294903f018a036c06480671e121104284929120b13c260d6842100ca14a4062903f00ce3c0c29c8a4f087a036c06480650a1213ac7884421835a14a4210498180ce01940e281cf1e35235e3fc83b2884340fc06284d11e1210f40d680d9019201a402d88d71e2e10840e78539130256c486690992c1612ac863808d2c4642ac1e782f0930340fc06281ad1e12235c78b84210a72150c37d89810896203445586ed14ed26060d68f09207e031446b8f17084214e40e784d100d247944c08f49097212cc84990a520b6430a7a4c06900b63efc7d88fb509563ef404696229303126421081cf0df647947a484ab01ce021c29c81cf09a210f432186410be217dc7c0806900b6588c841827113013e06034805b211a428c84288bf283e4f9a7a4cf812149108624c843d01b2019c82c960b097216c42d78fa9208e1c4c0e284212c26413a210c06700ca3c0c073803b20be01a4825805b0036009c13784212a6a412278bc8d7018a10f481f80671e2e14e48f690589e2f235c81f80c509a23c2421e806900ce3c5c7a491ed20b2424c0e790511f7e12cc25e90c31f3e429482dc08d00b6588a828c43d23da12647c091e521493e7ea3983cf879e525a7c0c0e7007601a4849805b0036009c13784212a6a42227a4c0db019257aa78bc06501b60324afd48d7882203142208f0900ca3c5c0d685b58df65812062cf09035a40fc03585b511ae42ec277806b00ca3c348608f810df6019c82a81cf098e03cc0349091087a016c0628f49273e1e8432185f1210e09b410792b504a641fc18a831b069a0f0485840c580d63e7c83f90cb00d612640628fbb0966540a062c06b00ce41540328f0d1f02073c26380f300b6021c01d87610f3a1e5c06281f12afa42827cfc06b21821bec21e80d70192157429185b30ada15bc86595671f3b0f247c9c1a304053e1e10782529f0301a40359091055a0ae485090b1077e51ca7a4c0db00d6021c0468fbb21fa42e246bc529035916d678481ad207e10f484b852900d6582c2d787130b62006c83f85b515563eec2ab890b2be6235c04f88e49e27035c01287d906fe05f22dac06500d63c34033905501de073c03490910b22035c02d8499095612e485c8fbb011a133401d85b520de3c4ca65818528fd3c4e032806b1e1a03bc033905500d2424406c80c900b60d541be836705e242c4850831b29ad16d607785b4888f57d42234f0b8fa60c4a784c1ad207e01ac0338529215a4a4482848cf8ef621542c648cd8d9e1b9a2dac11922a506b681f806900ce019401391bb035a3e1c78985b5119e13447cf8f091f023e747968f6f01f20ab429c88cd2bda2a347af936b041e09ac129831b1f263c2c39285b69e17035c06495d91e913c26467852d121d233e035806500ce3e5cad68f268b6b01ac03385b52b86233c222913324b214bcb0348cf80d6568cae18067004e4a5492d913501e6131c13782ad039e57b4ae9803f1e1258048dc859b119e)) (q (ReplayFast.packedGroup 6 0x3b404b8087098a110427180d900d2019402d8027097e19b414683e51ee63e6c7bb897f07c60acc82881cf0eb90f9604380d900d2019402d920525e20f947b28f831efa3dd47c081cf07c63f521f2c065144223920a6c8cb027208e4220843d029a0f942b384110df2566c9df86fb14ad1be638986f907a2295e2209605277d159e0a68a5687a30f44af443e581b600a400d84b12b3a105a0a6c0c5027208e446580ed0082021c26284410a86044c06d806900ca016c01485910aae159c9df8f731d323a6c4bf81cf0a7229dc1f28fa7029a1244249855f0cbe16247bb885105661d822b3c8cb018a04e411c85570a4603b40208441087a044c0328567240a16cc74b84b1029a26a429c8f832c2e3d8274bc02901b6035c064801b082e12442f6856f1f3a1c4a2b3c1390882019474a872d23ca159c7a54e9589c616f24d4c3cf06a5159e7a285391351053624c80d7019201942d995670792080c0c281a301460d343aa831527222a840a681cf1e7d0c668f28f64843303dc0e084c50226019402d87631d4e3c949c5936b102607c40f683190d220b940c38191238a4e8410c85671d2a3a5c96c456788fa11fc2b388430c99410639e86eca07303dc0e084c51e4a4e2c0f8831b076540deaa185ac94af13ac2778a56a06b0d949925031838203d49c74f3d8b5e1c4a77bc089010e022c06c8065004e3cf47778ef7203f0da41454f3d81120234032801b21122aac2578f3c9d4f1dcc753875c9fab41443ae4fd3a7a61edcabc4fa1862a54a2792c7950f224e444088ea7883e0522752c795296a07b2465cea50272232c22084431d4e08e439285bf1e4a433c9304f2580d249349194ea79d4a10f409c88cb018a044c11c81350f360944b0590bd121e14e409c8441018a00f422180d900d24aa491b90412542499404383e3274e1d1439792052401233e29c88cf08f53a9621e80db0192143409c88cb0882110c48785392549232e46595fd0271232e46581388fef0ee42d6885d0fed232e03292911f411cd61f193ec8473019403382391e4a04e448785391f1d094606d80c9286908e611c80f101ce04e422091e524a23a9480e42498192006c05842398272110403482390492487494293e7240a47ba124c0c5007a08e4039824923ca48149a24249887a036c064824924fe092e2558508849304e411c80c500d2488c9d3925500ce44b4089806b2bce00f4039843d00b6023426583e304921dcc21091b3116e070439a824d273d0926033912d00d2488c06c80c900b61ccc1258249271607040e682eb23660f0c93742398e8a1dc409c8441018a019c11c9127022611ec9414239847204e4221843d01b60324033825127ee44a2128c43d0272110c06d80c927ee04e4948928684731d143b88747018a00f409c8443026a01a4033805b118a232c12891af2252487c3cd88b70382044c93e84cb07c608e2465c0c500ce23143a287710e8e04e4220803d00d2016c8d69127243a22dc0e081130292106c20f823984721cca128c43d02721104b058251246a1572128c74b0f2e031403385910b5e1c4c12890ed225607140f6818f030e3f4c84490da84a3031446287450ee204e40898251236211ee0e784498a720522128c0c502261d143b88747007a04e4034805b116222dc0e0841b0a72107c399922104730944408413980d608e493c847b00d608e42248069243204e421e801b004e108493980f311961d149f3953523d5232e11c8449018a019c0359125022610f409c847b084249cc0799277039e131c4658fd51d4e493a7eac06b00d2486402d826f055a5782753c0d901925212465c06700d64494034921900b60cf493582b90636232c9c544e5a7921bb223dc06700d608e489292752b5a49da11cc1390892031421e806b00ce00a400d90cf09ca08e492d911d088a496492f847b082e17c492e90832bb911ee0358ea5203e039c034920b093211ec3a393e7240a478223dc0e700d6019c88e8069241600f40128753014602949028185031a420c8f091770532426491e94af2ade0c6c92b423989ca10f409c80c5089200f40358ea7022608e423d8ea52b8609bc15693a70e8a1d1c9bf936d240a574c10782550bee3f54802c4110c793f56064801b288602ba23dc06b003611ec55595a284733a9c078813500d601a402d82392b461e6c9189293055a4e9c3a28fd5253d1e6e9a392e484733a9c07890cf007a10f403590312b8609bc9d387450e8e1dc43a9879b240a574c11c9035088a40da11cc20f0052006c802829b093208e42ef8416a063036c064850920624814841503189561264078803d00e61d143a387710ea648149da82ad206240160358027014602940c68f09052e40148ae952723a940c6035805b207240cc7eac1cf2ae53a9e078803d00d610f403480670036009c886913504de1114899807322721d1c3a98ea51faa580c24c80a5053654d48804ea580364ffa3e3c20f055a1f1c2e483af0eaa1e84129831506991ece25e84168b930a6c05044e58892031409c90cf087a01ac21085c9240a420c37d803d00ce3a9407980730e8a1dc4272924d223a044c3d992571d4e0c5492e81cf028d139621e806b0842172490286fb219e00f40348067221a482c089806700d601a488680f3118a016c84180730e8a1dc48189227055e073440884e50986) (q (ReplayFast.packedGroup 6 0x1a3a37cd4dd0e61172610a8a688b671c9438e45af820a0bca1f3c03b07cd15ae2f88567843a08fa29ec6c307e2141e2eb8036883b184421a441b84464cba1f5c059047d0f9e073940487cb04c42b587d887a35714137905a84a3071c9bd9380847353041d6421982524ee20d7c1af04322eb411a8bbc843308c41198bd2835f2e645d282371735058e10d8268829b1adc35e935302730b0413140ad80a602b208ec6cd0b8627fc37440c58bfa4582014c029023a04e421e80c50886019c220913f00d244448a291e5224209bc1288fdb240a25a488240c580ce019421e8f2d087e3cac798825123ca3bb4791806700ca4814b0b8f1c8053019c032811d047204e421e80d7019201a4014801b029a058c06281af1e3e3c6c1e895e9040a0ebc1e681852b563c8c9028f1d0e264e6c2f687b31dd906be033843d01b60324014801b088206bc28390f32286105c1e895e2835f10f406d80c90a1a11040d7806721e612f41e88712835f10f406d80c90a1a110403380d7019201a488790f322863f6490295e9040a479488183af030a4e6c88f40c5829a019c08e82390272031421e8069035e00f4220821909320f948f6910f1fb247947cb9085223d0f9610c843d01b6032428680ef0882019c034805b221e12f42598f9f2276447c04684cb055a4e9c3a28811038a450210cc43d01de110401e806701b6032403480290036141c8879143082e17c48f29103223e4f9c3a38753063202c47ec41af80ca0474033814d212e3cac8f28f2309de26bc170898682c708e40a6959b00ce019408e8139018a10f406d80d9019201a402d802707ca3c7c78d8219035e3cac2838251093212ac7768f290082063c26583e31f2e1d443be87fb08fa11fc2af86451e263c6408a81bf263a058c159835505263c820d7c065023a019c0348f1f047204e406284c52b5603dc9028f1d008a083c9778f23055a0f9c0d78eec87cf13bc14d89ae87cb566c388806700d200f422090972286443c902910304da43cc07793e70e8a1d1c3a983e51f3e447a1f2d37f00ce01a4887820f055a095420e83191fb242248708089022a1cba18cc18f0b91053608e82390272031421e814d06320f942d7961c87cb00f42d8843d01b2035c034806707ca030405c83e7037e070c0e2914721c644bc88991e5240a0d9c1dd83ad2246441c18a826f295d0f9e05c806701ae01a401290e921f243dc12886fb23ca48140e581d11f9643ac87390d321de09bc1b3817b030a1f1a1f2c03d0b62019c21e806900b60f9487490f704a247942688fcb21d6021c073826f055a4e121f2c43d01de0f94b01806700d2016c12884ab1f9a3f747eb91e509a202348488fd087cb03bc01e8591207e1264b0f4319829a019c032811d087a0c6479e82511dee3bb40338065023a053409c85b11e5e26042688f1b018a0104074818f00ca019c0348f1f00b6479479182ad0eba1d4c2e48f491e390c6621e960a835f0864064806700ca016c00d9089016202b478c84b3035e04547948f1b07c606fc9be421981b2019c032802701160224790901f1e31053608e814d00ce0194ad58219240a3c7210cc067023a01940a691e51e4601a44fd8f1e829b047409c8067088205348f2911e829b04740338139088201a4926910e823b232c2a18239023a053437d89332bee232c11c814d0df624cc08e85430272243c29e86e711561cfc46f843d0df6190c21e84110be2580c34d82d304de483a10bc56f092d0536465843d029a16442ae814d0b2211c20a6c8cb123a155c499811d1196150c09c843d00d601a448793c50a7a18a433986e728be22aa08ed04b018a047427788c501ee070409c844100d2019424c8217029a3c047b984b3097a3e6c1f18319098a110408982ad2062108c29c853d0a6a086218cc13900ca110406281c101ee13bc10b8f01047203647c283cf2799085e020903e829b1044062811d119608e437d89330d8a13bc46280f7038204e426284410a86044c02d8923121e108c20d85390a7a14d437388a5114622bc43187f9029a085c02283e506321cbc81c879105720ecc0f8431980d2019418c43e5838201a40328f710493083cb08421780d2019402d8f4f1d26479410b8f53055a0f9a0a6c22f0bc9047609c84c5088210f44658239029a047412487b5277d092606480650052006caf4959b07a2092420b87130bda02c4780424987820f3403480650036009c38984bd096219bc77a8f011df23bf477f94310df618e407c82ad039a0c6c0468ef30bee09ac12c411d829a04e4220843d119608e4062806507ca16cc08e82491e02416425e81ff07d5092637d9205049210962f6864284931bec26280d7019201a4032871313520f2410183eb06fe068c77a8ef31df20d34ac68eef008a083c07c82ad062a2324212411d919616cc09c8441018a01942ab82491e02481408e80451de50476465843d0052006c2918417047204e426284410a8601a403292050bda3a5c389856d13520f2478983eb1dde3bfc77a8e8f1d1a3bcc77c8089038e0f8c107826b01f204721f2c4410192019400d8ef10162110421e93bf0df6575a0a6c139088210f446580c5022608e40328041029a29742ab83e5277e3d1c24e95d712150f962ab843d0052006c2d983e5082e159c2f68f948acf11040328f9b12fe127429c8a4e87cb) (ReplayFast.packedGroup 6 0x2922522c02914893a3e3678e8e8f1b20fc3c64f7185f20c427b2c4ff01c53d8639487129eb74f6c3734f5390da22227a7c6d10dd13cf61d18f3c9e8f1c944f64f3f8e4e1c6279ec6e10e413cc636f85cb0c5d3cb638386c92b2d3cae36f862e935319cc4d448cb8d9a232c2074f2983b204a40be4f25aba21bb274dc3991d353c8642f884b114a4cd4aff86e89e3318c42e58f18833b079c0ce4f1b8b8a27ea78cc6db0c49139627283b88c5b18b44524f139536548c1dc4f1180460902784c1d307b53a6e3938e9a9dff16b428786ec9dfb54049a193bc9df3108c3004ef78fa60c3a77ad5df0dd53bce99a830e9de321ec43c4eef83a6038a776c05f2725272601489c89d4f088c16382929d371c7c38e86df0e5d3a6636c871c9d2f1c1ca874e93a7861bb2747c54729f53a360f390369c0303bc7884aa981e6456a4a2c58112892a6602c94ce8f6307243d8425181de094218cc0f506312a4607991d2950f021c83d4a7781de07b2539c4c72ae129c60e7931494d30734a5e473981e61ce252ec0431e11294e0e58aa8949f0434aaf4a4b858655aa520c04129b50a0615a8280947b133c9594a2f89963802460c2b7118122fe03188be917b00ec45e4969844a25a22b5c0590ad528ae0208f96942f04a48c048b780be22da44ec0e71139284e1be932293ff1c9c4ff49a38cd6284a0a6c60d029925ae164903492cf1c8c52049638e464d024adc2c725a5224e2bb857d14a520961f784928c9f17f437c42a18112022ca8041fd83fa3d6c13791e283fb09ac1368f7c833313b42d241978542065c0cc81fd0c9e25ac386808d010e224c41288210f86285a449d4ff094a258c52e419992d61c3404680871126259c0cc866b0d921c34046808b103e209441088a70f86256c44b8a95149e1c6432986551d8d256e043808b133e291c5154893833219ac327896b09321c34043808b14ba13b4a7f881f104a229c3e18a3d12b61c620ccc64f12d62584517819914ba53fca738a70833325ac3868089011a021c4d185b70b76138c0ef84a529ce06620fecea30c9e25ac24c889314ba07f4327889314ba25ac364870d011a021c5438705112e20844b3c4a512c7138c4d185b683fb1c34044808d010e022c4b184e30b7a07f43298655202206848b841fd8e1a258c27185bd03fa1c44043808b0e321c7c35d86b7074a0bc44b3837914d2406c348900a92cf0224046836f0cb2464c348917892c71c34044808d010e292c38c89ed0e3e1aec35b86e106c20e94539836f0cb24aec7f591692316464c2fe8aab0202461c00d896309b2259a539c3610e22021c045866906f254fc53490132036403c26b85fd2a9e400401a826894d319a438681a10b7a135c55580232a9d292e0428089011a021c04586530caa1a24343924b202245c4555810102da006c07148938c9e25ac24c870d0b2213b4a7f881f1036209441088a7107a1f0c52588930e3228f632a8a3c94971b245438705112d28f604680870116194c343924b29e24042449c0870116224c335895b949e0a8c15282e3046e28aa449c08d14e64ae454341978542193c0cb8a5d0c9e25aca7f8821104a1f0c50b878f12b6208c449885b09da28f250bc6c9112e1c1c50b866b149528f6388870d073228f438e81df0d721aec2d693230a86067c295495b8c9e1b24388870d112e1c1c4ad866b14960e6438f871d0caa298e35d8372947b0e6451e4a4b810e022c5078a47133528f6388870d0e3e0f6c339959492b71c443868089010e022c4b08a17137206641cc94f50545065e150864f12d61c34044808d010e268c2db85bb09c6077c08581f903fe1294412878f032e06644b04197811a021c4b584e3094a20943e1878f09320224045866b016628f409a819712b624ec523c237054928f6044808d010e14ac9a392c325ca3faa4d1c5430c9e25ac04680870aaa155c523866b147a268c27584a5103e229c4328a629347292c51b89a30d9e08dcac84a638bc2179435182370dce26f251ec08d010e28f45538a6d09d61b3c2528a5f94be1b9a523c08d010e291c55784eb094a1bb452fc8a7103d29764b5808d010e022c54c866b13622a4411b82a50f82208c2534a578aaa16da527c6cb0db21ba44de4a1f914e1ba24d3c1ff0b79193e046808b134e193c207867306c21c344f649e1843609824d3c7030d9254424b5c6c90e1a0234043808b12d619ac3378a63134e1c0ca88864f081e194433983610d621b7c38d89e1140f4b2415149e1870a0b8c50f907d13c125ae4b586c90e1a021c0458a5f0cda26d45528703140e0a8c1718a2b2a221c0c044808d0116193c20786510ce60d8435888b50dbe4eb438d83630732283a503c703259125ae4b5808b010e08dc15287bd266a1f0c364830d0d5a1c2a4b5c9a70cda26e4a7585c510f221944b589fb846a178a4f0c399140d0a86150899505c225b2150c96d13f6278433582a1132a276c3de823310ca17924fdc9fb13290a86043808b0cd626544ed8233054128861cc871a93ff0e7486a49fb810e022c4fd887f0f860a8a4fdc70d011a022c327840f0ce627b41b049a9870a43524c0c2332a3925fe160826692d30c9c132491d84360992465d4fd0dcd23262e6866b0be91f1eaa786648f6b1a6caa886ec8f6703c437c475b820202ca398c2950eb51cbe26f82cb0cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x10441bf83af1b1a1c8c36c87130bda259c8e98529240a278c94995e9253d363620a840b080a104471a837f075e4a84364855d223e3b5cadb8e4125221c0c7ee8e510e1622d43fc87d3107a2e0c6d1837f0a5614446c691e31c8d36361d7837f070a36327eec5470a962d4a76bd11f075e0d342ae837f2542125428286c924fa4a0476b91f50e1622d43fc87d3107a3f745249291253e00c40aa92011b4704d418786b38d660be46d15201a252447c1d7837f0a5614446d1920124da363692b83a71b1948061c2831b06e6106c90f4fdd9fba402a8fac57d0aee47d27eec6d10d9e36b46cc84791b4938d61bf83af254210142088495082a102c7ee9291075e14142ae8e35223e1c0c900834d2532369c93e92811cc21b9c8058fe70936229c09a929519e54a8606380d10412456294fc37f252200dc94dc1712225447e1bf91a102e2447a94ccb570a922dc288fc37f2342447c0b68152a4034804739529585c624aa949c37f13c606ec0da958102e2032401b492189d62482948c307061200da71ace351d0d06662be8198a51f15f493f522986ee0dd404986bb245149fe3649308a4e71c143818b80a037406c8f2526b87320f62932c39922494986364830f1fce4cd4728924f1095497627792bea20b15f42bb8b629b0b36142a38b429b1b056c6c3c1b5037203f41044d858d9244146c286d1249a53ea6c2d1051b1236146c38d8d09da48f292bc3b324ae391c92cc2e31a0d391e96393d51c8d495e1718d16a49f1c143818e7e9b4736dc6d78da31b82161496f524d8e0a1c0c704523d88f21e3291bc7050e0636d291ac8af29e53c9637688a71e4a1ab4425522f8afa15dc6cd4ef185c60eca742c2bf0519395e364839923ca3dcc531871f0d961b7c7318e731d0e36f472b82770ce63a1417c92d10a26171c77852298e4e0e6499b837705961c6a6d3c6cf0da2369a88fc30107461b8488f8346a44f1c3438d521585f21b44b0651e58e4e0e6438e4e71916a20f49634e618d921a9c17c91af29f538d672a8e711c6a39842bc870523c9483e2088824a40b0c1c2e886c2a4031b247288e57112e38da3c6c5850f1a4ae28fac4ef1c2d225e44b8479104247b627584a2a3cb1b3c2a4900aa3c7056c1ba51d38d72148c37e50df872e0c0486f51c584620c328ddc62b0c4e46e62709316a36319bc75551af9b6215e46ce51aba60e08ea8adc6dd06020dfc8ad492b86fe1ef43f983b307720e140ef8373037609dc04b82a286231b244258897266a1efc18882a5012e24aa8d0c30107460dd28c9c27723170c041d18372a30f420c6da51818462420a8bbc6d12015459e42f87f1077145863398694a2bb13b404f84a4a2b70dd41b9816d02e2106c86f4d15823a345229ec6df0a79454e01b83070a79451e11b930ca28715fc2be8c0ea193137c849c72321253a6e1be8e9b0e4e43228a0c54716ed44fe367900aa2770b8c11b946e9de73bcc35086ad1fcd44e696788a50d62573a89bc2372aba573489ac6a724cd44ce393950a8c5b18b43764aa3846e2a8a3c7c6a9112d1e2636487890f1e4cd438586ad061d3a2e7448d171d16370411b90831e765472898c5470a963892897c2371fa944ae2be85771c95449e11b82351875394672885790aee395a728ce730afa3942892c34f07b1439e11b90e6a2471b8c2eb86c29d0739e42bb8e82a243352c2bc8d5ca23f106c1b951018d7a1ae4880511386f20dd4164828ca223357c2bb8d6697a344445e8857b1ab944462bb857f179d3bce3628ef2a21f36e42bb8db29f1748741378f8aa20f44146fc85791c0544162bb857d1bed440e11b8c3897e32fbc2bb8bf0a203097431750fd826a4dba87bc6c529f543d643285e2a1e74d1c1f790f180ae105a611c57d18453bce805884b0d4e3bca877c5c7216132861188ca09ca7394c2be857f181543b609a9346974716045d14e539ca6160461050eba1d6352c2c08bd0a1d715f42bf8bcaa1d335342c08bd2a1cf1b2455150e385be4b8a870d3352105437e0a98346a00315dc800473d8e7a1ba286dd55b138530c611b82351861434e98589c2a19b1f4c86650cf84664b3a866c6a70619432e11b8fdaa1930e6453150c3860228141cb86dd0692106c19f50b188461524858417782ee0e9c2b786b90e3942c685886e6a1771fb445150b1915621cc30050a78b861b3496750a59b7a421468750a3846e3f467e886eaa13308dc17c95d10dcd425e0f38b10a1271b6438c4949894e25242f150918d9a1ba2844c0510169421611b908385f20c32544c3fb15113c2e785870aa0f70df4a8b505b813e129a551caa30e15416626f80e2a0a30df4180839706e9412e35c856ea08f079c1f9503f9e760c4281cc4d70b6d40d629081790add407e11a951ca0371aec509501389ae124a807c3a30dc21c72805c6c929f5298e531871ca0030be428992d89fbb00a451d4fdb8e063f662e28fd5a616178a7e8c2f92ba121d638185c510e93f3628c84969f9715245ac4fa78a921b9a7cfc6db0c5d3e763ed830f05f235f27cdce710a8e396a7cbc095258214ac1f7813d006d3e5604a83ef006d3e165c2854b16b13dd60f38aca9c8339047ba8b5c9c83390474385451cd9143e2d3850f0dcd3e0e01984969f0321e47bec86513853ddea6685ba9eeb152c2a48e609ee71c8c74c4a498052) (ReplayFast.packedGroup 6 0x437c1b98d2104ee1bac452886310ee4934339871b0dbe51fc6b0487ba23e21ea6e0ced71c8d21ee43d83111d4636be6d28daf21b634126d7cda5046e36bc2e292ce9b5f36946da8f9b213121ee188830f1d4632c476b8d2f1a42391c422c6eb115622bc39f87f90d5f0b8c95f85a107710c4688f94c3061e533c357815b06211abe2bb87050abe1b1c3578daf046e33f428988448d5f1abc2e2887b1cd936be2bb87050abe1b1c42590e11b5d0c4618794c3299e15dc38286c706fe0de413b83110b8a536c11b8cc927ae33f2188cd1706223702a6dc5772771533e1878b18a9870c3c7518b82a6df151c9b74da58d9e1b446d254c18a8e2dbaa5ed1771aad50fe36287032aae349489f8da8a5b74b6c9ea8e689c2b0dfc0da4ca39c2a1c0c1c292e305be328aa01d3cf09e9391e3638e47273708dc7924e479c8e555c69041ad90ce06b27edc6c710be22d47ed888b10da1a5414a924c9f033e04926492b914e24aa7e9c6730e41362e1558fd2913f362c9cd487ba49e1b1c42285c5280639fa422c84b113e21ec42293d51b6d429611b939a9b7b1b1c6de943f214952d62a39176a80b1b1c749539b8dce4b34aac52af8d8e53ea6d7cdc11b5e4e6c6db4d3190d61eb495744a3aa0a128a187cd31061e4a6e2f48b849a630c3c6988b88a2b71d8442885889cc321ac43187f911160ecc99186949a6339846984dfd86fe00c494d4d31a80a3dcc1c2915b061e2be469882e307661fc443195591b1708dc5884d318b8a1c0c3638d8b1c0637f469885130dae1ff611b82f90ffa2184aac54af991215e464b543f8dae0be4a1f54a58d1618f2a4bc34b26515216432951ca20708d48814311846e0be4188487b85f21b5c43d486982b606d2407c80f10d151fe4c08c4ea887170c44c53d389da40da9dac85f0fe21452926c5c50c993cee11a8f3aa1a71c0c8694a0785c6281a187ce61061d461e1198ad0a2c3104c7b2c40325210c3e7b293d322b617a4a21924d061e1b248b08afb230e15dc5be518796b213bc5be87050d2d45868b08577230e2bda79dd0831e7655628c3c23716aa13bc95f888b10c61f34aac9186a2c31b248b093b527b613bc42f888b26da1a4a9dacaf322c31b2411b93b509de4afc8b0888b0d5254629edc7050e0634129dad3b50e0a1c0c71653b58d92212c99a9083163d0c3e3918eab0db20dfc0ba93db0d820bdc9da857306ee12d41c281b70372077c09a830f07694936a21915b0bd250145a4924d0aee38246c48cdd28f70be4933c23724ce5562926d24d228e2bc2a2fc84b266a2194a28c30d0d62178aa21c5e9280a2c4c58394430aee2c3aa0ed41d0d35510e3638e4722c22baaa20c2e3257e4dec1d9516185c6555442f8385111645844b154358e0a1c0c73b5431820606ea9dac30706d64ed2688c5c71a2150169e986d902ea1464ad485730826121c238929127b50c3ea91830ea8074b6c9ea53fb8b8e1b5433a93ed849e180a9cdd3d5108a4e6a9edc37f22260de428c957a9ecb456c9ed44f789ee3d92421c8430c954f960ba94c2a7b715644e053d38bd20dfc9e953d785f2144ca0153d38e464f263388712a1971b1c86553c599ba08cc63753bf87ee10ea9dcc6c71fb54ed64b182cb05194e9e1678eac9caf1b3c72b53a18c6e259a9cdc703113d4e4e27787b4a6f71cfc3fa536f8d9e53ba9b6c67321254d8e362885f11161fc4171896f27a22ab434a92e30da2070c26480f70cf24f929a2c2cb26814d0e17287b4a6831c9c38f5337825a055234bc2e30d2d4cbe36f871a8d2f1a5c97193238ce60e144b1531daaa21a6a98ac2e305c231ba985c2e10d294c2627692f185c21ed2977c2e3111d1a5e1718696a5bf1c143818e4ea5b30e147b952d385ca30e293ed27d25a3014c0dc52b386520dca956c2e30d29456e1d1915a91131fb44445229873248a2952c8ab10e6180a94fc6730e314a4e1678260a503087474250df86fe46840b6817121bd49f60da81b901fa02c286fca0508361b8486f52618b9654b292bc6ad061948f6171873ca40b0b8414f51f585f21b4418f50b185be0eca72bc5c70cea42c2708c0291209356e95391bd0b364aa26a8d29106e5297e708929e8d67024401691128bd30dfc3598405082a17a2359c41108163a8c3598a5f223e47d444b8e571ae635146a88d651ab64ab491e4a5f9aba35546a58d6b224235b469f84790d9e15242758a5f0945480627684ef1a7147d68fa854b0a8a356a8facd45220f151c69d4ed79aca151c6a94e618db2479272bce35112e391c87b4e518b8e19d43264e478e0a1c0c6b14e358da21b3c68f4e1181b20a326fdcb111b1b151c5864d8586fe361c1ba81d7036922e63628e92912f15f42bb8d488d673a8c20a840506fe1acc2f4c7230db21c4c2f685e912ce474c3618529240a0c244f1930f253e38d484946b3912e3634208837f0816157488f88b90e4e37e438981350bda36147ee8e510d65361609a911f0aba14146c28e51026a1ace92786c90d6649fa6c2cef323ea4a9a45cc55d0a0a22e46c2834d1bf613b494048979b1a10442058e11112d3906048809306ed38d606c92450d1d38461bf855d223e37e409a8e352532384271ac727249e395a708cda717121c0c73092609bf314ac6d1c6b923c9225e3649107249a38447018df9112e37ba6c6c415080a)) (q (ReplayFast.packedGroup 6 0xbdc203852b149204d48b08ab119f6279a1d3c2430a86088439286d92a990a1e1d382868a035884186424384420dfc121872d0e2619c44cb90df0a01265e110837f0e5a1c4c0ff8a348a0308842ab82210e5a07fc1bf92648487140452f82210d82276c29589970dca0c041a68307027e090c8f8823713920dfc52249c9880e23a44d09160932f140452f86c113b61b94180852b069a0c1c09f824323e2265c4e4837f0ce2275c38949c9880e27248b049978126023c4cb9247053240b24edc2210aaa297c18082f70a020dfc39287130ce22a044f589db21fa22943764a81844215544e48a8094bf297c67b8cb914be1404110837f0e4a1c4c3388ca3080e27aa67bc22106fe1c94a078ca3279132e6110837f148a297c20389c919470dfc359822102da0a1c1d28ca294bf08841bf8a45223e32e42808a5f044215544f58dfd06fe1acc20985230a7a44dc68a4a5f8a02297c3764cb9a23e14042948e350dce229c67b8d35252a32e267bc5011c6a331e3738a5f914a218c4e14a458ce250ea4d0c029134127ae01489eb214626824ecc1750ae51ff65c1857916d90a1e110837f0d6605b41b98511050e104c2018a5e8a232764651450184420dfc39287130ce2140425b85b6874f0e9c1d283a304420dfc39287130d66328c0139113148a067c2958511080e1ff2522c725146b12dc2df47fd939200a452289eb146a268438187fc99471c9418785b68a0308842ab855514920dfc39287130ce22a042804a838b8a192a540c52913b70dfc4f191608a030dfc110911f0a020dcc13b89da93e712f40dd49db8aae1c942d9871f0dbe19cc7c08a808a0308842ab837f0d661c9438986710aaa2924280822106fe1acc2aa8557223e292439287130ce20e14321823d1bfa0d340ef91f313b6148c209853d150217141da89f30fe114060b6872506fe140418785bc95033a2c6b949db986234da4ecc0270519275e3928220925719d477c47fd8dae1ff2422c6db10891ff62e286c70ff92116394855b269d17a6394855b13ad05b61bf83a702da0dd22eac55b138114061d2837305961c7a188c6751fb50c3e28084f901c50886188929b06220c3c2f482211d1221142ea85771d4639da422c5471ccd17562f483110442399c2f4830f0622088474486cf1ade3a8ca1a900a8443175411086bb23c908862ea83111d4617a442285770442437c6d942218442211418885e90baa3a8c36885771cb2151c37388a510ee0c442f4837f073247941b986df04ee394473a48458baa437c2f485d51d460884188889f0e06211472394bd1b51227e2a38b72908b1c0c6d991771abd175611083110bd23a8c2ea83010d822114895857708262a0c5408f64908b1c0c4228931113e36a2422c8451aad175688f85d4913f0be444f91768bab17a418885d51d460884381892b1a02331467b8577296924ae2ea82210bd20c4475189d9221e15dc36882f91c0a39642a382e31fce1bac09a892a93b308842f483110e062dcc498c6c51d1d21162a3943e8bab3a8c1108703062217a41aa8cb513b2276c699911126c6314a110c5e906220c3c6b886c90e060dfc110922902b605d473c8e8325b508862f48311061e39a42ea86c10bd20c441878d710e063a8c74182f724fe04d429585430d9222d441e8e790b0a4f54110815b03be38522eac311061e17a46898ea31d0639e46b8837f0e061b2445a883d194642947344311861e0c4417b8301108a17546b58e871a1a36ec11b830d0fa622bc7a745d5908a0c4417b86c10baa150c2958135126233ec57c45d5998e17542e2884515f208dc0d64cc7862221146d285d506020bdc69186d11aba171438186c70dce229444c85131aa924c64228b108bab0c3c4228d6d0baa343a422c3110d820c3c4228cc70a8614ac09f8b9722620ffc49689312521331e42283110602358c68b8cfd198e15dc6da90a31a09331e18888451ac6345c67e830105ee1b1c91a87d3061a08dc9ed8cc69a2f358c422830f1a2e36949278e7f0aee451a6b1c845162d33ee11b903f2ab1227e2a1889f0a55211618886bb23ca369467d85c50e060c4418088451b5e15dc6b190991b1b151c57a4d638d8e44ba422cda519f60c44180830f15d6358c2bb8ed71a5e21146904d639b4a33ec1888301061e37046c68d629b4b0c4467ec6c10d3933ee18794cf0b8a1c0c18883010d8e33ec6648cfd0dae3a8c8008d0699f7533c2eac31105ee499a188c3110baa2e2267ac7030af239c244fc13524fd21ee89a85e28bab227c43d83110b8a175467a86cf285230ea2eac87b046e227c2e28311223e369c96745078baa141a44fc311061e3a8c739887b0b8a1c0c7318513223e36f243dc89f1bf621ea44fc3111ad621ec1888cb31aaa1b3c44f487b86220c3c6b643119fb20c447cd85471b4a21ec2bb870519f6439c88f8dac9fb30c447cd85471b4a21ec2bb870515ea1b1c11b8fd8a14b478c9ea4cc7a2ee331a7cdcda510f60c442bb837f1f3642642bb86c72342056c9b78c37046a3c9284cc705227e45dc65f4f9b8d8e4e6a723c6cf1c8e284a736c5c5219d391e0ad94ee9b4b0c446c6911f10f60c446b1ce350aee1c1495741ad835a178a43dcea306225304187831110f63a8c6b190df1b4a391c68290991b69391e2e29429214a30e26b1ced71ac632c41bf87270732) (q (ReplayFast.packedGroup 6 0x4fe245bd35304c91db630c94a88b4f00f408a818701de15060b28e6700e914fe4b4843b277e00d4197826487d3040c2df421381260b1c07141e989960f8c2134145822a06fc0b241438b32071453b40db839e515202dc5cd0cc90116487847101b605140a1804501b607a40a2805b062a01ac1a68541152d011606d81e9028a050c49988ed0d92016c03480450eda0e6454e921f063649b20a2c5471265050e02d81e9062a019c1a7912880b71d9c2a18933119a2294431855d13aa22da022c1e90286051439380db119a22b442e88a310621f54452883f0fba1f3447682f9118a1b5c4ea805b1476245c38e91e50e0a15dc28992b9070a23eca2285a50b4e226429f84cb07d247d4a3b8517042603dc159804526f922de035806908c6102c45b89230b82170c3158928916f102c2f089228edb23b4499876d11f5145e3678fc883d3036c0f48585005223b447a8905122e503c47d82fb0a2e1db44998967274218d4ad9476d8a8e1b3c8768fc88a2f036c47a940f11f600a448287670a2e15f4203890a8ecf00a475c45178e0e036c498893283d300a406d80d70192019c0328471126623b447a85470d9e23344d9940f114a228c4568209120223ec3e6883110ba07a47e493bd1d12145c02281370ece1db43b8874b00ea3d2c45b8f2e953b0c541a74a97a50e14c493b45ab8d721a722a0c06b00ce49d429c912883d322bc3fc88ad10ba07a42d580f90771145e08985170a812a4e32f8492951f0a341b94a6b82ba4f524eac9d50dbe00a44948905081604744914a3b8b0a245a513c2fb06bd282e17f831e93eb03bc0f593b300e9275636c8932935f1b841a749878d7e1adc1a140db81b6261a18bc2ff070e0c7a06dc0db13aa00a451d8471153a289c4d78633151e08d418b8a970b8a5564a14886b0da21f4c4fa93bd281e282a18bc0db0d060c5a513c6df01b526be2388a9d01b601ac034862b248a174c547912b152d036e06d8a9d152600a451d89d50bf22a3c2e1823513f621ac3e993bd1416503c84189f48bf315649d040db95260c5c33986cd0dd222ac39f80db144e0b9434a40db862e036c06c868f15261b3437488ab10e619cc45287cd135e56bc30185c3151e19ac39389d50bf2542c50549afa81e282c4ea85f994be26ba18bd0fd1e621b148708a930d9a1ba445288ab114621cc3ea89ff13ea56bc8738317063e0bfc505853587324d0218bcf3113fe27d453580d9019201ac034806705de26bc170920b22123afc2fc8535062e2262873c9ff2b5e27d454986030d620c7c1c29340a1c300a451d806900d618a43198a8f1e623cac4ff85c113ea1b448704f3180d201ac8738f311e56174c54b8a8f0c5200a451d8635153a44ae53591218d9e436a873ca2705ca032406c82f31526439c238863b223f102c32050fd88e22a72873c06b00d249a492f85fd24254386a1489d4a1bf18844f3431980820c62745c7271d15269e39689a694bb03ac52e4a4f88ae293a520c0e9148143562be94fe9d331c8c74c50cf857a4dca852c05f271542660df91bea07f070ca6b43d382020f4a816c2b3289d408e02f95daa02b07046b147a38f461d2c039800704a92a465488441262622c400a800529a94006363885e9ffb1b1cac74fdd8af2212a7edc7250b793a6636c871905a23a627ecc5550b753e6e36f868d0e353e0698e86e89ef31c942dd4f65a9a61c7a77cc10b27753b5e2bc90f69d2f080474748d191a21ba21dbc2e3076d3a3e1d0839f01c525d6392839f0e360b144ba4e8b86fa49aa744c1e70afe169a743c04d01013a0e332895b0c5d39c635c86bb026539a607d80b0912f225c8904e678efe1d1a731c38103fe06ea723c6e30c5533ee9488cfa9c2b15f44984dfd8a3214743ec4cfb99f600da6e8c1d30fb137060eb81b29b7b480c7d1826d247136d62be8c4c9b5f09fc14f4a0984fe297c504864c9b5b127c3254d15846234523c6c5770f19369e6d38ddb0af237426d3c5770afa373a6d2c70f0375255e91d895723a136169239253052e40b26b9cd732482408c14c91e69ae735cc14a829b202935ce7fe829723b10f9e13883e69ae30afc1474d6f857e0b14332435d84fe0d7251ac5cd0bea016451a4d6d83b61f626b5c03129bd358e089814887f70fec2484d5d8686531419f4d379f1a494c137921e9a6b0b34131416b82d606d40ea81329a2f14e4aba4d15a162548c9de4d1386b22b52687c5210ada15bc2498173261d33f60b7856e99f704f40b88d8499ef14e470f4cb98dc627ac3614ca3807a01d23d8c7b11eaa4c0c8e14ab19fba4a62540c23104e5297e11893bc94930d0c522c12d0d8528d62e6866727ba17d24f5c30313d5272602993fe8f6327243d849eb860a00da4bdc02912f5279e167826293b70184b1149d782e615ca4e4c27104d63d9a4dfcf9124aa26ee137922293434b0401b813d0a55265e3648e9691d313ac95547b1a4124c0c7bc46b386160fc22eac125024e1b0a288c34b0dfd0e9e10a87b0850f0e1ca3742438a3e124a0b6c2430a86265c1218543050e0dfc18086b304421c948c583a321aa05b41658510850f090c143840726aa0e9c5bb8b0d28f62c821d3c54916ba2c7ca3d8b08850f090c2a183a70baa26ec4df9161050d17561d382210486150c2ea89a1050e23a48b043a78486150c1d382870d82) (ReplayFast.packedGroup 6 0x1cb41d78591023e285c2dd85430aae148c0b383bd03de06043c88f031e2a082c26885390b1906060b380e9075e07bc3c88ac300c6285c21e843301d2021c20f87411022060429c9049049a42d20c0d053049a417a0b3ca17087a10cc2719055217e2b0c566853b088d047e21e843301d244a408d83af0b2206040df81ef0f22082c08f89b7217e4b9485c84cd0735047e1d780e9023616448948181037e07bc3c9875310261dfc212838504a23a444db8f1525ca134478783e30ac6120c0b2816708fa001408f849f20fa0282128c425075e03a408d85912252077c0c081bf03de1e4410587930ea61dfc3ca9391087a025c731872d0076028c2dd89b70aae4b9412886d7067607746b881530222059236bc1bf20ba415c268839a84a3110c0df954502320944383816511621b5c76b8acc884b0ebc074811b0b2244a40c081bf03de1e4c3bf843d208a109482f811902ca157c9728d70a08b0ebc074811b0b2244a40c081bf03de1e4c3bf843d136e10949728d7102ca04444d981549feb158c7874d71a1a2158c863442580c60ebc074811b0b2206fc0f7879103be021c39685bb136e155c9728425216a4314265824d1021109603183af01d206fc0f78791010e134421288108f8b088c3098262884b4b941d780e9037e07bc3c8820b049a42cc1cdc5630b15093615481df055e0ae415a839b084a0f6c846824d21350e6e0ef861f07a9060621e8433012e398c0748087075e1644782906f00ba41d483981c509a207bc3c8881103020cec833906c849b0df44ad4181a08a14e4561411b83be1cb42dd8ff50b7a458421e8d71086606041c28189031e1cb41d785910a86155c291824d20de41cc0e284d120ea0cec822853902350cee03381dd282e054c195833706660cec1cd802b003e00cc524830f0bce105a126c18f142e09341dec1c503824172126ca17087a10cc0c2818f0e82093482e84d120a9093621e81db007610cc0c7818501d20ebc0f887950e9201cc3e2824d077a15b42558b61013e2bd23e2d0d109a243023a0ca17007610f421980e9075e41343a081f10f2a1d240399049077b076c126856d0956135c1f783bd15321f12824d0d10a7243023e2c7c50a72428413890868f8b42a4138908a8e83076c02e843d075e417c126856d0956135c1f79147077a2a64827904904e24e1c3e28740a09b076c50b805d087a0e140748087075e046c82e905f049a157c2b685890956135c8a38851077a1d8482782ab0e830ac4826865f20c109360bf817d2a16007c01984b72b81046e01d805d01d2021c0f88b790f2a1e443a49391102201cc0a4814b049a046c36886e70e820c7a7fac5bd22c210f46b8843301d244a40c081850312063c1d785911e1a3c1450b81db1e06070478a84d10a7207c43ca87912722082c0a485890222157c0be42e9852e0aac1744d718e5a077c8f14a8faaf64cc22dac6e50c850ef61de920a8303077c39691e30b7a077c2da83d5021a458421e818f031203a48948097010e0ebc2c8843303023c147fa906f00ba070c0f8879120e6134440882a905dd06060ef872d0b76077c50b85bd22c210f4219818f0b6a1cb41ec837d07aa06141d78523151e35c4834817b030215b425591a0a0d310f407480870b22007c0198111082e12aca6581bd03e21e543c89391215a018c83490ab10220ad484e50ab883e132c2688149227941a685a847b20a535c60c285bd22c210f40ef85b507aa1cb41ec837d082235c48d094ca9ae3043426b8508951f043415f8d71051600c40bd818101be15b424485088b6b44a40c29161087a16f40ef872d0b2216ec291852920d216d41e383cf246a038406f84d70ada532c0be8031226a04bc54745b58e5a077c2dd8591225216f48b085230a5210f42199069030a063c1d783db06fa16d485b90c100c6070c074808721a242ac2689071855e4dda2dac5230aae41c42da51178c1a1b0a838c4110bce10f48d094cb02f6135c8a38031025e142436180cd0516016c3078640a0d306240c780e9012e077c8398f052aca3fd48349070884b10941e7506980ba07141d781f10f2255cc833c2af05720ad4834906520ce043488b5245882e00cc0a0524184e201ca91ac3c724171c4c25b9488a3e3113421951618e5a077c8b091e38a5216ea8ecc3e3099610a28e8c03b00e945860c7819322c214ac2a185550aae2d7c7798b08a37f1b443678d90a343032c06f8508a2c3077c39685230b75451e26b8824a27f11cc2b65139813e2c022dec1df0e5a16f2897c01f225d44d6019801f0cda19ac20b513185fe0d7a894c1df0e5a013489481070b7e15540404fe3811602247f147af9f6a3ebc3d78fb2a25f00cc20b46b3806a00cc35947c581160aac14a87c4a253077c3969128a2574b9c2df5129809a4b9c03f84650b7d11ae083846aa1fb03dca3550e784460b1c1304d879b0e07540da50e189ba0fd421d50398022005c9b34f4b89420a9a798cb4303ce2b0a1a2c4630689169626a84c90b49016e335805a9e5f13543404ebf891215ca75cc2cf04cd3a2681c856c90f73a24351887a9d1344e43744a978d7a15ba53bc66d2a2d28ee275869302c21782223c4470dcd27562bd885e92d31b142c08e92922f01647ca490b895e53c2482c7290ab61bf247dc5fd24f11ece15687b291eb074c0bd48c580ba)))) (q (q (ReplayFast.packedGroup 6 0x21347e0529b865a3eda94cd0e7252b0ca47db528787c63eec93fc453010542060459080a4db3ecca948faaa4d74e5c7e2526984d609bc7e28faf1dd61a449cb8fbea4cb03e415d826f0882193a8a3c4ab228d226e13582951135498e0e88fc284f7000c007827aa4af18447e2524fa80e3ea2923d5871f654906a958faaa46b06f40ab5213a9a23f12516ca2d144d482e307959ea3f3114420e506b8e0647e236bc6d720d518162e18604a3ff03bc0f551f98e0a1c1c6ef51e3855e231286fc4e121be188401a843aa39f0704298814aa36f138421d47f78afe1fda8b3d38f2046458600a8426a29f47cc911826d1f2143e687c91b7234945265708ad703ce2aca89ec12f02f530c66248c3118e544d60828082a25315f49e94a7f8e0e1c0c50c4a5b89da16b2375c6eb26764af251cd5a914fe155451c4a55a252296c2bb8a54a25315e42be8a7ea0ef155429548438b0a4e722b2c4791086159243ac6c710e9418e35d86bf0c491d0e13f8742a08f15fc823447788ee418a7f6cfed2292063483b4fef8afe1c1c0f391669fd306347f747939fd21e4a746c57f1d19034e06980d101320eb2893c09301220df41bb50d1917e506c52950c7806a00cc18550c58e06160442f4ef79386436c43586a71ded430e3678cc69bb7147c2b64be797ce376c2bf8be497cf15ec2bb8be697e32fc42bf857b1c054306242856ca17f024c04a947ca1731c0c87b50b7971613b45b650b588e62a0a859d2cd2a3942b626f856c84af083c136825693bb1b444ee4d0998a2359c1198cb29943449c6508d08a1571ac418650a98ffe20d284ec5e510d61f4c92b930ca137507c0f4508da7864242845c1ff0b75421e25c80b291a31b44468507f963208dc5c8507982b200c413450758dc60d1a839c2fb20df09fc1b150538daa4fb2826c7ab15013f9617c86d5049e471430187ed0f9519362e986830cc909061208683171219345928fe5170a2b8479d8b108483090439189ec848319341a78240949313ac556464d9fca2e14570905316222b84120864d17121a0c4ff8b4706a60b944b1838528da4132326cfe5170a09042e2955910c221ac43687d3277a2cdc1d18a49231609dc326867312c627fc1a94a4984820df457c8b4706a60b8c73042419fca2e145248b8b15c22c4411a82411712556443587d31e762c945c28ae1162208d49de8b3721862be411e82ed168e0b8c8ee504d87464132120ca4917161c8c12087131fca2e145708b11046a174c341866512c609dc1c28365166e0beca3a506d84665562830c2cd1d5929265888fe520c22e1219fc33f068607745248152a0d30e641eb42419fca2e141208af90cda2e2458892670e1a0bec17c8b37201e2c92833c3b312bb19cc4ae5055a6a64152120cb11048214645bd8b650e1a3f945c286df20ca2e242e2847920ce4a7c32550679fca2e142e2887910ca27ec57050658dbe1a0c38c42419fca2e141208b8b1622418689b8af8a0bf19cc349424196ca1c349a88b570a0a13ac120805700b214ac5888fe5170a449c82f505d8ce627fa120cfe50e1a4d4482b8b6516ae13ac2828b85082e0fb4120854312ce14acaf68ae113d22c4411a8f5d9eba110c8fc42418e1a4d445ab84eb20ba14ac5ab84eb1fca2e1458891270482417e8ff86fb23dd41767f28b850a52259caf68ae120a647f282bc02128b14156166833104c102d602780b4a0a708d4588504f846a21ea7f2c41108163f92824c68313fd411639193509fcb2d945ab84eb1fca41145c58ab10f6941167f28b6516ae13ac282904524c6424c339869911161f3482482eca09b4ef459b4fe59fca2b82824c09b16222b8459282f9238a2be2822cae11fca18c45c5863315621bb4455873f16ae10445b28ff589d61a6a7f2c2e115f13f8634190929ec71b7c34186269417093c5054f359e6a54247b14f359e6a09bc13691e89e6b473c13892129e4f017402f80631e4d07be2cd81ee9e2b017407882ab0ec100b601a802d004e00841bf8d509cd31b3c2c2932a9067044c0e08832808f011c73447418a263cd236bcf150dae1d02093c123024e15ba77cc09305963be278ac18f0e813c3e0c781871fc1193e269864e9e1b0f343ba4f0581ce01da781c1c301ee1d9276bc2cb05253a4626c84388e874af41c387429ae347cc92a826b244525063938e8f0e3922c62db810b0b751e4e3c98fba8ed71dac7d84793a0fe0624837476ba0ca062483c47419fe6061c7f246d7831a453a2dec5bd1a4a08c466245bd846a08cc652453b9282038a24fc03f2481111e01f8074884b17cc11e441f84ce098c1979352877b00c4998439b805e105a19dc03b0141094602b8140849b04640a441f3a60e4cf20c0c11902c9045e39681df23c6045a0b3c381036d04eeabd828a823f076c1b794ca8237157c2c5411781d2046c04b8e63023e01042c883af0302077c3968ac303e62b343ca87930ed61d4c09b813b0142045c2dd8555157e059c559418183be1cb42ab85ba82cf152436786e72696471208fc5bd023e06fc0e283bd142e41ca08fc72d01d244a408d80971cc6077c08f8167007616ec2aa85571806150c1d784e30b2207bc3ca87930e921d4c03b92f10141059e0ef85bb1e2a1554291843317f23c3429c8f03142e3c144db95651fea2fea08fc1df01d244a404b8e630236) (q (ReplayFast.packedGroup 6 0x10ce065808281af3f1422f80d708663eea3bcc4d5099a3f1c78b8fbc81af035c7dc81db1f5602247e181dd1f5203447d881bd01ba134429c89db2235035e7e280d11f6206f406f80cb01ba0ae406b8fa903b207547d58fc31f5a022407787791f6a344c94c87910f454a660688fb100c206f4ab988111f7a13542688fc71f76115c78bc3f50839344e1d794ac8ef3035c7d481d51f5a03bc7e18fc501a23ec40de80df019609bc1d887790f4707c42c885990a1a11a47e0477981ae3ea40ea8fad01de07647d580891f8603447d882b900c206f43c8879710221e8c26885f71a263eea06bc0d11f620c6c06e877901ae3eb478b911a8ef303447d8831b057206f406e877907ba4a641378fb5295a0ebc1c9529981a23ec40de80dd2bde03c488dc61f1f69433e2e9865f0c4d3c3618d8fb89ddb0a4c24b8355290d344e266875fa1c23ef2398c0f501e218967d6946d1dd511260de81dd03b63ea4a9d84491f85052e078849e81af07540e994d71f51034606880dd28f63eda068c0d11f521cc47e380d71dd6052c77686248a7f4a547dc43358c32098a0a5cfa901a206f406e8eeb0c4a03bc29f8fc1066a052c989874b00f201cc221803f1f8a3eec88d8fae8e6353d4065802125f61cc47d4853f29ce3f02398c21b04463ecc11280d101963eb40e981d71f560dec7dc8fb706b23c347d98faf1f6a0a5461746259f5a075c7dc8fc303a63eac06e862504c253d418a8fc72702135415e87790ebe0f7407890ce8c4b3eb40eb8fb903a63eac06882250446344c7d9453f9dd60344077853f1f8e53d410d82231f5e3ecc01f80730e8a1d343b887c90c4a1cc47dc4625837a076ca5e953b029114fe77594ef0a7e00fca6e8fae8a7f034477680ef037a14fc039800d2b0914fe02e80d1037a03bc77693d9270a3eac15e81db1f710cd67e0852f1f85034606b80d0829f1b7c31240d79f8a032c97a40d1837a037477580d12aee561c1338faf29e23ecc18a827127663f1c04582b71f6a3ea47db93f7065252b429f8fbf1f5a513c07981d32a764292068cfc51dd601740de80cb01ba184c30c86171f8e3eec26992991f5207740ec81d51f723eac7d682bd011203bc3ae93a501a20984873820d1f660a0417082ef1f69034606b80d104ba4ecc19a814f27363eba94ccfc50c263f1c30c8fbb09a63baca7d92991f8553ee77580cb01ba098410d8faf04e23ed417993f79dd63edc1388fb5079a0efc29f8faca5333eec29c8fc70bee06f418a814b0ef620249fb842d00e2004400a90a5057a0adc94c8fb8a9eb0374a79d40f04c5539e77581bd04363ebc01f94f129ce3ee40eb81dd03b63eb47d4953b1f8603bc297807326e20522a73ceeb043653c41118fb3044a0e14a738fad03a63eac689c37b1a25539e1118fb31dd6086ca788faf007e03bc039874d0f921cc639894e6a9e33ebc13894e7a9ce3ed2a3dc32d28f553be26984c9099e3eec7df8fbd08ab115498250cfa19e3ed29fbc53908554ad623493f69ddb0c548738fb3056e022c06e826104363ebc010826701964bec77592b51f8a134c30c8fba8a7f3f1477580ef1f7206f406e805d0a7e0c544f0826121ce099c7d78227044a3ecc30c86170c261b0c7dd8fc709a64f243a484470886148c7e0453f9f8a3bac0778fb901be53747d782711f6a3edca738fc71dda3eec30c853ea9cf032ca464eed837a0af4269945920463bb404594df80223ecc21685f72b0d53767e294db843654daa6bd3811f55535624f8faea9a7439c0458fb28ebf046404481bd01ba1d7aa67c31504c1531607988c4a98751647d454c1a5f63baaa5ed40f006a46dca2c8fbaa87f0adc7e382ab1f6a503ca1f54b583ba056294cd2991f65522615782bd1f6a3f1c08684db281951fe8738fb2a8f709840188154a8eb0424a13546f801a051aa36cfc502064bd2a35c5f728d63efc1638fb305823ed41678fc700be0aa407080cd2af24f2442988030d02191c7e28fbd0c323eec215843d049551ae1608fb5059e4c3aa32c00d001e5192550c25b0eee2a82a2acfa9066f0cdc7dc4a4582562912a1fc10d1f7e513c0828eeb021a3efc0848fad287e3ec4066946b1f765154131546b82123eb40828eeb021a3efc0728a9128b314e47e15455806a033c21d544f89861314a22cfbd21c23eeaa1fc08b056609b492b92b4a85314e49b1541ba52a4aeca07c6131f89501e7df93ff88ae3f129fcc64505254fb6032810501c54f5e1aa818502f54f4e0e182af10214f2604582b5273d4f0eaa59257898a130c2648fbb1f7a3f1c92b90e0a76709b47db832d1f614e6e1f89532a72f3edc1968fa8a71704a40a953879f52285c7d5537788ce3a1a3e2c2a905560ab41588fb31f621f147e35241809a10f40405079819e4bd47e240f9a55e018c7da80f904e200fc03b874526fe41e47d882ad041e49941298fc7062a137c7e18fbd2ae6478e0e781cb24823ea283cd2af1f6a03e4138803f00ee1d143ff84c126ee17dc9be8fc709be3f0c7de808d03d214e47d49079142e0cdc7d58fb90392478a9bec6911f694dde9fe8fbd09be4c3a9b9c1032a963bac9578271007e4b329b7c3bf1f6d4d8e0ac8fa8a67b116c7e2533ba62e033c03f532b89a23f0a98ec46d01054c3e3488fc6a6071a447df52db803e01f2966c0f300ed4abe220843f1dd6) (ReplayFast.packedGroup 6 0x3ec421a81c91f6604a47d5812d0c523eec26e84e11f8615d47de8fc70396158c32381e5193918a698c8fbf0a7e3ec421a81c91f660854260806102523eac04483bd02223a7474f86291f8e137c7e18fbd0396158c92083e30ec24e7c3b293672706200c40c85fb0bfe294c0b281e908fa0d6c9fcc533282918a626081291f560ef431453e783963f0a98cc43503923ecc26080cf017a3ee429f8fb102523eac1de802b09b250e47dd8fc70c533f0c2fe81cb210110d605e8fb90a7e3ec4094812d0866188c7df8fc709ae15d421a86291dd603c40778fb51a27344c7d646299f5610cc7df84d71f7a3f0c2b184d91f8e51b47d680f51f6a4c6488d8628a6333ec42198fbf09b23eec2fe8c9a886b49a47da94bb1f6d072605e8fb903923edc19592348393130406780bd1f7214fc7d8806102523eac04483bd003e1d843b1939f0eca4e0c9b58803103207247e3843509ba135c7dd8fbf0bfa0e9c00b80c51e5f49a47da936f05e50e9e26080cf085222841d3443582523eac04483bd098214fc7d880610ec24e0c3b28819039204440188fbd03ca0a4c1aa8a531f850e9e775843d00fd07967de84c101120ef40308765103219144d181e50ac63f0a0f2c4c10066007c241848107c612647dd940f082d072626081110062138426f8fbb1f863ef42b18a5307c64f9a05ec53f1f6201840948fab01120ef40888031039202f4311843527060e9c26084e109be1d947dd8fc31f7a20642b18a5307c60d640f28482874f02f4096812b290e02f431181291f5602241de81c90a7e3ec40308033025a205c3b28819086a4e0c08880311f860e9c7de856314a60d647d9828d0c8a220624183e30c350e9e7d5821700c2191432f83a71f65205e7e184d10c3746dc7dd4435806604ac09680bd02523eac0e48089077a14fc7d880610c461d847e184c709a23eec30d94070869188e012802b01a2039421980e309b63efa05ec1291f56072429f8fb1077a0444012802b006203447e3862301ca10cc0718fbf09b2135c7dd8fc31f7a17f42b180bd1102205c7978a2f03cb19141468fb2817b10cc7df8fc309ae3ef42b180bd270621440b2858b030a16440f293191f59188e7e3862302523eac04483bd039214fc7d8806125361d8c429936b00663f0c9fc85fd289e3eea9fcc53f1f620ef401880d11e5e19141468fb3292a172294dc4d3099e5112311c6df070a1c8227bc033004a00ac06884c10992134c2498fbf1f7613dca38453fa53614fa30ec61d0c461b0a9f3c48306aa4fe2993c0d102ad14fe0188260877b0ef4154803104c20ef49938fc7057a14fa920c44124823baa993c3bd055200c4a79478788360dea1dec0bb05520444019801f004a00ac0688fb105760ae415682b31f8e3ee47da8fb328f64fb477583bd06aa4a441b783651f561e1c9938faf0d1e3f0ca438521092e3ef49f38e6714a5521e9058fc48f0f3f0c7d882b31f660aec7e3865f1f7a191415c8fb9077a0dbc7d58355055a3ed4068802b055251ec9f68eeb004a292c7d680c3022200cc2b18a530f021e1c3a48819090600241f18fbb237210f478643bd9f620ae47dc82b3077a3ecaa3dcfb105763f1c1598fb3055200c4343828ca8df1c5c32e86c2a70f073c0e59386a8d3054c7d45461806a513e21b940f88a23f12880c45728e12a861819101224522ce15d85390bfa2a823f3c4c909a6133c7df8fbb1f7a025445943939f5a070418a80e5018e3ed416780d100da043c7db83291f7252241d883931f8a1f9c3098749277755dca6a5247839a1d2402f843327923ecc3a2800d10220ae47d8940f2b0d437e0e6805f086618849fb87450e921ffc3b88147001a00549dd8fc721be3eec26288a1279217dc92353f788660fc403a843d08823eec7e28619086d18860e6805f0866000c0048005007e051c7d7877b2722560c40485f711423eec3108fc72777132415e939ea76701847d9808b0e8a204494cd2631f71475e0688152a39f1844870511b88da04340415023858a4eea78bc26b24d63eba786c0ef00e9344ea4c8fb694e7191c34048c385820bba3f4c2b900ce3ea40e6831b28e60ebc1c987e70fd24e44a3787608f47408c21346f9820e020a068c0d11f89189630894a88b1b20bc27a40d181a23eec06f844987da51a2219c0f301ee18920eec4591f8903467e1858d01a214b47e084631f89035e03a8009085103460688fb108923ea40ee8fb90572035c7df81d51f5a03dc2198eeb0882131446187a30df209b47d78fb728c23f123d1c4491f5207742fb8fc51ee619022c6c0d11f6211247d481dd1f720ae40de81d91f56022406b8fbf03aa3eb407b8fc300c213143b088510b361632219c7a30865230e06b8fbf08923ea40ea8fad1f86166c7e085b9087e14b470f47a381ae3efc26284491f5207647d58089037a03447d8806103aa3eb407b81dd1f720ae43b088511f861e8c7e0852d14e51126a2c84488f4711bc7e2444981ae3efc3d18fad098a03dc5488eeb08923f0406591d71f891e8e06b8fbf098a03447d8946d03a6075c7758fab1f863ee407985391185112606b8fbf098a03447d8853108923eb4a3681d303ae3bac7d58fb901e6230a224c53101ae3efc21f85a308921dec41d854e81af035c7e2444981a23ec48e784491e191de626887791f75035e06b8eeb08da))) (q (ReplayFast.packedGroup 6 0x3ecc7dc8215063622cc7e140c583ba3eec09c8fb10bfa01847d48111004a00ac0688305018a0394219873103ca038c7df8fb50636135c7dc8fb71f863ef41df944d21a103160ee8fbb09a604e47d880611f52071c044805f077a1d8c9b585af1f6a49a412480c51dd6001c9c245af80c23ea409c8fb10c523edc18d8fb903ba3eec26981c7077a022402f876510121d8c429875d0efe0c142fe8111006603441df83ad06aa1a040b486450abe16bc77582f3295a033c7df849727fa3ef2182c1dd1f76134c09c8fb10bfa01847d481c701120ef40888315214a07960ee8fbb00c23ea4088802500560344072843301c63efc26b8fc314e23ef209cc031060a079439881391f690796182876d0062079430e476d83ba4cac7dd430580620c14166860ba52a0982182c06102b639c40188fc50c1610cc3988fbf1f6a4f1c160911b295a0c141a08eeb079a03bc7d6460b8bee3ee47e286131f8e1834305862983ba3eec269861d83ba3eec0308fa90112071c08883bd28b24ec2305c1dd1f763f1c26980611f52071c044805f077a04440198031062a0a047da873104c2439c3ae876301c23ecc3bf885306b205a42af87c7092e29cc7de45ff825e04c430e41dd80c23ea40ee8257839e3f0a0eec0611f5207743058fb11f6e0c6c7dc8257074f529c7da42578bfe3bac1d382570bee0ef4019873104de18a42709317087a09eca0846299f8a3f1c019869122023efa30dc2c305923ed47d9873104de4202305c2570c323f122ffd33d0066007c99d43a7874e495c7df43a7806613041d345fb9f7255047d94257806610ec0308fa9077a044426084dd09b23f0c7de8fbf039e0234219938f00c23ea47e180330a5e10dc2278fc083bb01847d483bd022200cc2fd84c109ba13647e18fbd1f7e073c0468433276214bc7e0825703ba10da12bc5fb1f8601847d484c1039e13647df8433077a13747de808d00be1d8c9b580cf003e17dc218807f1dd63f1430c8fb10b92095c7d9856b1f5d17ee019940f262d14fe3b68fc489ef01dc0038252874f4ffc98b437b8eee1722140c2c10062533a0f2c31504c902f63c283dd0f6e1e043d0821506360a0412982df28790186019837b1f8e0e9c30d80bd06f63f1c1678fb100c20b2c7d9801f019a0b147da81e526ca0c5499341e584de5302030c0bd06f63f1c1678fb100c204a47d582d11f720b2c7d98359042a0b147da873103ca038404483bd022200cc3cf87a1274a1dfc9cf828502d2132c32284f6874f0dec7e3812d0256521a1bdc1e5017a04a47d58089025a04ac1de83a71f6a0b0429f837b24263bac7e285fb0c2a3eea2fdcfb100c2134c3ae80ef1a250dee05e83a71f6a0b047d881291f560b0c7dc82bf1f660d64095837b0bf63eec2fe8b3a8bf702f40708033087514fe0948fab017a0e9c7da82c31f720afc7d9835905823ec410a81e501c20ef40888033274a1dfc14281690c8a191c27bc55f092e3ef21d3c3a71f623edc1969326886b185c88b43a7a4d20e9a124c7310bfa09247d7869124d63efa1d3c033074e13242698fbf1f7644047e243a78e62007c1d38eeb0d223f1497c8fbe874f07940948fab01120ef405e80e1006603441d38fbb0bfa525412c43a788764c5c2fb843d2821079609481c9a7ce3eaa05ec02b004a03440e480e3017a3eb4aa583a71f8e51d49be40bd817a3eec2fd8fbd074e3f1c29f803303ca132494d84f71f7e174c8808f6283cb04a47d581bf086a17ec7de83a71f8e0794015802501a2072407180e50a7e3ec40308089077a044401980310ec21d8c9c1885321021a047d986451dd910d605e8fbb0bf63ef42fb90e0817b0e9c7e381e50056009406881c901c6039405e8fb90a7e3ec40948fab077a17f426984348bf70e9c7e381e50056009406881c901c6039405e8fb90a7e3ec40948fab077a133c2fd8fbb0bfa10d62ff8fad037e10d22ffc0e528da552c957864f1dd517ee0e4812d025600cc21d86df0d86182c7e244358112096418a9416874f0794015802501a2072407180e5017a3ee429f8fb100c204a47d58089025a04ac1de8111006600c438b86c31f86072c1ad8fbd099a158c3b08765270620645298355074e0a4c7d990810bee1a3a1d3c6450ba622020f2c1c9025a04ac0198fc503ca3eec228931083cb00ac01280d10392038c07280bd1f7214fc7d8806102523eac04483bd022200cc0f28fc70bfa49a42698fb527da292c0868eeb1f5a3efc0df8fb70ec21d8c39c948f2706214c7de835502d2157c3408645092d07960e48fc5017a3ee40f28fb3025604b4905946f0d1d07960198129025604b40e4802b004a0344071853f1f623f14905881701ca02f47dc80611f5602241de81110e2e1b0c7e181cb0ec21d949c18851103207947de835b8cb6085a0f2c1cb1d3a3a7c1f1856314a6120c23e816506b619242c094210b1d072605e8fb90a7e3ec403081291f5602241de8111003e00ac74e8e9f019e130421a81c91f6607943148fbb1e5e3f1ca1c84df1f7e3f0c7de81cb0ac649041f18761273e1d949c188031032294c0b283a703d211f41ad85fb0bfe4fe2314c1e50a7e3ec421a81c91f66085426080cf017a3ee403081291f5602241de811109ba13847e18fbd1f8e072c2b186470eca1e0c40c8355147a4a1c775826f1f6e523c7da41e58a7e) (q (ReplayFast.packedGroup 6 0xd661ac8fb8877b230c7d885f71f8a52341778fc701c217f41ddd4a91f750e4e9a9826287234e5ca14435987863eb219bc3371f890d5eab08fb4866f0d5c7e383371f76116c20e802301010cdea688fb50f8a07947d483391f7e51b47d68433066e3f042378e86866f13140e0843f0a620cdc008916686af53447da833926050cde21f8336867311b437c4337838214c43d140f99f763ec419b8faf01f24c3a19bc2ad00c610cc26080cf004a03443488fc709be3ef47e1808d07c649049c3876310224e7c9b5874510063f1421394290a5a0c547e084f729923baa07cc2ad05a6137c7de8fc32482023421984c101c2034483c8eeb007e03e446281c51f590cd67e384df1f7a3f0c92083e3011a08340318433098200940688e9d1d3e091c10d82231f5e3ecc1558295066a1d8c9cf8d8b0f6e200c108842708521924a1485370a6614e44248fa906ae0cda19ad1e3065b073c0e89454860b3f14a308334842725fc0868fbf041f3edc18a832d06520cbc1938fa921be3ee206dc26f0e621d2403c40c59f520734927402b807e0ac4398864f00ee3ec43a28069276e034415882110c9e3ecc1098fb0805300ac0838eeb05023ed47e28fb70052036c7d8826f055a1cc418285f7018a3f0423486fb0c8617c47d7820f04aa4dfc3a2849e818b3f143088fbb0bee00ac0838eeb05023ed426d8fb70052036c7d8826f06721ecc0628fc2860b00ac0838eeb05023ed47e284db1f6e00a406d8fb104de0c1422f8ad8860b10f419c86410df63f0206dc0cd0c26099c19683931f5100ae26d8fc501a20c141408fb5055a3f141ac8fb700523eb4398802501a2036c7e084690df619042fb86111f863eec06281c5005614e4a3440db9f8a3edc1408fb506b24c7477580291f5a1cc426d833900f21d2c3cb845f0e62136c068850d12fa25ec2c880e305a23ee40e180da86b3136c06881511f6209bc78b8eea8053136c068946d02163bac014826f060b3ec40a8c2cf0c262802014c37b1f82042c39884db00520d647d98745276e05447d882cf06090dee08584db25690d66a368eeb09b601e419cc4430c4a3eea0a8c02501a24dfcb0d93650bee0c540a88fa906363ee416883c10d1e19148164029a8da3bac08584db01a2024c1658ef9284e01ac0148fa91f760d647e0853100f2507c19c435988d2108219cc1e91f7a197c8a3430581a201a430982132aee1a3c7d98faf0c8a084215fc3ed23f10a06162861e83cb00948eb41dd8582182a0b4c7d91f5504e60e2957281b70ec40f840c589a23eec22b8778817b0434811402583ba3eec9958fc3006202f47d880c5059a533c01240618e4e27b2012c0bd1f62031416680611f52073c0ee8fbb0a7200947d58131025e0ef4088803101b61dec40481392762022c04680111f663ef4216836f0bee3a9c134866106721b0a09cc03102d1031605e8fb100623ee406281390e623ed4160816983ca17dc13141399f7204e40ee8fbb022201847d480c501b61dec4049391017a3ec40e78539004a3eac097805f077a00c49d893c900223ecc21682c70bee09a43708340827307747dd811100c23ea406280db0ef620249c880bd1f62073c29c805f077a04e49d893c929bd04e60128fab02621cc47da82c1083e17dc0f240c5817a3ec41408fb50e620c540308fa9039e07747dd853900620994a358260817b01847d480bd063605a47dc40bd82723ed40ee8fbb017a3f1c2fe80c500c23ea40e78539077a04440f29465276105a609c8fb5017a0c547db83bf21260d42062c1dd1f7601847d48111057e0b0c7d98fb906360dec06d40bd82723ed416280bd004a3eac0198031011602347d980c51f7902f609c8fb5058a188c05e413980c23ea40e781dd1f7614e41de81110e6204e4775946d1f5a0c147e3938f0062022c0468fb31f7a05a432f8ed6860b1cc40308fa9039e07747dd8539077a09262fe9269005505a60128fab03ba3eec0308fa902220d541b78fb90636036c3f5839082731cc40308fa9039e07747dd8539004a3eac1de8033006209bc01585fd1f8e02f4045808d1f663ef416580c589be197c1498179092d02f60308fa9077a073c0ee8fbb0a7204449c7402ba9ca40e42164025817a03147e380611f5202240ee8fbb077a009401580d1058a188c09c80e3021a3efc2628d171f8504e60628fc700c23ea40e3808903ba3eec02f83bd0982137c26d87651f7a3f0c7df8809027102f60628fc700c23ea40e3808903ba3eec02f83bd1f6a1cc43b68765101202f426f84db1f7a3f0c7df813987c614e49208426817b3ed439880611f52071c1de808900be1db43b288550eba4e9409c8fb102d23edc18d8fb9062a02f47e182491f6604e47d8821503ba3eec0308fa90a7203147e381c7077a00cc06887150b1e157c2b18fbd092e1914329828506aa0eb41dd8712849307747dd80611f5203147e38fb51f8614e439881c7077a022402f876d0eca2154019858f0abe158c7de865f092d05a60ee8fbb26563ed4398861c817b1cc40628fc702723ec40308fa9038e07747dd83bd022200cc07082d105963ee47d9831b06b202f430e81690996157c7de8689092d031609c8fb100c23ea40e3808903ba3eec1de85fd09a603141828fb50e6209243148eeb0636186c7dc4305818a07747dd81391f6201847d482bf0586) (ReplayFast.packedGroup 6 0x86c7d8400f8052039419b8eeb03ca3ea47dc81cd001e57bc7d8400f801a0cdc775800f007e3ebc012c21b00520334130400f83ca3ea47dc81cd066e3bac02e802901ca4e140068fb903ca3ea401480cd0116000c0078fb3004a3ebc10e80d7018a1d149bf80db13c23ec206dc31b04a5035e01480cd066e3bac13782611f61031601480e5066e01cc7754025801a07947d48fb9066e3bac13880251f620c6c4b84025a9a600360f28fa91f72073401480e501920cdc7758025062a03147d880db011602340068fb31f7a088c48b8faf01ae3efc08680f881af00940458fb3044602347de80290192245c7d7800d062a07947d481cd01ca0cdc77580d701f33ed40a39371093d036e18a81e51f52073401480e5066e3bac02e8811273e1e449c880db03ca3ea40e6802901ca0cdc775805d004a03447df954b021a3eb47da9381076240fc7d593d723fd036e0f28fa9039a0cdc775805d005203944088745019e0324063802509c6035c7da810f1f6e0c9c19780db1f5e4dcc29f8fba81b7086c9cd40d7866e083c77540c5862a07947d48fb9039a00a407280cf066e3bac02e95ef2c3209bc7d78fc51f6a04347df8013805620449cf90a50e8a1e84002801300ea096c22085f7077500ae045856b1f6500a60a680c501f23eec06b802b1f620ab419b8eeb04de1cc402e83ed00524e7c0468fbd01b617dc13d815f887a4c1206dc0f91f7602343af402981f23eec06d931700523efc07c8fbb01ae138498740db866e3bac06b802b1f6210f406d40298052098c07c8fbb0526095c7de8fc701f23eec26c80d100d6098c12c92992a823ecc323802b1f62085406280d7055a0cdc775826f004a586c3cf93a510260a141aa8509093212042af815f02d1096612b8fbd011a03e47dd84d9018a01ac06b802b1f620ab419b8eeb04de1cc406882b3210209642fd42b381f23eec13182938bee3a4212cc0c501ae00ac7d882ad066e3bac1378731004a0344237825884c703e49ff8fba84af03e4124cfbb27fe4c12062cfc301ae00ac7d882ad0e620cdc775826f03ca03147dc80f91f7601ac06884c709aa13347df8fc71f7a0b449ca415189ae054207cc0f9029b0094068815304ae3ea207cc02501a2054c07c8fbf029a07260148fc6829b035c0158fb11f520ab439884d328b2092207cc41901ae00ac7d882ad066e3bac137873101a2499407c8441098a3f1c0a68fb301260b2c07180671f52095c4638262829b00ac7d883371dd6035c13792651f8e106407c814d1f720b4414982571f52528404881c8852700ac7d8808b098a0cdc775844101ae0ab4137873104c701749cc414d80563ec410a808b098a0cdc77580d7055a09bc398805d004a0344931939f0f4211bc129402b81ae098c1678fc7260600ac22f8fc480573f1401594191f7500ae13182c71f66022c1668fb9059e3f1c15480d70e620cdc775805d09a600ac7de914707de12ac322805b082e498c02c87631f5e1edc108402b84c60b1c7d982cf1f8e191c1668fb901c2035c39882d3066e3bac14994db1f5e1ebc01583b1029a3eb2149c3371dd609c4a6d8fae84c701a406882631f7e4e547de82b305263eea159c2631f7e01a406884d901c600bc7e2861908ae52e2149cfc304c63efc06b802501a200a47e3829305620f8c265808d0e620cdc775805d004a03449cf8803056622fc1c8842c85670ac439883371dd60174a7187450bee4eea149c32d039e4d8a131cfc501ae098c309930e84c70acc7dd80d705a603449be8263066a280206bcfb51f8a035c1498fb105820ace30c830485270a4c7df8fb501ae01ac06882f3056613242618fc71f7a0b1404a80e285670d6417983571f660acc04583371dd63edc1498fbf08663ed406b806b077a0174068939f0f42172418a841f1f8e0b143ba80e30ac20efc893441f9f6a0ef41ab8fb305660a4c7df8433066e3bac02e835901164e7c3d085c9062a0bcc06b806b004a034420f8fbd012a038c161846d1f71107e7da83bd06ae3ecc15982931f7e10cc19b8eeb00ba0d640458765110629ca1accfb71f6a520c94c42f3a8123ed2149cfb505da3f1406b8293149d035e7e2940901ae0bb422f8509052712dc20f415188be092a0a6c3371dd610f4221850d0b623f0206bd4091f760ef40688fbf01ae3ef40a68fb30126504ca068fb10526019c7d483371dd6054439c82b9084105460e081cd06b105367dd83bd066e3bac7df80d71f7a4ff4403936b05e605347d882b30b9210a439c8315246a3ea20a6c2f304ee3eec1de83371dd63efc06b8fbd27fa200440994091f8a0344034814d058214ec0a8940d0cd228147e38091056e191c5178fab0e72057c50c42f381ae3ef47dd8fbf05e64f2c7d842f3877a0cdc77582b30e72520494c40d79f763efc26283371dd610cca04805d004a034404a940d1f62035c1498fb305e61dd41618fc71f724a649e487a1118211be18a846d86364d8a149c0d128e6504a06bd40901a20254a068fb11f76131421983bd066e3bac02e80d71f8e0b14071802700ce3ea42148fb30cbe0a4c1cc87e91f7110a626283371dd610cc02e8fb7077e3ee494c831b27921e842e440d7898a0cdc775844108660ef402e82bb1f6e0f341df8fad1f72070cab08fb327664f2440180d688434dbc7dc441f879e3eda20ec4412599)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1274261879c92bf22c410185ba92170e1c89843438d7e0d0a454d16d229a458c86c88a91e6d235e6b38bd303ce34ca463c4510be90ae615c82b5240d1de63bc8b88918728442b648c1825652d20b4c58509d205a229fc5d30a7d182e085860a917f130411045a7837e169a243c4871bb50ba607582e89167022c78a47e980621fa20b6c5df02d9220626595d490d31cb484548538ba63d8a424c0e723a1210e01d8f04902f135c4854145830e0512407c72507790b060d582c0858f067c1634807810e3f8a0c1c1d90305200608090868fef1b2479247eb8afe45723f4c01f1a1d0c4638183108fcf0e7c9a247c58afa53da3d9c30322451ebe3968a1c8f4b1b143648d64889b1134a31424d838e093219dc2970675092e26b824a8f3f0b2c32f887c8f0b162c10587908f0704fc09e8506859b0b3413347799eea2d323bbc6cd21ed1db60f387f68ebf15f452d4741901e4ada398c73f05250f9e1f3869a8e2b1cfc82f46f98b5a216c39f92be8cc311cca81464989de4a7cacc462986fa48a2312c8a50fba44c2311c6d51415188636d8f19247e57e416789e08c3f1a448da422d84ba08b2090c55702a60484096852a8c3b19cc30dd5530dd1186609a88688c2f170c829460b89b600aa303c5190bfb0164a2345fb8c62026a2edc8b10a1216da2e4c2372b4d16be3438f3e8b1f027c2c092c9054d14fe341895b0cd114ee08482088a6f0a24116439387321a0c4b1434386820d0c16683928a670b3413444f78bda18f226ac2e524a913063368eaa8947079ca0e449f8f4e1fc413983b3048e56fa240c2350901125e393837d20d11206364945e88df08dc43187cd28a111b606186bd1d7d11262a388cc886711a42824429838207b2210c2fb0a01107e2bb8545108510663098eb8877b1b7c345871887771b4c41887ed2afd0ede04b829712ad0e9e1fb931687230334a454359838238021abc0fd01650cde396950a866b13442cc852d084e42a42a7432f8dbe1c72196d42b0e390c9e26b849086371334aa3404f836e013c0da430584fe3942179c12302f90b1e09181d302f90b0607e80af809e02ba159c4eb28390a7614e82b31e8a09b48ce42b384e209ac7a1429da3323d0413791968097012c040429389da1a4a142cd5f189e32c44c08d6084f71aa4967426385ca410212dc5811095096625f83ef092d095e20d907484ab1b3c5b7425385c60edc9bd8694849300cc0118140842b025403482cf20b1009601290251ffe0a5480c42138846181a107c58121ed0796396838112bd07761c0837d02f5072636e819b942e0d020b4c57908f2128c3a0414d853a50cc18641478cea1a4a087c67300b503e63e7918081b70b9446b40d78aba14aa068c2710895031601b85db0512030e2449492817f100c01b4039898e0744408402b85a255a2014c38107b500960129243053247a2012c29b052e476a009c1db1b81003e07b94a2801b03fcab040078cda5362002c00d062a003c7d881e51f520014014800726be3ebca1f947e800f0cdc0038005002600a2006c337000e0014014800d00273ed408782b1039100360078fb1000a07947d4802900263ee40068fb3287e3ebc10d81dc801b004c7dc800f1f6200340f28fa9066e3bac01480e50446549c7d593d9007200fc11d8fae802700a40868fbf001e3ec400681e51f520cdc77580050186030407282bd0c423f1c0398745248e5792007cfb7000a0ae47dc82ad074d0036002800d1f620ab415c8fb51f72529c7db400d800a030c01480c7066e3bac068800d1f720abca448fb51f7e083c062400d800a030c0074007800a00a40848fb5055e3ee41558fb305623f1c156941b1f61001601480052786001419b80070052043c0068fbd26560922006c4cd1f85001e002932b1f7600a406780cd01a204343f38fbf1f8e130c7de83f528ce3f12002c00d000e3ec4002800fa52a07947d4802901ca033419b8eeb04ce4d847d782711f6a3f1408681090c323efc7d68fbb29862a42002c14d001a001c7d8800f03ca3ea401480e5066e3bac02e9385000a00fc8528faf062a0092007c08b01123ecc7d582232a4d001e00681e51f5200a407283371dd6017474e8e9f001e0ebc00387450e9600ac3cb8fad038247fc0f888110afe02240cd4007802600a407283371dd601cc0a68003000d00ae1e08fb6801f004c006802b029a001e0078fb5002607947d4802901ca033c19b8eeb00ba20449cf938513b61d143d0800700f2095421e84230bee10e47dd402b83ca3ea401480e5066e3bac0458089017e3ecc7d58fa10f49003e009800d03ca3ea401480e5066e3bac0848fad03821e947db8315077e003c045808924d9003e0f28fa9005204247d681c1021a3efc07280cf066e3bac02e88110e8a01e4a2b800e802707947d4802901ca033c19b8eeb00ba09bc1368fb51f8a3ebc08681091f7e3eb40e0802b10224e7c3a288030026002400290a5049e22842248fba802700a407280cf066e3bac03a8445001f11047e091851f7500360f28fa90052039406783371dd601747dc81cd001e3ed40868fbf001a3ec418d96191f8a004c7d7400d801e3ed40068fb9018b0cdc775935f1f5e00fc014821303ca3ea40868fbf039a039402e93c721ce3f141128fb30c2e4f243a493f6801f003419b8eeb001e09c413780d71f5e) (ReplayFast.packedGroup 6 0x2f5c8518bb2874b1c9c00680ff1a520bbc35d83a49ddb03fc059401b80363bb2746c01b1d19182e00d860a8f07006c3c14a0d80362832283c01b0a0d245e00d8916817b006c05e402b803600aa05fc01b017d32e600d8cb88b9f006c2e74941803625026a8c01b1aa13a3e00d8e8e9d2f006c74b4cfb803633ea4d0c01b13410c3e00d830e93d7006c4f54fbb80364a4229ec01b0a793ee600d91529f2f006c7cb4401803610027dbc01b29c11e2e00d878a81c7006c0714fb580364b1201bc01b006d3ebe00d92c09f3f079c28a4f9583ce572a32ac3a3231619544b14a71846e421495891931b2d15c628a92bf03be29c2260c4c102d9090e2b782430ae13dae982862e9e9b263ca984f4989c64afa750d5a91d413b66a6585709da3006c4d380bd0ded3b1600d80df234228322c1cd3f209e31fa190c2e518fd059617f890b070e0c8484c83b50232062c0b2877d0b053ade53886929d1337442ed86b91d113aa600d86df101e2502750c01b0db23a647b987af0742250418790c90ae2269ca654e838ba63a0a708c38114ed35be336839a950b1b3c7104a6385ca32124f0c6b929220fea495c6df0d06489c1cd49298d9a25ba491cd6f279923b644592ac8bb338c46ca913b19d1047e24480c3023e15c2184c6bd0d6e15b432d9530856b195438f41799256278447682b500a60c2420a841300b22bcc55f8b0902f22d62184c37f15090ad6494801b125614644f093472b52248c47687050612176433585cd080a4a44361935b0dc21b642ae85910e4a15bca1d950302ee285c1b48367091a0d3402d8ec51da63b447548ed90d12022c15a806303a2298c26880e301ca456a2ecc8ed12561464ad480c507de540a0bcc2371d42027c5a840c58036105c75f817901890c2600d86df0ba61a0c361830706124a447ca85d906e215ca4f0c52913c12916184814093c324ac4768ea31256146402b88ed148a1b644948e1100361464ad483ef09124a444f090f29d371b642ab8dd0948b04d44958519124623b43848e9b260a2914392869d0ade05dc8078a1712be150c1a68ed31db23aa429c8e271de634ea522c92b11da3a8c2ae8a731246081c75b8abf148a2d0274dc92b0a3223b44ec8e118ae605e41284dd1803656a4305953094c73b64a818539260a3b4a522c1e716ad0e961d286890e3524b628a937b255924ae3828b54821f09dc08749298e062d72491c8ed0e4e0e6438f837d14c61c0c382950b0caa38b4487ce9b2a052416244866d0fc615c4970852102f51be638486f8920304d42ae934691db1c1c59748df9ba206ea3b3c63d12cd01ae38292dc80d31b9caa8895280cf29140a940458ba619a44ad8f9e803701147a4892d003601a40338767069223b44878e1111be2114a90806b120214c487d8235124618dc88a4901803624b43b38349008a38444229521120201a4add8637247101ae7a4892d00d601a48e38235124618dc9184901808a155c496464f8b8e24aa15dc2bb0c9d239617c81352c191bde39683812745127e14986731e7d11c61a783d487f31c144b742eb8b0225ba11fc6d11f0107f60fe91c9241a09c47b540d98cd61c4a064c26d2211019699685571fed009e8cd8f4d04da469200dcfaf1c2211c47da89050ece38441fc8faf00360e1449188df12021bdc31a892905ca170c38d86730d2a222c43189fb11d9006e7d783f912461d9c70888df12020364064806900ce019400d802711ca0bac11f82df04663cd48e091df0de218d449495212a3a0c94431849e9f6b1b647d743f9808a1d9c70883f927420d4a1fcc76707f238427d9c37f2c113ec626284269f5f0d4c3b34fab8d9a3eaa7d6c8630f9a42ac4fd4fab8cea186a7d4c7051fb902e605c80749e871c9499749338b8639842f147678ece24b64998e11121e1b3c2058923023a24a47a190db12593e860e281ec9eeb156497b47678ece4bda7b1c5c325493d162bd91509e8701ac0348f418ba63cde3418f2a9e5f1b841a84f2584e23dba790c05725a13c5e28c92c282771b0c1b8813a9e2b15fc87b4c618d9a1b446304f058d7e1aec360862b274e418a77cd32307653b367668aac9ddf477437d91e69dd74fec44486949d5f174410d85f49a13127444e4a839d5e2a0a650cca11a1111de77584769ddb02447774eeb9fda063c0c38fde9daf0a547fc47a39e7e0eb2008d16700221e8a753c087011a3faa74fc4c3093a13d49e780a49d3b1c947cd4e8d8a42147c01b461f8c3e46a263bcc4305c631da733d4ad01c22a422b2c5790b8e19d42b2460b8e4a16cc2dd860b0b6d380606f8490974715f45d14ddb88461e4a6e0c1451cce01ca549c4df1525362e04493ea849b14bc126436d83b60db489e464f81ce193a699c0cb01be14324d6c9ad0dcd34a61cc837d06e5345e70d858117fd17662ec848f0cd1195e35e86570ae518fe31f928880e700f407780729a270bb49284d0f81160aac9cf4a91821a1432539cab116bd1eae3938399005109d63d5827494e3138c7ed4a5b846a1082529c6e10b65293e1d3862e949721dc85a46b58a8a144c2c286b4947b23242048640945f1c143838d28943b1b1c86942598e22096250cc4ed0d35282e2bd8e2894031b14790439b8d06536200ec01d073525c6076897093c3173436149db89de3a324bec4df092125ee073947892e3)) (q (ReplayFast.packedGroup 6 0x15fc5ab45258a4a2c7a0c5c6ed114a1f741c3890b144a056c0c58bfd0aee2fec28c8ebf198e3002359cbd70afe365232ccbe10afe37222ecc17911722d7a292c38704a5080e10185810afe3862129c17910be1fc41da92e305ca4522101cbfd0afa2fda06bc025040e035c0128725072204640eb8203065e1a3c11cc66d0bb9080e01283910e4a075c339852503be150c1c282531bea37b466c86cf0c360b8463440d7804a081c01287250722075c32c80d683af1c7c0eb823881af009429286390a86035c1c892f30bb216cc3709057109a09a410145d98ce60094292854303be0e142ec40d7804a0e4406b8725004a077c1c281d7047219cc2ec8659a0ca19c42eec383287517660bc825317da37ac6fa8df30b021dda292c557040d12ee387871a841f1b7c3418720840705e44df8b9d190a31e463d86cf041d046606780df0405035e79785b2804b176401280d702321d9c1c98869044104662ec802501ae046474589af23c90e960dd805305e904666fc819f2035035e2ec802507323dcc2ec80250e4e38742ec802507021c9c38986710232035c0f9c5290375046606b83a50f55035e0ff855c804b176401280d71c2204643f78af303e612ea287d3470a56147446f41198a52046225dcc811896319464181b985f6499a08cc0d70bb20e043938713037227ca06bc5d9004a035c39387670702046438941f396b22c2458f8f3b16b904667f0867081af176401280d70702046409e87270e2607cc0b386d90e4e424c28786530ce107ce06b8525004a155c08c813f026a176436c83810e4e05e452882f500520f7c1cf839d0df63ab40f98f351896319463c8c7f05f64a3a08cc0250bb2046497b84ad87823dca08cc5d903fe077c2a1811881af00942ec838101ae146428e81b9036a35b47b941b98bb200941c089e303f63dcc1e08e8f26525294849411982f22d645ab8b510d8e44a206bc6d907021c9c08c81bb00a6105c17a83f101ae00a208cc38113c607ec08c81b90db21c9c849894121921a1c345850f0bba4cfa08cc6d900a6105c32c8f7281af0e7486340258bb2009406b85270bb2009406b813d095a0e043938713023212ec37086df25da4f042ae8a7326b64a7425b91451ab633dc95444bb8bb2009406b84bb0232059c1c0813d0e4e1c4c258850f8d661c7208cc4bb0bb2009406b813d095a04fc24c83810e4e1c4c0c294cd2752143c37086df25da02649e0855d14e64d6c8a291951f464a74821840309623c9c044811901ce00ec01b92a30146083439a4975873a034c747450f8bb2009406b813f288e533425d813d095a0e0439387130cda157453984b10ae6077c39389b31f821c741cf94ab1ae633b46728ce719d246fc2bb850e8977176401283810e4e12f438944ad87021c9c389866d03fe12ec0b384ad1ada0cbc4ba44ad9fb612b4a8149759ada1f6406e80df12571a3c38f44bb8976269a06bc3810e4e1c4c49580d707021c9c38985190a3a12f446fc8df037124ae25e8e62804b17640128a670a4e00942ec83810e4e1c4c3388a6714e6157409f8505075e415c7cb83eb12563fe497692a72546480c4ba8185034a0b045289195237a3e8c0df803f13e924ae09f8f970bb20e744ff892b13ce190c4f48dbd240632047f68c4a94cf0e042ae93470a56147428d84171fba014c46f4975a08612745a846b3aa0635b232cc39d0d6500962ec83810e4e1c4c0ff867112ea1ae436586e10dbe4bb45518135027a04fc6758e890ade3f6c0b795030a86299c26b86590a12043453880251c7e36947e48cca804b32ac6a1822f004933ae0ff89a723422aac671c7d902cd2a8e73189c9134d25d61c087270e2619c44ba813d027e2a8ca9886532a052a8e0ff89a70b662aac6b6816694e3372c71e8d41237e3f224bac89107021c9c38989750e323b143438fbe8d2f0d3c37b45d99fee29c467185d91be2336432a8d831bde1c8c45f8deb0afa1b1c0bc8aa31a5919561d18f728bb329c43918ff719c622fc755837f0ce2195434b86c7161217648118b508bb333a46ca85d9046e0be41c295a712c61a0c719469799c63fdc5388723117e14140bc8ceb1c62386c171857d09da1a5c1768eca9f8b43cc9f24ce394e2155c7fb87231d560dfc6718df1098219c432a89c099c73f8c538450f8b0a143a538ca711be237d466c91371a5929c67fb8a710442338c8128a7316b23f145af502589124f92671ca7316b2338c5af4a718e4a29c470ec4c116b129c6751837f02f22d545ac86c7161240945388e1ca04b44dc5794a7199da15e47d4870b266a1f0c5384ff796b22cbc7fb8b08a04705e42be84ed0d2e2bca80cc27f0cea39447a992ac9ff314ac09f86b3082d3fde2108a5b1fdb08dc6194feb8aae27027f1c5570e46424c2dd8fdf0ce6077c49689a49d3b0ea474e4fdf8db2182c8494fdd9e42105a6b7c4891add332e6ba8ccb2146349a734c5771cd13f1e8df86e69f8b05e437688b9114a3f142378ce90aee339a7e2cd3f0aee34f2671c17911723f1489b8ce30afa33a27e2cd3f0afa34e27e0d2d5048a1c8271fcd4310f6373471f82fb2b4d36967e08d44865b014c20b40139b4a0cb4009871c9f87190c9444d87942e361a6a1cd45214e350a527c6bd0d82293a7e0c23719d93efe506878b2846038a129ca2504a633b27decc031792) (q (ReplayFast.packedGroup 6 0x1cfc1719067255934f65d7857f198534c66968c1d0af2303a696c57b0b02393a611d1431846160472a4d2783fe398c09181669a2f15544344cf78e0e1c0c6c04cf58afa1fda44fc89f170933b62bf8c2899d72fa42bf8de299cf36d4628416f819605ba66cc6df19b1283640787251e8e1a345064c5b82aa4f0428e852a97931b4462d4bb3979216045d94cd98d1a189a665c6df1ba1331e2bb8c08991736e42bf8bde974b2e942c08c8a991b367c2c08bde99073d941ed4c818246094263fc6cf0da236a263ecac70b022d9a632c6d10d9a36fa3b5c76b1e1e3fa48a54bff8d9a2ffa612cba31fa243aa5d1cc250afe16046ce4b9f974632242bf8b9e80ab015401b4c2597b215f45ee4c23a28630925d4cc8f0b022ea25d3cba70b023232601c58118452ffe36786d11b552ff62c08b6891871adc4614bf7846231ea5f6c34f03c92f861b685b297af16042bd8d9a979330642bc8c0a976715ec7254b9d8cde50ea5acc2311fa11bae13f86ea947f17ac51f4b538e0e1c0c66b48c38d7a230ca984aa3a36e1c62542c05b28fa1a1c2484a718d9a3912533c05100aa06ea531c5cb247e0fb48dd49af880a26ba52dc72d25c10f661ec810905dd26be2e58415135d29362088504949715ec2c08e4c947f148c3614a398dc20eac38e4a0b87fe26824fac0351e2102c600f80b0916b1c1c45a416f83ea0e040b7804f809e02c40b349f3a206313a12bc301072e41445028f2904ad279e0fd81b493c7146436149d582ba33d24e6c969006d26be7d78cb883370c040cd49a98a922b723c3c3ed23711e0e35e87830a55066e0cd878692d3015c295495f89b20e9a4a7c80f1d3a1e2c7bc48df8e4a403a305c7250c15122e2b690c1134e122c246901291b7285c1a348cb87463eca12ec25d1c8d22d63818de890db27ac361425383260a9a0b2c16504a62fea3d5c34f25111cd639681ff00511c568a888a486b300fc1ac43b59ed653621c8d57b05210d8e698898086433dcc0ed89b6831744bc0be41778afe25ba06bc27f249900960128177072215fc2bd8b571d362d52061c27701850096190802501ae062c38a89e316be16042bd831516aa14641da85431f8e22943ee836321462bca1b1c56f02b6243c69c8d270fc60bfc1b18cab04fe2c5a38ac0d713662c7a359c6df2c1d160e430886d2499062e06b8025147e2ffc71e818b0afe15ec68b8e311c56243c28c87e32a060fcc3d78e3b08e6150c75488cb1c71149636f91e4831738f40bc8a8512dd05de3d58b5881af035c0bb92f703161c8c807834a82ef00940bb8abf16b214942bf85831c6d1496539852482ef00940c580d702ee26a445a83218d662d7a0bbc72502ee257a0c5cb410e6a035c0c589670db21c8c012817911b627345ac86c7157e1c5428c934704a204942ea920b0b82258c2f083851cc2411c19047158e2a1eaa46dc0d71382062a39ac0d7004a0fcc39a8b590f5622d62bd8b548f5705e456c848116111cd65f08bff1792296c5ce47158afe282a32ccfaf0a55062e01280d70e2a2d64363818b1b9a38dc4d78c0283172d6406b80250e2a062c35986590afe15ec70f8e290d9e4d1c09a88db1a7d062e5fe8bf90a8e062a38ac3f3004a1c544f187350af638bc69e904f18f91cd6363872502f2212c45a88a7275a1cd46e68a4d1c5e05744858d970dc2182e30587188e6b1b1c0bc88b5275a42444b786a70d9e09546e28e2302ba0d7c1c2832e8e2b0fcc012817917fe38f47108e2b0d9e15ec4b746b382f2187e4b785d98d9e2d4a1f9c7250a324d1c7bb856e876b4d1c093825082cb15ec2c08e1681af2d045ac80d70aae0e440bc816516ad0e460128abe81af15741f9854301ae2d6429285810af60e443768b5e872322ac457873f0ff22d441c881df15e63d247ed43918e4a009428a83b519ce0e1428c90c10ade1f8c80785b3065e1c7c347952b19764bb41c882cf21f1149636381791d262d7a1f9c02516b2157460185430dda22bc3fc88ab0e7e3ef439287351765094e2bc8bf681af2d0406b802516b22afc2ab825282cb079c2bf86c725b20fca06bc0250a8605e42ec80d717da37d46f68def0d9e3c5206bc5d9004a150c3d586c711be062c06b89af1c6d035e01285430bb21eac292818b02ca035c2a186ed114a00940c588df0d8e05e474989d5040615fc51c8e291c3e146424386cf1a7e435c0ca819108263fcc8d98f5b13d6200431c920b05a6187c8d6416591be05e48df89690dce25bc45288af0afe15ec35987dd0ff205920c5c8df0d8e05e4601894f17fa2fe474986ed0d9e080c2bb88a517f6218c28c848703161b8420989eb0d8617042f0418b8406062c5eb45d981ae150c4d485d90dc22d7c3768fdb2a6222ac27187148bb32d0459785d916be2c7c584838721ae064451249a9804a278c5ac473585c64ab44d483b28a4b0094292855716b22afc0bc87351bde34b44f98c688e6b2afc129c6c70e6a4b641294525804a150c0bc85250f56278c4f38e371a8a32144f9c57f0901279e0bc88b90afe160a4f1cc031792413c5ce49af94c63fba46fc6c702f2373432c8e928f5705e471e8bff1c621d9e2bf88b88a4b14942a1802516b21b842ec8abf0af616045af8b5116aa1bb428c87e32a622294a818b5d0ce6292a292c02506a2155c5ac8b410d8e2cbc2928abf0e6b) (ReplayFast.packedGroup 6 0x1a243904f0fa84a1c72700c17f03b61c72696c70f1a5a15ba164d33105920eb401a8e00883b3c3c788403f807e1072750cea109211d660b28549180a1604561433d867a0dd239bc0a30e6e1d62732c6cf0d9a3992793c6a31e4d242e5298a391c720ea4a748ed888db242c23692bc9f1b1c143838b34956b2bdc2bd8ab4823f0c243f1811f1be90ad615a837288db09dc0ad846c9eef444c14682f29edb2b342bf8b8a851b03741468f6c9edf33f40714f6d86e6076c1bc4a3b8b8a28ea7b5d555169d3d6e7ad8acc9ecb140c2df445f88be16fa5c9c9c32be22e4a7afd52b136d147e0ba851f091e15ca300c5c30c02546c2f14f5b9716079c5a74f49a21a110c78f4f2f8af639262bf8e489e4f1b1c7ea4ea18d0e1c7a6c2c7050e0e3782218c4310ba61f1a4d2c08f012636144d24a91a8162a426c7cea11b1d3c1e36880688f27110c3c9447788ee3c1a792c24f1591322627784eb19113c56574854b15c113862708f3e99073a3c6414f1196a213b45ab447788ee09b43b5433d942e0cf2787c4ef09d62d92765d3052ac6268a762d0e70832016a750c4ed1b2938fe7508f6694e738fc53949a993522ba271fcab11c7d2316a6288c501ce40aa753d2971f193a8690c844124393a4e982861113453a2e165828a9d133a24ada8f5f04de479a744d2111e4a4732740cf5f23fa11048fd4e699cd23db421f8f689cd3110c222922a9cab3dbc91684412465393e5ff90f69c9b461471e4e4b819a03741024a8395065562723c03d00760012722c0ef03e1390608694c69c7f2e2c2a28b789c7b3e44942844124f13036ab190929227244c2a48906980b390c2bd8c049497292c6064c178afa15e42c08c169ba72c2c2bc8b0e9a9315245b948d191a216046a44dcf9b9e16042bc8bb89b9f2ed42bd8cf097c72f8c2c0857917c92f8e6e7857b17c52fa636782550af615e460248df9ba616045f4424394721b8446f95311db2137c24982431c7700cc0bd4e398dc254c2129d3d105be08c41294c098af615e46044507aa5e141c65c4d459a8a4d1a71bc6cf21dd2f665eb8bd90af22f6a167c2cf0e3538ce5ee857b1b6116362c68f029c631c0c45c4e2ba45e46ba714c4ed257d387e3748da9914a229c4318da88b4b13b4149875f03321a6c2d282b1038a4de270cca511ecd385e11789dc9a5b54a438f4bcb8dca1902468cbcb0af22f3a0c3c3871216061c4684c8f8dbe2f8436148f38b02261233bc8f3165223cc33b8d2d16ba1b4437488a50f9a229c2a186c5080e2c5c5b58a9b026a4d1c7d48b8091e7323c4798677164215242058b1e991f23cc59086cf21b62c9a479cc8f0da219dc37488a5114e1f34205854311e62a6c09a8411268e1b1470b854916c23ea45b74e1796a23ea45aa4df19bd243142bd8b629bd32b147d48ac0991f19dc6478407163a366e7e58b72991f1b4437488a50f9a229c2a186c5163a2c4c5b38a9b1f5204d49a38b7c963b1b4486d48f39612152458648dd96c215245a848d59586152455f46778cee2ca433b86d10dce22943e68ae711aa2bfa46ccc8f1f52327246ad181162d1bae11a90828cef1c0c33b8b1d15a61bb445288af0f761fe457682df27a222e43758ab903260a9c1188b028dd719dc58e8ad30dda22bc3fc8aed21624f440e18703117222ac39f88f711e606149a192ad01ee168470c46778cee236436886e7115e1fe445187d511561cfc43988a50f9a1c0c37590b90ece23546cd82e527f61a546f4867311b9366e5678ad10a2a064454d48d98da21b9c455873f10e61c0c55e8ad715e24fec1708df116961a5436f86732a6123565888ae115360644ae546eb8da21c0c55b88d915662354ae58e1f20160b949a185a101ee0e2c1c48e170d2919de36886e7115e1fe445187d511561cfc45287cd0dca0d4471482ed0cee0b949a184d50d2a494c33986eb08c6190446ecd9b2162387c57546eb8da21b9c45787f9044242e41d983b9070e168459b4677830a1b4437388af0ff222ac39f88e10dd6237456782210a2a0b8c95692bf0b220ecc07b86790cee0e2ca294b87970e13b45b44e298da21b9c45287cd15ae2bc48c08b069c3f1b44841873d04d647d266dc2e119b538769a38e1b8816157270cc6791c2f19dca294df9810629444f494308dd72b543758ace9beb1ae42d94df38b02027c27584a8828f13bc0a34df19e2a2d1a6f7c6750525126e207849b028d37ae84b8ab682d70dfc5ce415582aa055c095816a9bd31b1458a8afd10be3bd46f1c1910a29331e2bd8b0e980f331c6034a0dab5228326e6c6c92189279e1c089e692eb0e644ba4dcb921e3a8219dc0e7067509ee350827a86b71af41ad4dc98a8e39a20f7c0f703dd2f8635d8be09b7f1cb499c4dbd8e062c5a3f4c0330fd128e63928a389b73022475348c1866623026dac6c9211936ae381958883930d240e44da98d8e53b220fc705083d188602e93848a231ca428843fd8c6218821dbc2d3076d03d607a93d2801f0714007435b87fa0d6a6d2c549218507be0e281ee88eb1c1c23a4a358cd628d26a8ce411aa1193e369864e9b370e147a14d498af635226cbc6b9149d34b62a48b76981f34b46074d83aa06124c06f9515136d2f863608be10add356e29386c294ab295445c4d45880e1572676cced1d01350e5ef857b1b65350645787f91156)))) (q (q (ReplayFast.packedGroup 6 0x173418347318ade34b40d186731d6d080e10186970e62239420586d10d8a1ba445288a70f9a46043b385470a963392472c7310d2e03441ab82030da21b9c4538b590d8a08845a9876711ca33c42bb896e91cb15f44b7473184061b44398854311ca4d1a398c0d106ae1a5c10186d10dce22ac39f867704422e8c66887310ce601825d1c6d10dca3f2409a8e1c8d2f03441ab86968ecf33fc7d48cf286af102c37288c91e6e1902101c2030ece37ec101876706ae32b46a592f1081648021abc6d104061d9c58b86771fba102c37388ab0e7e0d5c984849f0dbe32da3b3c0d10d2f19dc3728d1703fe3f6c720869684071b44374840b0dca1d9c28288c91d8a355410183568ecf232420582bb0c81176e39392e0840722ac4068431040634e21abc3571a7d10c6455873f114a207480543459c6a25ba15dc6831e8d08fe7188b1681a3102c068420389de112c3da827104de472a0a7c6d10dd222ac39f8a1881a3053c068843105a61b1411f854b02f2080c15d8d8f15590aee2a5820302f2261211fc14f0a0a0aec06884311dda0b4c11f8345198636745ee8d95046213ac04f8ffa868b150c36886e9114a1f348c08ba8847f3664691849b047d03460a785db0576034428283450ecd176e06882bb029e176a068c14f01a20aea46cc6e9114a1f348c091c517461ab44b745db8dda4d2c2ed44318576053c21888d90ece2e9c5d4cba90a9605e4101898519752ea65dd8cc319e616043688f51130a04d4382934719fd2e9e37282e104620d3c8ee47678a0a1bb445287cd0bb62e9c81f84ef1dca1d9c45c4ba79776330c6748cf30b0245dc2758ee491b3141436290eb01a2366424d8ecd05c232ac2a58cb2893713ac9008d3e8863053c28282bb0a861bb445287cd0936176c1a2c3450a861bb445287cd0bb640fc27784310e121d9e5d186d10ecd10c62a186e511720d3c76a43458a861bb4452814f0a0a1b145dd8cc319d233cc2c090c5130a13ac6868ed51dd23b1421883448bb708c48c08ba30fed126e2a180d18dda43ac455880d0a0a40fc45c83570d4248047c080d11d750d5e6598d4b09d64bc215dc14f173e1b941a782bb1e2a05e44c28c58857714145cf88b9207e322476a42958b6246ca0a7c40b029e150c816872d052a502c2ed4295829e40b4396854306ae3a1c14a85430dbe244c30542958dca0d3c320902f23e649547c8829b04e22b3a0a7c40b0dca0d3c14a940b1dda390416986ed11561cfc34a82bb0b9619cc816849b251246140a7449b8dda22ac39f82d30d2a19cc7a185ed07890aee320897f205e488c21c92791d0e3e448a78e3d05750a5662586ed114e22946ea86e5069e3a1c14a902d191e149493987cd0d8a22e46e78be314be37c446c42958dda22ac39f88a510ee1b943208edb23e649547c882711c9e2ea45d3849b052a31e2625cdd51b7a312c64788d11171312e6ea8b170dda229440e86e5069e190471a8c4b05a63bb47d5902f196e2f5404f8d4e98971b943208dd51b7a292ca81920f1d0e03847b28c4a9bab1b9481688c90cd6190419b8dd4989731346158c4b1be62e6a6cccd4b0a9634e26a3cc050a9205925fdcbfb0a923042677c8a7114a1b147d490c51c5a152472d4c0fa5be3cbc42f4c038936300a14ac6751ca238dc34a8d4719de366414a8fd094971b9c45390f702ca41046078a4b1cae3012820c6c50b023ea40348c1b0cea30726aacd550a96441a5f2c70717c935566aa85491a7d2f2e5e588c8a07f05e410188b8a05b19dc81688c91e6f3b1421845378b9a3fdc79b4307860e14da81cc6a1143d40b633b902391921b9488f500b910a0a4c7f9c4731fe53fe62c0905a82670a241b48133006d3fde30892eb13453fce33989a28a6f232476285369fdf561c9594fed95ce2b3c572830515a93fa674283bf06e5338602d89a3051603848724c7799c231da7e3cf1105213a8675089e88eb7363458043a9861e0ea42d9435786ae1d6c2df4f9b809a4bf48954f69970611e45b64c9189b61c7a621cfc715d12eae5d58c91013e310a6f7c3d11ed209ac7bd43b58ba60ed2670c2e519c110c62e6866b0dbe1a0c21883b4987730d41498c3a8b07160caac428da2260a349614dd78d121a1c0714dd58dbe19ac341839b08624c147414d7f85fe41ba66bc97f005133466bf8cd119ae3f7466a93091ba9335e66b93091bad33466688de49bcf09fc83e895d1b5533467ee8de6999b014417a4c87990e52ba398c6d11e9e3f044558cd10e6233326c0c727073e3e6a6bfcd811af635dc6f78d7e99c30b8467045ad83ce13bc2a585ac9fc719044df4c8f8a32230c6474fd59faa2cda5e4c6cf1791223e362888e8863016c4d1863321ce433a217c42f08613f767a790bb27f5128e17284a29fab151c5994fcb8a26510a5dac72707821c7a3b3c76721ee15f45da4d8d9b1a2be27e3cae10a8e2b727b2c2671e69321e2bb857d190d3a869d78f6525f5333e3828707199d0b261648ea09f830b8430d4d2d9a5a016a534d249215e44b49118a6924dd01ae2c2806a92571c9c06e80df074224aa3f3c7e7264912fe18784be9f7f52144254fbda9021c7a300c4230c013ece26f87189b871c143838dc28cc7198c3334fa3950a0fbca3e42cf8aae4bda134c2690a660b3a122d2d5048a1c6a7cbd34708c61572788c28b2662) (ReplayFast.packedGroup 6 0xe921fccd8d226e37ea1edca010d421ab4b0643a597fa2b221adc52b12d24912175cc17180d09ee2bb8c08845b137c1ad42038e220e920cdc7050d6905be71d901281a726cc069414f89be540a069c08f029e0f6c06982eb029e1b94341868902de080c1a7849682df0bac37286890336053a069c08f029e0f6c047814f02de0bac33986e50d0e1a0c3448535070a0e6406989750c3a09ec1a7822c84f7318413d83f90dd2583445288ab026a1f7439f89e71876056c237835f18cd18761a78ed08a6b1b94344819b87021c9c0cd82ef03f64492175c08f029e0f6c175814f0e4e1b949a0839f04060d3c8328497811e1b9431d822d1db6321c630896e845b0b3431d822d26ae35c2101c3990742080c4d381011556013c00f8d6c85d7023c0a782eb07b719c42ed422d8c7608b2175d3410e4e505c372834f011e419479f863b059a1ae4911928d225a4a2c2b690e124f223ec29c8b7484f709ec3838c4684f7339c13d42b5a0963cfa13dc92918a9053e4d9814f04f60ad48278b9f226e30b43688e1e856b43ac15a86a505d608cc29a42b58dca0ad46288c45189a13b43688f8105a6223a15ad0eb056a0e641be8727194a32cc65686d11e9e13b44558f810e7e0b4c149849707b619cc5da42eb988e27e462242b584661a9213dc14f056a0bac13d8715191e44dc6e78c2f13f230b213dc2b504f6311c6228c4d17361c1c479427b85d60ad40a78535046609ec6478e350c390bae15a814f05d61fa489b8c2f187e30d45cc87070b0236d23f4c2eb0e2b413c0a742eb856a1c546308c47189a2e6c38382ea8e2b1b94047863b056a053c29a8233069e47ca30ec8d112dd14d63628ca5194e32b45d68f4f0b021c521fcc2f905f6315a15ac6e5111e0e6444b877917fe0b4c30e8534829f26cc04782b50d8a053c35086d11b3e317c5ef8cc50b7a0b842c7414f95c6053c46c8afa829f32d46298d4d1ace3494170814e856b26cc04783f9056a1b9444b88b50fd2244c46f898518bd237e45a890111bd244e6478bb2920326142de847491bf237c46dc9851af91fa60478c650fd22e944b7489786fa0e644878629111e4fc40be8031003e00cc7428d50911f0d3c24b42b5811e0ad44478c67174a1c1c4b786cf1929223e4d9808f07f20ad439390650fd3023c372863b18ca31f44f88cd304623af44b742b587320df4393943b23ca1aec15a47798d063d0a1fcccb518a643a417083f91a561c1c4b7888f0da219cc4ff8d2487f3243c6ab8d5f0d9e0fe20d6c5c50359122e448848b1edd1d9e376875f915a21743af4731a2822e22352c27b1e4e25ba1abc6a711161f348e2430785c22862181c2e1054d08b6166914e83370e041a783d681a3431c544408f8486102c06886e30b960c1c372873106a6066c147822d011e244c4d7408f8486102c37688a7060e03442e586e30e621b941a9819b05da105420283571d0e1a94048808f018e035418185090e4a4c5c3b385230a5249843bc81b303be0cbc1c28331144a1ec44bc477994fe22e47ab86c51bd11d9e93a8ea71349066e18083a303360cfa398c40b119242fc34189af1d262a82352d5a90a3232e22e7c37f2315090e20586a515622f2c35282430442034437086ed0606229445387cd082a10144f585cf20d61cc22e7c7e90b9e278a398c6c51172369c44b876714be321a352c40b01a21a942a189130dc2182a352c6ed114a21dc0689023060e1c9480786e50c823a1c1a982ed1f2247cc92a82711fd91a5e18088db06e9117e0768e9e8487117c121849b88162ac2121c45f204603443928243201e3e34205849b1a8e25bc3678a7089371b1424d86e90d4a1b3c3668255182a37644ea8e6a89371b144538cef1f522fea22fd023060e1b94376873108be126c70d839088bf1cc43769023060e0344372845f09371a5c24d445f86021b8422f89e28d2f22ac39f88a510ee102c34b4731a04603443928243201e41ac45c8be90816292a34bc697207e081c2828c230ef222e42758eb489374b7c36286ed1172126c45246978e06300c45c445f952e285c22f449b981e301a22fc353068510c61e88def1eb10d0e35e83428723540c9a383ef1b0502c60588202809f07fc1c0804e86af172c4d7828f04590c0ead48a7f14a908b6181822c851f1b8c20d828f25aa0e440708a4e860f26cc068420383fe349c671417188c6117a068c20302e2034434b822119ee0c1c71588b90816384a183c20302e2034434b822106ae102c1108cf71c261bb445c89b7114a056c3ee83071aee15f46bd4307860e15f46d0907319790c1e6dd907319850b2655589a682e3034410188c9059205c4205866b0d8a176c18387070862126c70986ec89371c1c37286c5114a1f3442f87db1c5604d47cb44319a3634746528d2309360b8c2be8aac860f35ec6ba83070a961bb2183cd77086235ea0b8d0bf06fe0c1c0b843579a3a34646918d1f0e0e3852164c405217e19ac0688a5b0e4a0aec7558bff0dd222ac39f83571f460b244d186730d121a1c349878b1d290d5e335943b14b6146439842038d2e080c068835712021b44110906b190e25ba3b3c7670afa15dc678490181a20d5c34b82030da2088437488a50fba1b944db840b02b626844808f5093432c5c6238d7f185523961448cfa82e3105420289a1006e14a40b8927c860f)) (q (ReplayFast.packedGroup 6 0x57c21c4c7070c910d7e0a388890c9d09ee60b827a86b32acc2bd8ade868b08dc8c342eb873a294a13dc2eb04f6392218bc4231dc5020651c86e10751001e04083170bbe001c27e8025052b152414a4007827a19dc37285df06a2101c0128643000d0a569aa91371619020618b813d02ee1b942ef83510102101c1a240818dca08f41a882ed0b2219dc0c28555004a190c8f99255000e11ac7c8827118620a541388359076244b4a0b926e800f104c0408e3d260a100c9ad91b9000d0d1637285df1f850c5e09e86772a2604f437283f90bbe08f41a684070c863b6c8f988b9194215dc1769103278a135462742ef8c5e116431341fb9f061f6209ec38702ee0e0439393f3071204f4ad086df070e05dc39384c107024fcc1c586ed114a218c5c9413d82ee04f40fd83870e4e130404c8e8f077a05dc1c383810e4e4fcc260813d07160f0437285df080e157431f413d82ee04f437283810e4e449209ec38702ee0e0439393f309820e841c583170dda22943ee839f070a0264372834f07be0bbc05593330376056c6fe8135027a04fc1a2853d05ee0d7c1cdc23504662baa1afcbc906be3f9c623438b8dca3f54398875b037237ea18bc177070e0e0437688a510c61c9c26083852be2229458a87dd0f9a11bc18b8cd4871322440ff872d0702269c3d78ea909f2320a1c3c5df04710d1637688a510c6179218bc7db0c32289a058c8ad10ba22ac39f88a5103a43542d2404f809e02c43ec4239847a034a0c3d0b3269905de1d286b50cee05dc1a2818704721b443749137062e2ad489b89850e0a2bda18bc8a510c619b408f8489073657c46d4857f1a1508e617c86d10cda1b1c3749137114a218c11c8bb90e0a25bc3b3872527e62edc28988990b862efc341864d06ca3d0a11cc66d09120e6caf88bbe830f08e41a281770da21ad433b83a50dd2485445287dd062e0e1c0c383890af62cd21c4cf8d13090e1e36886b51b8625bc2bd8b44862f1b4437488a50fba4854336811f09120e6c18b8187092e15fc08e8de4862f125c2bf811d1c1d08e61a281770da21ad433b8645074a1ba489b89dd114a228c3ee87d507121cec4b7838b04722f9c1c38317257a047444d873c84731ad433b823907490e2e35a8bb087131b4437488a50fba19b4244839b071211b408e8bea871304745fa434582ee1b4435a86e9074a19dc1a2861d198e1b4437488af0ff2228c41888ab0e7e229432284990d8e217c38286ab1a5e274c4e88cb1247a4ab495f851507120e2c26480f703ce3c0c4178855110613d42c5868107b6354a30ec8a510c619b408f8489073657c46d4857f1ad10d160bb86d10d6a1ba445787f911561cfc1d28677178e24fc49e8345179e1c143f98577175a48f495692bf0a2a0e241c584c901ee514a1a2c66d023e12241cd811d0c3905de0bb9137175e0d14660857b092d0d1689b86b50cee0e9408f87e882ef1ad433b83a51a3632941718177101a3484382834482ef2f0c08f81771a461c240f386a5077105de08f8e3502ed20365e1857b1a411fa669e849682ef2f0c0bb8d228d6b1ad458e87e90d6a0e9489b85df080e00946d28cbe8fd338d486d86b48e771c145f246b58e76203444b91370fd21ad46864897a26e0e94a898767092d203639d83a5162e19b4393950b074a38d437488a52a261fae5e887ea8e77203439d9137209e310239dc3a50cda0cdc08f9137199e177c44b8bff10f625bc08e873b0af6340a406cb17074a19b419b811f112e38d4374880d1149225e3969064901b28bc71a896f101a15ec08e8d60901b28bc3638bc517862f3c5ea8bcd05fe3f2a3f9c98517851fae363885f1ffa28bc11b8cce8fd32c5c89b8bc08ebf38cc2bf875e8ecf1d9c2bb857b17751d9e67f857f17711d7e2bb8bda8d0f19b419b4571806605f21d2c3a5035e08bc43d43db8a924d220d7c08f035e2d9c04781af01a615c472987e90fd61b3c37488ab0e7e25bc38287f307b61a1c73743db811e034c0d785711ca61fa43af87eb0d9e1ba4455873f0fe60f6c09a93470a861d9c04781af0ae22e123f9cc211c522ef23f5c08f035e034c2b88e530fd2304c3528e5f03ce572c64a475f8ebe355a3f4cbf31bfe3834367854712621b9c38288a51c0a207466f8519227e1faa343c1e70d0d1d7e6b388d70fe6151c3af45718ae206bc047880d0fd22eca406c08f035e225c2b88b730d9e1ba44b787050e4a1b843f48d411a011fa6370863a8ae3236404781af0b0223cc4c2870516fa023c0d78c7f01a61ba4455880d0cee15c446f87250fd204d48328519268e41dc2a18b8d11d20092479c1af011e2c9a46fc08f035e2dca2b8c8d90b02023c0d7889718fe023c0d786e90d4a22ac39f85711969236604781af112e31fc5e98c1311b22ecc28c8913184e1ba43f488ab026a203483b802511aa23a246cc1af011e31fc0d7808f0dd21a94455873f0ae22ef244bc08f01a606bc5a447f39aae11246b347e9835e023c90a8c8d07b51c5639287148ecf079c3b3471594721b846eb87188d6b15fc24b46a58d8a1fc43f9903910bd1a1e2a387668c77230c5f089e28c3b2f5465b8f9f1ad114d6135861a835f06bc82783a5892e43ac4688c8f074906be0d78c4d226e30d20d7c08f0a6a21ec24b8581035d14d624b85811735125e3628e1f0d461a84ac543a5823a) (q (ReplayFast.packedGroup 6 0xebc8a442dda4360b74519d1f124310b7616e921f0e8a1ffc0f484558a5a488216ec45524360b74910445581ca138c08692090202400c085919f020e3d9c26992250a86289418c908f08aa28ca16ec10b233e134c9128a2501ca138c08692090202400c0838f670a860c64847874b0f2e1d1402e80cb02720abc1559217240e0b740f5818503124594091956c85bb043416e920886331d2c3cb87470ea61d1402e8ec11d86063c18c8a41145607b40f5833b238615f416b92070f3e4e7409c921a946748640658745244209c49c4910a945f21247b3462186de481a269c10d24120ac40838f6700ba0404801803b010e042c8cf80e523e248642698621243e110c7868745144a2042310d1f12432134c08692090562041c7b3805d0202400c01d80870216467c072845d145e1d743a98a330c42280602c89bb0be227d45004a378a52423a519c0871ece00ec3d88620945f042c8cf8a25837e070450cd165142e442a500c4170a521264515908e938b3abc949459f8e4622fa1b1c673261508ce170823306c516766d789c50f7913962cf85a10b3a13922cfc7b50b3e50724ebce8d13ae00da4f8c6fb24b5279e812822085fb08c416f888b112a1eec3e687f9054e471418993d105fa3e62476c6db0df91e36277878c8f5309fc6bf9507148d0c0e8c082310fa21efc18146ff84624812371c6c922a112ae25592e50496141482b912f14ea53e235ac0ef28a519f60648e888943555457543978d9a3d8c84840218042526a19ece691ca90a261be8a0505120c0482486b5072e0cf437084a08c57299c11d433d872e0df4180833c8c3b4fc4784458d8d8a16322d4c3810b51163638590cd12dd0a1e36d86fe81d334ec0748ded050e3644370858d23ca37122c6cc7b01d237b41438d9113fe19cc6728a5f0c3a1f42250c37d0dc50a1e67282871c4631ec1b2c2e1049e41348c040e998f60d940748e25050e388c67282e31f56389c39186d90cea171c7f28d9107461c721b2cce513ce03a663d836504ee03a4364817919ca2fdc30c92ad111622543dd87cd0ff246049de82531b2237142e78bf886cb33940748bf725621f0c44a92ac81d318ac710866b050e388c51b8a3302f219cc02d82770cfa19ec67282e301d2389c3918963070a0ecc3f887130fba0d94a3b8dc481d30b8c36686e912de1cf47c088a5115622bc3dd873f0ff20a8c357851501d212842c646e386023fbc34b462b8bbe009206dc0db11290a1e1438024883711bc47642878f5219cc69d828718f618c47138ce506af3f041ab930a850f34ec14386e30b961ea4345868313e20c041d3862b0836462c4fcc70f201d27c667287a90d06279e7128dc518f6144617089e6850f339463d89f113f2389c1438ded1a7608c46c891810fa21efc90282770db61cac37e82e10f521a2c3418e2513ce371469491851e090a1e6728c7b05c21b6c6c887a902f20ebc69d85110d9208c48c082870fa21f4c3e68dc50f7e1c2c3f886830442094c5fc49f999ca1ea433991bf1f8231ea4f8cce50f5219cc3188c7b1c4e46fc7e047a9a126389c69d8ce50f5244dc71047a99a7633944f8866b00b609dc4fc86e3076a31ec123823105c2481454087a90f7927e669d8ce51b2227e445287cd230231ea4fcd0931c4e3d3c6c849f3846a48143de933510ca471435889fa93e331ec4f880611bd927c617283af2126389c33b8ce51c4a34ec4f38f3d1b89279e1188daf2866297a25dd18b074612ea4e9c441135d1cee39d89d293ab3a047ae8445087e3d624e9cc7305c2337a4e8c32506991a7697285b687e714649a383f3206a1a7412847f3869e32145d587f2935f391c03a49ad95d22b544d68ad0934b1b0c983812f122d01e607780789343018c04684cb273d0ab6156826b1f0d261e09e867692f33e247c785631e7124f673e8db7049e327a496c6c91e1524a611b85c502b641cc87a87de92272c0413f8b3e9203033406583ac91f71844ab1488981d6343a268c22f07a3104404742718ee21ffc29c84d122c211ea137c2e105ca2bc2064c0c904de09c41358def0a623c7a138cf590a623c72137c3d104e209bcae443f787ee2a8a064c8890a6243fc0648f2291e73cc45b848e991ea15ba46fc8d9186e0b8c63648d985ca336a46bca892025226e7928ab88a774f8c29d43e995121242041c083020e0fa2161c2c312c52266567944115ad225e21f8f7e911337bc8f0488398d224b4619483195b22b745728ddb156520361668eb912c51fce8138efb088240aa38cd5630e31090e20882428fd341fc580433f8d720cfa3add21909a248823a0c6cf1f4d1bfe31886fe8e770b941718c3c8e132b3c1718ad68d0b1a1402d46b5ab0e34d41b9460d8dc2179c30640ab94723a74407830f0156038a355c0811fb510063358a5a84b335ac20040ab81560962028c05128591a063678d568c9b146431fc059235518be77395988c4f198447c461d8e7e4c2a30cd5932615183620a8523080a21b22d2c581149114f63418e8289fb08d49dc44d587122c121a0c9f3220608cc65841539aba4d74abb834101ba054a25fc60d130d12161a28acf046a2baa236d3891b0d11ae0ae8a2683930c041cb81c920a10fe62428ed887b71c1c3818b3c87532dc42bb8b6e867f1af4360833e874b0334336811f0156122425f438b8e82) (ReplayFast.packedGroup 6 0x5e261921a80170bcc8b240098202487406792210012165c90f800b2432488c22c88fb0872365c30a400b8202487491084ed0016486c06580cd019e040490e859b233e3edc80181092412005c14d82972386481c3cf805e802f032c06680cf020248742cd919f1f6e400c0818f670076017408492090b2e487c26382dd01ca22743aa88030e92115c421803f05b61e742c3842b0bee17c4231863c8017040490e859b233e042490480cb019a033c7db900302063d9c26382dd07c612740058d090eaa1d4440187fb03d2161423e400b8202487424e82dd019a0a6c14b91c3240e21f4322847f102a1d2417088428013040490e9221098e0b7400592190012400c026919f020604247b392090076005c90d849d0072117c16a8aa8802f040c7b3803b0212482402a8101243a131c16e80e5002e13d455488290f621d4c44e82970675005e084920902063d9c04380630202487426382dd01ca033c065849901ea481c1f790e50556124c3228017274a1edc3ae8a8d0396442c9c59164802f0a5c15583ef00c60a0c108820d002e470c48b8521018222240e581cf22ca04a488540c190061d2421384570a722a6403bd3df2215013602a808700c6040490e84c705ba039406781c500ee003c9cf875d104e019c9d284f51ece126424e810524364824026922308ce052a03bc0550202487426382dd01823d9c0829209055e0aac90b920700ee20ac414880310261d4c08d921b07c612740f4831b08fa14e48b2855f22160dbc0c1411b819a197c07a8a5d10fa470a07ac49907de2a4a03bc2dd0202487407284f5093212749118077243503060e28101243a131c16e80e5019e019c415884f09ea126424e921b0236439202ac101243a131c16e80e5244a015490481051ece030490d849d09ea019c41540c1a44a01549048109233e07140828f670202487426382dd01ca033c033882b109e13d42c584990abe4392033c2dd0e92212202ac1010d224872004c00b24324884080921d01fe4824004805500bf1a449124055a442486c1f180fd233e071407f920901f63d9c0318101243a131c16e80e5019e033402a92070556343c39c88030bee109c34792230a5a51f490f846300490156029921b01fa467c07f920901f63d9c080921d019a015401f887d0ace17c451a403f9ece1ec401f91c280ab0f8c04680630202487426382dd019e032c06687450ffe03d49fe8427242e17dc29c868f22161c5c32e8066801303f48cf81c501fe48240318101243a131c16e80e500121d143a787490ffe20bc687805f09ea1a4490383e109322a4c912400981fa467c0e280ff2412018c080921d098e0b74072805509ea1a4424c9223244a01dc9038d0f0012200c02f407795261cbc3078a88801303f48cf80fb1ece0b740048f0c80bf0b74080921d01fe48243489225098e039427a8499142203f48cf81c501f63d9c06780cb084e228429c85f722161cbc90388b310a2162c2af83fb09221b0c01986e102b1015607e919f01f63d9c080921d05ba039403b80ff2412033c15782b10556485c91292070cbe12cc24987171511002e910800b057e486c02a900301fe017c9044055a442002c15f921b05ba01543aa874900be48240828a2e80ab488400582bf24360fd406380c11ece04140819209233e0ac41559225240e2a4c32f8499263e297451591c3211e049c10e805481830afc90d80c10202487426382dd01ca105c3a2874f041620bc27a849902364baa20bc2dd10910afe080921d098e0b7420b882b0e920afc90480ff020a28bc80144579376210a20bc2dd0202487407284f5093a400c07f9209057f0ac415f400b82024874005900301fe482434882be80ef017441588270e92003c001807480bf040490e8691244a473c911400b8202487491084c705ba039406780870016442c02f81cf10221d94413885509ea126424e921b25d6157c2c4852f230a487a005c101243a488426380e5019e0334063800b233e040ca3a8f672412017403b83199b16285c8b242bfa44a0afc911407780760b74080921d01ca1d1403b869113760afc91240399ece00ec02e9209010e040490e84c705ba0394066849d08be13d45548297104e1ec49038d8b00724c948b2836f242d002e0438101243a488426382dd019a0c643fd800f00ba00040058f67020a482420b921b093a117c23f829b052e19148e1887d240d105e02e8f67260a116c911431985ba040490e80e50e8a209c27a849d24364c1422991d11ecd0b76080921d019e10f416e921f087e517490c42dd85ba033c8c242e98d22482216ec43d02023a1c71f414b87de2a4c2498417240e19142f8821123850406072810d0202042c08392092006467c7b3808700760174269922505ba052c03a897b238610f451282e9137634dc18c9219140217c42b587530c86481c25582ab2436132c3ae431989a648940869209020e3d9c080900305ba25ec4dd803b01ca01d421e88fa85bb134c91281071ece042c8cf81012006043490484e301ca0b7451282e9243e0c6451b42e98886488c15f921885bb042c8cf8a2509a64894083810d2412039416e82e90e923d9c02e91470cbe481c3ad8d0e86771e7c90342e9a60a0fd43a687c90e8e1d4c2699225020e3d9c085919f0202400c086920908ae140c27f89bf1526481c19d82e9030a))))) (q (q (q (ReplayFast.packedGroup 6 0x14b484d807480ef003c8478077243a003c847804100f2487c03d807f01423d9c3b488488143000493f921d00f2487c03d807f001e423c0209219026e1dbc41d92210a5a165c2a7407f887e057c90c407ba43a03b4007908f0082486c24e95b880f34874076800f211e01048ab8f6700f2486c9fa954880f3455c7b3921d01da003c8478041012e017c90c876913a501de08981151431017e22793048087044c467403f8f36003e02f921d007e4864294921f25ce3d9c221805f243a4b9c7b3800f1002400c01f921910921d2c41c8529243e010c2c884550a9d017e01f92190a52487c21f800f00861644000805f1ece03cc03b882b0e9220dc9118849088e154c80191c30dca02bc2f884070c8501de294921f087e01dc050900280bf4864294921f087e11540748467244500fe02b8001007e01e47b3403f807e47c490e403f80be400c1f6807b093a486c26e803e80f714a490f844510921d3c41780e70086164427a84c7244101e6229807e80ef003c400921d000202bc294921f008616440798445002d017e000944b001f003c80189c900bd019e9738f6680bf003c80181ab233e06948b281bf011206140218591243a03dc0f687950f321d2441780772432018c262945300be3d9c71f8079088e005c16d91c3199a482202fd21d00ee4864262800f200606ac8cf80430b22061407b800100be487c21f806680ef000403b927f1ecd01de00790030356467c0d29165037e010c2c88185243a03dc0f68799105e1e543a481b1000201b403b8079088e470c9f78f61002e33344df8451293d005e24c84b3002e13d203bc0a52439003e02181850b22003c7b38077233e01ec90e80a7014b111405240a781ce21243a592210f2e3e8203dc077233e003c7b3807b014b14a490f407b830a47c490c844310921d2c3cb8143244101de00781850086067c0fb81ff22ca01dc0e3807b0b62488490f824d0ee61dfc0c0855f0ac64b9490d407b9ece039c02e8087243a488c052807b098a130c90c921b08a24c12052d21d1ece039c3a887452a92212490d843d260a38fa03dc1c70ee21df440893812a8a0aa41c6831506aa0eb490b400f801e4b9c021805f03be16e2033c06700f6442a033c1c1085214c400a879080ab0aa407140158ffe1dc421380150291010e021921d0a52487c052805516ae010c90e852900ce487a02ac001088a015491140a5a44610f4294921f00864874203846708a23d9c90c80a120060b048cf85a308aa2dc2050c45510921d2c41c854f00cf165c910404380ce000402184d70a15010e05084611ece10f40338001089a4864294921f243648841f1852d066a010c8cf82c120050286282806780ce486420191012445010e221804280cf10442038529243e000401292230886015697a8f66809b110c2988043a136212201dcd330409003e9d7919e8017118c9114009a966442a000c001200603ec7b380ff2412488402a919f0202487416e80e500160024903400b80ba07142cd84c71166343c3cb874903e20b9403c40098002400c07d8f6700ba03fc904922100aa467c0e28101243a166c26380090d7e1aec36080e5019a08a4145813b06d6459490b8089076241c2000d22100aa467c080921d0b36131c16e80e5010e019c27a8829104e20b43a98797001607bc0518001008600ec00791c31ece4c8490482d7014d002e050908f00aa467c02680cb030a062400540a1820248749108055233e166c26382dd01ca01040c780672806028a033c04d020248740678499093a439490d4055a442002406780cb019a3edc08490032412028484780670f02029414b8055240e45940e582290516063408a9448814b019c3aa80cb019a033c7db900302063d9c01d804d020248740728d09014a486c24c90e480cf032c06680cf1f6e400c08180671ecd0286026922100120b1c8b281cb00ae028410f823a8143032c06680cf1f6e400c04381031ece00ec08492090202487491084c705ba03943d891c31086231414d874705620aac3a99225240e342405280f5243501362af89b7009a0614080921d2442131c00480cb025e0db40bd921706e2074490380a1200603ec07f80fd1ece48248cf88b30b360ec43cb8e4481430024026818506da485c09780cb02f60dc4903922103a2040490e84c701ca028490481051ece017403393c8814300240268185025e032c0bd8371240e022c1b69217057248840e882d3052e02847b38103233e063c060908e8143040490e9221098e002435f86bb0d820b74036805d007653144b887b1134a486a026c101243a4884263800905ba039402690030236467c08181091ece4824093812b221602840c0814b22c9028601d805d010e1e049c187490eae1d8442182d50141052e084920902063d9c16e8055117904ae09594b2824f488400481cb039e07448b2910b242e0ccca95411ba4420714080921d0b3603940f69221038a040490e859b098e1e12026c101243a4884263800901ca03ec07f80fd1ece48248cf805d009a230490b83b1055e07bc18c8790809b040490e922101fa467c2cd80ff241203ec16e80e5019e442c21487950f221d24138804d24321a44a548611244903060248a4480bf11944f4405580121afc35d86c1019a0a5c09d9206809b3d9c16e884900f2400c07f89be807f4c5c01cc4512445) (ReplayFast.packedGroup 6 0xd4c176840905be0a3c91d407580ea424c58c40758afe2adc2bb8b0f00c6544c03a85a913fe261c58940758aee2c3ca89841100ce2c4a039c6cf1619019e58686cf00bd018e585857d2a622c4202fcb070dd222ac39f88a510ee2c5c2e286770dc22bac956867300be194413b827f09762c1202fcb07162e1ba445288ab0e7e22bc3fc8aeb0e06400495687bb11de23ac2678647247a543428a92bf0d5e19e407681c30326514a02ec2e515a101561d1869680a71b2407c40478d9208c430c810f2595010e33a82e51dd500f6228935a80730bb411e803d0086011c029913700720b8c1708c4880a700f4021804700a608f4176835323ba0b9443d8ca880a721ec615404d8dd21b3c61b4047890a010e39d823d05da0d4c8ee803f95f62c4c1188ae2807b0bb411e8c770fd200e61a991dc80331ab48e240178f160056a9882d10b65003e13386df1d5900368db90c7277d002e2e888c68003002401c8000801300041f69317237200048f8921d244a502c1744001802e0024005919f001a075401f921b000252cc023801f025a08148b292210aea16c497e85631c7e15545aa40098016467c00681d5007e486c007908f030a00547b3803d002e0024023815722ca00642d89221243a38fc0e5856301e6150200cc00b233e00044d98208802f002c8cf800d03aa003c0ab833f0a550056005919f296e003690c910b002e0054006800f211e442c089803f243648641f184cb00c6002c8cf808d008607a400c877310261d4c440847f0abe1914910856322ca01340c281a12006010405180eb01521ccc904820d04fa3a14903404d8016467c0e9843d25b605f200cd2192216003c84781130031010e007908f02262014989801988f6488200ad10b243200fc90d800f211e3d9c01e8043003200540f440198086003c8478f67007a00348858113007e486c90c83e30996018c005919f011a38fc221921f24460dec9129221039e11ec00c87730ef60834409880908fe10b432282790cfe4e3c0788e852411010e8859219002f14e49104015900a2024989874f0172358a006d10b001a487424c9219002a400c91081cf0016467c00b8f67109a487c2988461001e423c01f921b0996018c0008d632722488ca6892090a122a1c26d9224802f00fc90d8017009a487a00bc00b0086467a00ad10b001a487424c803f24364864265800b233e003c8478801034245940e3801724124b9c7b3803d01e2005490f804388ba52fa00ac4430a6201d400a8744802f014ca9c83d2801b126401f921b00021274ac090028017003402190030016005c02e8e18802f4884006921d0b3603dc01f921b099a0714046801728a6061400680432006000405640178016017c02a8787244a0ac400b920880ab002c00680432006486402a8a511c7d015601f921b07c61d24401800d243a03dc007908f1f6201546518f6680bf0034021900300a6488490e859b01ee07140008ea4802f0aa400680432006014c00082bd242e0bd425e83c505e1002e00580392431002e21e800d0086400c910921d0b3603dc0e2803f243600041f1800b243e14b47d8880510061e5c415801721f90156910852d22ae487a006d221038a003c847805f001a442c02a901527224c4c3ca874b00ce0aa405d81eb075e4b9c7b3807700e5019e910800d22160154007908f0226019c21e803f243613340e2808d271e40c40779209226a3d9a02ac53914650036033843d00be00fc90d9221099a071404692e71ece0174077807b22ca02440ec922300aa487c8f8800d2432157c1f18f29030601e435a89a10b221614401842d0bee190437a88bf0a0901e604880010552038c26d9225057a0adc310921680ab03bc02e803f2436488426681c5011a00042cc807900aa1ad2006d1f124324b9c03d916503be003401f921b00ce4b9c7b380ef00ba10f402f9221099a071404686b50eba1644409888109321412006c12903b2024400780010552038c26d922505620af415b9209242e481ca56956f070200340dd407b9ece03bc007908f00ba017c01f921b244213340e2808d0ac637040a293830efa1d843c882a903d60ebc03bc2d9295a4822033c05f00ee4594048807b03b2019c01f921b244213340e2800f211e000402e803d01de01d43a2874b0ffe1fec09c8797055207b407184db09b2489490c83e303d247642c2867f090501ee910800f211e442c9738f67007a03bc03a874504e228ca03bd221007e486c007908f0ac6169c033405f801e423c0c2818f1002400a00bc185002e02ca021c00f211e063c03b4009801e423c0888113001100fe01f800f211e010c801805f243201ec90e807701da063c0c6919f22ca21347b38e3f135e1d14023910b04e24882023c1292965010e00084b32b0100fe910803f243a010c801847300fe12cc023407f9ece03cc03f4043808602948cf404388e6010c05092208087010c000927e8087003c3cd9219243e003c847921d00ee0614053910b2442165c26281cf0085029e9808a6125fd0296007908f031e1e6c03b40a19ece039c03fd21f2436003c8478f67007a01ec90e844500ea1d2c41c807f0b2e486c26e92190a5a153a03fd21f00f648742cb8f67088a131c007908f007a01d43a7882f09ea12649a390e480f700040a8922280f3003c847803d09ae136490d92190886)) (q (ReplayFast.packedGroup 6 0x26cc81e89dd01dd01ce49b860a80d3150c20880670a561ae49a388d308161c9c4b392f70fde18c49bb880d0be217b478783cf26b6542c3898e01079220c423b80c91585019e20a8543028204940918a1300ce1b644b385e71ab5019e20a8141024a00c4293840b0a8602d40338a7307e63e8c7458ce080cf102c20285430722125414883db00ce023c2f586c30eb21b2c4b74067972e030407689132021001e0038b130822002e00580071625002e0058b190db201a42fc932d00ce2c24282841d161a3034a8f8b1480cf17e4033406980162c6403486370c623dcc58a8ad107320e8c581800986962034127800880d317c4585800b163218dc58484eb0c6201a4039838500ea0e7440683a1073e2c545848ad10db22c3460684230f4648ac19c8281086101d65688b0701b601d2039cb0b00162c642f880690c6e2c242758631162a2b444b18673161a1b4c1098871111a1a641708aea80d318c458a8ad1049e2c0c034839d1ee501a65688631162a093c58182470c6e2c2436c88f1160e01d4446889510161fe498d8385161a303420a9377080a108c95b89eb08622c441a393750241019e36d8631265a18c45868b1108222c2c58490930d163f8458b86db11e205a4587832100c7172c4f18415080a298c90789b71f7608944eb913c80bb18c44764007800e2c64478806900ba3f7c0038557163101760038b190e461b6458880d32a9a2c440038b190e461b6458386c70a86018c0c2805d0ab22c2c20e8b09161a15f426a8067033216147518b0e80cf15f442b885910b6218c40e880b0e7e1794254844b24ba0f9a031c00716321b1c07b8b11156e2c1c6f5854309de276c37c8aea80bb01740318b15000e2c6458880d30e462c1c36393f300ce2c141bf8ab71bd6081c4e085430ab22c249ad8b0d13b6108c759406780ba018c58a800716322c440698b030e461b6417f954d0b86001c58c86c70ab22c24586819b0201018e0038fe11631017658b8b07000e2c6457582e31cc241b4568400780ce1b94039800700ba2c2c6b7811d1629001e5878705000e018c2bb8931161901ce09e904913fe2c543398ad10d9a429c29a8396800f1b9409e800700e5018e58886e511e2019c0318b0f14721c5417583a500e701745854067962e2c3456886cf1cda2baa031c06700c6229403940678dca2c2c1c3805c80c71b1c38288f10dc21c54067885f0e4a19b403184070806047498b853d1629017658c8b070932019c58a80a90d9a2c44276805c80cf019c588857d01f1017602e8f8081f3125c58c40678576019a054c6c701522c2457580f90db2156c6e88b0f1ba60d143828fbe81f302a45848b0b0d8e03e44538fa9161e15541f940f9a1222c62054cb07161657c4431888b00eb13ac02e869a80d32b4407c8b1500d219cc03a83491606185c437886313022baa03ac0a91eea2c22034c5df01522c2407c8b1500d22c2c3638f7512c60e64582838513fe2c0c36c8ad10782188c2f487d7162201d48a840f98152411458440a98bbe23c40548b1515a201a45858aeb05c2041458884ef0d36222c431906d162e0e4c7088d6f0fd502a62ef80f915d61b1c39186d902222c440548a771c220df455b8b050afe0e22054cb11162e02a41888b050afe088455b41118bbe372c58686d3022219b458b8675007e1802088cb0d08462c3c2fb843d181a177c39186d920f6296c5828e01156e057431e918881f301a4585407380e61ba2069c59101a62c5c07c857d0aee2c2c080d513161d03e62c88b070d8e2bac07c8101070a258c33992ee81f32bac58382e30e0a1c1c5878b051196081c6f582ed1d61034e58886e10d8e191438180d301f219cc4ff896300ea2c1c1c284a08203438c56840f996222c142e286c713662c1c07c924d1b5621fc43b87f911161abc57540f984fe2baa069cb11162e1c0c36385df04422adc2bf884b10ca00fcaac406780ce2c62034cb13093203e41be8069163204f4069918b13fe0a2411782770ce6160c58b406981f22b4458981c900d22c0a07cc03f01f223c40808b11020b155c7ef410196262c14383857d261903e65898499163204f4069822f214e2c548248b170b8a01cc96740f78ab22c22034c39912c619cc3938069162a4d441c98b0914762c5a034c6172a3657c2005c00b08162c2c55b8581161a1b3c37286c5161213ac3a08549114a22ac03491510e7e19cc582869b05a6017458389ff111d002e005840b1611002e58580f711561cfc4a98673001503de3a08b0c80172c2c27586e50d36017458380f7162e19d458a87270dbe1c6c1cc800a81ef10f40c288eb075e10046aa8b110dda02c62be80b081eb1b6499640f382de532a078c6b90d8214740a940ef965211e459140ed9ed22e5a075c9b3069d039e02c85f481cb3ffc804826d1e0103065b69139159902ee3d887f2807f121401f40b988062732056c20103f2360440780e281530c147a98146814f505c38e40a5a7824cdc0aa40a3813e1604254881f104221943c785e2809f1e8c02780a18d72122a03fc72720c901ee204808e80f315f445c4077849e0002031c57b1d562ada02fd18507f9002e79f8b0d16321b3c582870700be002c031896e8017174ca9e866d12b63c447418039076a0874005405f96322c1c5758b050e0e2c5c02f867704fe2c4c4b7806315a2) (q (ReplayFast.packedGroup 6 0x1fd4189830d0a2a1ab40c8870a8147035c4ae835c814309bc384408184ea4ef2027c2e51fe900ce11a96210dd500c670b83d0803718c4a4b40179b7e54e452d4015990253e2009c725006200541978013002e26dca81956706ce0e0a00bc013191e0052009c0150e4a419450680130d8200ca009c01b002a1b7cad4880f002e3e9450680312a06013c04084af0025013ea818015141a1c9483286df11ad006e00a85291995005674d80a300363f6c05084e3006256a40278a390dc2294c35580bd002a0e1446180e3020e14644db950313c626944e883310f622262027c04f1d72028a027c01b1fb63de402784690c81013e00d8fdb0e4a013c7ec80cb0496540a027c031069a028c339801b1fb602847bc85432b5202f4027830f1f6a038c08389bf15a62ba456c8f0715b5013e051801b1fb60054344804e814700c484980391c7200c4392871f2a621ae42b795290ada006c7ed80a100b6483a050c4d709b63d3203ec4150071013e35c8033a28e15b200dc01b1c721b84ad48033029e005a019c01b0e4a403c5f086e112160c244f1401b80363a6c0188038803700c4392801b02121dd47de401baa06006c392871f006254c435c856f2a52016c90780e1023205d40eb401b83be56a426f80330f161a3c247843b0036042c08180fd1d361c94458811f0ce600c41a6804f011e058c01885550c8226fc71e8882809f047c018834d0aaa099c7f187f2803756a400d802b1bea15ba019c4df019a005435c856f0d12037441280311f262e72018d5a90e4a243c4d9804f00fa07fc0fc8e97015a08047af8ed901c63dcc2d9871f042a1a2416282cb0d7215bca6688f5006200cc24984070822559c1f58639079235c4534407d809e243c3928fdb00fa028415a871f074225d40bd87af0a0600c4079952700b644ba050c0a300fa1ebc05089b31d3618ec38b84708147013c4ba8f73014203ac1ea40a185023f6a03ecfdb0e4a01f439a85b30e3e0b1408680a080fb3f6c02789b312ea043437b807d21260d3a03ed503009e25d43d788c31366243c38b85db13c6194c051404f9366243c39280e1019e037c03e8fdb09ae13e464884db009e3b6203ec725077a037c06789b3121e07fc1fc8ed90166135c26f84dd21923ecc38f86b911d20f041e18031003e14cc52b807d1ad606bc05d40a3a18e124a04fc09f0b0213ac4a284a90d5201e640f88650bc101ae32286c9170603b4289806a80e7150c2aa855900e62e2c03c840716da066442d873f17162c041838ae880f71b24003407980f201cc2ac8b790aaa2e2c2c28b831d4626dc0038b3f00f62e5c051857d16da10245c889291601028e03985590aaa2e2c03c8b790b0a2e0c0038ea3167e01ec5cb89b702b6244c4cb407b8e0e1b24a8184730a321f8c47c8b6c80f301cc2ac8555081601e4003950317221b1c7b687e900f635142448135172e0c4c38187ce80f72c0456686c716da42dc051407980e615645c180730ab215545c58b790b0a102c5c886c70a861c147b6939d080e42da03ac41116d901ce2a1855500e6102c5c28b71119a2294003846f15f101ce2a1807300ea01e420586ed00f6229445588af0f9a1cfc3fc8007277a21ec59c89dd061a2c9c356828915f62d24357893080f72dd40c38b7280f3150c376822f00f201ec03a8b8d0a86101c22e846316ce15f42768ee90eed01e6452886300ea15542a1840708ba118caf88b69170e3ba42be940480eb01cc20580750ba6150c34186df015201e417740a980e602a41c2820e8153001c89b86df00e6174c34182ef048e150c03a86cf0dce228c3ea88a5107e47d4576820f0dbe001c2e983a3066214fc4f1904f08e64ae456f4079848e001c36786e711461f54107838523ea2c9c8248b4904c62b8a03ac0730aaa150c36f807516c213b43da86ed11561cfc24f88de80eb35bc1d48b6f0e0a22e2039c54300e62ddc003807516c210245b981ad046a2b7203acb770e0601e2039c5430d9e1b9c45288ab11461f343ee887710e61cfc03980750162001c05485770afe1a4c34a84e709e6164c05a89df080e24245b48ac1220a394420785c70776146415584731102180c9f28573102a2064598815b0f421d9417d8a27071e0ab418640b58aaa15642a18b6b17022b2c6a289e7026a145c59e40a9800e15642a1807300ea155405440b18a86156403980750aaa02c42ac80730a8601d436786e7114a15542bb857f016a13941728ae70ab215542a186cf0dce229403980750aee15fc05a88ab0e7e22bc3fc86af0cea2bf205ac0070ce61f3405a867516d22dfc5a58ac91a8a27fc2d4813513ce04f47ce40b5800e1f345b58b81169a2b2c57f8d4513fe16a4237813513ce3e72058c00701533bcc49881350e0a1c0c5b58d45170101d636786e711561cfc2be84ed05263724339800700ea0ebc49886771e7a0f6a03ac57d114a1b8c03a8b81169a243c59e407591561cfc14988a50cea373449380b080e7150c36780730dce22ac39f82930ce615f436f849f0e4219dc1d183db21ed01ce367840b080e150c37388a510c62d9c5b580071e362b6a034cb8516722d9c2be847480cf150c393806725c221a420585ed12ce29ca033c5430822001c2058067268e14ac35c86bd00d247942a1872714e61a744698073011e4d5446a88dd045e17c42f98663013e) (ReplayFast.packedGroup 6 0x47e2a1811f268e04d40038ab10e62102c77b889e823f1b94539811f16f615e42038b64823f15f42a5854701d2101c5b0411d9d1210c433e854d106a1ffc0f481fc823718448494119858a0b0a08acf350145043e61a82e318d5043614e867d11e50426662813d1991027e78b852a80f71b6c9a7407980f22cdc06188ff020901e603d807907b6042455d857f01861c8c36c8649001217e459c80a300f22cf40848abb0afe043203cc0c300f2259c03980c300f2042455d857f0e461b6400484ef021e2ce4363809f0c922cc47c68ee91ade121ca388b33062e2cea087c00909de16440618fe116764d6c2088b330a0a547a03cc0791672043c2088b30821f030c03c8b390c6e002427785910932141408786fb1daa0452087c0c300f22ce431b8e87021d04560848abb018601e459c86370012164424c850509de18c459d857f0e461b643248b331d96108c76e410f8b22030c03c8b390c6e1264282800909de028c3188b3b02122aec39186d90e02128c596834916363b14127935b067901e60848abb0afe030c363810f0c6a2cec051811900f23e3408a40798b86540c2398079110904660878407166104561cd8fbe821f1b1c0848abb0afe030c39186d90012027c59886490012030c7c68d6f16664d6c59d854508463b8437d8ed2813f002436381091576027c577410d89fa001a084cb33021e0024277810d1676108c06187230db21c640848b3d00f6164408a8b310a0a15f476f8648822b2bbc004854509de030c7088b2d24ba223440592aa821f043459d8109167a030c0878b311c2210245968b3915de001c1718111846e24ca087c10d1676030c2fc8b3901462bbc4c08161060d04360848b3d1fc2030a084c109021a2cea084c0c302122ce48498673018618c43818591021e00242778411166214142be862e821f17e4061410981861c8c577810910c6222c08793510011043e277869b05c2028a086c10d166a15dc08781191671043e0868b3516661614289835f0aca00242048b30821b2ccc0618115021a043c0888b38821f00d447f810f16620e2c00480731415043e203810e822b105459c811508262cc208ccaef2196001a08ac38b081a0022089d0c90925043608680c3022317e4087c35f001104365778b3901861b642fb872315461b4c3228245021a001c11b90cb0afa181c59884070012180421191f70c8e4752086c4731672001c11b86751505042683680a2820f1b4450f40c3967e001c3628b330d9e030c59c810700261c9459a81090dc21ba44538fa91662043455d85a915de3504596410d967e041c0098b350d8a2ccc36786e9114e3e342bd884a821300c458d41079666030c59c8007167e0f441178b37089222943e6830d0d5a104470a8b308187030c59f40d980e61572061c007226e2bba055cb6f0af62b0a004c007004a00245af84d100122d7c05587d3115e176437440ab80122d7c4ee8b1f01562d749de830d165e1a9c1448b4101662bca02fd335114e262c186400981562d740bc8009000e1b2402f8b1f03922cbc17d8af3004a173433580a32a2e08c48e282e1070211d43e88abf0f7e163c2bd920516a2030c5aa405f862a0024003872b01562d740518af306ca08c48c082e116b61f4436d87bf053e09dc012866b0c621a1402f86fc801303640558b5d1fc22d6c18a8009014503660038b41163e2bcc06c80a313f22cbc52f8d150fa20e1439f836312c503660558b5d004a1c8c06c40ab81562c7c08380a315e64c2c44587cd2302001a055c10701462bcc17080ab02f24c2c44587bb0f9a21dc012810916b618c42fd8b4105da3b3c97780070462471417e82a70d6236b2084caf301464c2c44a87f9111621dc3dd80ab02f20c147288b2f04ee07241808b4121620e141b9800706fe1b2455f825325dd041e9b680ab96be05e430f8025020e19145af890702122d542bb857916ae2d4439285a9173a46c45a0867701562bcc597901916b504260098b570afa10445a8410796be2afc0038025020e15fc2bd8b5700262d52083c179020713442c64045808a19c202bc0570492050487885e70ba903f66df81ff1392059a051c0f90202028c56d857d0af22b8474d8ade8147040436c88e301fa040436c872301f2001c0318ae315c215fc2bb8ab315be167c56a8acf007e544c17d8ae70b8a43d43ef887901450406574800700c62b8c01f887a81f3018c5718007007e4272031c40b00c6040457486c515ba2b644d48741114e004c3928adf0e0a3ea456d80f923620d6445c40f982022ba456c89a915ba1b3c07c410180c61b6447180fd8aae182a031cadd01fa1c8c36c85f915b22b8427780070d92238c20f8adf064204047f08631077a018a080c0fd0bf21b6456c8ae109de001c3648723083e2b7c572871908460d7c573951315b6141476f862681fb310c574800715c20f44117841119ea2b6a07ccae909a226b207bc03f277903d620c89c481e71adc1a140ef8bae0972075cfbb0265024e04988e481b71ae439040d78d820a32024c0491d41034e1e38fe8819f14dc42940c98512095a05ec63101e902ee1bf8372816b0e04a8b40b38dd2229445587bb0e7e02c6958810f255902b632683d0815302a411b82e3054e1b240568313031e06549da40ad8fa61f3438587f103261452054c2370d921ef43e187bf266a)))) (q (q (ReplayFast.packedGroup 6 0x15e00388e700ae017436c899d11ed017602e857f032e44cc47e82a10fbe4cd48c088e080bb021c02e89470392250c181893880bb0a8417d87df266a471449c405791ce1c9c0448087070226cc38981970afa24342d4859f14ee01e449288f70f5224ba024c1970e2501161188988806b0dfc950803480771b9401c4035881a147c0ba80931f760de2014cf211f75009e7e986928047001c3ed80788043275419e826b04da3a2444b8430803b35442b88376802f19944be8666802307d4014400d801a1cac4b38011002b17b497040118fde0044395801500f6203200ac7ef0022019c82b801680234bdc25687ef25ee004403380270e5601ec006805d002a259c378801d0f0644bc1c080230d8225a47dc83ed26ee008405180a50cfa0efc7b940239ab60fc419681ba802b009c033872b00ba00540114027a5ee259c9bb86f1004200343f780110702029400a806701461cac01e867d25c20f341df85ed22b2080c27b813f0a4e0ffc505957b1aa2008e01f800700f210840344021801a0e04395823d0be61c4a006c00d2802003439591d3293a14aa006c0a300224bdc39587ef12ce1b647b9909323ca029c1df8419001a4ddc33e400d89c218440064017901a3604130401590d24bdc0118015002e019c05180110e561fbc53088b10b7642f41e681f90042062a011c86925ee005c00887ef00ce028c3958a61136e22c42dd90bd07820f341e4802106b61ae4360851b0dfa257c1ba83270c7a142426d804480433a1c62d805d1d22142407082670cfa35ac9f4803b00c9005e2fc823d0e56008c0b880350e56008c2df85030fde211403380a30dfa1ae4295840d0042009c00b80ae8043047c0108264804f009c08b80e4806b1cac01185bf00920ce403240238bf24bdc1e483cd0fde1cac00880ab108a019c05180b9016a008c06680351ec2099c13280e1044e19c49a38056819b1cac7cd40358fde4bdc00880a30e5602ac1e680b5047a19f2011c035004627d413292fd0cf902d61f68845016902e60ff92f7079a1fbc39580110156211405180490492008445d82650cfa3cd48808a60816b10ec27d8a6080cf001c05a87ef25ee019c25b907b0ac2041205ac0670e5616da055d42f0b75027e36c83f680cf1044033809f1176101c01f8009004202acad48519016902ae97b800900421fbc05585610a4e02d697b8e8700221fbc9e080a30e5602e409280b513aa12dc1e7867d04c203349f040b5a6b61b6c30a86fc81570084395837d27e63ddc06b89691489027e2038e870e5614ac8e98411047a027c83d8009007e18f4081811b13a9027e2088011268e019c03c803f277a1f443e58867107a17945638b8514d62df2033c72b070222fc033850f097a4b82033c067026a1cac45f8381286e3844051803f1ee21f4403c88670bca2bec2888b8e80cf04d43958381286e384405187ef0b7a0c4c3e88867164e5564594403387021caca1b401181461fbc0038011046a2c8417c85008023004439586db0dfa18c45b940118fde00cc00885f90065004621e800716422dd40088b7280af3ae495d87c6807717bc31e4033800e00cc3f78b2100762a6c3e8886716ea093c80f8b73101a4bdc033909524721bc4208805680772dd43f78b21049e00cc56181351d0e4d6c085803b100202ac803818f031a468c8b581d3013d02ae95d891d12fe35cc57a403ba5ee00cc0748ac3026a3a1c5ba87ef1642093c37280ab0216037405a83c1285e43740938f491ac61dec41d85510b2200ea093d2f70fde099c725806509ee42f2085c7ef01d2203419e40b581d22b0c74380dd100202d206ec0e9026a3a1c3f786e52a56027c06e80df037a099c7a48d630ef620eca588550816b04d43c98f3281574d1c06680cb04ce0cf4400810b0ed64b0c295403392ce02ac3f78b750c62001c590803316e502ae05587ef0169047e1668cd6816b2c841b28af48023093c17c86d50b8608d44fd886110d61f543f687ad063e0c8c301860504e6073415e867b05ce0042055c9670bee02ac31b8d570fde347c1198cae815718f42f680b480ef02ac03b4103896e1412055c2cd12fe0f5a005c11f0e06049c055800b113e0f44117858d1bf5002e08f8703024e02ac00580091a92040c003400b8016101c08f8703024e02ac2a1812b035e25bc3678c7f1cca29bc4a7412b845e1634340896e8017101c08f870301560f44117858d0015047e093811f01562e045c7870507a208bc094c58d162d049e0558496823f1b9408f840b024e004c44f41278a864d1c4db8123026a049c4e1886b0fa6004c1288dfb02ea1f6c7ea412780261cc208fc01314e502ae08f80130252049c055857916d644845b04129824e101c14a8008824f049c20384111b35049e055857911ba102c055857916cd02ae055825521b62e02055c11f0156049c5be82550dd222ac39f88a50f76102c46e83d1045e17cc52d9355168a4c547a592be824f101c20880250a923962055c12b0bbe049c05586cf0a921ba44528863025a04bcaac822f025206ba097cd31080e3002096c5490af604b469884071c5904b62bd86cf0dd2229443185492ab208bc0d7840716a902ae09380aa8257049c095812d1822304c2bc8411180904b62c0857b1c86104472c412b824e1524095816508162eca095c4110253101c01241278026) (q (ReplayFast.packedGroup 6 0x15f47964067802603649a3403580ce2db40098b8b0afa0ebc00385df00ae146404280d90a5604d479680c3006a3f12042c01301b22b340338b6d00262e2c2be8007268e04d43c480c10339019e003806700f22c04a8981b9172d019e009806713ce3db2033c01301b214642ef8937080e100c4b480c5143a2e5a032c23115d1015e5c886c7172e2e2c5b6857d0e061c2c3e9805596da2e2c2be8b9716f203640358519268e26dc4b48135024605040ba8022809318b4468823e800b1c4425e81f28007001c0018049114a1ba402a800500ae1a9c043808b09a20532002c00505c6015202bc0550006012445286e90d9e29b489b89ce80ab000c02488a50dd21b3c4d540498f760014043808b2a1a239a022d18b0e1e0cba015c5cb0dc20384346825f19b23cac31983a680531c0c42f40058006001401486d10d9e27ba014c00300521ba2002c0030052001401590490dd21b341b04029800a00a4001813d114a21dc3ee80890116011472889df06c219cc02489fd136a35fc39386df1442283a024c00309a21f343dd80550092266202ac08701160a92022c003027a22943dd80870116011455289b909a20a92022c003027a01144da899907a222943e6822f0093420c4ca4045800604f445287bb010e022c15182a505c208bc4c6807f204500a600288a50f76021c0458045009225b40148994809322943ee82a111561cfc02489ff0ce625cc985899a80930a244ff867313224c2c4dc404590ee41744ef4005938e267c043808b008a22943dd80050549011600186e90d9e288a015c00b0dd9000e0228003120500a617082a28007239c47080030462001a001c003000e1b241718087011654343df87f507721ef499a814d06261ab40c8802a8007000c49f893500ca1b240228003129624ec49a89590052255428c87230092065c3898383011a021c045950d00561f04381882312c21f144a884891d7e0da47634049800601144a589591276021c0458057080e2534a8687c3112a4972014c0450006252c4ac893b0aee021c045950d010a20f43dc4003800601543dc883d00ce2a2c9d6804914360dfc4de8029008a28c4042857914ca1c945ce84c1154d02163828089011a00ac34f856880cf004c0144055800626f40228a95146100a600189bd000627940018a9f00522a2c2bb8705008a28c4364802b810e022c50340298006022404589e50052286c77e8231132500a600180291196280a014c00313ca000c4de8003008a28c4043808b00ce01543e84003808a019400180290e46167c0428a7d112600aa042c0030b3e1c8c04285770055021652c85790057065c7554029800605d4110851f06fe021436c87230e26195c01489e2800b08c44bb4003810a022404586d90e46024c86480031ee6424c74c822d014a45d4002890101a200ac8a680a71f9a085a053c8070112022c3298817124645cc8b6859b14520b8c4d8400587560012052c65f0489001604280e3062a0224045880722de3edc07d80ff06560ca4454400381261c8c36c8003048a197c84940038126029400186d9010e022c7b990931d32076c33983ad07ca403419286c30b82196c4738079125e001c50480f88007029c04980a50e46061405b8003010e022c38981a7034600147f88f73202e1654419900d04323f3a053c093014a432436c8085010e022c7b990931d32076c32983ad07ca07ec0b9900d064a2a2408984130a0e1a3a052d0c90e4606a438984b5104a194c84940938e461b640c280b70006023404580931ee6029c0d481a50342076c38981971bfa11b454789c92232427c05291a6814f424c0468089011645c47b99331043a457c115895b22d21c8c36c824501264b5c8c7831d124645548bc826b22fa029c8c685991311029e044808d0df64642052d24b0b4220ca049cf730e461b64043808d011640441228db9266208a481d8fe120520fdc10c903305da3f5c29c902111b2260a034c6c9271901962ab80851fbd01563df950c808b011402a805d8aae003202ac05512ca26f402e8aaf008a01a4044833713ca286c032907280d30174557805512ca0114396871113ca065c2c08a65286e26f40348aa680bb279402a8965137a024c02e837d14360a84032c7e10f7e20840324093832e19b42c08a6480bb4ba4022405580aa26f402e8aaf13262794043808b0462024c3dc82a4812702249d690730732286a034c087011653ac5218a4680bb264c4de804508022a9c04589f313c901564f280450e6a0b4c043808b00aa286c15087e10f7e0a8c4de4055808a079439a838100ba280c37085cf06020154144822301a501760228a9d03c9012615089e4808b0114024805d1516023403492b914f101a6024804500ba1c9c5458577032e279442387e50542542c50d4067a302264a02ec089123215dc0cb805d12224f5442387e5054241ec47e405d801a150c0468559139e1e344e54045953e0224045800700ba072459b8efd008a26c202ec9f71312001c04383031361015e2bf857d12a1012648f805713ca012450d82a10fc21efc410805d12ca26f4032c08d010e022c5238aa71ff21044532405d93ca012450d82a10fc21efc043808b00ba2a9c52389bc80bb0e0439385a90e2629942be819680931c9c1be83991b4601244b2817513b216ac1bb871b0cbe18a2024c57f0091) (ReplayFast.packedGroup 6 0xfa203fc6ed001601343748e650d9a1b3c1e8807f19f1029e02686ed113e029624d86ec809b177c02686e90d9e1bb400586cd1ab2412401d404da09e44dc0264097872a000e1ee8002811b08f40d7407f845e017c44687bd0dca19ac2e680690162025c04693dd0816039c320807f0d0631c4a1d896b1e85025e370864d08223e8a034c35700be19cc3de8068811b025c04686e10a9613bc04986ed25e20b8c455873f0d2619cc4ff80a50e0e318c1d18026814b13bc2a586ed11561cfc349867313fe024c97888b90afa15dc087951300d5025e370808d0a9613bc04986ed25e20b8c455873f0d2619cc4ff8c750e0622e42bb80ad00d5024e2a59392811b0f44370822f010615dc32680668107163435086ad2755000e001876280d301a402d407185c22ab2037c08b16fa02f402e8feb00ce10f460682cf168a2dbc5bf842305da019c56f82e5000e1b2448d8a390b221c8c36c843d011a497c764854302421044041911d16c63dec2d282b300de01c44198415080a179c85089eb1ab502364f8925e8117001c57b808b168a0b8c237841b0fe23be2045c00d0aae2dec04582e115bd022e03384ef0d3611bc445408985c632c2043c00d1381021617d8de6805b0e64016406984ee1bfa033c06900ce002403ac40b007101a6003806700d238bc01280751b8e134417d830d0fa622bc12a86e880eb00940338e2f02f21c9c3d2839906fa26cc6c9810710961c4c337866b011e0594016822080d3102c034402d86fa100439a81ff250200b4315406980d2341c64f8e7905c227cc13b846f0f4e2a0412380751b6e24f479d8e7f0d0610bc7a0407593e609dc5028de105f61444ade8e7f20922e52034c069068221ea034cc991a0208c41ab89dd0ce627fc6d9406780121c8c2fc855926a200340338d2f189e0b9403440678ab20034033806ba62a4b4c66e40678ab200345a285f90e464d442ac800d00ce39840358d031cea08c42f2406b8ab239842fc872326a20034033901f16f9019e0338c3880d30a147308d2e80cf326464d811118dd01964ab83b70532477202bc1dd003d0156856871e803f1b64370834f0e4e0f5c38f82c507b100760bf817d003e0072023c0570cc2013c5c5805516da011c5cb8703000e1b2447c4057808e2e5c0278b8b00aa2db42be800700d62de2027c04f00aa0304023801301da2db45668581172e1c0c00380570816002427580690949015e0238055009e004c06080ed16da2b342c08b9717221fa42e28948809f004c023805501da1ff402b8035169e07fc1c08b6d081600248f6881b107a013c0ad81b50a5203f202bc01300ae04d40238035169e07fc1c0805516da1ff40768065036e025c253881f266a406c0114065808e2e445cb815b009e3df4420404f808e01545c18b6d009e2e5a02bc035169e0e040ff81b502b6398c04b805516f2004c0238b9716da2e0c3fe80ed0a26129ca8292c680ab011c5cb800708222e4402a807903722c0202ac047172e10445c885c516f2101c0048035169e1fa42f188610fda193c2928b94809f56945bc4047808e2b340278b9100aa160403a4055809e2e44023800700aa01e438386c9081610440048b6d01822482023c04f172200d45a780470b522db2023c035169e013c5c884011716001c02a80790e0e19ac364804709da23e47f9959880ab00d45a7800705122cac580807f00ad013e01a8b4f000e013c03c82fb00aa41245ca95bd020101560038b2b1602015402bcb9506ca2ba202ac03500fe2d3a027c035169e1c9c2ef800707320a2459582f90fd2569c3598b94808f00d45a785810afa2b3452d8b8a806b011c5cb803517061c14003804f1722015458087e905c602a42ce8acd02da030a02ac04f1722011c5cb8035000e1ff402b80ed10ea19cc33a872513da2e52027c047172e001c580804f00f21444574404f96020b8c01a8b830e0a001c1d786c9009e2db402a80650e163dac49692cb0ff21f0c3e9838504ee1454153830d031e0212032c035170615dc2bd8b8b02d62b3202ac065000d013e580800700ca001c1d786c9006a2e0c38285791ed60e1438587c31f524cd4171830d2562163c0434047809e2e5403380070d9200d45c187fd0e0a011c5c887e91f7d011e574803500ce1ff40038b830e0a0b940238b00809f00d403387fd000e1b245c1870516da217c4458055172202243198101009e0022044c03500ce001c36487fd17061c145b6870b0f8601545c8808910be222c7d49335126e2324117810121060b947fa8b2b16be03bc12c40899fee4bac464947d045e09dc9588b0080ab001c01a80670ffa2e0c3828054810f09dc042cacd05ee02ea033c067010a0e1403c800705f600d45c18b0108222e443f485c908ea2e542bb87790481021603c800716020b8c1d987f10f9a4ef420887e880cf019c043866d06fe00d45c180850aee50ec5c54085806a02145c14087806a2e0c566857b0e0a001c1d7808717222c0407c8c77008d021e01a8b83159a15ec042c705000e01562408ae8806b015401a806788222e4202ac0131716001c3648b6d0afa019c5cb87030e161f4c0098055000d019e03380c3006a2e4458085cd002624dc20a82e3080a3eec4f180d921da019c0618013075e001c37085ab16563d6c7894067806a2e440098b8b000e019c09a841116da))) (q (ReplayFast.packedGroup 6 0x6621e806680070064001806f009d006600c8177009a2294372800700d2040200cc007158a2df403086c5003206bc117801b009a229445788a70f9a1fe4189830d0d5a096c02280831bc637da00dc019035e08bc0188bd701050066001806100320e0c5ce401984aa01841aa8b45122a2bdc17186e900623e0430d873d115e132415e87f90772078c0f080968007000c0308b4480072dec0018bcf1aa6019c277854501121db2001c00316f62b142bf81e700ce13bc01a801900361db417282e31871006e277854519263e5417287f50e7e4db434c401989de079c2bf86c91b0a009c81b4003803600ec0018c97000e00648c08cfe8033018470187d10f9a1cfc3f8931b070a258c33992ad19fd000e030801b011600647028c6f1a5e00ec00194970c62381c1b28cdc8033006403381e709de0184035941c8077006c00c800300c234846c48db118ba3e543f887f500d21cfc6d985f900124974660401b8032000c030801b007636243af8db11b6e1a947ca403b8086018401d8031000d010e00d80610032382c6b28e7303ce029468340278a8a397200dc019000601840138d2f1c16006c6c4402780ce009c3af8db11b6e079c01ac4ef0a963bfa013c06700c2001c013803b1ce6079c27792592839009e0188c9e8033000c0308bcf17b6006460f801b806200ea00cc00317b62e8400c8bcf1fc2306c1b28bb8803301845f78ba117b630740218c1b0116006c60c40038006006432a80348033019c1d180611c16380c5f8896309de19cc6378019111601ac34c401980c234bc36487cd19ba0064038400387460d5403b8067009a22b442e80610006337467f85ad1771000e03386e1009a22ac39f8003004e380a001c067009a22bc3fc88ab0e7e0c54001407780ce013445787f911561cfc18a806117e21d9c001d2bf255a1454778925d099213c415e81c3072a29ec0014069846a3eb2032c02b14790186008800d0aae2dec0038ac50db215fc07c86c9212647943398f8d0c322bda02bc5f700ed01562ab822080a308c40344049801600ea013c4ef004d00de0158d02805b02cc6584025801619da00fc0a3083a3e2c928401d92ae019476b901c8023011c005c025003a004400f8727011e00b4024800b0cd6173433189e101a24c1c7e38a848017004404780370016004400f802d20d60124047822f0e4e014404290f680a323447e88bd880930e7400e95a0806f17cc2ed402da3ca007601b805100220094047801d0dbe007c1c08401005a299c49582c9142900de0088025011e4d640088025011e1b8436f86bb003e016402b8061150a24ac0bf81570016023c02c840b211208bc35b86e5009204d473880370be6086c1a780550001018600880250fce023a02bd3dd1a5101460088025011e17cc0284037813205fc738803680a3007437081f90022009404781ff00a21b7c35b801f0dca35ac48e834f02fa000420580558dca0d3c32080e7230640bc0a090af031a226c03140258822004200ec0110dbe007400f902326b200943f3841115090096008801d0dbe1aec393837d0732284c8118d6b0c3a015a00ec00b0d96007487b86e10dbe007c38287031b7a4f6c91b8e7b06ca327200ec6df0022007c3938243082217cc970827a802308e44d9813d0022009400f9435003a04d402a401d802200741c080250bb608843728407097a15742874055801622e48878ef52221009600e83810e4e4fcc11c4011803a224411c8011004a0e7c18789a6804b1b9400e89b317d9004639383a127e2004200ec01d080e08e200ec06100fe26cc09e8c65004a007c36286e91156229c4398055003a309c60c8c130c9e3ea461486871815007603f805500c226cc09e8c650dd222941cc837d0f76007c36282390d0e50d4495862910be00742bd82771932357c37f8d0080ab007c4d9813d00c2319402a86e880ff1b942ae89b3027a3e142da80a880c3018402688a50f9a007c06486e500fd0186292801f027a018434194350ce6023405380ad0156236a056c985165102ae362827f1b561a8c00590f6814f1b944c28108811b007c09e8d430da2002c3738055914a01e456386c51e8a2df200fc01f0e4e015404680ab019624140538238815702acad487271d1e250438f86b919fa375a055c48d131e16ba046c0a70e4e015400f808d0e3a0e844828607035d023602a80a70d721f8c0464055814e1c9c02a80ab0ce24b82055c0550e4e4b8428c84b10ad90156053808d003e26cc09e80a7116a004c28c856f02b615b423980ab0ce601546c08bff00161b9c87b88a5191633b467587dd10ee35fc688864a815726cc09e80a70026007c45a87270e3e27b463f800b070a393c3738c8b0c4a33aa02ac5190e4e015400f83a10ade545400986e51a890156197871d0d1e1ae402a401f87320df400f95a0810b1b1435186cb0d9e1b4471a81291af2021465f40a98dca1eaa053c3d100b21c9c05393470be64b8444340a78dca004c06c40a5a302548c9e8407f800e03dc061402b814a00ac1e840459b9e020a015c30100fe0e8c015887d00890296003804d114a1f341e8822f277a1b94061407f8d060c041d180db24c1013637486ed0d961b3c366800b009a01fc6ac8d570152029203fc6e90dda002c36586e5014e01fc824803901531de4407801308221a0c4d180cf0662) (q (ReplayFast.packedGroup 6 0x13401d8017002a028c29185fd003a1ec2026c017008a017c309852320c20132006c01700e6141420e800c800b001400b406782624cfa032c325008d00e619480468003000401c400b8232002a031c11b00150086010800a80c301ec005405f8002525c005405d800214ea02dc00104dd0166406800a80af195400540559dde002a029cfe100150146849800a809f259c005404d92c6002a025c7230015012636e800a808b1b6c005404380022af201ac001168d00ce318800a805b00041a540298df6002a00ec00105d900660008b42802f4bdc0054015a6ee003e994800a801b00040508d12800b155c005400180160014006855900021bec37983490a461cac6c0800f0c7e00541df871c802b3a1c08a40058016003429180010de618fc3958349002e156474386fb022a002c006852300021bcc3958349002e156474386fb079e028c21280148003002c0068001000a234c20888010ab2294400c801d0c790006000801d8016007404e400180160034000855900ba00cc00fc63d047a00fc8f940018016003429185591d0e0064377801d007a18f42f38405082a1b0c00089eb0122025400480288003002c00685591d0e006400e863d08221bbc291805d116e007c005800d0ab23a1c00c86ef0a46007445b80010c7a179c36184f720f614a400293f1079644f436b889b01450066005800d0ab202749ad802c800b002c1c095170016003429485230702156402e872b0086026c02286f3003200142e594370cd6298c01a927d04421b0c9a985ff06150016005800d008a012425680048093002c00c800d008a1bcc021809b0a52148c1c08559225e415c33885d324fa1b0c782830b260a0fb48dc83710cd10066023800b001a011437985230086026c45b8559070237e41df83c1000a028c79a85f30031011e7b9800a808b002c0068559008602749ad838100ba37e4081802d805a49e2021c00b003a00342ac84f68077002c36d863114c500e693c89bf1cce00b201bc00b001a0bb4051800b001a081c08640138026002a014c0910075007602e8635005200342198a910e561bec36d863126ee08f401b83df07020df41ea8d330a52148c25584b900862a3ca6587b1003a1b5c5cc403786f63cfa014c6350db600a447d8f3e8053003431a863100ba1bec9bb823d006e00a401c8f54805300a46504037847a00da021d055086900de01f91ee801300dc4bc800924ee45ec2b19270805b00b47c840418dc221b201dc095004900de01b927a807300248f54037a506158c8bf40358db648fc78c85cb1e0a03d438691d30d8500ce2058a4c80630044295402da50a002622080088057110c004402989de0022013c55f0fb1000e2b78002804b15d400140218e46027a00bd35304d1002e005804680231464001400b80421b9400580110dc2009401c866b0b9a0f44208935927ba193400b402580161b9403e40118dca002c03a80108043012401283d10dc2002c372802b06a603c431f401b936e000a00cc05928b5005679a94a70e39004e2ab808712ce004c08d803c8027004c36c87290e39004e05192f712ce006400682ed284a0ca49bb8015087a004c39486e50b221a7408e4019a5ee0ca44b39425070a0054006800926ee0bb405180210cfa138c5a1944115e90056a00896680230054025800b0092101400a805900220124012866b004e17740248015003200942e6866b002200a43728351003642fc33585f1043a3ebc32c802d02ae03aca1d402d8012037c8d08e4c8053009ca4e8014802300640138015045e00a4612801080530124004854b000e00c45924011802a08bc00840278092009400c80150dca002401384010a0a17c4025834f146a4c1471e40278092009400c80150dca009c2828351001210142f88029043a012c51a805b1c7a137c98b4029882a08ea013c049004a006400a8405082a08ec02480150cd6173410e801b8026005a00cc411009100561e8804880231fdc003400380362d14008800301162df2001c011001a028c00a802700522dec2be8019001213a40038b230932000c28286fb1dd2014c57b400380221cac0018381002a015c1438b7e805301740084027802200342ab80110e56000c01388bf16c5009e5b18011000600cc70880110116357c6ee8c991cee144468040158022000c014872b013600540138b7c80532d1400dc01b000d009e045801080370ebc0088af70116006c59189c105c6009c5c08fe116fe0d94051402780222bdc00186450e86015403c401b8036018c64c401b8036019c11882e300062dec92e888b0f761f3414f8a5f04ee173c03c401b80de00460088039000e006c008802700ce01ac0018047002219dc02688a50f9a4ef401688ab0e7e1b140c2869b1f56024c27584f1006e1f343dd82a700520c4c0208736805b011c0088677009a22bc3fc88a50f76000c7048d051bbe3bc4958837f06025492013c4d1008d006e023801b004e00b462e8031189d00b6023801b002200b46c48f4f114a1f340088d2f23023372016c047004e006c1e8822f006a1b444ee802c806b011c1e8822f1a42017c3de888d01623302013c0110071006e57b80110072011c02688ab0e7e22943dd80270036023c11780b08037011c008801b004f004401c80471a5e0144637401b80720134455873f114a1eec058822f00c9) (ReplayFast.packedGroup 4 0x1402b80790146001c004804b000201840278033001e007402d823d007e020402a806d0056018c218400180ae01e405180070002000c0078009009e00c4295851d008e00f40069377070a0eac013800b280219f400c8d1515e90006004804f26ee011c003805700f20bec051838500060024000822f061a1f2c3e693ad0fe20054235803080030004023832500420cac009800f001200da001c057026a001c03c80230f9a1fc40088017008e0e14516815b0005005e02380070146004c00b401180ae008c3e687f1000e01e405180130022011c00bc385263600d42bb8f2c802b4c6c021400f80720002006c0010656011a004c001001a455c0518029008e00041948008801b000402485230bfa019451f400b8026017400593690365002600e8f34800b00b4000c01700e6003c0008017000a183400280130002012400b8523003e1ecc0048a17004a019c00a80bf0019002600f80090d160142004c0130012100c00640158026104c0064009802e46140008005003e004c00a8523001e006c0288053042e0024304850508260102002c013002e02440178095018e03542868523002a4c5c0024025801e000407984bf0001001600480248003005401d800500b2005c039800d080610dc0519005000100ee00b8073008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38225 : (runProg 6 (evenMask 217) (s38225,get4 s38225 0) p38225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h98 h106 h107 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z6959,(R u1 Z3 1)⟩,⟨Z804,Z4356,(R Z7561 u111 111),Z804⟩,⟨(R u98 Z1741 98),Z4998,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2634 u52 52),(R Z5623 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3822,(R Z7079 u111 111),(R (R Z191 u76 76) u84 84)⟩,⟨Z1044,Z4626,(R Z7759 u28 28),Z1044⟩,⟨Z1895,(R Z5132 u84 84),Z1895,Z1895⟩,⟨(R Z2851 u63 63),Z5839,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3998 u12 12) u76 76),Z7208,(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z4782 u12 12) u76 76) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R Z5286 u86 86),Z2071,Z2071⟩,⟨(R Z3120 u122 122),(R Z6729 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z650,(R (R Z4154 u84 84) u107 107),(R (R Z7359 u28 28) u111 111),Z650⟩,⟨(R u126 Z1542 126),(R (R Z4879 u12 12) u76 76),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2368 62),Z5427,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,Z6835,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3675,Z6986,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4434 u107 107),(R (R Z7594 u28 28) u111 111),(R u65 Z847 65)⟩,⟨Z1771,Z5036,Z1771,Z1771⟩,⟨Z2658,(R Z5674 u107 107),Z2658,Z2658⟩⟩,⟨⟨Z268,Z3854,Z7121,Z268⟩,⟨(R Z1099 u54 54),Z4668,(R Z7837 u111 111),(R Z1099 u54 54)⟩,⟨Z1939,(R Z5172 u84 84),Z1939,Z1939⟩,⟨(R u57 Z2938 57),Z6047,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4024 u12 12) u76 76),Z7244,(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5319 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6752,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z680,(R Z4206 u86 86),Z7416,Z680⟩,⟨(R u127 Z1589 127),(R Z4913 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2469,Z5460,Z2469,Z2469⟩,⟨Z3501,(R Z6878 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z7031 u111 111),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4494,Z7639,(R (R Z914 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5069 u84 84) u86 86),Z1825,Z1825⟩,⟨(R (R Z2717 u84 84) u120 120),Z5703,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z3879,(R Z7156 u52 52),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z4740 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R Z5214 u86 86),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6409 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4060 u90 90),(R Z7284 u111 111),(R (R Z487 u76 76) u90 90)⟩,⟨Z1390,(R (R Z4826 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2212,(R Z5357 u90 90),Z2212,Z2212⟩,⟨Z3339,Z6779,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R Z4254 u90 90),Z7490,(R u7 Z710 7)⟩,⟨Z1638,(R Z4933 u86 86),Z1638,Z1638⟩,⟨Z2507,Z5504,Z2507,Z2507⟩,⟨Z3533,Z6897,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,Z7052,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),Z4535,Z7723,(R Z964 u84 84)⟩,⟨(R u98 Z1857 98),(R Z5097 u84 84),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2764,(R Z5798 u107 107),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7183,(R u71 Z332 71)⟩,⟨(R u56 Z1195 56),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2022 71),(R Z5245 u86 86),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6639,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z618,Z4107,(R Z7318 u52 52),Z618⟩,⟨(R Z1471 u30 30),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2304,(R Z5392 u90 90),Z2304,Z2304⟩,⟨Z3386,(R Z6803 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z761,(R Z4299 u90 90),Z7515,Z761⟩,⟨Z1659,Z4967,Z1659,Z1659⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),Z5564,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,⟨Z3594,Z6919,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z6969 u52 52),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z4392,(R Z7578 u28 28),(R Z809 u76 76)⟩,⟨(R u98 Z1750 98),Z5005,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2640,Z5628,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,Z7090,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z4636,(R (R Z7764 u28 28) u52 52),Z1067⟩,⟨Z1905,(R Z5141 u84 84),Z1905,Z1905⟩,⟨(R u127 Z2866 127),Z5858,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4005 u12 12) u76 76),Z7216,(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),(R Z5292 u86 86),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3182 62),Z6737,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z654,(R Z4163 u84 84),(R Z7381 u52 52),Z654⟩,⟨Z1558,(R (R Z4885 u12 12) u76 76),Z1558,Z1558⟩,⟨Z2423,Z5435,Z2423,Z2423⟩,⟨Z3454,(R Z6842 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z6995 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4443,Z7612,(R u65 Z854 65)⟩,⟨Z1788,Z5043,Z1788,Z1788⟩,⟨Z2662,Z5680,Z2662,Z2662⟩⟩,⟨⟨Z272,Z3861,(R Z7125 u111 111),Z272⟩,⟨Z1129,Z4688,(R (R Z7849 u52 52) u111 111),Z1129⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z5195 u86 86) u90 90),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u57 Z2942 57),(R Z6195 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4030 u12 12) u76 76),(R Z7253 u28 28),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z4809 u12 12) u76 76),Z1372,Z1372⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z5332 u90 90),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R u126 Z3302 126),Z6758,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z686,(R (R Z4218 u86 86) u107 107),(R Z7434 u28 28),Z686⟩,⟨(R u127 Z1597 127),(R Z4917 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2478 u64 64),(R Z5475 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3510,Z6884,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z7039,(R u65 Z63 65)⟩,⟨Z918,Z4506,(R (R Z7650 u28 28) u52 52),Z918⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R Z5075 u84 84) u90 90),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2738,Z5725,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),(R Z3907 u86 86),Z7163,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z4746 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z5220 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6507,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4068,Z7293,(R Z515 u12 12)⟩,⟨Z1427,(R (R Z4832 u12 12) u76 76),Z1427,Z1427⟩,⟨Z2250,(R Z5365 u90 90),Z2250,Z2250⟩,⟨Z3353,Z6789,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R Z4266 u90 90),Z7495,(R u7 Z719 7)⟩,⟨Z1644,(R Z4940 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2524 57),Z5525,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z6901,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,Z7057,(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z4592 u107 107),(R Z7732 u52 52),Z969⟩,⟨Z1861,(R Z5115 u84 84),Z1861,Z1861⟩,⟨(R Z2771 u125 125),(R Z5805 u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z3984 u12 12) u76 76) u86 86),Z7189,(R u7 Z336 7)⟩,⟨Z1203,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1203,Z1203⟩,⟨Z2041,(R Z5251 u86 86),Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6683 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4122 u84 84) u86 86),Z7326,Z625⟩,⟨Z1481,(R (R Z4854 u12 12) u76 76),Z1481,Z1481⟩,⟨Z2320,(R Z5398 u90 90),Z2320,Z2320⟩,⟨Z3413,Z6811,Z3413,Z3413⟩⟩,⟨⟨Z778,Z4316,(R Z7520 u52 52),Z778⟩,⟨(R u1 Z1678 1),Z4973,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u98 Z2592 98),Z5573,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,Z6976,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4400,Z7584,(R u1 Z817 1)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5021 u107 107),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2645,Z5634,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7100,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u86 86),Z4651,Z7787,(R Z1074 u86 86)⟩,⟨Z1919,(R Z5146 u84 84),Z1919,Z1919⟩,⟨(R u56 Z2888 56),Z5957,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z387,(R (R (R Z4015 u12 12) u76 76) u107 107),Z7223,Z387⟩,⟨(R Z1312 u28 28),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2083,(R Z5298 u86 86),Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6743,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z665,(R Z4175 u84 84),(R Z7386 u52 52),Z665⟩,⟨Z1574,(R (R Z4892 u12 12) u76 76),Z1574,Z1574⟩,⟨Z2454,(R Z5445 u107 107),Z2454,Z2454⟩,⟨Z3469,(R (R Z6846 u28 28) u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7002,(R u65 Z31 65)⟩,⟨Z875,Z4463,(R Z7616 u52 52),Z875⟩,⟨Z1797,(R (R Z5060 u84 84) u86 86),Z1797,Z1797⟩,⟨Z2694,Z5687,Z2694,Z2694⟩⟩,⟨⟨(R Z296 u86 86),Z3866,Z7138,(R Z296 u86 86)⟩,⟨(R u7 Z1139 7),Z4716,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z1956 98),(R (R Z5200 u86 86) u90 90),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z2946 57),Z6307,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4036 u12 12) u76 76),Z7272,(R u65 Z431 65)⟩,⟨Z1378,(R (R Z4815 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2198,(R Z5345 u90 90),Z2198,Z2198⟩,⟨Z3318,(R Z6762 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4227 u86 86),(R (R Z7450 u28 28) u111 111),Z695⟩,⟨Z1614,(R Z4924 u86 86),Z1614,Z1614⟩,⟨Z2498,Z5481,Z2498,Z2498⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7043 u28 28),(R u65 Z67 65)⟩,⟨Z928,(R Z4520 u107 107),(R Z7692 u28 28),Z928⟩,⟨(R u98 Z1847 98),(R (R Z5081 u84 84) u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2744 u54 54),Z5730,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z324 71),Z3955,(R (R Z7170 u52 52) u111 111),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5228 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6535 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4079,Z7298,(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4838 u12 12) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5371 u90 90),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3372,Z6794,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z4281 u90 90),(R Z7502 u28 28),(R u7 Z725 7)⟩,⟨Z1651,(R Z4945 u90 90),Z1651,Z1651⟩,⟨(R u121 Z2542 121),Z5535,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6906,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z160,Z3787,Z7062,Z160⟩,⟨Z982,(R Z4603 u107 107),(R Z7748 u28 28),Z982⟩,⟨Z1869,(R Z5120 u84 84),Z1869,Z1869⟩,⟨(R (R Z2821 u86 86) u120 120),Z5819,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7195,(R u7 Z340 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R (R Z4771 u12 12) u76 76) u86 86),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u56 Z2049 56),(R Z5260 u86 86),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3106,Z6716,Z3106,Z3106⟩⟩,⟨⟨Z631,(R Z4131 u84 84),Z7337,Z631⟩,⟨Z1490,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1490,Z1490⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5406 u90 90),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3422,(R Z6815 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z783 u12 12),(R Z4336 u107 107),(R Z7527 u28 28),(R Z783 u12 12)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4984,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2602 98),Z5592,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3615,Z6934,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z6980 u52 52),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4408,(R Z7590 u28 28),(R u1 Z827 1)⟩,⟨Z1765,Z5030,Z1765,Z1765⟩,⟨Z2649,Z5656,Z2649,Z2649⟩⟩,⟨⟨Z261,Z3835,(R Z7105 u52 52),Z261⟩,⟨Z1082,Z4659,(R Z7825 u52 52),Z1082⟩,⟨Z1924,(R Z5166 u84 84),Z1924,Z1924⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6021 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4019 u12 12) u76 76),Z7232,(R u1 Z398 1)⟩,⟨Z1355,(R (R (R Z4797 u12 12) u76 76) u90 90),Z1355,Z1355⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5313 u90 90),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z6748,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4195 u86 86),Z7400,(R Z676 u30 30)⟩,⟨(R u127 Z1583 127),(R (R Z4904 u84 84) u86 86),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2461,(R Z5455 u107 107),Z2461,Z2461⟩,⟨Z3475,(R Z6866 u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7019 u111 111),Z35⟩,⟨Z887,Z4484,(R Z7628 u52 52),Z887⟩,⟨(R Z1816 u107 107),(R (R Z5065 u84 84) u86 86),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2713 u120 120),Z5693,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7152,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z4736 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z1963 98),(R (R Z5204 u86 86) u90 90),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2956 121),Z6359,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4051 u84 84),(R Z7276 u52 52),(R (R Z464 u12 12) u42 42)⟩,⟨Z1385,(R (R Z4820 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2207,(R Z5352 u90 90),Z2207,Z2207⟩,⟨Z3326,(R Z6769 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z703 u110 110),(R Z4239 u86 86),Z7470,(R Z703 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4929 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u110 110) u111 111),Z5488,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3527,Z6892,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3760,Z7048,(R u98 (R u65 Z71 65) 98)⟩,⟨Z942,Z4527,Z7713,Z942⟩,⟨Z1852,(R Z5090 u84 84),Z1852,Z1852⟩,⟨Z2755,(R Z5790 u107 107),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3975 u12 12) u76 76),Z7176,(R u71 Z328 71)⟩,⟨Z1187,(R (R (R Z4756 u12 12) u76 76) u84 84),Z1187,Z1187⟩,⟨(R u71 Z2010 71),(R Z5235 u86 86),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6559 u28 28) u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4095,Z7309,(R Z545 u107 107)⟩,⟨Z1461,(R (R Z4843 u12 12) u76 76),Z1461,Z1461⟩,⟨(R u106 Z2282 106),(R (R Z5385 u90 90) u107 107),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3380,Z6799,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R Z4289 u90 90),Z7508,(R u71 Z742 71)⟩,⟨Z1655,Z4955,Z1655,Z1655⟩,⟨(R u121 Z2550 121),(R Z5554 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z6912,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3805,Z7069,(R Z166 u12 12)⟩,⟨Z1025,(R Z4615 u107 107),(R (R Z7752 u28 28) u52 52),Z1025⟩,⟨Z1879,(R Z5127 u84 84),Z1879,Z1879⟩,⟨(R u56 Z2829 56),Z5826,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3992 u12 12) u76 76),(R Z7200 u52 52),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4777 u12 12) u76 76) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,(R (R Z5280 u86 86) u107 107),Z2058,Z2058⟩,⟨Z3116,Z6720,Z3116,Z3116⟩⟩,⟨⟨Z644,(R Z4140 u84 84),Z7347,Z644⟩,⟨(R Z1498 u125 125),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2356 62),(R Z5422 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,(R Z6829 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z794,Z4344,Z7547,Z794⟩,⟨(R u65 Z1701 65),(R Z4993 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z5601,Z2625,Z2625⟩,⟨Z3619,(R Z6949 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z6961 u28 28),(R u1 Z4 1)⟩,⟨(R Z805 u76 76),Z4363,(R Z7562 u52 52),(R Z805 u76 76)⟩,⟨(R u106 (R u98 Z1743 98) 106),Z5000,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R Z2635 u52 52),Z5625,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3823,Z7082,(R (R Z192 u76 76) u84 84)⟩,⟨Z1046,Z4628,(R (R Z7760 u28 28) u111 111),Z1046⟩,⟨Z1897,(R Z5134 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2862 127),Z5841,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3999 u12 12) u76 76),Z7210,(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R Z5287 u86 86),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6731,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4155 u84 84) u107 107),(R (R Z7360 u28 28) u52 52),Z651⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z4881 u12 12) u76 76),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2370 u42 42),Z5431,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3446,(R Z6836 u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3677,Z6988,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4435 u107 107),(R (R Z7595 u28 28) u52 52),(R u65 Z849 65)⟩,⟨Z1773,Z5037,Z1773,Z1773⟩,⟨Z2659,(R Z5675 u107 107),Z2659,Z2659⟩⟩,⟨⟨Z269,Z3858,Z7122,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z4675,(R Z7838 u52 52),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z5181 u84 84),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u57 Z2939 57),Z6053,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4026 u12 12) u76 76),(R Z7245 u111 111),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R (R Z4805 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z5320 u90 90),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6753,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z681,(R Z4207 u86 86),Z7419,Z681⟩,⟨(R u127 Z1592 127),(R Z4914 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2472,Z5462,Z2472,Z2472⟩,⟨Z3503,(R Z6879 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z7032 u52 52),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4495,(R Z7641 u52 52),(R (R Z915 u86 86) u90 90)⟩,⟨Z1827,(R (R Z5071 u84 84) u86 86),Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5717 u107 107),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,Z7158,(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z5215 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6411 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z509,Z4063,(R Z7285 u52 52),Z509⟩,⟨Z1391,(R (R (R Z4829 u12 12) u76 76) u107 107),Z1391,Z1391⟩,⟨Z2242,(R Z5358 u90 90),Z2242,Z2242⟩,⟨Z3341,Z6780,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),(R Z4256 u90 90),(R Z7491 u28 28),(R u7 Z713 7)⟩,⟨Z1640,(R Z4937 u90 90),Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z5513,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z6898 u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,Z7054,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z4539,(R Z7725 u52 52),(R Z966 u84 84)⟩,⟨(R u98 Z1858 98),(R Z5102 u84 84),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2766 u125 125),(R Z5800 u107 107),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7185 u111 111),(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2030,(R Z5247 u86 86),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z6647 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,Z4108,Z7320,Z620⟩,⟨(R Z1472 u30 30),(R (R Z4851 u12 12) u76 76),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,(R Z5393 u90 90),Z2310,Z2310⟩,⟨Z3388,(R Z6804 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z772,(R Z4300 u90 90),Z7516,Z772⟩,⟨(R u1 Z1672 1),Z4968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5566,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3595,Z6920,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3654,Z6971,(R u1 Z11 1)⟩,⟨(R Z810 u76 76),Z4394,Z7581,(R Z810 u76 76)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5006,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2642,Z5630,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7092 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u86 86),Z4643,(R (R (R Z7766 u28 28) u52 52) u111 111),(R Z1070 u86 86)⟩,⟨Z1908,(R Z5142 u84 84),Z1908,Z1908⟩,⟨(R u127 Z2868 127),Z5864,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4006 u12 12) u76 76),(R Z7217 u28 28),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2080 u120 120),(R Z5293 u86 86),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6738 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨Z656,(R Z4164 u84 84),Z7383,Z656⟩,⟨Z1559,(R (R Z4887 u12 12) u76 76),Z1559,Z1559⟩,⟨(R Z2425 u63 63),Z5436,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3455,(R Z6843 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z6996 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4447,Z7613,(R u65 Z856 65)⟩,⟨Z1790,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1790,Z1790⟩,⟨Z2663,Z5681,Z2663,Z2663⟩⟩,⟨⟨Z288,Z3862,(R Z7126 u52 52),Z288⟩,⟨(R u7 Z1132 7),Z4695,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z1951 98),(R (R Z5196 u86 86) u90 90),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2943 57),Z6245,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4032 u12 12) u76 76),(R (R Z7254 u28 28) u111 111),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z4811 u12 12) u76 76),Z1373,Z1373⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5334 u90 90),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z6759,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z689,(R (R Z4219 u86 86) u107 107),Z7437,Z689⟩,⟨(R u127 Z1598 127),(R Z4919 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2479 u64 64),(R Z5476 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3512,Z6885,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,Z7040,(R u65 Z64 65)⟩,⟨Z919,Z4507,Z7673,Z919⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z5076 u84 84) u90 90),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R Z2740 u54 54),Z5726,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),Z3915,(R Z7164 u111 111),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z4747 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5223 u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6513,Z3018,Z3018⟩⟩,⟨⟨(R Z518 u12 12),Z4071,Z7294,(R Z518 u12 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z4833 u12 12) u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R Z5366 u90 90),Z2259,Z2259⟩,⟨Z3355,(R Z6790 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R Z4267 u90 90),Z7496,(R u7 Z720 7)⟩,⟨Z1646,(R Z4941 u90 90),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z5526,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6902,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R Z7058 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z4594 u107 107),(R Z7734 u28 28),Z971⟩,⟨Z1862,(R Z5116 u84 84),Z1862,Z1862⟩,⟨(R u126 Z2803 126),(R Z5807 u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z3985 u12 12) u76 76) u90 90),Z7191,(R u7 Z337 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u56 Z2042 56),(R Z5252 u86 86),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6713,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4123 u84 84) u86 86),Z7328,Z626⟩,⟨Z1484,(R (R Z4855 u12 12) u76 76),Z1484,Z1484⟩,⟨Z2339,(R Z5399 u90 90),Z2339,Z2339⟩,⟨Z3415,Z6812,Z3415,Z3415⟩⟩,⟨⟨(R Z779 u12 12),Z4322,(R Z7524 u28 28),(R Z779 u12 12)⟩,⟨(R Z1680 u34 34),Z4974,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u98 Z2596 98),Z5587,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z6977,(R u1 Z15 1)⟩,⟨(R u1 Z821 1),Z4403,(R Z7586 u52 52),(R u1 Z821 1)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5023 u107 107),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2646,Z5636,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3831,Z7102,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z4654,(R Z7821 u52 52),Z1075⟩,⟨Z1920,(R (R Z5157 u84 84) u107 107),Z1920,Z1920⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z5975,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7224 u111 111),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z4793 u12 12) u76 76) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2095 57),(R Z5301 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6744,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z667,(R Z4183 u84 84),Z7387,Z667⟩,⟨(R Z1578 u63 63),(R (R Z4894 u12 12) u76 76),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2456,Z5446,Z2456,Z2456⟩,⟨Z3470,Z6852,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7016,(R u65 Z32 65)⟩,⟨Z877,(R Z4477 u107 107),Z7623,Z877⟩,⟨(R Z1813 u107 107),(R (R Z5061 u84 84) u86 86),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2695,Z5688,Z2695,Z2695⟩⟩,⟨⟨(R Z297 u86 86),Z3868,Z7139,(R Z297 u86 86)⟩,⟨(R u7 Z1141 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z1957 98),(R (R Z5201 u86 86) u90 90),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2947 57),Z6323,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R (R Z4042 u12 12) u76 76),Z7273,Z436⟩,⟨Z1379,(R (R (R Z4817 u12 12) u76 76) u107 107),Z1379,Z1379⟩,⟨Z2200,(R Z5346 u90 90),Z2200,Z2200⟩,⟨Z3319,Z6764,Z3319,Z3319⟩⟩,⟨⟨(R Z700 u110 110),(R Z4228 u86 86),(R (R Z7451 u28 28) u52 52),(R Z700 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4925 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z5482,Z2499,Z2499⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3756,Z7044,(R u98 (R u65 Z68 65) 98)⟩,⟨Z938,Z4523,(R Z7693 u28 28),Z938⟩,⟨(R u98 Z1848 98),(R (R Z5082 u84 84) u90 90),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2748,Z5732,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z325 71),Z3966,Z7173,(R u71 Z325 71)⟩,⟨Z1182,(R (R (R Z4753 u12 12) u76 76) u84 84),Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z5229 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z6543 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4080,Z7300,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5382 u90 90) u107 107),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R Z4283 u90 90),Z7503,(R u71 Z733 71)⟩,⟨Z1652,(R Z4946 u90 90),Z1652,Z1652⟩,⟨(R u121 Z2544 121),Z5536,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z6907 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3789,(R Z7065 u111 111),(R Z162 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4607 u107 107),(R Z7749 u28 28),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,(R Z5121 u84 84),Z1871,Z1871⟩,⟨Z2825,Z5821,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3989 u12 12) u76 76),Z7197,(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4772 u12 12) u76 76) u86 86),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2050 56),(R Z5261 u86 86),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3107,Z6717,Z3107,Z3107⟩⟩,⟨⟨Z632,(R Z4135 u84 84),Z7338,Z632⟩,⟨(R Z1495 u125 125),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5413 u90 90),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,(R Z6816 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z784 u12 12),Z4340,(R (R Z7529 u28 28) u52 52),(R Z784 u12 12)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z4985,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2605 98),Z5593,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3616,(R Z6936 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z6981,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4415,(R Z7591 u28 28),(R u65 Z840 65)⟩,⟨Z1767,Z5031,Z1767,Z1767⟩,⟨Z2651,Z5657,Z2651,Z2651⟩⟩,⟨⟨Z263,Z3837,Z7107,Z263⟩,⟨Z1088,Z4660,(R Z7827 u111 111),Z1088⟩,⟨Z1926,(R Z5167 u84 84),Z1926,Z1926⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6023 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4020 u12 12) u76 76),(R Z7238 u28 28),(R u1 Z401 1)⟩,⟨Z1358,(R (R Z4799 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5314 u90 90),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6749,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4199 u86 86),(R Z7409 u52 52),(R Z677 u30 30)⟩,⟨Z1584,(R (R Z4905 u84 84) u90 90),Z1584,Z1584⟩,⟨Z2463,Z5456,Z2463,Z2463⟩,⟨Z3489,(R Z6872 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R Z7024 u111 111),(R u1 Z36 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4486,(R Z7633 u28 28),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5066 u84 84) u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5694,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z3876,Z7153,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z4737 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,(R Z5210 u86 86),Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z6383,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u42 42),(R Z4055 u86 86),Z7278,(R (R Z466 u12 12) u42 42)⟩,⟨Z1386,(R (R Z4821 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2208,(R (R Z5354 u90 90) u107 107),Z2208,Z2208⟩,⟨Z3328,Z6770,Z3328,Z3328⟩⟩,⟨⟨(R Z704 u110 110),(R Z4246 u86 86),Z7479,(R Z704 u110 110)⟩,⟨Z1633,(R Z4930 u86 86),Z1633,Z1633⟩,⟨(R (R Z2503 u110 110) u111 111),Z5490,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7049,Z88⟩,⟨Z943,Z4528,Z7714,Z943⟩,⟨Z1854,(R (R Z5093 u84 84) u107 107),Z1854,Z1854⟩,⟨Z2757,(R Z5792 u107 107),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3976 u12 12) u76 76),(R Z7178 u28 28),(R u71 Z329 71)⟩,⟨(R u56 Z1189 56),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2013 71),(R (R Z5238 u86 86) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R Z6563 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4099,(R Z7310 u28 28),Z599⟩,⟨Z1464,(R (R Z4844 u12 12) u76 76),Z1464,Z1464⟩,⟨Z2285,(R (R Z5388 u90 90) u107 107),Z2285,Z2285⟩,⟨Z3382,Z6800,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4291 u90 90),(R Z7510 u52 52),(R u71 Z745 71)⟩,⟨Z1656,Z4958,Z1656,Z1656⟩,⟨(R u121 Z2551 121),Z5559,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z6913,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3806,(R Z7072 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1028,Z4621,(R Z7754 u28 28),Z1028⟩,⟨Z1883,(R (R Z5129 u84 84) u107 107),Z1883,Z1883⟩,⟨(R u56 Z2831 56),Z5828,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3994 u12 12) u76 76),Z7202,(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z4778 u12 12) u76 76) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R (R Z5281 u86 86) u107 107),Z2061,Z2061⟩,⟨Z3117,(R Z6721 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z646,(R Z4142 u84 84),(R Z7355 u28 28),Z646⟩,⟨(R Z1499 u125 125),(R (R Z4876 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2358 62),Z5424,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6832,Z3430,Z3430⟩⟩,⟨⟨Z798,Z4346,Z7548,Z798⟩,⟨(R u65 Z1703 65),Z4994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z5606,Z2629,Z2629⟩,⟨Z3620,Z6954,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z6964,(R u1 Z5 1)⟩,⟨(R Z806 u76 76),Z4376,Z7567,(R Z806 u76 76)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5003 u107 107),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R Z2637 u52 52),Z5626,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z194,Z3824,Z7084,Z194⟩,⟨Z1049,Z4631,(R (R Z7761 u28 28) u52 52),Z1049⟩,⟨Z1899,(R Z5136 u84 84),Z1899,Z1899⟩,⟨Z2863,Z5845,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4002 u12 12) u76 76),Z7211,(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),(R Z5288 u86 86),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6732,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z652,(R Z4160 u84 84),(R Z7367 u111 111),Z652⟩,⟨Z1553,(R (R Z4883 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2402,Z5432,Z2402,Z2402⟩,⟨Z3447,(R Z6837 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3679,(R Z6990 u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4440,(R Z7596 u28 28),(R u65 Z851 65)⟩,⟨Z1779,Z5038,Z1779,Z1779⟩,⟨Z2660,(R Z5676 u107 107),Z2660,Z2660⟩⟩,⟨⟨Z270,Z3859,Z7123,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z4679,(R Z7843 u111 111),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1948 u54 54),(R (R Z5193 u86 86) u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2940 57),Z6073,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4027 u12 12) u76 76),(R Z7250 u28 28),(R u65 Z421 65)⟩,⟨Z1368,(R (R Z4806 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u106 Z2166 106),(R Z5321 u90 90),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6754 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z683,(R Z4208 u86 86),(R Z7421 u52 52),Z683⟩,⟨(R u127 Z1594 127),(R Z4915 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2475 u64 64),(R Z5473 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,(R (R Z6881 u52 52) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7037,(R u1 Z43 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z4498,(R Z7646 u28 28),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1836,(R (R Z5073 u84 84) u90 90),Z1836,Z1836⟩,⟨Z2719,(R Z5720 u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3895 u12 12) u76 76),(R Z7160 u111 111),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z4743 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5216 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6455 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z512,Z4064,(R Z7288 u52 52),Z512⟩,⟨Z1392,(R (R Z4830 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2247,(R Z5361 u90 90),Z2247,Z2247⟩,⟨Z3351,Z6782,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R Z4260 u90 90),Z7492,(R u7 Z714 7)⟩,⟨Z1641,(R Z4938 u90 90),Z1641,Z1641⟩,⟨(R u57 Z2512 57),(R Z5523 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z6899 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,Z7055,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z4547,(R Z7727 u111 111),(R Z967 u84 84)⟩,⟨(R u98 Z1859 98),(R Z5103 u84 84),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2767 u125 125),(R Z5802 u107 107),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z334,(R (R (R Z3982 u12 12) u76 76) u86 86),(R Z7186 u52 52),Z334⟩,⟨(R u56 Z1200 56),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2031,(R (R Z5249 u86 86) u107 107),Z2031,Z2031⟩,⟨Z3071,Z6675,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4115,(R Z7322 u28 28),Z621⟩,⟨Z1475,(R (R Z4852 u12 12) u76 76),Z1475,Z1475⟩,⟨Z2316,(R Z5395 u90 90),Z2316,Z2316⟩,⟨Z3390,Z6807,Z3390,Z3390⟩⟩,⟨⟨Z773,(R Z4307 u90 90),Z7517,Z773⟩,⟨(R u1 Z1674 1),Z4971,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z5567,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,⟨Z3596,(R Z6922 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z6972 u28 28),(R u1 Z12 1)⟩,⟨Z811,Z4396,Z7582,Z811⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5007,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2643,Z5632,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,Z7096,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u86 86),Z4644,(R (R Z7768 u28 28) u52 52),(R Z1072 u86 86)⟩,⟨Z1911,(R Z5143 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2869 127),Z5953,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4007 u12 12) u76 76),Z7220,(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),(R Z5294 u86 86),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3201 126),Z6741,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,(R Z4167 u84 84),Z7384,Z657⟩,⟨Z1564,(R (R Z4889 u12 12) u76 76),Z1564,Z1564⟩,⟨(R Z2426 u63 63),Z5439,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z6844 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R Z6997 u28 28),(R u65 Z29 65)⟩,⟨Z859,Z4451,Z7614,Z859⟩,⟨Z1791,(R (R Z5058 u84 84) u86 86),Z1791,Z1791⟩,⟨Z2664,Z5683,Z2664,Z2664⟩⟩,⟨⟨(R Z294 u86 86),Z3863,(R Z7130 u28 28),(R Z294 u86 86)⟩,⟨(R u7 Z1135 7),Z4703,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,(R (R Z5197 u86 86) u90 90),Z1953,Z1953⟩,⟨(R u57 Z2944 57),(R Z6255 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4034 u12 12) u76 76),(R (R Z7255 u28 28) u52 52),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z4813 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2194,(R Z5340 u90 90),Z2194,Z2194⟩,⟨(R u126 Z3306 126),Z6760,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z690,(R Z4224 u86 86),(R Z7448 u28 28),Z690⟩,⟨Z1600,(R (R Z4921 u86 86) u90 90),Z1600,Z1600⟩,⟨(R Z2480 u64 64),(R Z5477 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3515,Z6886,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3750,Z7041,(R u98 (R u65 Z65 65) 98)⟩,⟨Z922,Z4508,(R Z7688 u28 28),Z922⟩,⟨(R u98 Z1845 98),(R (R Z5077 u84 84) u90 90),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2741 u54 54),Z5727,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3939 u107 107),(R Z7165 u52 52),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z4749 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5224 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6515,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,Z4075,Z7295,Z519⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4834 u12 12) u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2263 u42 42),(R Z5367 u90 90),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3357,(R Z6791 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R Z4272 u90 90),Z7497,(R u7 Z722 7)⟩,⟨Z1649,(R (R Z4943 u90 90) u107 107),Z1649,Z1649⟩,⟨(R u121 Z2538 121),Z5530,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z6904,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z7059,Z141⟩,⟨Z973,(R Z4599 u107 107),(R Z7737 u28 28),Z973⟩,⟨Z1863,(R (R Z5118 u84 84) u107 107),Z1863,Z1863⟩,⟨(R u126 Z2806 126),(R Z5812 u107 107),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7192 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z4769 u12 12) u76 76) u86 86),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2044 56),(R Z5256 u86 86),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6714,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4127 u84 84) u90 90),Z7332,Z628⟩,⟨Z1485,(R (R Z4857 u12 12) u76 76),Z1485,Z1485⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z5401 u90 90),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3417,Z6813,Z3417,Z3417⟩⟩,⟨⟨(R Z780 u12 12),Z4328,(R Z7525 u28 28),(R Z780 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4979,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2598 98),(R Z5589 u107 107),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3613,Z6932,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z6978,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4404,Z7587,(R u1 Z823 1)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z5024 u107 107),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2647,Z5641,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3832,Z7103,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4655,Z7823,Z1077⟩,⟨Z1922,(R (R Z5159 u84 84) u107 107),Z1922,Z1922⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6005,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4017 u12 12) u76 76),(R Z7225 u52 52),(R u1 Z392 1)⟩,⟨Z1341,(R (R (R Z4794 u12 12) u76 76) u90 90),Z1341,Z1341⟩,⟨(R u57 Z2097 57),(R Z5303 u86 86),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3246 127),(R Z6745 u111 111),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z670,(R (R Z4191 u86 86) u90 90),(R Z7393 u52 52),Z670⟩,⟨(R Z1579 u63 63),(R (R Z4896 u12 12) u76 76),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2458,Z5447,Z2458,Z2458⟩,⟨Z3471,Z6864,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7017,(R u65 Z33 65)⟩,⟨Z879,(R Z4478 u107 107),(R Z7625 u52 52),Z879⟩,⟨Z1814,(R (R Z5062 u84 84) u86 86),Z1814,Z1814⟩,⟨Z2700,Z5689,Z2700,Z2700⟩⟩,⟨⟨(R Z298 u86 86),Z3873,(R Z7142 u111 111),(R Z298 u86 86)⟩,⟨(R u7 Z1143 7),(R (R (R Z4734 u12 12) u76 76) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R (R Z5202 u86 86) u90 90),Z1960,Z1960⟩,⟨(R u57 Z2948 57),Z6331,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R (R Z4043 u12 12) u76 76),Z7274,Z440⟩,⟨Z1381,(R (R Z4818 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2204,(R Z5348 u90 90),Z2204,Z2204⟩,⟨Z3321,Z6766,Z3321,Z3321⟩⟩,⟨⟨(R Z701 u110 110),(R Z4231 u86 86),(R Z7452 u28 28),(R Z701 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4926 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z5484,Z2500,Z2500⟩,⟨Z3522,Z6890,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7046,(R u65 Z69 65)⟩,⟨Z940,Z4524,(R (R Z7695 u28 28) u52 52),Z940⟩,⟨Z1849,(R (R Z5083 u84 84) u90 90),Z1849,Z1849⟩,⟨Z2749,Z5734,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3973 u12 12) u76 76),Z7174,(R u71 Z326 71)⟩,⟨Z1183,(R (R (R Z4754 u12 12) u76 76) u84 84),Z1183,Z1183⟩,⟨(R u7 Z1997 7),(R Z5230 u86 86),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z6551 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4091,Z7301,(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,(R (R Z4841 u12 12) u76 76),Z1447,Z1447⟩,⟨(R u106 Z2279 106),(R (R Z5383 u90 90) u107 107),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3375,(R Z6796 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R Z4286 u90 90),Z7505,(R u71 Z736 71)⟩,⟨Z1653,(R Z4947 u90 90),Z1653,Z1653⟩,⟨(R u121 Z2547 121),Z5537,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z6910,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3801,(R Z7066 u52 52),(R Z163 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4608 u107 107),(R Z7750 u28 28),(R (R Z996 u28 28) u52 52)⟩,⟨Z1873,(R Z5123 u84 84),Z1873,Z1873⟩,⟨(R u56 Z2826 56),Z5823,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3990 u12 12) u76 76),Z7198,(R u7 Z342 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2052,(R (R Z5278 u86 86) u107 107),Z2052,Z2052⟩,⟨Z3114,Z6718,Z3114,Z3114⟩⟩,⟨⟨Z635,(R Z4136 u84 84),(R Z7340 u111 111),Z635⟩,⟨(R Z1496 u125 125),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5419,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3425,Z6818,Z3425,Z3425⟩⟩,⟨⟨Z787,Z4342,Z7532,Z787⟩,⟨(R u65 Z1698 65),Z4986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),Z5596,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3617,Z6937,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z6982 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4416,(R Z7592 u28 28),(R u65 Z843 65)⟩,⟨Z1768,Z5032,Z1768,Z1768⟩,⟨Z2655,Z5661,Z2655,Z2655⟩⟩,⟨⟨Z266,Z3839,(R Z7108 u28 28),Z266⟩,⟨(R Z1097 u30 30),Z4666,(R Z7828 u52 52),(R Z1097 u30 30)⟩,⟨Z1928,(R Z5168 u84 84),Z1928,Z1928⟩,⟨(R u57 Z2935 57),Z6029,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4022 u12 12) u76 76),Z7241,(R u1 Z402 1)⟩,⟨Z1361,(R (R Z4800 u12 12) u76 76),Z1361,Z1361⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5316 u90 90),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z6750,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4200 u86 86),Z7412,(R Z678 u30 30)⟩,⟨(R u127 Z1586 127),(R Z4909 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2465,Z5457,Z2465,Z2465⟩,⟨Z3498,Z6874,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7025 u52 52),(R u1 Z37 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4491,Z7636,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1818,(R (R Z5067 u84 84) u86 86),Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),Z5696,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3877,Z7154,(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z4738 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z1969 98),(R Z5211 u86 86),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2961 121),(R Z6395 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4057 u90 90),(R Z7280 u111 111),(R u106 Z473 106)⟩,⟨Z1388,(R (R Z4822 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2209,(R Z5355 u90 90),Z2209,Z2209⟩,⟨Z3333,Z6773,Z3333,Z3333⟩⟩,⟨⟨Z705,(R Z4247 u86 86),(R Z7484 u52 52),Z705⟩,⟨Z1634,(R Z4931 u86 86),Z1634,Z1634⟩,⟨(R (R Z2504 u110 110) u111 111),Z5492,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3530,Z6895,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R Z7050 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4530,(R Z7715 u111 111),Z958⟩,⟨(R u98 Z1855 98),(R Z5094 u84 84),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2758,(R Z5794 u107 107),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z3977 u12 12) u76 76) u84 84),Z7179,(R u71 Z330 71)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2016 71),(R Z5239 u86 86),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6633,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,Z4100,Z7313,Z609⟩,⟨(R Z1469 u30 30),(R (R Z4845 u12 12) u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5390 u90 90),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3384,Z6801,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4292 u90 90),(R Z7512 u28 28),(R u71 Z748 71)⟩,⟨Z1657,Z4959,Z1657,Z1657⟩,⟨Z2556,Z5560,Z2556,Z2556⟩,⟨Z3591,(R Z6914 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3808,Z7073,(R Z189 u76 76)⟩,⟨Z1030,Z4623,(R Z7755 u28 28),Z1030⟩,⟨Z1893,(R Z5130 u84 84),Z1893,Z1893⟩,⟨(R u56 Z2832 56),Z5830,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3995 u12 12) u76 76),Z7203,(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z4779 u12 12) u76 76) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R (R Z5283 u86 86) u107 107),Z2067,Z2067⟩,⟨(R Z3118 u122 122),Z6722,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z647,(R Z4144 u84 84),(R Z7356 u28 28),Z647⟩,⟨(R u126 Z1530 126),(R (R Z4877 u12 12) u76 76),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2362 62),Z5425,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z6833,Z3441,Z3441⟩⟩,⟨⟨Z799,Z4347,Z7557,Z799⟩,⟨(R u65 Z1704 65),Z4995,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z5618 u107 107),Z2632,Z2632⟩,⟨Z3627,Z6955,Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z6967,(R u1 Z6 1)⟩,⟨(R Z807 u76 76),Z4379,(R Z7568 u28 28),(R Z807 u76 76)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5004,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R Z2638 u52 52),Z5627,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,Z7088,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z4635,(R (R Z7763 u28 28) u111 111),Z1060⟩,⟨Z1902,(R Z5140 u84 84),Z1902,Z1902⟩,⟨(R u127 Z2865 127),Z5848,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4004 u12 12) u76 76),(R Z7212 u111 111),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z5290 u86 86),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6733,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z653,(R Z4162 u84 84),Z7377,Z653⟩,⟨Z1554,(R (R Z4884 u12 12) u76 76),Z1554,Z1554⟩,⟨Z2408,(R Z5434 u107 107),Z2408,Z2408⟩,⟨Z3449,(R Z6841 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z6994 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4442,Z7598,(R u65 Z853 65)⟩,⟨Z1787,Z5042,Z1787,Z1787⟩,⟨Z2661,(R Z5678 u107 107),Z2661,Z2661⟩⟩,⟨⟨Z271,Z3860,Z7124,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),Z4687,(R Z7844 u52 52),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u34 34) u54 54),(R (R Z5194 u86 86) u90 90),(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨(R u57 Z2941 57),Z6075,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4029 u12 12) u76 76),(R Z7252 u28 28),(R u65 Z422 65)⟩,⟨Z1369,(R (R Z4807 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5328 u90 90),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6757,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z684,(R Z4211 u86 86),Z7428,Z684⟩,⟨(R u127 Z1595 127),(R Z4916 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2477 u64 64),(R Z5474 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3509,(R Z6883 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7038,(R u65 Z62 65)⟩,⟨Z917,Z4499,(R Z7648 u28 28),Z917⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z5074 u84 84) u90 90),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2735,(R Z5723 u107 107),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z3903 u84 84),(R Z7161 u52 52),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z4745 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z5218 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6471,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4067,(R (R Z7290 u52 52) u111 111),(R Z514 u12 12)⟩,⟨Z1393,(R (R Z4831 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2248,(R (R Z5364 u90 90) u107 107),Z2248,Z2248⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R Z4263 u90 90),Z7494,(R u7 Z716 7)⟩,⟨Z1643,(R Z4939 u90 90),Z1643,Z1643⟩,⟨(R u57 Z2518 57),Z5524,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,Z7056,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z4548,(R Z7728 u52 52),(R Z968 u84 84)⟩,⟨(R u98 Z1860 98),(R Z5109 u84 84),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2770 u125 125),(R Z5803 u107 107),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z3983 u12 12) u76 76) u86 86),Z7188,(R u7 Z335 7)⟩,⟨(R u56 Z1201 56),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u56 Z2038 56),(R Z5250 u86 86),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6681 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z623,Z4116,Z7325,Z623⟩,⟨Z1476,(R (R Z4853 u12 12) u76 76),Z1476,Z1476⟩,⟨Z2318,(R Z5397 u90 90),Z2318,Z2318⟩,⟨Z3412,(R Z6808 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z774,(R Z4308 u90 90),Z7518,Z774⟩,⟨(R u1 Z1675 1),Z4972,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u98 Z2589 98),Z5568,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3609,Z6923,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,Z6975,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4399,Z7583,(R u1 Z814 1)⟩,⟨(R u98 Z1754 98),Z5008,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2644,Z5633,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,(R Z7097 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u86 86),Z4650,Z7778,(R Z1073 u86 86)⟩,⟨Z1914,(R Z5144 u84 84),Z1914,Z1914⟩,⟨(R Z2874 u120 120),Z5955,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z386,(R (R (R Z4014 u12 12) u76 76) u107 107),Z7222,Z386⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2082 u120 120),(R Z5296 u86 86),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3203 126),Z6742,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,(R Z4171 u84 84),(R Z7385 u111 111),Z663⟩,⟨Z1565,(R (R Z4890 u12 12) u76 76),Z1565,Z1565⟩,⟨(R Z2427 u63 63),Z5443,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3458,(R (R Z6845 u28 28) u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R (R Z6999 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z864,Z4455,(R Z7615 u111 111),Z864⟩,⟨Z1794,(R (R Z5059 u84 84) u86 86),Z1794,Z1794⟩,⟨Z2665,Z5685,Z2665,Z2665⟩⟩,⟨⟨Z295,Z3864,(R (R Z7135 u28 28) u52 52),Z295⟩,⟨(R u7 Z1137 7),Z4715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6271,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4035 u12 12) u76 76),(R Z7262 u111 111),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z4814 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2196,(R Z5344 u90 90),Z2196,Z2196⟩,⟨Z3317,(R Z6761 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z4226 u86 86),(R Z7449 u28 28),Z692⟩,⟨Z1606,(R Z4922 u86 86),Z1606,Z1606⟩,⟨Z2497,(R Z5479 u107 107),Z2497,Z2497⟩,⟨Z3517,Z6887,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,Z7042,(R u65 Z66 65)⟩,⟨Z926,(R Z4518 u107 107),(R Z7690 u28 28),Z926⟩,⟨(R u98 Z1846 98),(R (R Z5080 u84 84) u90 90),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2743 u54 54),Z5728,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),Z3947,(R Z7167 u111 111),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z5227 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6525 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,Z4076,(R Z7297 u28 28),Z531⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4836 u12 12) u76 76),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5368 u90 90),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3359,Z6793,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4279 u90 90) u107 107),(R Z7499 u52 52),(R u7 Z723 7)⟩,⟨Z1650,(R Z4944 u90 90),Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z5534,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6905,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z157,Z3786,Z7061,Z157⟩,⟨Z976,(R Z4600 u107 107),(R (R Z7739 u28 28) u52 52),Z976⟩,⟨Z1864,(R Z5119 u84 84),Z1864,Z1864⟩,⟨(R u126 Z2815 126),Z5817,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z3987 u12 12) u76 76) u90 90),Z7193,(R u7 Z339 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z4770 u12 12) u76 76) u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2047 56),(R (R Z5259 u86 86) u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3105,Z6715,Z3105,Z3105⟩⟩,⟨⟨Z629,(R (R Z4128 u84 84) u90 90),(R Z7333 u28 28),Z629⟩,⟨Z1487,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5404 u90 90),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3420,Z6814,Z3420,Z3420⟩⟩,⟨⟨Z782,(R Z4335 u107 107),(R Z7526 u28 28),Z782⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4983,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2599,Z5591,Z2599,Z2599⟩,⟨Z3614,Z6933,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R Z6979 u111 111),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z4407,(R Z7588 u28 28),(R u1 Z825 1)⟩,⟨(R u98 Z1761 98),Z5029,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2648,Z5655,Z2648,Z2648⟩⟩,⟨⟨Z247,Z3833,(R Z7104 u111 111),Z247⟩,⟨Z1079,Z4658,(R Z7824 u111 111),Z1079⟩,⟨Z1923,(R Z5165 u84 84),Z1923,Z1923⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6007,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4018 u12 12) u76 76),(R Z7228 u28 28),(R u1 Z395 1)⟩,⟨Z1353,(R (R (R Z4795 u12 12) u76 76) u90 90),Z1353,Z1353⟩,⟨(R u57 Z2099 57),(R Z5308 u86 86),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3255 127),(R Z6746 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z674,(R (R Z4192 u86 86) u90 90),Z7398,Z674⟩,⟨Z1580,(R (R Z4899 u12 12) u76 76),Z1580,Z1580⟩,⟨Z2459,Z5452,Z2459,Z2459⟩,⟨Z3472,Z6865,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7018,(R u65 Z34 65)⟩,⟨Z882,(R Z4479 u107 107),(R Z7627 u111 111),Z882⟩,⟨(R Z1815 u107 107),(R (R (R Z5064 u84 84) u86 86) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2706,Z5691,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z302 7),Z3874,(R Z7143 u52 52),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z1962 98),(R (R Z5203 u86 86) u90 90),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2955 121),Z6335,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4044 u12 12) u76 76),(R Z7275 u111 111),(R (R Z462 u12 12) u42 42)⟩,⟨Z1384,(R (R Z4819 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2206,(R Z5350 u90 90),Z2206,Z2206⟩,⟨Z3323,Z6767,Z3323,Z3323⟩⟩,⟨⟨(R Z702 u110 110),(R Z4235 u86 86),(R Z7459 u52 52),(R Z702 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z4928 u86 86) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2501 u110 110) u111 111),Z5486,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3524,(R Z6891 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3759,Z7047,(R u98 (R u65 Z70 65) 98)⟩,⟨Z941,Z4526,Z7698,Z941⟩,⟨Z1850,(R Z5088 u84 84),Z1850,Z1850⟩,⟨Z2751,Z5736,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3974 u12 12) u76 76),Z7175,(R u71 Z327 71)⟩,⟨Z1184,(R (R (R Z4755 u12 12) u76 76) u84 84),Z1184,Z1184⟩,⟨(R u71 Z2007 71),(R Z5231 u86 86),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R Z6555 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4092,Z7308,(R (R Z544 u76 76) u107 107)⟩,⟨Z1458,(R (R Z4842 u12 12) u76 76),Z1458,Z1458⟩,⟨(R u106 Z2280 106),(R (R Z5384 u90 90) u107 107),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3376,Z6797,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),(R Z4288 u90 90),Z7506,(R u71 Z739 71)⟩,⟨Z1654,Z4954,Z1654,Z1654⟩,⟨(R u121 Z2548 121),Z5538,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z6911,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3803,Z7068,Z164⟩,⟨Z1023,(R Z4614 u107 107),(R (R Z7751 u28 28) u111 111),Z1023⟩,⟨Z1876,(R Z5125 u84 84),Z1876,Z1876⟩,⟨(R u56 Z2828 56),Z5824,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3991 u12 12) u76 76),(R Z7199 u111 111),(R u7 Z343 7)⟩,⟨Z1235,(R (R (R Z4776 u12 12) u76 76) u86 86),Z1235,Z1235⟩,⟨Z2057,(R (R Z5279 u86 86) u107 107),Z2057,Z2057⟩,⟨Z3115,Z6719,Z3115,Z3115⟩⟩,⟨⟨Z641,(R Z4139 u84 84),Z7346,Z641⟩,⟨(R Z1497 u125 125),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2351 62),Z5420,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R Z6827 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z788,Z4343,Z7546,Z788⟩,⟨(R u65 Z1700 65),Z4991,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5600,Z2613,Z2613⟩,⟨Z3618,Z6939,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z6985,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4427,(R Z7593 u28 28),(R u65 Z845 65)⟩,⟨Z1770,Z5034,Z1770,Z1770⟩,⟨Z2656,(R Z5673 u107 107),Z2656,Z2656⟩⟩,⟨⟨Z267,Z3840,Z7112,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),Z4667,(R (R Z7830 u52 52) u111 111),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1933,(R Z5170 u84 84),Z1933,Z1933⟩,⟨(R u57 Z2936 57),Z6031,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4023 u12 12) u76 76),Z7243,(R u1 Z404 1)⟩,⟨(R Z1363 u28 28),(R (R Z4801 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z5318 u90 90) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z6751,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z679,(R Z4203 u86 86),(R Z7413 u28 28),Z679⟩,⟨(R u127 Z1588 127),(R Z4910 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2467,Z5458,Z2467,Z2467⟩,⟨Z3500,(R Z6876 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7027,(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4492,Z7638,(R (R Z913 u84 84) u86 86)⟩,⟨Z1823,(R (R Z5068 u84 84) u86 86),Z1823,Z1823⟩,⟨(R Z2716 u84 84),Z5700,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z308 7),Z3878,(R Z7155 u111 111),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R (R Z4739 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u110 110),(R (R Z5213 u86 86) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),Z6407,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4059 u90 90),Z7283,(R u106 Z484 106)⟩,⟨Z1389,(R (R Z4824 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2210,(R Z5356 u90 90),Z2210,Z2210⟩,⟨Z3335,(R Z6776 u111 111),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R Z4248 u86 86),Z7489,(R u7 Z707 7)⟩,⟨Z1637,(R Z4932 u86 86),Z1637,Z1637⟩,⟨(R Z2506 u110 110),Z5494,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R Z7051 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z4531,(R Z7716 u52 52),Z961⟩,⟨(R u98 Z1856 98),(R Z5096 u84 84),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2761,(R Z5796 u107 107),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7181,(R u71 Z331 71)⟩,⟨Z1193,(R (R (R Z4760 u12 12) u76 76) u84 84),Z1193,Z1193⟩,⟨(R u71 Z2019 71),(R Z5241 u86 86),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6635,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z615,Z4103,Z7314,Z615⟩,⟨(R Z1470 u30 30),(R (R Z4847 u12 12) u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,(R Z5391 u90 90),Z2295,Z2295⟩,⟨Z3385,Z6802,Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z4295 u90 90),Z7513,Z758⟩,⟨Z1658,Z4960,Z1658,Z1658⟩,⟨Z2560,Z5562,Z2560,Z2560⟩,⟨Z3593,Z6918,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3809,Z7075,(R Z190 u84 84)⟩,⟨Z1032,Z4624,(R (R Z7757 u28 28) u52 52),Z1032⟩,⟨Z1894,(R Z5131 u84 84),Z1894,Z1894⟩,⟨Z2838,Z5833,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3996 u12 12) u76 76),Z7204,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z4780 u12 12) u76 76) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5285 u86 86),Z2069,Z2069⟩,⟨(R Z3119 u122 122),Z6725,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z649,(R Z4146 u84 84),(R Z7357 u28 28),Z649⟩,⟨(R u126 Z1536 126),(R (R Z4878 u12 12) u76 76),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2364 62),Z5426,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,Z6834,Z3443,Z3443⟩⟩,⟨⟨Z800,Z4351,(R Z7559 u52 52),Z800⟩,⟨(R u106 (R u98 Z1740 98) 106),Z4996,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2633,(R Z5619 u107 107),Z2633,Z2633⟩,⟨Z3642,(R Z6957 u52 52),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38225 ok38225)
