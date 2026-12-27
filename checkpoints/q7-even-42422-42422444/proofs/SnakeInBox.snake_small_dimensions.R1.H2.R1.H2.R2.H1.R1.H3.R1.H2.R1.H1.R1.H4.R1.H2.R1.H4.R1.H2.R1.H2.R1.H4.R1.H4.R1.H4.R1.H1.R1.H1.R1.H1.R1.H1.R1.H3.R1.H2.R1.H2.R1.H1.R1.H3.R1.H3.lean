import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31283 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 15033172008) (lf 59926672416781) (lf 59926672416781)) (node (lf 9002984002601856041108) (lf 125351037042746) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 828753600296828940) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302673) (lf 15033524320) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 1144008871808286764) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 9371981922920320254016) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 6272586621870053474326) (lf 3162407) (lf 3162407))) (node (node (lf 1777815) (lf 1116978477548339228) (lf 1777815) (lf 1777815)) (node (lf 1144019320927797406) (lf 125351036928052) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13134604257418382180388) (lf 1026937269984608340) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342667) (lf 104465953177632) (lf 3342667) (lf 3342667))) (node (node (lf 2886000675) (lf 9372062967922403770396) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061188665412) (lf 864791189785149494) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1007667) (lf 134701180551200) (lf 1007667) (lf 1007667)) (node (lf 3391869) (lf 7674701309857208188966) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 136347495333899) (lf 1597587) (lf 1597587)) (node (lf 846773498580123812) (lf 1008926169741606952) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53332287348809) (lf 1117009263874179130) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 972878683977744396) (lf 3260675) (lf 3260675))) (node (node (lf 5436219409) (lf 119856096297046) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621479630) (lf 119852807929928) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506477) (lf 7305703369191469744150) (lf 3506477) (lf 3506477))) (node (node (lf 981871590588432522) (lf 10469457948) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 126450682888244) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 1026940568519524438) (lf 16040911015) (lf 16040911015)) (node (lf 3178841) (lf 6494001601647080685604) (lf 3178841) (lf 3178841))) (node (node (lf 29139809902597) (lf 4832264232) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449731143) (lf 116560447045686) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 118759604838488) (lf 991349) (lf 991349)) (node (lf 774704900767711243) (lf 891813893100847152) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 11074183301) (lf 4832313355) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 864785690750517292) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357961290) (lf 1144050653250650170) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 1144037459983581280) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1008900880974135340) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738332016672) (lf 1144040757645852744) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473719) (lf 936833390257373210) (lf 3473719) (lf 3473719))) (node (node (lf 990878240020267148) (lf 1026906483658915868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021443) (lf 1144030862041055284) (lf 55531042021443) (lf 55531042021443)) (node (lf 15973564586) (lf 9150612001129799385178) (lf 15973564586) (lf 15973564586)) (node (lf 3375461) (lf 882806693040783396) (lf 3375461) (lf 3375461))) (node (node (lf 56628540153895) (lf 1026920777309929512) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502259728) (lf 1008906378532274230) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647)) (node (lf 1026906483658555399) (lf 1071961177267748926) (lf 1026906483658555399) (lf 1026906483658555399)))) (node (node (node (lf 1155085) (lf 105558888153099) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 819749695953223724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999919527894007962) (lf 139650862661696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 7969741118750436147220) (lf 3277083) (lf 3277083))) (node (node (lf 10537312389) (lf 774704901707366428) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956079) (lf 864791188308672564) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 125358956118106) (lf 15504023779) (lf 15504023779)) (node (lf 3457347) (lf 909828290133966874) (lf 3457347) (lf 3457347))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 1117018059967332404) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911055) (lf 134702523580428) (lf 16040911055) (lf 16040911055)) (node (lf 3391859) (lf 8191327236412815376420) (lf 3391859) (lf 3391859))) (node (node (lf 1400875) (lf 1026926274868150312) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9371981917422762115126) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 747674506507845644) (lf 16711884985) (lf 16711884985)) (node (lf 126450682626055) (lf 7674728344649111994430) (lf 126450682626055) (lf 126450682626055))))) (node (node (node (node (lf 286731) (lf 3892740107) (lf 286731) (lf 286731)) (node (lf 11068532859376786292748) (lf 17046683688) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 14227767354) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388959) (lf 828755799320117260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433739) (lf 16644137080) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 8412580083304722071596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701911) (lf 14630469704) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408169) (lf 101165136347158) (lf 3408169) (lf 3408169))) (node (node (lf 1777849) (lf 819740898920677404) (lf 1777849) (lf 1777849)) (node (lf 175926223028256) (lf 12885426228) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 8486484175180238897236) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260753) (lf 118759604551712) (lf 3260753) (lf 3260753))) (node (node (lf 12013838499) (lf 94562832187432) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 8486367065097252634678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111830139851395718072385586) (lf 1103478676735262756) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3506557) (lf 7969876236634862157862) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 12214951990) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580074636) (lf 1144034160575987752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769429) (lf 125351037157434) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 1450129) (lf 139646433148939) (lf 1450129) (lf 1450129)) (node (lf 105015642841255) (lf 125355869110316) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621381278) (lf 136347495612488) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244337) (lf 936849887629803542) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 1116978477548388380) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 704564) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1026943867054456918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987))) (node (node (lf 55528894275589) (lf 119852807651368) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966989007) (lf 125356540198966) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053)) (node (lf 819740897712504843) (lf 1071957878195994672) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 319495) (lf 116553870163979) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 94563771777068) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825607806998102042) (lf 1008911876090298432) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178773) (lf 101165002129428) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 85765396955164) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 8265123224305089069100) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179345) (lf 123159530176596) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 6272640667264605274138) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651824268) (lf 10469687324) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11953940559313576148996) (lf 126450683002932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 8486529217773582450784) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 999900283352629284) (lf 3506533) (lf 3506533))) (node (node (lf 88859811084653856798556166) (lf 4832313384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 1144014369366655030) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130743) (lf 6051225687487578062860) (lf 16712130743) (lf 16712130743)) (node (lf 1144000076588236828) (lf 972885284000301124) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 95118293082253) (lf 1144019866924613643) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 9150404810258172526636) (lf 12953460909) (lf 12953460909)) (node (lf 6241869853) (lf 1026926274868330560) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 891813891221798932) (lf 3391773) (lf 3391773))) (node (node (lf 954848892909928580) (lf 8264916049926136627228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 100061329932340) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892579) (lf 125359358771296) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 7969885237237047148570) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 1026906483659030556) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1144050653250650164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 1103464382010146836) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539315) (lf 7231916401692590342182) (lf 3539315) (lf 3539315))) (node (node (lf 11745468587) (lf 589864) (lf 11745468587) (lf 11745468587)) (node (lf 51132995510293) (lf 954868679756480570) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007675) (lf 882782497342226444) (lf 1007675) (lf 1007675)) (node (lf 819749693805658123) (lf 7969885257028256448574) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 425995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 1026937269984591912) (lf 103915728511147) (lf 103915728511147)) (node (lf 47834326425623) (lf 15301640250) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 7969759128750899150860) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1695919) (lf 116554004594699) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 954857684640268332) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 16643981384) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 7305649325995941199894) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 8043600157037493141532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 1035933474257109044) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 9150593983432754987092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 999903577189629984) (lf 3424597) (lf 3424597))) (node (node (lf 15235080355) (lf 981879282806915112) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 954863182198407222) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 1103500666968145956) (lf 2007219) (lf 2007219)) (node (lf 3408255) (lf 7969930279830390702118) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630683653) (lf 981884780365135883) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 1035953265466703912) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 1026940568519524410) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 8191327223218675843084) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 1144034160575987723) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 954857684774584364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690051105) (lf 1035947767908483144) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391797) (lf 8191210135125922136086) (lf 3391797) (lf 3391797))) (node (node (lf 10477894764999764770828) (lf 864776896133988380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624729795) (lf 15435874356) (lf 13624729795) (lf 13624729795)) (node (lf 2040037) (lf 1035953265466703958) (lf 2040037) (lf 2040037)) (node (lf 3318163) (lf 7969759141945038684196) (lf 3318163) (lf 3318163))) (node (node (lf 94569074278532) (lf 136347495333928) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 954863182332723254) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079)) (node (lf 10469212171) (lf 7969885249331675054128) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 106507) (lf 125351036928007) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1035922479140732972) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 1144019866924679232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 936830091722489876) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122323) (lf 85767678656540) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565801250972) (lf 9150593961442522431532) (lf 105565801250972) (lf 105565801250972)) (node (lf 123709958095056) (lf 139652204838996) (lf 123709958095056) (lf 123709958095056)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 1026940568519524404) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958119) (lf 9371981940512506298464) (lf 1958119) (lf 1958119)) (node (lf 3424615) (lf 7305793448880598712356) (lf 3424615) (lf 3424615))) (node (node (lf 126456052375714) (lf 119852807700520) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107619411) (lf 9150566945342316298294) (lf 6107619411) (lf 6107619411)) (node (lf 1144050661371723958) (lf 828747003226963980) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 3892641803) (lf 972886383511928902) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 774698310208405636) (lf 14227767307) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 11543199788) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 9150566950839874437184) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 7674728321559367811092) (lf 3522845) (lf 3522845))) (node (node (lf 10256632915856606773254) (lf 85765799706652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117023) (lf 1116992771199516724) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 126459138850916) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 936838887815544864) (lf 3293511) (lf 3293511))) (node (node (lf 35736342732817) (lf 8412697168098940895260) (lf 35736342732817) (lf 35736342732817)) (node (lf 15436669122) (lf 981884780365168694) (lf 15436669122) (lf 15436669122)) (node (lf 1712305) (lf 1103496267847827476) (lf 1712305) (lf 1712305)) (node (lf 3424633) (lf 882806693175001126) (lf 3424633) (lf 3424633))) (node (node (lf 1417261) (lf 123151745351720) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 1026926274868150330) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 6125057699778824273932) (lf 893021) (lf 893021)) (node (lf 11543863340) (lf 8191327250706466537534) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1597573) (lf 119852807651339) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 119852807929896) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 981901273039798330) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 855785093665898508) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 1008922874092453972) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1026915279751938092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 1026937269984591944) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375405) (lf 7010510428015306260502) (lf 3375405) (lf 3375405))) (node (node (lf 711654513434574986) (lf 9150404801462079504412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272048) (lf 5771952180) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012120989734) (lf 9371972926716181774420) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359063) (lf 972891874627551264) (lf 3359063) (lf 3359063))) (node (node (lf 29139809902627) (lf 1144008871808172072) (lf 29139809902627) (lf 29139809902627)) (node (lf 5302214727) (lf 1026920777310076982) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 134703329247300) (lf 1859795) (lf 1859795)) (node (lf 3539327) (lf 972878685991010346) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1613957) (lf 1026920777309929483) (lf 1613957) (lf 1613957)) (node (lf 7449468971) (lf 1144040757645852712) (lf 7449468971) (lf 7449468971)) (node (lf 136354476007636) (lf 1144037459110920250) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293453) (lf 828747003763834900) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 1026943869671735392) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 8486457131592242069548) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555800609) (lf 1117015860944044104) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522869) (lf 101165404782618) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 954848888547246108) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 981901273039798324) (lf 15235375299) (lf 15235375299)) (node (lf 16040681643) (lf 8412724223781565628506) (lf 16040681643) (lf 16040681643)) (node (lf 3440993) (lf 7305703376888051138596) (lf 3440993) (lf 3440993))) (node (node (lf 1026915284114751620) (lf 100060390408232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412361) (lf 8486457137089800208438) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679)) (node (lf 85767678558219) (lf 909831590682116158) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1155211) (lf 105557948629003) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 7084369473998944649260) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253867210) (lf 123158187999296) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 7674584206371291693076) (lf 3326231) (lf 3326231))) (node (node (lf 10182981046450943836164) (lf 1035913683047612444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244511) (lf 9150620983040286703660) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 15435874390) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 8191120065332397817882) (lf 3473729) (lf 3473729))) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 125358554259588) (lf 1026943867054456884) (lf 125358554259588) (lf 125358554259588)) (node (lf 17114718439) (lf 1103463281961631756) (lf 17114718439) (lf 17114718439)) (node (lf 3309935) (lf 7969885242734605287460) (lf 3309935) (lf 3309935))) (node (node (lf 1333091880732508196) (lf 105557948629032) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 9150593966940080570422) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 119852807553035) (lf 999913478834339920) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 385035) (lf 14630469639) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 1008900880973905964) (lf 3557187603) (lf 3557187603)) (node (lf 15101304989) (lf 9150593972437638709312) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 8191291198819703324692) (lf 3277089) (lf 3277089))) (node (node (lf 12282159251) (lf 85767678754844) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656622) (lf 475188) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13134604257418382426180) (lf 139653412798566) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162443) (lf 882796790993436704) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652048) (lf 9150593952646429409308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 1116992771199549494) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 1103473178237517846) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 972878685722574886) (lf 3539321) (lf 3539321))) (node (node (lf 59926403964965) (lf 139646433034280) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 116553870278714) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 7010501415318493364236) (lf 1810621) (lf 1810621)) (node (lf 981879282806915083) (lf 8191327254005001420868) (lf 981879282806915083) (lf 981879282806915083)))))) (node (node (node (node (node (lf 155655) (lf 1116987273641295883) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 15301640232) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 126450682888250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 7010510422517748121612) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433745) (lf 15301959780) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034767) (lf 9372062987713613070400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 828747003898052630) (lf 3227943) (lf 3227943))) (node (node (lf 1515669) (lf 1144000075715215388) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 136347495383092) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 1117009263874195540) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 107764488110112) (lf 3178833) (lf 3178833))) (node (node (lf 3422904355) (lf 819749693805658152) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061658452036) (lf 8043645207327418089526) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 811091) (lf 16443179040) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 7969849215037097885734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 139646432870411) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 1026940568519524392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769431) (lf 1144030862041055290) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 999900281742016524) (lf 3285391) (lf 3285391))) (node (node (lf 1187981) (lf 123151745466379) (lf 1187981) (lf 1187981)) (node (lf 105015777091735) (lf 11543429164) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708908190) (lf 123151745466440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 7969786155846221561878) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 981870486714007580) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 136347495497780) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 1035947767908483158) (lf 16577781959) (lf 16577781959)) (node (lf 3227993) (lf 828753601907441700) (lf 3227993) (lf 3227993))) (node (node (lf 55528894308389) (lf 426024) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 12214517814) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 1103500668712976446) (lf 958565) (lf 958565)) (node (lf 774704907143184412) (lf 936849889374634032) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221666949) (lf 475143) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 94562832252972) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 12885491776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260687) (lf 7969687075554907602964) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 1117018059967332363) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1026915279752052780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944727638820388896) (lf 1144050653250650184) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522871) (lf 972862187813208090) (lf 3522871) (lf 3522871))) (node (node (lf 990895282651873428) (lf 1035913683047874588) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042054213) (lf 119852807929908) (lf 55531042054213) (lf 55531042054213)) (node (lf 15168258218) (lf 9371972930014716657754) (lf 15168258218) (lf 15168258218)) (node (lf 3391845) (lf 891813892295540772) (lf 3391845) (lf 3391845))) (node (node (lf 56628540137507) (lf 1035927976698888232) (lf 56628540137507) (lf 56628540137507)) (node (lf 1513262256791027728) (lf 1026920777310191670) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575)) (node (lf 1026906483658555403) (lf 891820490707484740) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 80999653353768227677749252) (lf 981890277923356683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 8264961094718503436332) (lf 11879702701) (lf 11879702701)) (node (lf 1810525) (lf 9371900858127027437632) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 7674638249566820237332) (lf 3293467) (lf 3293467))) (node (node (lf 14295474325) (lf 774704902646890524) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956063) (lf 100060390408244) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876195) (lf 126458467762266) (lf 1876195) (lf 1876195)) (node (lf 3178821) (lf 999900282681540634) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 9371900838335818137628) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1144039658134208564) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718415) (lf 1103489670241091596) (lf 17114718415) (lf 17114718415)) (node (lf 3424627) (lf 8781623046772594769956) (lf 3424627) (lf 3424627))) (node (node (lf 32438747504683) (lf 1035933474257109032) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 9372062982216054931510) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521802424) (lf 765688905285763084) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 136347495235595) (lf 7969876249829001691198) (lf 136347495235595) (lf 136347495235595))))) (node (node (node (node (lf 548875) (lf 105557411659787) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 116554004594728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 704570) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310257855) (lf 7010528436916257636364) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695883) (lf 17046683655) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 9150449846254446313516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701903) (lf 15033172040) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457321) (lf 855766396733489174) (lf 3457321) (lf 3457321))) (node (node (lf 118759605059732) (lf 100066027552796) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926222913568) (lf 105558888153140) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 9150566961834990714964) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 122058139484192) (lf 3342673) (lf 3342673))) (node (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 9150449851752004452406) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 134702523777060) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 7674737338654227218470) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 954863182198259723) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1026943867054456872) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 126450683002938) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 7305793435686459179020) (lf 3514795) (lf 3514795))) (node (node (lf 1712273) (lf 1008926169741606923) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 126455380754476) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144036915530023070) (lf 139646433149000) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260721) (lf 999900282413105174) (lf 3260721) (lf 3260721))) (node (node (lf 51129237069845) (lf 1144000075715264540) (lf 51129237069845) (lf 51129237069845)) (node (lf 13624713411) (lf 14630469684) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 1035951066443415638) (lf 1892581) (lf 1892581)) (node (lf 3490139) (lf 8191102056431446442020) (lf 3490139) (lf 3490139))) (node (node (lf 88255274378863047984037892) (lf 123151745187880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 126456051843126) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 666609712812425228) (lf 2007269) (lf 2007269)) (node (lf 819740903416971292) (lf 7231979457584931782704) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 581639) (lf 5771837451) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 981879282806980652) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350227) (lf 1026926274868215872) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 855765297221861396) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 85765799608348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 125358553464916) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473723) (lf 828753601236353050) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 119857237147676) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 136347495612468) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 9150612004428334268512) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539301) (lf 1071957877390688292) (lf 3539301) (lf 3539301))) (node (node (lf 88859811120685952352403462) (lf 475176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 8265123229802647207990) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 6125012663782550487052) (lf 17114783975) (lf 17114783975)) (node (lf 94560953106443) (lf 999906881764573252) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 95118293049477) (lf 589831) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 6510321749) (lf 1116998268757917760) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 936849887495585812) (lf 3440925) (lf 3440925))) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 981884780365135924) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 126458870415456) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 765702099425329184) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 1035913683047989276) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 100060390441014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958097) (lf 1103472078591655956) (lf 1958097) (lf 1958097)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 11611234467) (lf 116553870278696) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400632900) (lf 105558888153146) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007725) (lf 891789696731185164) (lf 1007725) (lf 1007725)) (node (lf 94561892663307) (lf 8191246185913173721150) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 1138821) (lf 1138740) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 15435874362) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 8191120057635816423436) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 927837191354318986) (lf 116557561380948) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638307581975) (lf 94563771940908) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 17046683720) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 7674584207470803320854) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 8264961085922410414108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194305118384) (lf 1116998268757737524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219142) (lf 9371954912317672259668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 972885277557686304) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 1008900880973791272) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 100061330079798) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 134702523793446) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 8191327237512327004198) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155205) (lf 981884783653765174) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 1117018059967332392) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 1144034160575987770) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 7674521155976508391444) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 1144034161448697946) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 8043735273822407524396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 1144034160575987784) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 8191327228716233981974) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 8412580074508629049372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161600707) (lf 16643981364) (lf 14161600707) (lf 14161600707)) (node (lf 16644882660) (lf 1144039658134208598) (lf 16644882660) (lf 16644882660)) (node (lf 3342687) (lf 828759099465662500) (lf 3342687) (lf 3342687))) (node (node (lf 125355869642914) (lf 139646432870440) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 8043735279319965663286) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495)) (node (lf 10470121500) (lf 7969930285327948841008) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 221195) (lf 125351036928011) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1116987273641361452) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 116561118134336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 972858889278324756) (lf 3211543) (lf 3211543))) (node (node (lf 29139004465157) (lf 981870486713860124) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 14630469718) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375425) (lf 7305676349792728727578) (lf 3375425) (lf 3375425))) (node (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 125357547602052) (lf 1035947767908483124) (lf 125357547602052) (lf 125357547602052)) (node (lf 2089199) (lf 9372063005305799114848) (lf 2089199) (lf 2089199)) (node (lf 3457383) (lf 7674728330355460833316) (lf 3457383) (lf 3457383))) (node (node (lf 126456052433063) (lf 125351036928040) (lf 126456052433063) (lf 126456052433063)) (node (lf 5839151171) (lf 9371927874227233570870) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929)) (node (lf 105557411561483) (lf 999907981276201030) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 774704907278172292) (lf 14228217940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 954857684640153644) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 9371927879724791709760) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 7969876226739257507860) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044682629126) (lf 864776894657495068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200551833775) (lf 1144014369366392884) (lf 140200551833775) (lf 140200551833775)) (node (lf 59930162520133) (lf 136354743648356) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375433) (lf 972867685371379744) (lf 3375433) (lf 3375433))) (node (node (lf 53330676293661) (lf 8486484144393913319452) (lf 53330676293661) (lf 53330676293661)) (node (lf 15436726471) (lf 1008906378532044854) (lf 15436726471) (lf 15436726471)) (node (lf 15973613744) (lf 1103500665894404116) (lf 15973613744) (lf 15973613744)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 26941055131685) (lf 125351037042728) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1035933474257109050) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711434936395595868) (lf 6272631652368769122316) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 954857684640038923) (lf 7969885260326791331908) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1204363) (lf 119856096297012) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 123151745466408) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348821) (lf 1008922871206674490) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 1026937269984591883) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 1035922479140896812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 1035944469373550664) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 7231871356900223533078) (lf 3391789) (lf 3391789))) (node (node (lf 8043492070650799079562) (lf 9371765730346996776988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115490054320) (lf 119852807815220) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007335) (lf 9371981933915436531796) (lf 15504007335) (lf 15504007335)) (node (lf 3408215) (lf 999913472794427424) (lf 3408215) (lf 3408215))) (node (node (lf 55528894275619) (lf 100059182432296) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 1035927976699035702) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 134703463465030) (lf 1859763) (lf 1859763)) (node (lf 85771235328007) (lf 999900283755282474) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 10000375941) (lf 1026920779927552054) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 1144050653250650152) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1144039658134208570) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7010456383720266088468) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 1035951068926492768) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 53332287299617) (lf 1144037459110920264) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 855768595756744730) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 85767678918684) (lf 103914386186381) (lf 103914386186381)) (node (lf 8338874188302428700867) (lf 1008922871206674484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15235375275) (lf 8486511200076538052698) (lf 15235375275) (lf 15235375275)) (node (lf 3490145) (lf 7674638258362913259556) (lf 3490145) (lf 3490145))) (node (node (lf 125355869642884) (lf 12214255656) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502259728) (lf 9150539923744552026166) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663)) (node (lf 981870486713761799) (lf 936853188446388286) (lf 981870486713761799) (lf 981870486713761799)))) (node (node (node (lf 1269899) (lf 12885426183) (lf 1269899) (lf 1269899)) (node (lf 35737416572945) (lf 819749695013699628) (lf 35737416572945) (lf 35737416572945)) (node (lf 999920078253867162) (lf 125357211287616) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 828753600833699860) (lf 3162395) (lf 3162395))) (node (node (lf 10537312403) (lf 1116978477548240924) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956091) (lf 9371981911925203976236) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 16643981398) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 8781415875692177211418) (lf 3506497) (lf 3506497))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 1035951066443415604) (lf 47833655337027) (lf 47833655337027)) (node (lf 17114718415) (lf 1103464381473275916) (lf 17114718415) (lf 17114718415)) (node (lf 3342703) (lf 8191246171619522560036) (lf 3342703) (lf 3342703))) (node (node (lf 162730472685604) (lf 12885426216) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698569923) (lf 9371954895824997842998) (lf 14698569923) (lf 14698569923)) (node (lf 206716307144792) (lf 7674539165976971395084) (lf 206716307144792) (lf 206716307144792)) (node (lf 123151745089547) (lf 1071971072872398928) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 647199) (lf 14630469643) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 14832803997) (lf 9371954901322555981888) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 8781587009179482718228) (lf 3326241) (lf 3326241))) (node (node (lf 100066162565266) (lf 981870486713958428) (lf 100066162565266) (lf 100066162565266)) (node (lf 1144019871287656606) (lf 116553870164020) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13134604257418382426148) (lf 139654620758136) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195211) (lf 972868784883023904) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 864791188845625398) (lf 48933703852103) (lf 48933703852103)) (node (lf 974899) (lf 134702523662358) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 59926403964941) (lf 14227767336) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 5771952186) (lf 121510330671253) (lf 121510330671253)) (node (lf 16376365244) (lf 7305649320498383061004) (lf 16376365244) (lf 16376365244)) (node (lf 981879286095626284) (lf 8191327255104513048646) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 548871) (lf 1144008871808172043) (lf 548871) (lf 548871)) (node (lf 11068262641749675245580) (lf 15435874344) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834291348) (lf 136347495497786) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902398014) (lf 7231871351402665394188) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 100067571941522) (lf 8043645201829859950636) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825498701915) (lf 14227767368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 7010456384819777716246) (lf 3260711) (lf 3260711))) (node (node (lf 1777813) (lf 819740897981153308) (lf 1777813) (lf 1777813)) (node (lf 35738356162593) (lf 139646432919604) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 1144030862041071700) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 108863999754272) (lf 3211601) (lf 3211601))) (node (node (lf 11208532131) (lf 94561892663336) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 134703328296992) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 7305793449980110340134) (lf 3441021) (lf 3441021)))) (node (node (node (lf 873787397950750852) (lf 100059450884107) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846773498580123788) (lf 1035947767908483112) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526426882121) (lf 119852807929914) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 1071957875780075532) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 125351037157387) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 119858310889516) (lf 135802505339063) (lf 135802505339063)) (node (lf 1144037465621479582) (lf 125351037157448) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178801) (lf 8191147084731138834454) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 1008892084880883740) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 139646433034292) (lf 5570617411) (lf 5570617411)) (node (lf 16577781927) (lf 1117012562409111638) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 7231871364596804927524) (lf 3359067) (lf 3359067))) (node (node (lf 29140078338053) (lf 116553870114856) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027448523) (lf 119858981978166) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 1103500669115629636) (lf 958549) (lf 958549)) (node (lf 85765396856843) (lf 972878686393663536) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 13221798021) (lf 475147) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 11543150636) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357895706) (lf 105558888218688) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293455) (lf 747678904554356756) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 1144039659006836836) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 1035922479141011500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025212121) (lf 14227783764) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873420) (lf 1116978477548503068) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042021381) (lf 123151745466420) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857051963562) (lf 9371981937213971415130) (lf 130857051963562) (lf 130857051963562)) (node (lf 3424613) (lf 936849888569327652) (lf 3424613) (lf 3424613))) (node (node (lf 56628540203047) (lf 1144014369366392872) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206735) (lf 1035927976699150390) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 8781316788803793485836) (lf 17114800375) (lf 17114800375)) (node (lf 1116978477548142603) (lf 909834889216999492) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 9887580933094851559428) (lf 1008911876090232843) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460911) (lf 8412535047308448284716) (lf 12953460911) (lf 12953460911)) (node (lf 6510321755) (lf 981890277923536960) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 855785094202769428) (lf 3326235) (lf 3326235))) (node (node (lf 14295408773) (lf 94568469331996) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 12214255668) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 136354072559706) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453340374375221149722) (lf 3227973) (lf 3227973))) (node (node (lf 14966579355) (lf 981870486714236956) (lf 14966579355) (lf 14966579355)) (node (lf 56630687948871) (lf 1117019159478976564) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718383) (lf 1103496267310956556) (lf 17114718383) (lf 17114718383)) (node (lf 3473779) (lf 828755801064947750) (lf 3473779) (lf 3473779))) (node (node (lf 10994466657705893576714) (lf 1116998268757737512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 46734814781461) (lf 105557948629050) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 101164465258508) (lf 1040507) (lf 1040507)) (node (lf 139646432772107) (lf 8781532989073698357310) (lf 139646432772107) (lf 139646432772107))))) (node (node (node (node (lf 286739) (lf 4832264203) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 981901273039798312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641470535) (lf 14630469690) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773386943) (lf 7305676342096147333132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433759) (lf 17046683659) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 9371810775139363586092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451415) (lf 15301640264) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 6272631657866327261206) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 7822239228152575868956) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 981890277923356724) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365639) (lf 9371927890719907987540) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 936853181466918944) (lf 3375445) (lf 3375445))) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 9371810780636921724982) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 101166076616740) (lf 2007267) (lf 2007267)) (node (lf 3359103) (lf 7969885243834116915238) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 954863185889493046) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1035951066443415592) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769417) (lf 136347495612474) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7969876222341210996748) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 1008926172627337306) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1008926169741606984) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 864776895194464284) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 15033172020) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 1117015860944044118) (lf 16711999717) (lf 16711999717)) (node (lf 3539291) (lf 828755800930730020) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 125351036878888) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 136351656640566) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253)) (node (lf 85765799510027) (lf 7305793455477668479024) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1179780) (lf 119852807700491) (lf 1179780) (lf 1179780)) (node (lf 16040452267) (lf 1008900880973856812) (lf 16040452267) (lf 16040452267)) (node (lf 122610379350219) (lf 1035933474257174592) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 882786895388737556) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 85766739132444) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 8412724198492798189612) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 126458065109076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 6494019610548032061466) (lf 3506491) (lf 3506491))) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 139646433148980) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438291503) (lf 9371972933313251541088) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359079) (lf 7231979450987862016036) (lf 3359079) (lf 3359079))) (node (node (lf 100067236438178) (lf 116553870164008) (lf 100067236438178) (lf 100067236438178)) (node (lf 5839167571) (lf 8412697182392592056374) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927)) (node (lf 3489988619) (lf 1071964475802632260) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 6346382602072256233604) (lf 123154631229512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 864785690750566444) (lf 12953460881) (lf 12953460881)) (node (lf 6510321693) (lf 8412697187890150195264) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 999900282278887444) (lf 3473693) (lf 3473693))) (node (node (lf 47832446984211) (lf 9150359765465805717532) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200686117047) (lf 1008906378532012084) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859779) (lf 136354475212896) (lf 1859779) (lf 1859779)) (node (lf 3227975) (lf 101166075904032) (lf 3227975) (lf 3227975))) (node (node (lf 35736342749213) (lf 1116978477548617756) (lf 35736342749213) (lf 35736342749213)) (node (lf 13826056386) (lf 12214288438) (lf 13826056386) (lf 13826056386)) (node (lf 1958065) (lf 1103473178103300116) (lf 1958065) (lf 1958065)) (node (lf 3375481) (lf 7969786164642314584102) (lf 3375481) (lf 3375481))) (node (node (lf 11745452195) (lf 5771952168) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726248130400632852) (lf 981890277923356730) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007709) (lf 936825693675978764) (lf 1007709) (lf 1007709)) (node (lf 864785690750451723) (lf 7969930293024530235454) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 1204357) (lf 116553870114827) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 1117009263874179112) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151174) (lf 16643981370) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203706269886) (lf 828759097855049740) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1187857) (lf 981901273039798283) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 981879282807144492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862875) (lf 116554004594760) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 7969732112650693017622) (lf 3260715) (lf 3260715))) (node (node (lf 120407194837147) (lf 8412535038512355262492) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624304824) (lf 589876) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 8486529211176512684116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 999906875724562464) (lf 3490133) (lf 3490133))) (node (node (lf 15235113123) (lf 1035922479140667432) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 981884780365283382) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 134702523826218) (lf 2023635) (lf 2023635)) (node (lf 3473791) (lf 828759099868315690) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1220741) (lf 1008906378532012043) (lf 1220741) (lf 1220741)) (node (lf 3154468903) (lf 1144039658134208552) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 1035951066443415610) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 6125012668180596998164) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 1026943867054456839) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 8265096202707324796972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 1026943867054456904) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 747682203089240090) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 9371810766343270563868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 17046683700) (lf 15235342531) (lf 15235342531)) (node (lf 16040878283) (lf 1144040757645852758) (lf 16040878283) (lf 16040878283)) (node (lf 3375457) (lf 7010555471708161441828) (lf 3375457) (lf 3375457))) (node (node (lf 1026915284114751620) (lf 100059450884136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 8265096208204882935862) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479)) (node (lf 954848888546885643) (lf 882809992917844030) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 352267) (lf 136347495383051) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1144008871808237612) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 12885606464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 828752501322055700) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 1008892084880736284) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 9150611975841031946284) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709823844560) (lf 15033172054) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408193) (lf 7453250302382673575962) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 139648446742556) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1117012562409111604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958095) (lf 9371981942711529554020) (lf 1958095) (lf 1958095)) (node (lf 3539303) (lf 7969876235535350530084) (lf 3539303) (lf 3539303))) (node (node (lf 1035927981531652258) (lf 136347495383080) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698586323) (lf 8412724203990356328502) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 7231817308207136849932) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 116553870016523) (lf 1071965575314260038) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 647185) (lf 704523) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 94563771826220) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 8412724209487914467392) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 7674737328758622568468) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044239291965446) (lf 85766739230748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 140200551833759) (lf 105557411708980) (lf 140200551833759) (lf 140200551833759)) (node (lf 59930162520101) (lf 139653278580836) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424585) (lf 101166210138144) (lf 3424585) (lf 3424585))) (node (node (lf 53330676293649) (lf 9150566931048665137180) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457663250626) (lf 1026920777309962294) (lf 126457663250626) (lf 126457663250626)) (node (lf 1007735) (lf 1103512760522489876) (lf 1007735) (lf 1007735)) (node (lf 3473785) (lf 909828290939273254) (lf 3473785) (lf 3473785))) (node (node (lf 26941055131661) (lf 126450682888232) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 1116998268757737530) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007261) (lf 6493992581253686394892) (lf 2007261) (lf 2007261)) (node (lf 94563771711499) (lf 7969930296323065118788) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 1335435) (lf 125351036878855) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 125351037157416) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 1026937269984591930) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139))) (node (node (lf 3288604689) (lf 1117009263874179083) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 1116987273641525292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612367) (lf 1117009263874179144) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 7969741119849947774998) (lf 3440941) (lf 3440941))) (node (node (lf 981871590655615114) (lf 864776894657544220) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 123151745351732) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 9372062998708729348180) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 999917870841004064) (lf 3424599) (lf 3424599))) (node (node (lf 29140078370853) (lf 3892740136) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 1116992771199664182) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 134704134553680) (lf 1728691) (lf 1728691)) (node (lf 85764591550475) (lf 855785096081817648) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 11074117765) (lf 1144014369366392843) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 819749693805723692) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905947) (lf 1117019159478976570) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 9371900847131911159852) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600517712) (lf 1035953265466703944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 882790193923620890) (lf 3408183) (lf 3408183))) (node (node (lf 121506572230797) (lf 981870486714122268) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1026937269984591924) (lf 1613893) (lf 1613893)) (node (lf 15973761226) (lf 9371954915616207143002) (lf 15973761226) (lf 15973761226)) (node (lf 3514795) (lf 7969786163542802956324) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 100061329932328) (lf 1368103) (lf 1368103)) (node (lf 1513254010252492816) (lf 9371900852629469298742) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631)) (node (lf 981870486713761803) (lf 972881985465417790) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1400971) (lf 12885426187) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 100067101294636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999920078253801626) (lf 126456722931776) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 7231871355800711905300) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 1144000075715117084) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 9372062976718496792620) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913024067) (lf 17046683734) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 855785094605422618) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 1117015860944044084) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114718383) (lf 1103472078054785036) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 7969930278730879074340) (lf 3482023) (lf 3482023))) (node (node (lf 162730942472230) (lf 981890277923356712) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698569875) (lf 8486529194683838267446) (lf 14698569875) (lf 14698569875)) (node (lf 16712130777) (lf 7969687071156861091852) (lf 16712130777) (lf 16712130777)) (node (lf 125351036780551) (lf 999917876880851032) (lf 125351036780551) (lf 125351036780551)))) (node (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840803) (lf 1035922479140782124) (lf 3959840803) (lf 3959840803)) (node (lf 1008927827197329564) (lf 8486529200181396406336) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227941) (lf 8191327227616722354196) (lf 3227941) (lf 3227941))) (node (node (lf 1237141) (lf 1008892084880834588) (lf 1237141) (lf 1237141)) (node (lf 1144019871287591070) (lf 5771837492) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13134604253569890156580) (lf 981901273039814740) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244363) (lf 972870983906312224) (lf 3244363) (lf 3244363))) (node (node (lf 2617548835) (lf 9371972895929856196636) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 105565330604086) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007715) (lf 1103496267982045206) (lf 1007715) (lf 1007715)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 26941055082509) (lf 704552) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 119852807815226) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 7969732107153134878732) (lf 2089087) (lf 2089087)) (node (lf 1008900880973791243) (lf 8191291228506517274698) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 155659) (lf 100059182432267) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 16643981352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775721031) (lf 139646433034298) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544365527102) (lf 7969741114352389636108) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302667) (lf 16643981323) (lf 1302667) (lf 1302667)) (node (lf 29140480991253) (lf 8265006130714777223212) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690001999) (lf 704584) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 8191048005539336503318) (lf 3309863) (lf 3309863))) (node (node (lf 14564139157) (lf 7084369465202851627036) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028272) (lf 105557948629044) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 8412697198885266473044) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 114361557975072) (lf 3244369) (lf 3244369))) (node (node (lf 11476967587) (lf 864785690750451752) (lf 11476967587) (lf 11476967587)) (node (lf 1486230763019452426) (lf 8412580088802280210486) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 679987) (lf 134704670638112) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 7674728331454972461094) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 1117012562409111592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287332425) (lf 123151745466426) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7231979437793722482700) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 125353654517846) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 123156845821996) (lf 101717107859607) (lf 101717107859607)) (node (lf 9371954918371161129118) (lf 126450683002952) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 1026906483658801180) (lf 18143888236557) (lf 18143888236557)) (node (lf 97322144410151951708749891) (lf 14227767348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15503777959) (lf 1144034160575987798) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 7674593222366639472676) (lf 3391835) (lf 3391835))) (node (node (lf 55528894341157) (lf 5771788328) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 123157516910646) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 5534689831825006821388) (lf 958517) (lf 958517)) (node (lf 85771235524636) (lf 999900284157935664) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 188423) (lf 1138746) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 954857684640104492) (lf 16040468655) (lf 16040468655)) (node (lf 104576584816600607743361050) (lf 981890277923422272) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326223) (lf 765693303332274196) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 774704900767809564) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1116987273641639980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212113) (lf 119860995244116) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 116558702215196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868501719538221060) (lf 125351037157428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315693613) (lf 9372063002007264231514) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 972878685588357156) (lf 3457381) (lf 3457381))) (node (node (lf 88858040197222780681601030) (lf 105557411708968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206673) (lf 1116992771199778870) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 693631310576697356) (lf 16712130791) (lf 16712130791)) (node (lf 1144000075715018763) (lf 936856486981271620) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 9887652990688889487364) (lf 1026926274868150283) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 8486322023603420708908) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869909) (lf 1008911876090413120) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 882806691967041556) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670533) (lf 774704903586414620) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705567) (lf 954863182198259764) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 139652607492186) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 8191210137324945391642) (lf 3260741) (lf 3260741))) (node (node (lf 12819095703) (lf 1008892084881113116) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1144040757645852724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773452495) (lf 1103500665357533196) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506547) (lf 828759099599880230) (lf 3506547) (lf 3506547))) (node (node (lf 10994520702000933650442) (lf 1144019866924613672) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933972254741) (lf 12885426234) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 855760899175350284) (lf 1007707) (lf 1007707)) (node (lf 94561490010123) (lf 7674737351848366751806) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 548883) (lf 425991) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 1008922871206674472) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470487) (lf 15033172026) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204243271902) (lf 7453250294686092181516) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1695903) (lf 17046790270) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 11543314476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364418639) (lf 15435874376) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162411) (lf 828752501456273430) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 819740899860201500) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 1026926274868150324) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365607) (lf 8412724220483030745172) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 972881979022753824) (lf 3391829) (lf 3391829))) (node (node (lf 12013854883) (lf 94563771711528) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 12214403126) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 1103489671851704356) (lf 2007251) (lf 2007251)) (node (lf 3383707) (lf 8191246172719034187814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 100064886964278) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 1117015860944044072) (lf 3288719399) (lf 3288719399)) (node (lf 12691792317210438565960) (lf 1008926169741606970) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3383707) (lf 7969885229540465754124) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 139649520484396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690051161) (lf 1026940568519524424) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375413) (lf 7969849206241004863510) (lf 3375413) (lf 3375413))) (node (node (lf 51129505521685) (lf 105563585773596) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235326147) (lf 15301640244) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 1144037459110920278) (lf 2040039) (lf 2040039)) (node (lf 3211615) (lf 7010528450110397169700) (lf 3211615) (lf 3211615))) (node (node (lf 125905692565637) (lf 126450682724392) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 139650191573046) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543)) (node (lf 864776894657298443) (lf 7969876242132420296752) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1138699) (lf 119856096297018) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1026915279751774252) (lf 12819226791) (lf 12819226791)) (node (lf 121510733439179) (lf 1116998268757803072) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 891794094777696276) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465171) (lf 10469310492) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 8486511174787770613804) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 136353669906516) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522875) (lf 828755800259641370) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (node (lf 125358554259650) (lf 1008926169741606964) (lf 125358554259650) (lf 125358554259650)) (node (lf 1648378493358686254) (lf 9150621011627589025888) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3408231) (lf 7305766427282834440228) (lf 3408231) (lf 3408231))) (node (node (lf 126455515504802) (lf 5771837480) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107603027) (lf 8486484158687564480566) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 6493947545257412608012) (lf 16577781943) (lf 16577781943)) (node (lf 100059182333963) (lf 936857586492899398) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 702640716170477700) (lf 139646433034251) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 94562832302124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820701) (lf 8486484164185122619456) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 1071957876316946452) (lf 3490077) (lf 3490077))) (node (node (lf 47832447049751) (lf 819740897712701468) (lf 47832447049751) (lf 47832447049751)) (node (lf 140200686117039) (lf 1026920777309929524) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859747) (lf 139653010145376) (lf 1859747) (lf 1859747)) (node (lf 3260743) (lf 891802890870751264) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293663) (lf 8265123215508996046876) (lf 53330676293663) (lf 53330676293663)) (node (lf 126457663250626) (lf 954863182198292534) (lf 126457663250626) (lf 126457663250626)) (node (lf 16040730801) (lf 134702523645972) (lf 16040730801) (lf 16040730801)) (node (lf 3408249) (lf 855785095410728998) (lf 3408249) (lf 3408249))) (node (node (lf 783720904639398026) (lf 119852807815208) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 1008911876090232890) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958573) (lf 972854491231813644) (lf 958573) (lf 958573)) (node (lf 11543085063) (lf 8191291221909447508030) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1335429) (lf 5771788299) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1144030862041055272) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 17046683706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148553160883421374) (lf 7969786150348663422988) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214731789) (lf 981901276328181844) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1008900880974020652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195679) (lf 1008922871206674504) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867))) (node (node (lf 120407060603027) (lf 8486322014807327686684) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624304816) (lf 116553870278708) (lf 106115624304816) (lf 106115624304816)) (node (lf 13208400238163494748198) (lf 9150611997831264501844) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 999907975236206624) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1008906378532159542) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1103500667370799146) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 7969786166841337839658) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1351813) (lf 1008906381418037302) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 16711950553) (lf 1117015860944044090) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 6272586620770541846548) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 8412670155297269645356) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 1035951066443415624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 765696601867157530) (lf 3506485) (lf 3506485))) (node (node (lf 10478164982626875768844) (lf 10469572636) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161633475) (lf 116554004594740) (lf 14161633475) (lf 14161633475)) (node (lf 16040878251) (lf 1144050653250650198) (lf 16040878251) (lf 16040878251)) (node (lf 3408225) (lf 7231916400593078714404) (lf 3408225) (lf 3408225))) (node (node (lf 125355399856260) (lf 864791188308672552) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 8412670160794827784246) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447)) (node (lf 954848892238331932) (lf 891817192172601406) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 614411) (lf 139646432919563) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 819749694074175532) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410684874907) (lf 119859653066816) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 1026906483658653724) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244527) (lf 9371972904725949218860) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 15301640278) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 7674611231267590848538) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 954848888681562140) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1144034160575987764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958063) (lf 9372063008604333998182) (lf 1958063) (lf 1958063)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663461) (lf 139646432919592) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 8486511180285328752694) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 7305604284502109274124) (lf 206716307161204) (lf 206716307161204)) (node (lf 5771689995) (lf 972891881070067792) (lf 5771689995) (lf 5771689995)))) (node (node (node (lf 253963) (lf 1138774) (lf 253963) (lf 253963)) (node (lf 3557187619) (lf 981879282807029804) (lf 3557187619) (lf 3557187619)) (node (lf 15101305045) (lf 8486511185782886891584) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 7969930269934786052116) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 10469408796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 4832313396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 59930162274341) (lf 136354877866086) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457353) (lf 855775192826560544) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808796176) (lf 8412724189696705167388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 1035927976698921014) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 1103472078725873686) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 936849888703545382) (lf 3506553) (lf 3506553))) (node (node (lf 24741897609229) (lf 136347495497768) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 589882) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 828752500785184780) (lf 2007229) (lf 2007229)) (node (lf 981879282806915079) (lf 8191291225207982391364) (lf 981879282806915079) (lf 981879282806915079))))) (node (node (node (node (lf 1335443) (lf 125351036878859) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 136347495612456) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 1035944469373550650) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 936849886958714892) (lf 3227907) (lf 3227907))) (node (node (lf 5436088337) (lf 1144030862041055243) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 1144008871808401452) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612319) (lf 1144030862041055304) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 8191120063133374562326) (lf 3457325) (lf 3457325))) (node (node (lf 981870491076804746) (lf 85766739279900) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 125351037042740) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 1008926169741606998) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 6272640672762163413028) (lf 3490135) (lf 3490135))) (node (node (lf 55528357437477) (lf 105557411659816) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 1144014369366540342) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 134704671424600) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 85771235426332) (lf 882806693846089776) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 13221601413) (lf 105557411708939) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 94561892728876) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 1144040757645852730) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 1144037459110920203) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 981879282807259180) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 1117018059967332424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 891797393312579610) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 1008892084880998428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530236715075) (lf 1117009263874179124) (lf 55530236715075) (lf 55530236715075)) (node (lf 15973761194) (lf 8486529214475047567450) (lf 15973761194) (lf 15973761194)) (node (lf 3539297) (lf 855785095276511268) (lf 3539297) (lf 3539297))) (node (node (lf 30239724216359) (lf 981884780365135912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513262256791076880) (lf 981884780365398070) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679)) (node (lf 1008892084880637963) (lf 999903583229689918) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1663115) (lf 954868679756480523) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990912328639266970) (lf 136352327729216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244315) (lf 7674593213570546450452) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670547) (lf 774704901304713244) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 100059450884148) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024035) (lf 123159932829786) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 882806692369694746) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 1035953265466703924) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718439) (lf 1103473177566429196) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 8191291207615796346916) (lf 3359091) (lf 3359091))) (node (node (lf 162730942472228) (lf 1008911876090232872) (lf 162730942472228) (lf 162730942472228)) (node (lf 981901281160872082) (lf 9371972910223507357750) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130745) (lf 8191048000041778364428) (lf 16712130745) (lf 16712130745)) (node (lf 125351036780555) (lf 7305793463174249873470) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1187979) (lf 15033171979) (lf 1187979) (lf 1187979)) (node (lf 3959840787) (lf 1116987273641410604) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 9371972915721065496640) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 693636808134836246) (lf 3309861) (lf 3309861))) (node (node (lf 1515671) (lf 1026906483658752028) (lf 1515671) (lf 1515671)) (node (lf 9371810785588483047582) (lf 119852807700532) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 107598678076771388835266596) (lf 1008922871206690900) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 972874282441244704) (lf 3293515) (lf 3293515))) (node (node (lf 2885984291) (lf 9371981903129110954012) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 7822284278442500816950) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1007699) (lf 1103500666028621846) (lf 1007699) (lf 1007699)) (node (lf 3375485) (lf 7231979452087373643814) (lf 3375485) (lf 3375485))) (node (node (lf 59926672416805) (lf 14630469672) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406036) (lf 123151745351738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 6272640659568023879692) (lf 69826438225983) (lf 69826438225983)) (node (lf 1008900883859898412) (lf 8191327260602071187536) (lf 1008900883859898412) (lf 1008900883859898412)))))))
set_option maxRecDepth 524288 in
private def p31283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b41fe44038b5a100a2f1c5a90bc5401e02d90068237016c08d411980b6046208fc05b023d40b6198902ca29f00dc811514d8156431a8a5c05301660494088514989da00928a3c6b50d3f1d7434f41418596088209fc1410bf204fa88ac1d704b9441e0ab80490526445212fc30504bd4376118825e8e03154c30a4661a20e198232dc6d10e0118f63bd865a8c37027402b90dd0976186c31e5145816203c21abc02106ad450e25d83baa283008c1ab513f830a06da89ec0f9019544ee04080850955190e1d4857280fb190c03e50dd87224372866c097219944e600b804ca26f02b489ac3a9012524768658066920b241416f891ca26712dc1df464f8eae193a898c30502ed44be29081ce8efb0c8c1c443c18e060f0237dc77d0df544b602e8241012544ae1358092a17f01f485f80f2a253090c049492d860a24b2844c07d211218f2893c0a70451191e323807ca24b14ac0db5021896e4082891c63d00f906ee0dd81c88ec31e0c3b08588936b0b6c4da512184d20c5a130c30504c1447e25b83c0a16f195432f461d802201f485b861c8dcb1dac372511d830e0892865d0cb00f9446e0c381b08c7f18fc03e50b9858201f485c8110a04301f41e090210c79446687e830aa22f029413750bd830a42f288ac0b701e1444e23283d10902110a888c4811a99443e12282fc8d171a2c876c5a121d91a2e3458774a21b0964185510b85b60c1a884c7910d8f1e0c36351078eae1a52882c163049e0bf2881c70b0da218ea880c32906d91a5e34b87310c7143fe052821d04dd43f63b886d6a1f7090c0e650f98bae43de2f9876f0f061e02345c75d0d16076287ac6b521e71d7434550f1857a0c52315c62b0e2943be82484bea1db16c42eb50758f221c9e3c187268d8b41d436247718ee61dc2322c64500f943ae15b8314a1d31c7c39e87968e1f1e0c38750e78b4e09d41455079a0f21b12302c5bb09121812872c2750511438e0b18300a1c309ec17282c48f1b1e3c3c6908ca12b168413a9094a1bf028c37850db8b4e09d486d46858092190c342807d0a96072a348c1e500fa42dc348468f8ef61a3a341c76b0d054376050807ca1b70a2483482c4a1b31e3c36250d7811e0c02353c5a70512422c2eb407180b201c2319c6a70c65435634886a78d4e0972869c77d0c6542a6854825ca02716242f990130ebd426e84d86048c5f18bc3c6906ca1a313ec856c589215a1d02867c77d0d2143360a6812700fa0194865c63d0ef618c2864c09903fa0972378c059006601b2320c64100f91bb63b586ec8d0f1a1c39886f0a18f00dc02650c58c661a9e3be86a6a187017c1d28092a18342fc03e46238c4601f232ac76b0ca942fe32a876b0c81188e31186428d5b01f4322825f0c4f189c35646518ef6194285ec24f0542073232bc7570cc1188e311865701e101be02c806ea1770adc18d465d8efa1972374c77b0dd142e632e90b78efa18fa30dc61b216b19cc0bc411d80b60472859c08104dd42c632b87570d0942be33a864b8efa192a856c78f0ebd42ae313868683771a1c03e86270c8906ce0d980170375048602d80c1024142a603e86a50ef618f2853c08101060c02852c5b10c06402e80585d4a1470ca41b850a18032427e01181b0a13b00e480f509b8f1a18bc3bfc77f0be5426602d8120a01b16c480642fb8762133217cc2fb011a0be284bc08f05f91b0e2ac86108c5b18b43615095858a1b14317876d0bad41a683486c4831f063c0c8859ea1271714848c435211f16a415e85e28c5718ac3bb508d8b6241b282dd05b0d89422e3b786b18f061ac2314c7710c521b5c18350898c361c0c1de50878b7e0d8c20a5085876e15ca841c5c9210316a415d85e2a0ff05ac17e8091095141f62e485a90572178a83dd02f004941e631786d2836b061c01e81b4a0ef16f430250758c5e1b4c184507386120a64838c6d30d771e3c35d506f82e60c22836c5e50c091ace35983090c521b5a835c78d20d31e3c3575067851640c62f990310d65419613981c1052d1d8e3b18588a0c719ac388c7730e211c96392878f0ccd41862e28610a0bf1cac39e86cca0bb1e3c392505b8f1e1db282cc6290d7e0a6282bc4430b121ca43b98762a0ab105438687198f1e1c62829c7730d65414613682650125413e16685faa09b092c0f7504b8baa12f4824c7710ee61ce2823c5bd05be0a5a822c5a5083a0f341f55043802a00841a850419c5a07f47d7503f830e08540f7503d859629c280dc33120351a0612e86810ef61a9281dc081010a128a81cc2cb0bf540de37790358eae195a819c5f30e8a40c63b98784a05f06240c5859ea05b0eac1b6502b8b8a1282814c3b50125409e1c883bea04b16a42e285e2a04702a402650218ef61c0a80dc05f07560e3a263c4c70bf5129602f832b20350dbe194836e8943129404784a0a03f02ac026501d874e0dba80dc3a5071d40661d3836ca02f17cc18387810f061b5280ac4410be61c94809c78f0efd40460c681eea01f16842eb84fb0ede1d0e3c18742a01b175c301900b8eda40263c7878ca00f032408d45d98b4216dc2ec500587ae0f640124c6b8bd209ec16a82c283ab063412481d498cf11942f3848107a21102624cc67084610946244c67988a10b46334c4f98d631e42108c4ea00707040ec45d58b421752800c36306fd) (ReplayFast.packedGroup 6 0x3d292cc16304960bda92bd0530dad495618d8167048a0c02928d251063514362868414a4a70b4c18a5251a26e1352927c4d909f549361e6841b07d9492e3a68740a48b0f3492250d189b24342924c4890c0a12fc923c73b0f2d491620d860507da1c443c95243886e490623c84cea47f11dc2fd523d88ee0ff291dc0bb023148e61ea83fca07f093481f52378862488a91ac33106e948ce2c284fea46316a41acc2cf0bf50d3e1a7801906b148be0228358a45b00fc1958350a45709cc35c8288a4531c543c05227890a489623284bea44711cc1ea83fea4431c3c3a184f90b060faa90fc48d089148761ea8402a4370b6c16352198912108c25f521784e60b7c14c52158d92414c8735213883e48241f6521189c614f2907c70f0912483639b84bca417121422252098e2a1ddc2ea52078e220fb2902c5b10ba9480e12582fca403139c2728024a3bb11b48ee512b84c644aa8ffd1d70ae5475623391d4a3fb15742ad809323f70f1c26851f98aba024a8fbd0fd061147d621984cca3e7038c1ff51f181aa04d28f7c41f23bd47b61698308a3d7436433351e9820e050a8f3c5f30aea17528f2c2690ae5478e16991e18aa61842164c2750591477e87b85d4a3bb014c02891db82e604ca8ecc7290ee217528ebc3a9078e024a8eac3cf088d438e12590e2a3a700540d851d18a2a1d4c37051cf807e01ba773c041036d3a1e7438155239d3a1e7438e8502ba3b9a743c15b02ae057c74351cf82b2055c75851cda1a61baa328c029008e025c8e5876b0ca218c28e5c12d00c547262d581b6a38f13a429e51c588f205228e1c01500dd47060b080c1023146fe2299006a30b018c8c28178a37b02a48ddc039009946e628383528d2f08d40c08696a36f026c0168066a36b046408e80c908b146ce01f8070a29313bc8a451b18876128a8d7c3a9095146b623d85faa35717343074335866a0ccc2cf50b980aa08dc85c51a98eae1ca422051a7879e11028d2c6570c6e01928d1c48102f146861ca86f8a33f0c442fd519da0e20c1a8cdc5630c1d42d632890b4a333154c2a0519781220f228cac16b05ed464e1678226a26f09140b59136a32305ac814467d82fe079433e81aaa31f13a42a1518d863e0d9a8c5c555012546260228350a30f05e40329185a1a619d28c1c3b106e940a61299028a3030ec41b9517f89c6150a8bec64d0c6945ee194917987620db28bbc09d025a00a48b8517584ea0b0a1e1c70b078545ce8729069058545c60fa8696a2df0a2435886d5060d45b625d8178a2d703cc8b4d0350c41459e1d383c8a2cb14c40d9516380460d4a8b0c5a90bf5457e01980a30099457620980f6a2b71be485a51598d9e16228abc0a10f1545561f380d8a2a703cc85b8112a1c3438417b51518c1a0be28a2c03d00dd06e681781b886df0ecc1b751238c4a1aba88fc60d05f94386129860ea1b700cc037418b8362062c2a150d5a06613fa3c5c22d0f15429601e8177814e01ba078c0b7029a18d431b86550cf203c40bb829106060bda84dc0a700e1425619483548d2f018c34b81e48f1f08b43c750778be61b74184500d865e0cb42cf4c4f852e312635d86ae923b08b40f9878f82fe1e2e86a81e48cfb19f434942b58f021cec25e42ad855a165c15a46878d0e0da23c4c051123906ee02481ba8f0f179484d47858b6e4252342c23d0d091e0e1ca911e84c308c4130477d80ae1df23bdc5e520191dce6248c4e8ed7053c8a247698bd2436a3b1c5e921c11d7602081b08eb7179485247598bca41da224c5e7089111162f384448883179c22044fd8b4613f227fc5a309fd04460298110838f01240e3406780a2019a0f2c05503c9044e029811286d3012c1b4406380a2018a1c3c057070d0d9e025836686d7012c1b541cb8092072a0e4c049039103de02380f681e7011c07940f5808e03d2078c04701e101960288064851b169c146428b8b4e0a2a147c5a7051d0fc62d283f087df16941f743ed8b4a0fb2144c5a70511079e02a81e68713015c1c445d78b42175a300c5e50c010b0e2f482c2888f179c22344438bce110a164c5e905910b1e2f482c6858b17a416245db8b42176a1f5c5a507d5180e2f286028c0f179430345018b46140227cc5a309f113ee2d184fa8eaf1dcc3b147518ee61d4238ec7730e391bd63b986f48d7f1dcc35f47458ee61d1239ec7830ed11a6e3c1869a8cd31e0c334461f8ed6187a391c76b0e4519f63b5867c8c9b1dac32646f98ef6448a30cc77b0c311b7e3bd86f88dbb1b7c36e46cf8dbe1b3a35cc6df0d711a8e36f86a28d1b1b7c34646718dbe19c239dc73d0e751cae39e872a8e3f1cf438f47158e7a1c52337c73d0cdd0c9e3ae83268ea71d743a946f78eba1bda3a3c75d0e8d18963c786248e9b1e3c3a646d18da21d6a399c6d10e651c2e368870a8e631cc43ac467f8e6219fa33cc7570cf117ce3c585f28f031e242f947698f0217ca3b3c7870be51d963c285f28b131da42c4475f8ece1622370c7650b1118963af8588864f1b8419340118c4a0042310c6210021187e30f80108c331864008514b829a452a872c5a721c9444e2f391128c0b1794302504d80ba413281fc05d207d0e3e02f838e80e7016403941ef80ba07ba808c05d20210ffe2d683fe80db016403645098b561422202c5ad080910062d6840087fb)) (q (ReplayFast.packedGroup 6 0x6e43b801b059a0c340458087003a17142a284a30c1e15b418d4545859a016402d847502890076166830d0112021c1808314803720a4186808b0112021c02d87ab0946006c2e28301003a3b8c7df82e5255e043c3e4401d803a22b424488b2803b120424688c080370c342f18435061a022c04387ab0946016c00d87b71132206c44b401b861a20a43d587a3003a178c20c808b010e128c00d8881091220b200dc5c304f6006c02c8e230a8a1fec7bd4545879a16942f4805f00ba105c74f871b03ea1d8475284d70ada15123fdc089010e01741498f9b1f7e07d41808fa70ada183a00ec089003a07323d1c08b010e128c02d87ff0f461fec40dc10f09023b8a3d5c829061a017c02d92b7103620cc22e845f08fe0f2c3f885e310e63cbc2f4883708d61eaa41bc5a50832170c13d85e900be0174436852f1176421c38d876109b245fc45c483391021fc47978463256e17a443987ab8b4a1e0438a87aa9037022c043805f00b616542e284a908c11eae926881301aa1eca3d3d265097d07ee21b85e2828f20a400d830d0fe2051c3d385b70f561ecc0fd8f2f256e206c76285a10bd217cc39e86b90ede439c2ea80cd105f106408541fb8b42022402c805d003a016c234810f04f617a47678dd11d0607ec2f986cf058a0a4c0e68eca905b4a1c44747ab90e61fc40a387a7105a1ecc237827b0b6e16842f4805f00ba016c2a1859909ae117c3d5482d8fe2051c440847108c609ec2db85e90b42017c02e854309ae1eae797887320260f3c43e47a79bc620b441b475f8ebe1c541f541478fe2016402d882f0f4e1eac16681468f5720bc3d947a78f5620b418687ab0b6e16842f4805900ba1edc23584290f4e17543b786b10e7a439410181f91c1120b613d85a10bd2016402d82cd028a04fc23180cd10260a2c35c8f2f0be51eae25685a10bd2016402d92990f560b344199295105a11ac3c08715028a04fc23a80cd257520ce1668de6905f1fc42d085e908da20ec4499299105a1dfc95b905d1066043c889882e912720ec23687f10b4217a445385470e7a1dbc46285d90846224a462c7f10b4211b42f488a70a8e1cf43b785f30d9e09ec95b88c5058a043c2ec84231141231695b82d3118a043c79a48c585a64adc4628f35a55e12b4045808709461c02462c7f108da16842f488a70a8e1dfc82e911310ed229e2db846d0b4217a402f805d1e5e1cf43b785d5084645fc453483b88da1fc42d085e900be01742148e491e6a16dc2ea876f0eda1cf48048547250e1504462883b252715243014f35885211b42d092990e7a1dbc2ea85b5105d392602f805d22fd38e67248e39024e36d2775c76f0d62439a186c30d1dd53c7e35c87790ba93bae6fc87f09d8b11a443e4e8d80b2004c02e801d036e089a723c4fb1c6f1d1c35a4df98596016402e8269044937ce139828a861b0c344234de780b2016c0a3c47b01c6051a6f1c2cd2525373e2d082e50ef520ee41d82e511890c3602f805d061a15b42a0430d861a17e40448087062e4a1c1804dc9a0624392186c01b057a222478f830c8f3f1dbc188c6b121c90c3694b805900ba016c1888dc9061a3b1402c805b03ee07cc6e7430d861a0c443cf81031bce378a6e4c30d06221e7c0f88013003a06c46e48df30206379e1608de68f3f07c4009801d036202240e6805900ba1eac3cf87a7033a372474682c11bf207d479a4de380ba38dc6f181270252391a6f1ce3700b201746d881251bc537ce02c805d1be6049c775529780be01742fd858d0a853cbe02f805d0a8e4a9a78fc2cd00b2016c949813f028a0334071846308ea204c87386b70e2a4a5c43992bd10f93a367978e8d05263c7a95ec3cf07d94aee1f683cf10654ade02f805b08e64ada95cc3ed1d9b0a2c763c6b90e2d3b166e681fd1d99372602c805d00b6372476281f51d8d4ade1ea845ea56b004c00e81b08037021c00d80faa5670b2c02c801300ba007481c91c9044d4ac63b3874709f138de02c805d00b6373475b812d1c6d4abe45982e510654ab611392ab802600740db52a985324a7c2eb52a7a2fe220a950c5e90e794a1e02f805d23314a169428edc9bcf016402d8dd39bce374a725c5b72541379e9438e4b0252379a952c6c70d79416682c87929ba7374c75d52a3a53e0a6271dc6b91c754a8614c85d5253f18b43bc529980be01742a39298a53b09d4833529b890a110a94cd17f10754a5e440842910e54a564168429106d4a4e02c805b08f20512948c12d024a376a947c7570f25481e9038764a51b48a41f5528b8bf20c6a944c5530ae538ee3bc85d69ba738ec0968dd2a50f04940938db69bdf04a46f752859c32049c7805283849206340e75281848649ea93fc5770b06105293ec5a70d621cf4101828e8327064c0ca859ea4f706140e75279a1360b3c0375277809205f430c4ff9816e42da78acff9096612ec78a4ff99ff212dc7895275814a084c03852738b72180a938c3b306e549be120820f24db061c0f7478d8f1a1db2935c5a121ee176283ad07508850a761c78544852b0a542bd829ca4d310fc1c45267848a0bda932c73b0f0145560189154a4c701741258092a17f02c405b8da8a16f011c85f411182aa044485b80f289d713ac930c5cf0b3d497e048808524bb44e40e7525b82c2030407d5235875648d2860c14f2182) (ReplayFast.packedGroup 6 0xb5473753b985be39ba9a4c5b526914ede12593b582c60bf233fc67f06154836393920ca76710a42ed53b1819a0a2a9d7c27305194eb62118d00a23344642ea53ab8b7a0b7c30153a98b6e175a9d3c7970c014e968958572a74703549cf5069a0d245d294ec5e90b4e4a729d0c2db21da416c8ba539fa1ce422c876539d8b9614a29b5d36b0f25448e13991231be54e6e835860281830584060811aa6af17543b786b10e1e4d5a9cccec707d94e5e95d85daa72b1acc6f953678bca4d9a9c9c76f0bb54b4e39e87650ede414c96985d6a72305cc09b538f81aa0a3a9c6d22907dd4e2e3578288a71312142448cfc992b108c2168c94a70f3afc3b7538587d610541bb84bc9a5712346955383890a4b6a9c0c30b21fa175a909c3cd24254dfe00c81b6a6fb162c2fd537b875e15ca9bcc2c920d243923c6c78d0ba94dde24484bea6eb0354926537386864112985c41b01aa05cc985924ca42703549095371a1fa41ba9b7d20907d5484e2da9212a5a34b442ec536d8e2e1ae46f94e6fa3ee1762736c1af0a1139967328e6f0bfe39b29b5c77121d94da62d085a5167d4d9e39e876f21d9430602390c0a6cb0b6c3b45363884e10a44a2536181aa0fc4763828ea6bf1714309535d817603a2654c4270852106c654535b814242a29acd1090c054d5e1f693558b0e0a2a9a9c5e50b62477a9a8d0f70bb54d3e244900aa69b0afc6cf534b884e10a459153498846477a37fc39d0dfd22ce23c88b2a37301148dc5185812e46129a3c16901f545c604c9170a173055c85c47858bd21e1297bc09d25ed461e04b9186a2ef08b48bb502980b240a2033c02b00cd4d1604d8064822302dc08851cb8052472a90fc3d1243d482e232920a8f07027c3c14261813a09823bec3990ef91dee2d0877aa6370e4498d48df82ca237a9a1c16526094bce01492f2a6270b7c3ac524d88d6493293cc0a724f11dae023876a81930594064451b8a364c4a8dfc165237d40461249010a683014c02a82c8a67f0ed41268092a67b0f5499dc0e308054ce60d3820aa66f16542f151d9a3b2319a99ac2ed1bcd4cce0cf8547249d1a2612181d283b7067c2a381db249e1d0c3445331803e00540db532f830a0742996c38f22fd4cae2ce82b2a653029c3785327876a05ac30684a6a5fb01040744ec388ce11bc4a54defa5fa37bc761532588ee0ffa6abc5bf0b6a16ec6ab40ad815a134a991cb1f193203544a04453868627a2064c0c908a540a60519028838f05f411d81c6a1b7028c86d532188e24c7e1ea845aa63b026c1cb8788a01716c4805531b86420e2298cc51f1d3d46ae0648457213123ae17e91ab05ed237e1d68455094d231e463931911be068c4755319833a067c47f48c7918e235c0d388c8a62f11e41ac5315859a0c52989c5930b1a16640c793118486073a453c5b309b2229c2eb501384e6404a987c4d90bae1dbc3a187610bd613e2762c5111d894bde09692f6a61b119c1e783eaa6171c3c39b84c2a017402c30051878052461a0ddc17d037518ce3198066a61318a42ed5307a1560722982c45502354c0e0a7809d216d4c060d88508a06f40dc1b552ff87be167a97ec12d024a377233fc73b0db506ae33f81aaa5f7104c07952f9a5e2129297bc1fd00c54bd61a1841d1fe54bce096809700c94bc69118350a5df193432f5187825a461a976c097230d37ae01480971bd5019e0fe8066a5d705f40e352e98c56176a973c6b9051d4b961b18f8ca5c716d42ea52e18bae422c14552df88fe133a96ec547034e0a3c71b8500a5b71e3487652d983fa42a20ddc1d703754b5e71d8df287071bdc1c152d5a4fe144a95ec46725794b4e2bd828aa5a31dbc967c6b11be54b362ea86250ed94b2e37786ed206a190400380f2a5931ad487981daa19b014c866517d89b213e275fc6b1051d37ae096917c9baf375c75f81291bd5375e09681251bad4b1e2c3857b08294b162d585faa58716c430052c1852608ec86052bf85b642327fcc1551ff14aee3b792b98d620a22957c1a321c93bae77585daa54f069c2a38500a2fb01948be80d8a5331c3c39b846b097d00762a3801ca52f0f348435295859609a418d526588ca1e1a922c3cd07d545be139916ea443448c14451c59c6e0a2207bc1cb216203da8c7c2df0eb2454e18390738dba1e6282bc4750bf540fe76390e69f4f0d8c1a18fc2837708bc0dd4f9b82aa055c8394f35863e0de41b34ec5847a0722752c47b07f93a7e1d983749d070cac1c74de78b9a1842229c45321311bfe1c3854f0e621bfa6e4c04702ba1912462c3390b3d031606280fa9183055405b812522a522ee1a680410a1122e68fb85da91670b3c0a291c5115b02ec84c48a78ede1d0c27c489988d2179c13d810f20ad225e3928132912715642e5860e911f161414648898af215ec95c488188f2134243bc5cd05da184a436c34324410f962c183e509fd20ee2359244906f138c8bf903f0a7920ce232848508810d5e00a8356905b151c0cf8259041920a616f8308903710cc91147ff807e01ca3fdc05f00ba463a3e4c5a71b911ede3a5868d03b11eae3b2905305111e8e21a85e2861b016402d813e8037006c42341478e32105a00dc30d0036051c0fd805f00ba164c2a14147828e2222361c2d30a8b172c361408b83fa382200dc1470036222200ec19f0a01))) (q (q (ReplayFast.packedGroup 6 0xb7c18354f78f264eaa820d0411ea9041e18d810709a9483e907877ea96f52dc10654f5a0e6180a847c437211d53ce99994b7105953c61a18c90a9df0d0c64451fd88f247f4307542b879e50aa317c47f0c5d53a62358ccaa79b09cca7493cca69316849a453a98d721de49d454eda0a20c6aa74c41929d20ffaa75c2d31c954cee19e933aa9d303348335475a8ea13ea874d0e9082d539e2c38442a97b151ca5e54e58e1619eaa6bc5a329ad538e04f9088a9c3108c594478d8b621e328efc54723bd537e24492da828f051c3b654bd8b46069c3b2874520a60a3c14480cd0b0a52f420154dd84e616f43ab54dba2060eeaa6cc0a10779535e0d391e6a9ab1b7c31854d38eda1752966c5b725992e063b78b80a3bf168c8ef54d19d8e0fbaa67d20f0d5d53368288316a9970d0c64550038e961a34801522184e6488283ac5bb07a2123483a906ca9934d7ca5884a2a823069ca08545983465162a5fc47b297d531e2408cdca98b09cc2e18756a98711fc3c354c1821a050aa5fd0910b2a52e2a08d41114a952f619e84fea9774c4c835d06b27dd52e6071843507fd082e0d392a7041652de351874aa96b093483054b3a4ae0a2a28ac1c10a2952c683083b526bd52be1d684a2a95b09cc0d38e47051147b623f91ed26bd52ae1a18b1490772b7441d8ac6a953023c1e454a78a9211fc9fd54a58b961842906c5a126a51bae232920d0881192e32586eaa41f4174221509f884e483c8224045808a427c1a85351a6a2117aa51c259231d52862358b26a93f021425446018e7a1e4430052098b6a4824822549d84e6419a8f7c5b523dd526e1398298a7bb11fc449536f821a04fa930c01700460d42270c5ab09c249828f3d1e70d720a242c0857b23bd4a6e1e7929aa697161c2bd936e9a5b16dc2d98bb89a07344c2168c9e99ff2f642138b9c997309cc2db8296995309641834b2399522c8c5ae8427167d32a6654934b085a2c5a654cb1d08562cea5dacbb508562e5a64accb9195232546814cb999fe4f7465c4cff99fe34442128c96997332e420e8d2c9a07340c2108c9ca93316c42db85b317c1525e2118b18a92b0eb41d793faa6a30eb42544fef8b424d42788c46516553c367868fef09763c42786c4b509663c327d9c4b71f653c3e7878fed096e3fc25c0c5d50b6e16d45c050678b4e419a8f3c77923cd524e04884a2a92303648578178a8e311eca38548f884610b4655548d81c60522a45c41908094ec61e58587276152260ce8288a90f12349615153a7560b7c8a954858912108c80553b1a762100aa41c1970d4d520681781b0a8e310d4a38547f833a4fba9e6c5b7279951f636a830aa8d705cca358136a533106c94c547b83fa0a3aa3cd0ed28ef403c3b78585257151d62bd91c4a8e7033420c93870bb551c60718404a8df0334a36c435244551ae2d3866b0ce2414c2f985810515493e71b924ea8d3151c45354618a8e5182a33c3d108814efe24293bea8cb1194670546385be18124c9c1a70346264a447d053111d51860d3922aa8bf069c0d18996a8bb12342428d2c969f11ec99d48fda8ba23f42348b4ea8bb119423688faa8b7068c4ca50f98b4243e2a2bc5b128ad51660d38990a8af16d4693545588ca234aa29c41928a316848ef538182e64e02a27c0cd0269513623983d507fa488c195804306a5512e2d894498b6633e2a23ca97084a2b02a22c4251a51510e0ce8a2aa88310945a2543f92a611b467644b985be50fc25c84af061241cc3ac543f85be17649dc876d096240243ac543d99d211b44a7543b98b211b4497543999de11b44aa543782e620a2a1acb2d08da23daa19c47307aa01140208402a457169c915543185be405a314c6290bad50be2a482550ae550b616f916ea3b3108c8ec542b87a2340aa14c5470e79509e1e68d24a84b069c0d18986a84710a49ee542188ce3382a0fc1cd0a51505635c9414a83b109c1a183eaa8371d1436b541988ce2caa966c2732599505e2468d28a82b15ec144539582e64e523d5c5a70f55504e0ce8a109d9b3b341f854118346266287dc01721f5503e2448600a8170d8c212940aa73310741e69398a817502c2ea540d8e9a1db2a05c7750ea6144aa04c1a709b216cc807540784e61704312540583820d8c7b553ada75a343a9c2c73b0e3e1c542dd83cd09124e12a01d36d249950069cc8df2a51b169494653ff834e4aee95d85d8a7fb10ac2ec53fb8b8a183a9fcc5c10b4643e29fbc3b70a9215ca9fac03d00e54fce054826ea7e3069c9f7c27305114fb61e683ec918b0cdc46252e7a5ce17ca9f5c1a7051d0ce601180190671421612a9084a45748ac2f953018b1e116a19cc33906564c029f4c3510a114f9e21493e581aa22229f1d3e3128e11b466453e388d611bc4a653e19c6e0a329edc7490e961ae438a93db05194f7e12a8220a6af10a4444c88926ad4f7620f8cd4a72b0b7c9ca53db8b0e0fba9ecc5b30bad4dee1d2937aa7af068c92753d581aa4b5a9e9c6b70d721c542f9857f07dd4f462e68612a6ab4d541f753cf885233a29e6c5a723bd4a662449299249948a691483f08f4f12243d353cb879e0f346905033a06613ea95dc27325754f261298572a78f439c145827316e94f161088572a7874e1c2ea53c1811e0bfa824c4bf209217529dfc4891a414ef61659160a777) (ReplayFast.packedGroup 6 0x141cae0853f0a9215b4805875b1c2211fc16d83f92a1a56fc7cb817b0212022c6fb8e551e6645dc77655c1a40a1de436e81e12b6a56fc16d93a11952268aadfcaf9033a272aaddc5ff1e7d56d690287790dba1db480495b505b64e848468ca9135612244d355b5981e48143b6871915f2304c5fb8c0b272e12241b192c6ab2f565cab655adab12569c41d95532b3f48143b78be70d622c24aadd55b21c9554e27195532b1f142499ed33d2b035604937959eaaa72a0c283958f2ada0f54aa9558fa4221524ac7875aaaa72a0c271956d2b1e554aac9c1e122e9554e902876d20121d6c846854908fe14fc22d81e1021a554aac7c2db14e155b6ad19590aaa30b6cab34f9585b632a2796cccf08d633b24f3d5a10ae520ee4f3883b19f5022e7ca808b1e5920ee4f3958922be566caa895390082446c21c80cd1076040cab6483b94fe2aec5688a8b05b620eaa9cc4e32a72562aaa8d59b09c6279cac4915f1e6250acace95ad0ad6155c09f88df276a10e46768c152aa2317aab6cf991f4a07d4710553d9f6a3f2c2ff8fcc9e63138cac5850900723cc2a9cc50900863cc27d9d53d19dd3e5e02f95929e63563c9f44e119c223e5c70b81f71e79384679881f303fa3842798cdfd03ea3cc252bc2df05b6295a53cc2db0589279e4f3802300320ce40d8958a93cf569c2d589e70bf620dcac549e793ce54e4add49e7ab6a5624271959b2b7656b42a4856b2016176c3b690090b62180c0cb876f0d6210e44f382db14f255b42448fb304b2273aadeca6d21ca2902ad6d5ad030e14faaddc4e30a1200e49f455b980820522adbc46b18a556d6acd937aaa73065ca9c550d822e5432ad0c0912b4156ce88d853e84830904123853eab37138cacd958b067215b49f4853f002e56c612081eeab5f070463755a788f611d4ac495a72aff567cabf55ad8ae614fc1e4808303dd52a604094a8aaff5674abf958aab573e7470c81fd1e7d3ece7d98efeab5309640ef50b3811a42caad3d59b2b4554a600a80e12a5156962b69210ab47138c284856d242214fc1958241071e5686042826eab130b342d591ad2b114d160169344ab130b342d595890bf5567ea15957f2b3b15549bd9210ab13457cac482cd04d2089418b9295056e438c081813eaa7f020c048953eab3749bcaccc4e30ada14faacac1632131562623a95892b2a0384acbd11b2b01565623a958922be04fc8e990990102431a8e9c01f23a5562616685ab2b1217eaac9c32b004956461958c1ba6f60e3a5fccbf917fe10ac60d4bf988522fe2ac7c32b0a11562eac79210ab13457c166957d08ea5624ac5958f89c65564ac6c01700464fa2ac5d15f059a55f423a92112b130ce4271958127d20e3c00b9587812207baac2c0f3000e1be2ac1c0b101e55606271853f0a861554abfc339071d55f61348228aaf72b44517819d16b95596ab28c16aaf30b349624bb5866e0e3a5c8cbb5085a2e42359c6b3051155de01e9572aaeb152429f557389c61422ab8c6c70ec210f416253698b4e4da2ab7c24f039d55b63bd82db181d29e653c848914e9485e2de921697c7310416a8be2aad70b6c184556994a632a44d855679952495c872542b89c648442a181872ab1509e1c69210a54750aca138d0a98934fbc6249216822b045422d4b9da1da1dbc3588b97a1ca2f9a5c8cb91172e10a45ce4b8b8b624a8c9024b7996f22e2aab2d0e516692fd616d8b6a93cf2c248728bf517dd27164e289d705aa279aaa2c19d26f141e616d8ca920f20b1a4dbcca905b62be24dad545136a26daab1d559242155865048b35033a54e20ecc19d03b12fe62168bf8aabf0674872555d8106020417e555b833a276aaacc5430aae07baaabca9708522a42aaac43309a9554e3b786c7243629c2aa8c2db1e1d55261409548aa9f00fc84d554d953a2b442138abaaa9745d482d85daaa33546429f554985060092aa3c3a90791551616f82e5138d550e12881ce97eb12246054b8b97ea0b945c5554185b641b488482c6aa7f0f242b9553d88d63342a9ac1150285330e2988cc2aa2f0f442469086998716ac16791ad19854d3e23d9005004a037c1ff4cc3aa32078416785ab0ada17ec23c915f0452065c6618c950a924d3ca8b8c152a46317a9a7d2050eb61dbc358934f05b64394584534fa0164d3c2428c0e998754e46618d03aa6a340aa8bcb5d16aa1214a8b553b820a04faa9ccb35182e33ec13a9396aa6f1674157535985b64d641634cff99fe2eea661ccc31a3a109c6a95535885610a465d553385b60b0aa98c489090a28625f4c28520192dfe5f482e516fd2de616f82db16f154be35f8792aa5b11e48b040bf817a02fc2cf552b85060abaa94d099027d549e23a8458aa4b0aec1575523a1ca0b6c834552184ea09cc5b9551f8f3e43b2835d06b275554768b08475071d546e0e09046aa330b3c2b6915f0449545e59a936b166554562e8859eaa2709d421493969a9f28bc0e08d4eaa2301a40a2550f8b6a3372459c09300d222caa86c3dd08b551262eb90ed2891542e16d877aa2df0b548b7550995c20b9457a550788f217ea9b5d36b25851a3e3478672aa0b0b7c3ad534f99be339c9a78cd2aa0711e481c5501aa0210ac20f8a92aa032ac42128a90a9ff0a1c1f75479834e51e217fc08301020bfaa7ed09d09a553ee2338ba4a9f3)) (q (ReplayFast.packedGroup 6 0x1b52ae0c5530a7d4c7e239931eab7f10d481255bd83821462adac47522c156ce8738ec7249956b62dd90590c094d5e2359356a59f4b3c3c855a38a92568aad3d0732ad513063bc86dd0eee1cec0ba84c101420c2a343c3a102fa1a1aad1c3850a7947ce23d91f2ab3f1b1cac5559b897a0edc8f25597821e444aac7c0d51be5563623a904eab1709d4162558984f60a5a0a3c14725c5561e23d904ea09311ac2149048aaff11bc1f8557ba75654bc823556d8bd209d431253b18d6217a413a86250e7a118c9d8524ba496145aab4c27b05aa0a5aab3c70f24894bde01492f6a97311eca5c502982d640a2033c09900cd472e04b91caaa1b11d4a8655638bca55ea91cc47324714c3e2e482bb03f5404e2d39012a597168c98752c180924b02311c0470c453e6e0a68f9a9d8b011c96546878a221a1c762547d829e560a83dc03720f551eea3d927d8bd6080493e947ca8f71cf43b286d520a651ec18554298b4650a2ab0c4bd248e41b2914c5a524514c862389320aa731714307825326bd15a62e585690c2154661e8810f088552ce1e3933aa91b03548735419a0a215ca9e4c433264947de8fb85d6a3f3156c8fc539b848a4f229a7c49923354cee17882ef01254c8624a84d0a4df52ccab5517182e611b425f509f8a7e4044294507988d6427a800c2a50b3d33fe07c82b29987028c038487d88ce21f2641c2db15ed30f61e783ee983705ac17e4c05990a11ac6454b91972233fa379c3d507b24262022d15f008a0b3c379847b29192f8e141909896cb0b3c9624a9d97c6320a379c045059e1bcc9624a7589ce56324dbd1bd04511bce3799573136e139423a9589008a5464661926f229a15ca4dbc0450de655ccac485052ae611d4a8c89b724de306a379d58908ea0114379832b136d1bceac48475008a457c37949b799864842379c351198648441c7808f2a510ad624482b4840f038c21984cf027e03241ff41ed85b64e6c8724045ab121bcc02284192b4e457c2d589b72a0e138c10392b7244648e4021813906964c8426a849703d926de37980452b4e457c20c84e3136e135454e942b14ea15ac07095b28483155c120857283db4d3c8eb81ed15b3155c29f4a9daa72562c53ac4cf08aa04fa51bd419164d26deacd957e907716cc71d46f38de620ec022841901c6488a41dcc9500891bce37984e32b021422379d58922be138cac095a32ada55fcab1834d003e1bcc37ac0e3027d1bce84c86d381020132022c52b0089181e21984ce836309d453c41a181c6206a022d561008a20ecad3958922be081c1ea933b008a457cac495a71076081c2718123136e1b4ca15833903420f542d59433036240bc2d784e3223614fc2a4942b246a181c5818b1305b653d4ab44607832e0f542718c5f0c0e30f460289d504b230b41b185070ada3eb2369c4e30a120d2c09181a10de62d9458189b1162616e416d95690da64024301906d0a9211fc29f932103c2043483c46f386e20f5462f86f504ea181c16d819d13ee28dc2dc8a75060e1b5436986c720121bcc53c4a7583fa565c1b18a1e8deb0dc461e8c0513aa0674616836308663d62379d06d021a11fc99041a186e20f545298ad914fe2a2c4cb8a9d05b6181c56383632b2e068418386d70dea0e020d0c1990342095c8b8838122ea436437949b7808a562441d915f2b4e081c2718a75136e559c57c82db2001559e2d885d50ef21b744db876f0d6256b4adf958e936f26dc58450018b6217543b690090ede1b1c3ad908d0a9211fc29f932103c2043416349b78b624d2c4e3819d136d29d62d885d50eda40243ba86f72ace29d45288a43147e0b6c846847f1492134453ec3b7200129d6ab395870b6217543ba86f714fa29bc53a959d86c60e02acbc4331c5d563e2d889b7936e4f0aab3ca6d14824d2e9cf89b7819a206a103c4e32b021424ad1956d2b3a48442b584d109aa0fe42558165027d011627180450a12065c2719589040e43b43bc86dd26962e744db90ed0ef21b743ba90f30ede1ac4ad695a913952e765ce8b08a69743b43b786b12b1e56f2103d34b1559079e0d090e4808b0cf441d84e32b4e56248af959b008a55fca9c958b26d2079c103934b98be2ccc60a82db140e37d60ce9566840f294c53f8a8b153a09d456c813f021a115453c84d10d920edc56386f52001079e2568123240a1dbc3bc869b0d621b74acb959f269626dc2f895ad139609648868ca9033a1a2c6fa820702a20b840c0809703ce1a3c0bc55ad85b643949d0935383e60c1a9a5d2050ef21b749a9934b136f26dc4d1534ba40a1dbc358934b21ca07e49d0534b981256fc9a58288ab2f2a0cac7ca4514e2561e9d082db03c255d43ad483b90765586ab08aaeaaf7179c2f48c32907714ac41d533d8aa214fa708c57b20d930de0f991749077138c41d95a72b1e384441d95892b4e317c99e917f03c230dcac38aac986f30dc5ae957b2a454cf662f84e3267a0f545568c151666181c0ce8a068c0f0b6ca91936521ca078408686af0a7e116c804854908fe181aac3cc1505b6561c36a86d30d8e40248ba86051695561e6548a06a67b0d34acb4e119c224cf2aa9c1872b0d4cf627185091076569c99e4e11ab12569c41d95532b5a38448bf921103c215243ad82db2b7e56d2708d5892b4e20ecaa995ad069a565c1a684e322be) (q (ReplayFast.packedGroup 6 0x135410996231b3d084e2b8810304262cec6b94213820616a41348697057e0a8415381f11ab635fc6b88da30ed6084c10e86531b2e3644867817f046e07926adc571167717d42d485ad2c5d256e2d5913e8d2f07c434b8d93020603fc6b68d790ca2457c6af469792b603f407f8d6f12b609a40808b3b01fe098c34b8d9e967717d426a84cf078a05a48d1469783e22cec6c590ff041e35846ca8097025a00a434b4d59829e102c07a49798726450a4add15f2ca2040c084857103e235c42fa85f7029216a42d684d51aca12ec6ac8d5b1ad204b464b895b083e25e26acc5f509aa01240f8814f1afa35642b690231aea009c98ec23d263935f613581f1167619448638d5c9ae3359c6bf86511ae535966b28d710ca235f2b28c26b03e235846bd86511ade593e01a804cac9b02c4311534d807603a2956c7050df60e1a021c04301d1468e2d585f704d644ac89680592559440e0aa90350cae19e407991a30225358e2d684d10871352e2d4934c96bb362c6b78b3b992e16a42d68d4b1676106c2118b3e9677352c2d48b5d1675352e2d585a91ac62cec20f8d4b034628ba6b1c5ab0b5216b420d84231ac52d7620f8b5c877b440c1de400fa16e3b140078366ac97374c4744b7385b60b7c5b95649818e04625fac2df17e9591e5de8c2305aa318ab22c99f284a2782b21c2bb05595906226912ea283005c8a0526f88de3332910c5b72441464e1e6841f07d9390e2ec905b18d537be6f78e42909f179c2f4884e90fb016402e919290e721f44394e4f9c9e4c4a71fc27524dd110e1e884429bc304a46f04dd79bae38fab1fce8f05263c8a043c089010e006c17b563d85ca1e1ab1dc05f00ba150ab1cc12702f158de964828ca70f068c9c390eca78b154c9e295c0ac6b008c0108284ac6711ecabc56318be2583a492c925185e11b4491492588d211944924e6d869a39b2a7ac2db29ea55aab16c279019e0a2a28dd2830a3614faa21c46d0e794ae6a558b2e9b1f1d0c6c2d2b90b0a13f26b1cd1703462852566c5b71c764fba4d5c9ab16b2067c52647558a2e1d5414a49939326510c5664d0f8b0a0a223aac62d0ea9325e68783e71b0a0f9c20c80cd0bea16ac2fb915f2c56052464b84d5213a15c46c7962d1ac54d8e09688c6992f16a42d68b2301aa4d8c4bc842b192d361620c85f50b5216b46c2909d2c5f135464a562d825a08a44634d0f9a1e588ab15c5ab006e06dc0c381b30bee457c8a78224ac531ba439056238b5216b464a4d0f883217d425684d51a1e588c8a68d80ac4702ac863915f009a362c6ae802701fe025c09694911aed343e2d585ad13f6588c0d18d00967716ac2d68d0f141e068c59d50f7a1ee4f62b08c5472c2142b685684f8839308bc0e45627a1a64bca64bcc9701aa24fa56cc58d15b158962fa816b099d588e2d68b26ac4316dc8fb4d1192f20354688561f878e135284ac0392129587606a88d4ac371bec1c4561989d214fa87ac1a32a3d14562e0851483b343d40ec53df85aa31ac18381e127bd585e0348228ac2b17a480b56138b5a0b3c8d6517384ea45cab08c1a728e90aa62cf8529031e0aa28b1c01722c50aa612782a90399583e0d19474ac1b157c9fd529f85ca16dcac4929f21d9582e1da83ad238d56260e09588ac1311e423a8cdea8f316c42a39478ac0f16b423985faac0b121496150e9879a16ec3028489083643a2b01c43308095246058814f292158062388479023557f62fc8224998700cc6614a3f94f628fc0d18984a0ab49141e69054a67b0b9413d82c2a0e713a499e4eb9a0e63ae4afe468183fa026434046a98d52097284dc03b213557fe2a891c6aa6f17dc2fa8142a0e704b4afe4dcb825a04946e54bf38b2a54da5c4cc8117e60b945c44ebd8b820704ab44e53874e0dca727d073105137a62d2846f0e7937566ea8129024a37a26eacdd5025a3af271fce3f1b7538d671a8dae9c9b4064722c0190099390e6e08e43024e394a71ece3d024e393271fce4f024e38fa71ace35024e3912afecde5024a374275cc1291d71265e51989b1034e265a5b0c19d033e2d82afdd5fb15de067453255fb8346067c51e5481806e5202355c6790d5540be05b80f29dcf40bc77355f9859a0512afbc19303dd44be1d68e82831b063489755f5892202bcaf9c43b02350cbe1978352abe3064c8264e8582a23a12af7c5b70b6a2e4aaaac4772aa957a600a95e8abdb09ec16255eb82ca04626e6c05500a63732af4c02106a52fa6011802117d14f869f092a6abcf0b3ca96516d813e45b2af2d33101f53c3e7868f0e8493063412481cca2870dec8a155db87460e5c25e429b808e012414d51698536576c0239168abc7195430f83d32b055786238849508b551de12881d2a8eb51dc2bb9474a8ef51dc2eb55df81aa11bc444522589024892315c62b25c54b362d392cca64b033499255dd88fe463aaedc2970536056c079528fa51e41b2aecc3ad071d575e2a4875aa6f74dec2aa853cabab155429f55d385d60c62ae8c38d08b144861659120a3b709ec23691db05aa199c86c82c4a0bf417c2214c498b7a312282cc5bd20b21d62ae7c18f03a13cd61cf8f34ab9b0e4c2058f34a26b02ac0b59134ab970e641918366ab9302cc0a68112832b07bc0ca853ca2bb05748ae55c7815613262649546ab8b138c29f55c3ab3e) (ReplayFast.packedGroup 6 0x348a6b2c5b51431358e69184891a75357e2fc83149ab30594a5746d38b2a16741584687aa8614fa332c26906250cbe908832f0a7919869a7961f01250fc623780d5207e0fc232dc205228e0a2231bd03128fd149e04e90a886d30a642048758855f4cf43b181e50cc2044a128c2df195107360b584a88397166c2c982ae8017027400541c7859a0c5a0c7c395013610fc08986650cae196c31b8389000201920c6c163027d059e04f91a081eb020c0e6400f831e073a005c2330c81001e0e381671b8a001c6dd80f52631001e0038db3031a358c6d381c71b7e36ac6ac8d6d0726053c1bd840b0396002c0074167800e36cc0c681c71b7e35646d58d631b4e053c023839702ce36ec6b48dc112f2102c6d141cb86f636a20b3c1671b6a03cc6d78d65000e36cc0e38dbf1ac6369c6d581cb228503ce293925f06e5001e6cf80071b8a03cc6da4007838e36fc6d5800704a2365c6dd8d791b7903ce6cf91bd1b72358c6d381091b8203cc20584091b76059e0b38dc281e7071c6df8dc106fa36ac25d83971ab2358c6d3814f1946134c0b38dbb1af20c7c1b48dbd075a03ca0e3ce39038e0dae0558e4c838f0634369856b1b8a358c6d38dab038e370c1d1814f1b76407c209801700723b146dc8d5f063e36bc1b5850b0d0e44fa6cbc3af048e365a6d4c14f08160da26bfc329263135f61d68455071d21ae306913a8e0702141b6468785220742341c60f0b2614f232cc1532041186e1cb823f0c8109461d98007048e365c009902283971024024805702a60e5425d8d59000e08bc30d86471ff242dc09187332bea36a20e3cd6d01560ea40b38dbb000e45346d681c71b6646f46cf8db9012644a418f8379048e36bc6e290fb0d0d071e84e914d01560ea40b38dbb000e36e418f8379039636f402f80931b6a06346d5809d04aa36b407f8da7029e102c1b483a11b8a09441268daf1b62088c0eb81c686d33b141b341cb82ce36ec6dc8379031a36ac04e8057073236d407f8da7029e102c00741c783e626220b3d1790032407c07ac019204636cc0c68dab013a0cc46de8057065236e40108dbf072235a46e084bb06fa0eec43587050e061bec37c8d95263605346db843b2b2a36a2079c007045608cc6cb8db2800f03cc0038dbf010236d40848dc123760df46dc40f3800e36fc07981c71af903ce0038dbf029636ac07a8db702ce058c0b58da7217e370c6b48dc1081203cc6bf865881eb001c6df8d5906d240d46d580f51b5e01240a5823b0396369c0b490211b85072e07a8daf0092001c6df8d59206a052c11d86410d060a4c0e5800d0c4540d60e38dbb011e015c6de833106d935fe38587829ab3027c6d543698a16071c6dd808f06e5071e0e38da702020da2377c37723190da60038dbf038e369c6d581691b8612dc6e084d306f6101c65141c79ada36ac0038dbf013e40dc07a8daf1ab20da437740079b5603d46d785711b6608bc04e80f51b5e42c46e18d7f206a014c0038da902c2058c6d38db723460a4c0e350b1a16205a46d350b182ca36a40b58db701ea36bc1499107038f42c40e34d7f873e35fc6dd41c79b6e03d46d7914d1b5a433c0e3503581ea36bc024814b00fa40d46b18da722ba370c0b581651b6e441c6d4515d9b5603d46d791a3217e058c6db915d2581468e0a580f322bb10246b65143821237026bfc3a3073635fa377c2931b6d1b4e04e8daa86d3052c0b3816302d6369c85f92fb1b8503d607a8d631b4d03d607a808d039a005c36940f5a346142c29085271b8a36ec1d08081237636e41488dab06d236fc07a8db72286027471c436987420c7c04f837722860da46db86ef02c605ac81a90bf22ba370a8d1c081011a49728a1c14b047e0e8489f84131b8605946d490bf00a6188a89fcec5218201540058db106d6142c941429d88a20a7287fc16701f540de4bc870b0cb103de1c88321070d03d612780ab1b56053c6cf909d009a44d46dc80171b860c7c0e784130a1640dc07a4009800e002407b5021872a408287dc0ab218e36b4867c1d71c7315c46d94da38e0e1c0c32a95849b3f004c03f804c9b2f02a40494d9582a208c437c4d7f9b7a371428f92349afb0e446b28dba9af70cc480c4d799ada027c1918391255a450a0c6c22b045a08bc1198db11b5e06346e24d7583e644526b8d0fb009935b66e08d69821236d26b2d02d1b79358e07f8db49abf144418f83a106d5356e90a958a9a970b3c8264bef859e01a40a44b899952495ca444b7987fe47cc91d4643812647e4321919a96bb151c5574b3ba7b250341504a9d9d7238e2546cb89187e0b545f04a6d97be31fc16a8c3a94b329645c382e517e1296616f82db16e9295e5c482df05b62dda3b5c76b14b229b41728a8c8ed7295c53582d515011a5e5bc8a9c8b2317645ef42a7970a0b945f742a189b2145a08ac4750229087604e891c8427084c10e81091ab6361a10ecd83042709acb27857104d216a41098291057e35bc0f8915f1ac2472c31b8679025a17d42d58d9d043a35ec0808d4b09aa2d748b6814b2bc908768e586370cf204b401485a90b5a053c8c2916d095a10e46a542138d2e0a842fb82130492457c11342138d2e084c084821d0ae2162c2c8826b04c60ac40268017039e0a9c0b5960b23450a9e2fa85a91ac50a8601b895a843b0404109c5710bea))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac2148a96a457179491540f581ea0132b4ac1a70f915046a0889b3033e068c52a56938ae6183c0559546ad23333c2378952ad1f551c2b95001aa924002b46c13f029211d4aca568b834e3932706c05500a238326b4c54704b2067c6b44ead880e1024756568999e6151c55656878346493c9575685859e254ab41d60b09455a062e684950c2559fe2a9860eacfb16e4242906ca0e341c4184567b82e6043c36256798bce17a457f519d821e598275ec2d5233a3af2952d661254a3af2864c16502391b1616a86c52cc1431603390c521914b4e2d092d2acef2fd460356758abe471ab39c2db21f959c67a38fa503ae3de2974d2e92839570e2428a6c960b570c18448c1890a2c12241c2d504f617647378e4b0ede1de40a980b128fa1b1c36e865518d657b4183867700aa08b409288c1013a4c0c2418178acdf45fcae2966d875e0e3ab35c5f90f2259a696f92beaccf09ecb31d3a905154b3e96793129c231cb439586cf0f2e38429cdd39b05f90bee2fc83a705f543f618490fd21d9533e0e792830486088a82fc2cb221e598a49ac935051d40be0f090729b87043ca6790e69237246c33b4c23a0be57b2582c10f08d2370a49acb05125603546114905920e241248dc655205d241e48d893505ca241a56fc2df05b62b7a708ce1114f12cee2d98b3aaccb303c2368920acc7480c111566185aa57b248dc2db05aa246ab2fc1732ad5451e2cd9146acbb0d0c1f8565babbe2482b2cccef12aa32cc668565798a62c24aef892e96b32d6447f8173161d491e9239312847702c46f54237847608dc7b25655824a55aa146cec7051929b616d878c94b329645365653818643fab28c72308bd58f6063811eac730f442468414ac5f0b94302562985ca1d62b0fd02d2bfe0dc2afac5b70b622f22af2c0dd01ca0092ac2c14d2b094e1620e938492f3027c4bc541d88d65072a07c5bb281d53661cb94d8a9bb1794a6e51f188de47c297dc47725f51bbe1c986ee836b085c0da4d71815235c20a0c26902813cd62038f34ab930494ae455bd856e574a6e6c0511b9904860b08120aafb029c8e755718bd255c28f7c5a523dd1d7e2d2875ea3cf169c8f353d38b4a4f4aa05c5b528154c2e237930aa59716cc965420788f2081aa6ec5a729b953162d394c48417151c10553398a8e4ce2a9ac2cb2af94f9e23a9534a537119c94d4cb388de4f9a650cca1196612246565589836606dc0c395fc9ab311546ac5585812e58e2817c155205d55fe023815b0c89558601f832b06a54b6604c92d8a9ff0c3c2fd532b8b2a4caaa73c24f03a553062449560a96f1afc14b54af89124d9a923d24722e1515e2e1836309b2070428b540d8b825622971c4892c7943be87792e2a7630af494a53a784d23b14abe538588d64e12875c2cd21d54d9e0b98e4ea6c3161414b53378b860d8cade52fb88620ffa928c479059a494498a51f3886647ca907c469021e483a96ac0cd29814b062d09366a55b136428a529385a64f4293fc4770c0d48fe2d6923ea4d316ec1e684150e3e4e9a92ec4d90a2506e6a1981b8a40f12549fd4665859619928ffc0d52afd46d684e84d4a34b469445343e987d2229a8d2c33d27b21dbc9d8876c8d03075c34051a382a605443c64683812612742b18682a34346d422e518d893a466a8c5c5a30b4a3262348c0550d2145e68e992fc866b58d419a515d84ea0a328a3c2b10566093c00742c19eca0b047b751438b4a481a838d071052d44fe2db90f8a253068c27d511f8bd209ec3b04f6b9ed60de47b45107a97210d499b50fb8e1e169ca7f8760a1c34b6c25784b1117113ee2d387670be61d1c35c84faa19f151c0d387430d6213ee68784faa17f135c2bb90b1a52614fa857c2db241a48143c6877909621b74ab5503f8f3e481281bc42d240940d6b0789c8a063108c971502182d212a2807c2db0c093fe6379813e9d8b06cc88e81b68b1345242a1410782d618341da84a90b123b1416681490ad615b40834ec584a605ac88f458988ea11e4993456789b216fc2c445218a4251da24cc5cb0932159c3074e4d8b661a9a71cc5bf0e321d3496a4dc58b7e49fc28b4dc3a11a1e44363872729ce0b12391c119023e059422c445388a6280a030c06103ea022a390c33506d9114e22989fa885f11bc9b0407b8aa64cd203ac42f0e421c8c374867706ce01ec03a81789b830e7c25a840706ce58a42174dbfa1c2184a628c2d505ca31426dec3a5071d36ee1cd8db9896a12426dbd16d215e45526dac39b24d136ce3b2857d09f136c6165960682ef02ec08d403b807605da6d7c33506e136b62a18dab875e3a0a6d4c4970229369e0d18d79051d368e2e585c50a65367e0168097024e46940894d69a96e13ea6b2c4a102d61512691c1a304ea1a9a5dfc5a7202d2afe2ab918a916715f480748a18b6a347c45984770b5a515c6b485b50b6e2efc2d7861105da31946b282f305a6183c24d88a10b66348c2bd8b4317122afc2fd84e923ae4f12459c5b519fa2d0ca2b8d690b6a16dc5df85af0c220bb46328d6505e60b4c307849b093222842bd8b891b3e2afc06a88b29b3f515c6b485b50b6e2efc2d7861105da319417982d30c1e126c450857b05161ac436a830704aa47fa459c8b312c9365e16781429af338dc27e4d699ad2515a6b6c47709a935a62da85b30ab2) (ReplayFast.packedGroup 6 0x11b45ff5207926e11b464551f382d6524c17b46178b96157c30b408785da021c99d51a9ab2a42644d0c49b0c2526264c489a0a31711ec1ff840507ae0d4c01f8148a1df2fa41a945678ace42b435c833d2d5e439a4c4c1a7131142f62d196cf1736159c5c942b3aa920aca582c2d31609426ea2384231525400ea4b8b1c9fef58d4390414382c6050a103c47b040e47cc07184331fee1354267803f01925aea6d1c5450a65326e4a2841f127532662da90f8953302943784a919c6e5a6a4f5c19f266609648014745ad9e44fa225c48121dd0f9664291a90e8a0f9422585f90b8a463494391e105e2414415e831a8e8b0f9422587450b8a01ec9de91e12c1a49646478c87079a462cb6789eb162a47445c749eb97ee462cb6784532dce26e23a2cca507ca1d145fb91a90aa6481c65a8b1f264656ca225cc85231646a45fb83e50e8a32344f5852f08e217148c685a90aa64a1c8f093fb093e112c2268da3233257c48958573076e321c621893726162c524f5cc8d17ee1d148d483e523165bbc914852f08fe368c643918b2d9e0f3420d8c43126e323c8b884d90b7e2c5439c82750ead1d168d483e517ee1d1464c847524622a442978b1713d6326a3a2c3e5235211d491885c5231a1d1415e931515320bb400d4a99859a0af498a82f129d91d168c591a917ee0f94b7784751532322c23592312d9e14bc92c8a8f0eca1d14647933308a645f26d1cca3163a0f34b794a99989617142d485fb23c22c7c16782d313e609d45c48a98980b1c548c94683849647821f2cc85213630141f291a9250e01ec3419321192a32346d19259294e32426d1d2870aa60b2c8f294a90792029ca6694ed2a6a42f46d185332cea52ce2748529a05a14a2990d287092a1c04a599320a13746a41f28da5859a11d42a992870bf6162c2c6918d23c2183c29e933b08aa09b4a9b95112bf2426c2b943e587ca36946488c8b162a32cc49b4683812202140478682a4b3151c54752298aa61c0430785950b26173422d92592b813696b7791a8980b11bc49b43e5a35211d41a78bf723165bbc6028c9508723234a658da50bf60b3c54785472d9e1d9494692290e8a0f341f281a71631532e64a8c052d9e3274a658b15190e09d4b769348addf154c24a96db0a6a1c042ca85cd2b824964af054a7ad9e57bca28538ba51a15e4a2851d1834613641399407271527aeb7789eaa2b313648ac489989b209ec2e081c11132529c8e856f5996e2e6cb3d8942a2b309ec2e091592cc15bce13a96cf196e27c465196f1a55e1ae42b356efa55e4f7671b9332a1d70bb48755035a06a2bda907d3dd241d5bb627b9396a13f13a484f56eb83c214fab05d02d213d4b2e2d982750d4e13dc96551a9a24e462c6428c8d1912119c1e7895b191e13642e2855327f6478423f82d312b6323c5fb8c892d9e321c2df960b23514e969a791d727495ba61258195233657c2b73c4d904f6170485656d7a3325b5cae0560b84ea2c52893c53312b7224c2a2816b0ab2172c27495ff20e6582c80d919b071e498c9ce909f05520064135895b0bee449c2b951a98eae46a43648385058607848cc541f89d257fcb05901b071e008ca0f519b8b2a2ed4771919aaaef0b2c18d54f180e61ffcabb4cab883e32aa65fc17303461aca64ecc9d29e232faae8c3db2ba2009229ac471092a16642c984590a6a5b6ab72c8f5034e2502b71d06f22e25b86169847f0e015b7e27195c0adbb11cc21896d0adb71254307468387161a0ab6ccd590a795b5e27695d8adab2c5464296d381aa24dab68c495099d5b3e2f48bf6a02b179c80a51b7882646dab06c4e90b8e16a4b06860d238e3b8c81682a8ad9b0f348a156cb88fe412ab64c2cd06355b1e23f9240ad8b11fc1db904aa8070354a0156c39dda3d2425b8f44ad8311c42fd521d88e64872b5ec0b72d795afe21d838ead7b10ec089535385aa4d4c63556bb828649e409f56b9859e08827f5c1e12b813ac67f58eb0ad6f108c877566384e6598a315c41f0c565ab623796acad6b0b4c45c56b38b8e178ab58cf431e4614447a556af819a1012b56c41f24893abe7f58eaead570f5480356a98b6616dc4e1564b8a7a150c12695f6a7a70e146334aed84f609d45764f3d9e66178479e538da7a60a2c2c0858727193fde23d84049357264c4d54ded9bda04a40938e509bdb001c0928dec87bf11c423b83de81433fdc70f80a11c293fde04c809b1f453c5678a8ff69ffb0e5c1d1839d1ff93c363b58f0d2c955a9e0f98df68e070ca43814f019e023a9c3288e18a4f700dc026808324f606148924dd980a2015c6ec56a58b3e3b8e22883ad1769388e7858e23024e3b8aafac98112ea12344b6461b813e186a7f8c5b52be93fae7f5841308123fa27f5cfeb08163fc2b51d5e508010f6e1ee83db004912ae30884aa8d5b0c1435656a1883e10a450d4ea1808e012c750569f806e06da97ed2fd008614228e6c34307031c4c37b83808f470aec2e487a29d770f1c2b94e8b8bca17a46204e8586c6375a73fc181046a07920adc4ef03d614fa0abc15702aa053c0ad8eba82af39fc0a681571d1539fe7428e7e81970f7406551b78dde47348db533f80ba4cfab4ec1632c91241e6478ccd068633c2482c905120e24aab4dc4d9034613f2a0bd4171a995a66242848119551e7e3cf85d4ad2f)) (q (ReplayFast.packedGroup 6 0x490624a969d0c25484e82d933ca41f11a45d251ff88d233828fdc19d257547ce8f9938aa3eb1abc35d9046a3e715fc1f551df88e25942602d48d01aa301435b45278bb21de436e950507464ee4a7c81530a4d299661b8a648cc30234a49455d81b6173423b89a108661982179d5c522fe158c1c7403d807a56e206dc2f30aba379a065c0f901b6032a8e3c479209d4696a9391c0993f5a8464f50d188e243428c5d00522b357949e4514588ee0ed48fa50d1892e134285ec46919c51a1e9418686a06b45141125003890235426e1c48922e126862e682f5134130de90287790dba1dbc36382db207e30dc8854dbf9a6235249268d148da71b4c0074cffa82e34e265fc02303dd06560ca8540997b042c01a901e941f58745074cb7a376100a65ac3d508e6594405d845e996311ac50044a7810202142534cad8102527a655c2cb274d32962d683d50b3d328e8ff89a6993f282c2118a0e9937596459a4c5185e6024a626c91f02e62ffa625c0932c0247ea623c01500d65a32622c5b108ca121482541b987aa06e2225c4650895308e2f49428980711a46e14c0188e25b425fec46f24252fd61418cfe8927439492b910a822f124c1c584588197045c06541b98b5a06e25f4c2eb01250a361e680d5051a0fb25cfc4892d6d2e669d5942f29f12e562368b1c96f709cca414b1b93ea3242582d2df0f0d2bb61d190a8952b32ac64f49f593b22fdc64689e921ea2c524f9c38d0a7927b66508485091a328a4ecc3e5192526e6242926492831214727493d83c242fa49dcde324a249023a2d6c725b51b0e64d89388acf159c5bd856718a22f922b3d67705aa2fd45cf45298a52471a1f2c3e50ace424c2b383e50f461b0c1f285670b8a24ec3a2893c9277159c361893a927b36fc2a991e105ee020c122968e927717142a991e123e64fea484c553288e4782361c3e508ee1b0c2d6820711330b442fd46c387ca159c3d186c28e8b127c9af8163263d1b0e1f285670d861d142e285ad086a48e49118be901ca0d4a3a2c7a31212584c2978745127626e413d8899188e32b44f78b1b05aa32fa44cc10f1282226449e49b995c626e45ca8b9304ea4abc1e886b921791d163a28b6a9287128c6df4941adea313244cc10f0b465b3c952889907a2311249ec5a32d9e27644dc89ed13ea0f448ac490988ee10c4b6e87a31211238e2e2855323c24fec0b588e29277168cb67891f128623d449d893d119a09d41e896f0921317148d28dbf11c7154c94391e12dae092c9d247458b465b3c5fd8bfd15ee300c4e483d123a11b0e1f296130ace312c60089410a5e32f43618cb502e62c7c65287450f462e623a2c5bf04ea0b5483881c113e51b0e1f296131282159c21887a31845159e6488b0507ca32342b386c324b236c464446c38876449a2b3cb05299a1b0c2b38c8d160a0f943a2812311c632dc484846d15da2a54b6794610b6e400c8ef4a95952a11cc6584aedad9e2e545718a5b07aa11cca5e490995da48844844cb7ad9e2ff45b58af726160f5423993cc91c70f942d696cf1b6240e45ca8463227d1d1658286c30ace32341f296cf0e8a2e3ca5388f511c6481ca304cb1ad9e290c54a83d527992a4e19e8b4e8e8b36c4b09893c8d871b0ca668b048d871b0c64685a12d9e1d14549810f08d232c43bf90d92bda0b4c2a293f92d9e2c84a308a9a99635b3c571969514b52a4e3a28567191a5b3c5c78a9311c624fc47a846528c12a4e2b38a9308ca322a549c3e5160a0b345c785b72d9e038ca29918a92132a5c65b968b16391d1658286c307ca16b4b09903908c62424087874504d20b2c2d096cf15c61dfc86c94972b152426b67913f12111b0e81a8c8c8acf323458294cb0ace53341f28a9321a216b423b903924421b0c13d81a71c9a483c65852218aa6172c274960b2bfd483e1ea84952bc21c0408682d30ed11b0e3618b1aa1a357bc5718b95034e4c8420c879e952716b423b9039152a1b0e24a927e8acf2c14a6694cb191a0f9499284770b5a2c1481c8567152609ec868810f241e0f4458c81a71c9a1b0c3b4520f8b425b3c9078532a1a3154c2d096cf11ea24ecb7283d12442393426b93bd12852a4eaf785a12d9e2b8c4848b9304ea069c1e8920f21a22e6a2b3d5ef0b425b3c52188e31526296c1e8920f153613642b394070832534aa65c3e50b5a2c1423b9039191a29bc57b81a729962ff424a889310ee300c5b582731c99532e57b83e517f616b45828477207232341e894caa99b0bb46d154cb94de069c2d096cf0aa601ec5b582732442393426b93bd1805529e2d69586a92f0b4c18b5325840e0f92582cb0519214b2e92c8c8ca34b126c2674b05960a310a2b3c5b504ea168426c8566960b0f9464691a52596496458a8bf7160a4c92a45c8931aca5a0a582c5f1191605cc2a98b0508e648a4643847f2d6d2c166458173291632246f3810f16094c96b0989368897108c22552cb991a46941f2843326422c545fb92cb12b6323a965c2750b664b2c97083cb264946966468b152c1e27a2653c4d90b6616848d246c38d86329aa45cc8919162fdcb3d8b8e912f225c2235447add25b5a9ded6750b96582a657c33d019a522a611c3e5264211dc6008ca5173232bc26783d105aa11a4087847f18454c8e80283fea64311dcb6853159dd604bc45c530b923e) (ReplayFast.packedGroup 6 0x5bee2b584a52421575608f811d003e02340f795d4a61b10ac98656f98a8e2972ad8c54713155666ad89598adef571490881ef01223a0ab7ad677084a159a6d6c1eb1b595b4627196d0828f16d40a346078bf2181a628c2f518a15a8603986f1002a5a82b47c5532d1e4662276c4ed0aa65a348cc56f3a46a3a7c2a056f18aa6172c294c4e90a515bb62a9805c8c17182c30693a4a49711ac55045698b820704925933285df0bbc2b452a98b6e09ec95452518106098c1259250adcf254c2348ce492af5b9c4ab83d112b15ba60cf9032adcf0f3c1e689648b37166c2cb969703d25702a76c31505e24634a7656e58a8e335a0c8c1d104920644ae04c9f993e28bc50f841b14295b762a991990a7a164c34156db8aa6138cae292112db60e2c04183c904815b6e9368a7503dd5abe2f385e914ed52962af9619112652940f496aead4b172c27488932d4a59d2b68d2ff0a111a0e34196969e5f16ec2dc8d30993b3cbc64e55d5abaa4d4286ac5a321a95a5e2a9969723c10cee19d80249c7b0bcc195917e9bab375471e8006ad8f00ec26a56af89360bdab50c0810231158e00c80170aca158c0f7838f0a855a6629f854109da0e3a309c11d02c605943095697a32a183a897d12f0a794bfe80692fe957f2afc29f433b87b60ceab4ac343129d47060b491c1263d27ce5ae8cf480bb580402e914913e60092b47c44d0c1d5a36aec838f0c2a023c475568b8b6a16cc6984da9a56e36a2725c57720652f6e0118dbc9213154c484860e96e709ec16a8e4a854f2f6c5b982a6a89b151c5534cb5a89a32d2b41c48526cd59562f285e71a8d59462a38a829b53452465246979b52024a315c90516de59dc3158696ac8f4e9cb2a938a86df48d41b7853ca97b0b545e949f1a46a594401189f0a96f3eec7da83771f6d0bee17d8372919b3edc46694bc8e474d0c39153c1a7820b9416f8be6a7832db416d8b7c9d0b24142b396771d0a295a753ce871d4e3b7405b818e98f702449e04bdb987231ec16a8bda93e313b49a846038b7a180ca5b87928c03179430049ef93e227ba946cccb0a8e2a8219dc38d06753cbeb41968b1a2d2dfe9468d0b08d225825b7d64716fe0b6c16f8b6e8fe33cbc3f8568b868633cab41c343199d58ee2cc963b200959ee55f9600acef33745d182df18a9595616f9264aca711b466f50338b4640cab28c3751d3e48d40488194a6a3556429e432f9f2e556419751df804211cc1c69650a223179c2f48c309a5744446a149f9871a477a4fbd35108b527c66958d45090234d24f7cd2b1aa127261a18aa0919b0d0c7da48c1939227dc46689f113de23044fc42939d523eec1498f76ac732a6c0e08a5a8e431c845c75635a46a3a7c9084317ad1a0c5a83cc34320f1427e2a8909eabab57541c7561d84921484ae2561788ee40e27c8d5731f2e45fa7c4cf8d1f120ddc7c8560d80320dc2b05d0732b8a14ca95ed2bd1751580629f854100be4522afcc2ef0c851c860e08c8e8a47148c3904ca1a41a285a4f6c9ed19425a6465d55efa30249c49fd55e38e9a1c32946c46f08ce25d286bc09121ad1d9e2d287670e8e0d0c27c85832519578666b841f199556e647284691549561e6068469124155b662b8469125d555e2e696daaa9b11a44a6553f91aa11a451055378362595487355278856577aa7dd4fb1741244e4898469179536ce2eb876f0ee21d0c6d954e98bd244faa69c58307dd525e0669496966f16aca83487d90fa44acb0b809296332c642158425166d2c6658c841f162d51062169440a99b109466254cb8ba63252a5ec95712be0d8c49c54a188ea4b124dbd15f136d0b761e8940681df0b740778298a93f0b54b3081252c412e565ca88f4a92f0cf490e5241a482167a1bfc7770e761dd437b84bd081a0dfaa49c1a327dd520eabe8572a8f71a240e994772a7d2c460e08b10a8cb11b47f75425a84a59140cf8a40a8c309d45b6520fa41e242a8c9d1931295514e1b8833307f950862d3956ca51f0b2ca8848b38b7658e203cc5751165002603c8008853b0eb414e52418b2e49026ecc0531bb10aae155965286d316ec1b450f78b4e43da881c0b92bc536ee2d3947a8d0308bc3404dad9b5a14fa6d9c5a31b6536562f2928e9aeb02dc88148b38bd622ca030c25500c101de0a98dba801301dc0044337813a36520b3c15302cd0a7619b829c96f308b46ba46f38de62de2a03c5a7280d1f262f487c8a79f2ad4aa653bf91ee11a45954ab5aaae5a5c2168ab4a5b3519467452418b3a4904af052bd86862e82682c05125b12a5654a842508563412937c0e308f6365a913d2bd244e452c94d4cb1996227ea8ffd1ff129d46de81a88cea32711944a6503588d227fa7dcd26f12a13c2e47b846f164d3ad606a91929d1316d42db8bc29bcb3c2c7838de51e063c148db8e8899ff4efc67f418f9f763ee47df8edd031e386271ac5b70b662f726f0d0e527de2dd2546c2cb206a050252bca571519372e71a8dcb1bc23ad29d6d42119954c869908cca9ac74f3c9d64d2b9ac612146955447a9d233a2a17d4a116594fe663082d5182d4f365d3846b17414ef6485846d174d4e9e4aa846f19a14e2e629846f125d4c96500846d119d4c86237894ea4cb2e84237890aa4b327ec23788cea4af05cc8865251a06a0882766c46f01aa3b3265accb52445))) (q (q (ReplayFast.packedGroup 6 0x48a46ac856724ea1bd22b3d09d0ae5080e02e820306df0b3c4db9572840729d402e85d3040655cc05f80452db61552101c05d0ba62cdc166957309c64d44acc80452dde564205fd4a7059a55cc2d5804520ae154cb7d91e50405017605f836f174202fc1b7805d299a321202ec05d0ace181c29580bf06de34b42ea876d0d7627ec66681c1094e32e22b3c607017e0dbc2b34607817e0dbc593456793f647ec550436f8ace107c215836f1725159e2b380bf06de499444480d51215159e572836f8b6e175c3b7870f017e0dbc7859573067a2c548228b288acb436ca9a436f817e01741b785b70baa1dbc358958f119e47ec08f88e4894f0b4c890436f8ba610ac36185b727a90d7606a94d12b1d02fe05f805d023f457ca9a40cf940210b44f440bf817e46f4ab940bf86de129c29580cf06ba02fc31585650aea16cc2db93bd023d15962eb876f0d6251fca4493bd0b0243e205fc36f06ba033c29580bf0b6650d487c94412d9d0d7602e80cf06ba16842ed876f0aca239423692a128ca40f42f39607154915961b78aa686bb033c253836f0aca176c845856684031dbca1a85a125422be2067c52b094e0dbc30a82010c0e426c20c852b06de10b44748a630ffa2b3c27195730b6e09cc96b93d9019a034c067876f24461ac4ac893ef0a7a06642a4835c840302bc0ce883b085a1c84b0e94f11e4208046f8483b974e33ac41d947e86bb07043b686bb0eea1d4c28c933706ba45a230ac4a70bb61dbc358856511821db435d85f10a560dbc4de8a9714b658e454d85b719720b4c537929f153e4a242a996c50c2926f625385db0ede1ac42b288c10eda1c643ba87530a560dbc5558a5d03822a8c99b83630a9237142b9847f0a392306a3f955f16d915962ed87750dee129c5728b150a562cc457c929f166a1594594462b954e10b4b679207227e296a303ca43085a29322b3c19d28fe4ef48f34565aae64a2419e8a7c8a4b17a44e544a786de14acb5489e9140210b499284a7076e5b2c28ed4a909c655cc9bd96fb0ad60f2498f95c50106046400f81ee894f0dbc50085730a924a245049485139e373c4de436faae60a1684e9554831f17a44eb411fa27e2f5c2168b9a817f2c842168b5a815f53842b2405d815e129cab9805d0ba61064b7a8c95152a4b6c23f94fc80bb02bc20c84a72ae6017427185ab0ba6063c911852b0ba2329405f811f0509063eb0e85d3057e129c057957300ba5bd417c84e30a565bec1b78fbb1f6e457c8de91bb06f608a41f9913b0c0e2302057c0af0ba6129cab982f9067a39247f8818f057e17543b7870f0a3a3ef421c83f780720fda28ed64716de4914b3b43f7a08649841a883db13f1063e25380af0ba60174ab984e31c9239b41a583d508e60afc295836f0ba232941fb83f90866063c063931f195a32da1fbc2f91f7a3f4410cd6770ace0d8c52b418f804a047e0f580c3a2be46f411140af894e55cc02e85d305f207c419e84e30b5602bc9309043050a047cb688d130a4a147415f92110c560cac25295d9245a3e5c7df8e191ede3eec76e8fc1004e0564024931c815f55cc1a5966f2ae60d2c271805d1cda174c25382f903d602bc55a84a1057e3ef47ee9677054e12042448c73297a30ca057d5730696138c02e8e6d1c9207ac01280af200a129c2e985ab07f20fdc55e852b2df60afc1b785d10b3e58f406192c509420be47438219042256447428a9d031d2af602e81eb2ae60d2c2718e6d156b39248c547ff8bf208a233ec2350cf9129e253957324c2410c3ff889980725bb23ffc05d2ae638f40f483fb8aa60fec19592108acb2d142128b1c894f017427195730b56129c23985fb213a4f12253c05d2ae60d2c17981e907f7154cb46921080bb14ac02e43f39e7e3dbc0eb8f9c80bb55cc2e9833d0b5601741f984a70aca52641fd92ff156a2e44591819d15990fee92c85d70ede1ac438783fb258227a42158a168acb5bbc64a44a787e655cc92b8a7509c65bf4ac8955887f717c44fd89a308565b4c9aa43f387e611cc2d5889887e704acab9834d069601743ff85d3057e138c72485ab24ae15942aa91bb01020bfc25383f32ae65bec00f811b05a24b141fd8f0d153a2414ad545558aa65bf2095c2d1247d0176ab9833d025629d47c894990baa1dbc3bc870f0dba155402e8b992a2a4f8c8f9920d15792e6692c91f3194101762aa9573025629d48218b99007201725ccd573067a04ac53a8f91293217543b7870f1946575c2f887790dba1db480487750ea615242b596f707d6160cb7f8b9912a214544854b99abbe595c5cc8ae4adff2554aef8b34adef2af46298b991741328e2f88ca2abaf1554a8ac5ab25ff0b44b604ca393f6491465188d0a4af15b4b7e455589c604ac53a95732dfa155474193509f23410c2a992111b4300e47cb412b8ac604aa3b5c5d1194904aeab9834b09c639242d5812b0acb16742cb964b071e0244042808f2bee2afa1f9d0052a2904ae2e98565293217543b786c70d6255cc15f84e30b560fcc0954565aae6154cb7e856385a2581a101d57309c6498482196f70aca158c0f78f9082570be4ab987ff1b423d1c7108fbd0ed624149e081f704062cd47f78baf182e37cc09582c887e70fcca8a4d138ba24bfa631d5d72b892af66318abd12c6495c68956fda4225bec2b995a11d05) (ReplayFast.packedGroup 6 0xfea2b2d611130a53a44c1445da44214ca1fdd0f90c0e17a40cf8a3e85930b249d496f8810f0a9403d805d003650f4043820313a653a44e0408780ba3a2402e8b2f1822175c13a876f0d625224554401b854a01ec152801b07f612642a2855905e2021c8288eba87f7017437a42a5854a20ec22e82cb07f61b0c2b288770b5a46b243bca0919de305c66881a32a251b0e22e86c32a06163416582690282448443b937b03d20bac43e48c1ac1e2822361c83b054a117444c8697a74e255460b8cd1180a33721fdc2a507f5045e6f18479022e1a5a152c45d028215943618269054a4484169824b06021dec2a494a90ae515962b2845c907720ec59a48998b5a585a43bd50308f20b2cb6481c70442092c871830123d2589241dc83b08b921b6b0293f718891b0e0a0826905961b0c0e382d304960bac96d887d08fe0f14440483b84d20b2c85d814103c243b43b786c715ca4cf457c474584d20a92379c2cb04d242ea361c47905960504890929505a6438c8f4874488bb0174379845d0d8627ccb08960f13311b0e22e8b348c0f01e472590f888bb1bcc303845d0de6291441d94a721da1dbc2f286c2907711742d68477209e1bcc22e8a4521da1dbc3a185e513460074a14833d277e1dce219923888bb1bcc02e845d0c0f51e44c5947921ea29c222eca4508ba43b43b78547033e181a379c05d0de633d2390d02d213d1bce02e86f315511bd62e985328de7017450190ed0ede1ac4597955f18211b0ea1a94288c5738dc95346078e86433c2808563a9562c9a28dc42b10d91386b188f0a88bb280c4c5947913450fee02e8cf487ef53943c1434da88e58c4a1742c98a8e5be4a498a44840756c450140f980b6017c22e40cfa89a33a205fc42b241102b689d80ac80bb14ac02e80cf017e55cc27185cd0b56036cb6f85530a7a183cb208ee316ca57da067c203017d030e66c842319d502fe02e80bf0b9a0fdc2d58e492ae6138c1a6834b2a92167c65290051c7a07ac48440bfa89602fc2e980c307f60bcc3b980af0bae1dbc3b687790d621b1c80486dd019e108c2128bff2a6e24fa067c0cf2ad654dc95f84b512cd033e613842d17f5030e05f83fb00ba0fdc724957306960d34a2585d50ede1b1c35880cf09c203e460b90e7019a030caa481e103d60b248028025021a44f207cd573019e030c05f83f72ae60174724834b069a5524067944b0baa1dbc36387770e760fec270851b03c207a40f59283200a0094af280f9227a04349da82c9055a2f9c30385630bf204241ff45638baa1ddc39d8563091245c44904607923e370c5ff45638baa1db438c8c3506c622ccb038c2e8a37302c13a860718a91386a2585d50ef21b743bb873b166a1b0c5a28afd1616597c47c43fb87ee033c23b957306960d34724918b086607ac28d84e12d8e206a067c3f7289602fc2e9856305a248fc1798773015e175c3b7876d0ef21ac436390090dba18ac2eb87790dba174c3b980cf1f2a0fea315ca71257e55aca9b84b511d1158e1fb9573017e0b4491f944b0baa1dbc358856309c20784379862a89c3138c270462b83c218aa379c6f30dea282459a955f182d1bd62ea87770e761dbc35886c307f630dcaad43fb9396248460783fb17cd1b0e3618b088de731545948cdd2742302a315ca4514e22abc9d08a8289c3150c6d595c487f709649c043f780ba0fdc05f957314ea036c1fd904311310fde1fb94cb289602fc1fb85d70eee1cec2709657198a33446648dc3128d1386a2580bf07ee175c3bb873b0eda1dbc38793e32cae18ac1e69245067a142426b8c9b09c25084361cb2d1b8623da315ccd5165232cc4a44607aa660b6c0f08c628a3b0f34a1044e1acb62be21fbd57309c217e41fb96fb09a244ec8dd43f7aae639241fb451bab8a15b411144e1aae626dc79843c7a33614f21c5c091212d0c3e2cc914685e7523c2708cba854b0b3485d429f88f6039c0a440bfaae646f429585d3017e01741529573053e0d2c724834d2a92138c18782b7083256f41c582f3289602bcb7d85732aee4a2c2a494f10de60c64169877b078d13862128d2e878f12844aa8e231d7227b4970842d04ea30e21c5c3d5194a11cc2e686f313ed0c3e295830e85e70bb42e6933510ee0bcc158903b02d24cfa187d573237a55cc14f805d061e0d341a584e31c9216ac1c58dad2aee58ec8009120871701742e99573053e01ec05f84e30696512c18796fb0ae61524ac885432506181caea94f103c20c64169875b0baa1dbc1c586c707f22cd48ba8a9d12550e2e3b786c7166a45d4b3889ca861f55cc14f834b1c9201741a6954907aa138423984e30b56174c05f92c5078e0c3c8cf856d0a7a146c1c582ad238241421e3c4e30ba655cc14f834b1c9201741a6954907aa4dec6d880bf194a17342d78473054a0adcade89f709520c64086851d05a615cc2a4875b0baa1dbc3638b352b16305a152d57300ba0a7c15b82a4853f017414f8f30854b11dc2718e49078e5bec152856d225e13421e3c477054a15b42b884d10a7a43441d69418854b4decae9831905d2024c1e39554853f138cab985ab2a6a00fc94a912127d20a7c152900c8c2b0bb418a4607856e01722b3cb7d15ca2db49d08bae8aab0b3ca5042038ba6011202ec05d0ba6080c23d80452c66584cab985532dbe5b741a685552dde)) (q (ReplayFast.packedGroup 6 0x488c957830919ba106416c82d72d6e130c243935a859331646308be70b9a09d42a991e10c1e0b4c23f8c550b6a40c4b5b92e10ede0494acf416d803624bc4a689550b9a154c8f0860f05a611fc4a481478be216d42118629210a412a09bc2d116ba173416440af803604ac1018b0911ee2cd4596855302e6379c16980af1171034e2a3812b0402006c876878f0ef21b7409b90ed0ef21b743b787270d8e1ac406981472a6e316462b959718a9034e876876f0d6258b43bc86dd0eda402436385b10be2051ca9b939f21ca4d0442d8c59019a034c27a84f70336488ca10841918aa310ca6f940f09120f4c1bf82e72d6e187c30d41478be22f9c6078173173e302a09bc55f161104ae1008137025611dc10181472c1e233c0b685cd0a6a0f8c2f4903507d33fbc2bb8caf15690f8eac38b990bce30320b6c203040204dc09588c1028f2be459a85e90b9a14d459493bf193104ae101892b003604ac0a385d70ede1db4358816d16ca305a0b6c3e921cd051e2da8b6519b904de09b92c10402051c87687790dba1dbc36386b10b5a006c0b683e30bda204c57c93bf05b60f5454b877b22b215240ad45edac6254dc4e543e385a25b0454f416daada2c249a58be6828f006c47b96110f1d04de10083e30a8e17c410190ed0eda402423b8291003601742f684332cd22be46058137084a2fda09bd0ed0ede1ac4b1684770eda40242199669108a1c9c09b817102da133c65a847f181a4dac3c6946707a208fc1ce8623028d04de23b90ed0eda402421996690ede1ac433485b121fa446417082550c4a03349c3828f026e06a404c86328c4b10cc23b881b2792101460685992b22521c2a4853c8bdb43b43b786b10eda16c45848be7273e0fa687280cd09ea50841e593c887c7151c00d878e84030f8c9f185ed0aee1ecc1f48b27165a08049d945ed8bda0f8c9f182030036189449e96590b9a154c307847f16f2314c66481732d6e33125bcd42327c924f65848b35164e2cb42e684290d2f05ccb5a91e08c4b151c9f1892f129a255449088f7128e10a42e682750aa647842ed93970c1e0b4c3b787770346066c23f93090d8e1cec25e915722e917b61f193e300364b042a390ed0ef21b743b786c70d621e3c5cd855f2a6e30246598c0e8abf2cb4b2f8af887d3583c55a80d513f50f8e101801b0d2e3c2c9c583e3274e0fa4234846f198e3024b408c0105a6106498a43e98be224844a38ec32aae30042af841912a20fa477543e3a1da1de436e876f0d8e1ac41f1846f2a6e30221f1d0ed0eda40242d885ed0b4224844a38275273e24f41f186248d2f080c02e8bfb0d2d24ae5bc8abc8d2f1a5c2bb87b312562ad406a8c090bd243e42da8cc492572c9c57c85e923de2ca23d9c92111ee251c2f48ab507ce3fba34bc5470f6624ac5bc869716cb17344d08553250e2d925bcc81316f22cd2495ca4514e24a344958aa28f671ecc4aa88e516f317344d08b7897ff035414784f726a92fee960854700361e3c00d8b9b21da1de436e876f0e1e1b1c35892c117f62ffca9b8b272d5a2ca25ffcaf918122ff46054bfba1da1de436e876f0d621b1c00d8b9b09ee2feca9b856297f72be49c78c089737314c58493a317cd1e3e87687790dba1dbc358892f124223dc885956b274243d4872809d0f1d14d62d683d50a6a49025ccc5ad156a03342bb833d21f23fbc87b85b5083210042ce96a5185524f69d082db12792de62a98b6581b64e9430742c98b5a581c484420396ca080c16485b70bae1dbc35894930d8e006c5a296ef16b50b2600d85d3057e2b940d1960f1b160b242cdcae50b362db4b5282751c9a2eaa407c50b0a65080e5b2880f175e080c59a480f8036174c5b282bf173216c4876876f0eda1de435886c720121aec36e8b9b05be524c98993ab29f20c2447b8811101e0e8c12d825702da1be457c82f90d4a31acab48b791e7d2e6e5b28ae521ea2db25cccb6500362df42db8b091c76524a5c9d07304925bc25c8c1e12a652d964dd85b70036276c2eb876f0d8e233c4d192d7293e272a276c4ed2b81185e23f82d30c2d2d6e5848ae5165a23dc2db81730bae58843bb877905be1cec36e8b3529c25b8a5a4c90b01aa2e822bbc5a11b6615dc2ba92b08ee71dcc5954b4596122b9447b8af9233a2caa59bcb35175e31844aa8c170b6e09cc16a96210f0a04949704b218b32116a58ec9a714924ccc5a44b0b811a092c55f40bf868602fa55ec54714892ad696985750b024b8254fd0ed25821dbcadc90cf277d15a626c8568952f0f548ef4723a37e1c8a54ac4652a990a762cc829c951b016c6254a7d8aa2507a526c5a7224527de2d190ac93e716ec97149c9808e440a44bc469112d26f623884d48cb3027c32c49998be249f249fc269151924ae2378c04923f0b3c623428d88de0a32474c5a723a103e607c95d0907710a497446c38b7653022b2c14d1b3d0a964e488a680370174152801b0ba60fee6d291268407068c566401b80360a9410182ed85da4482101c2a50036154c2e9805d010e0504124953523ca029c8b386f509d24e72043c0870ab214ca043cdf904d2479475d83c52676368a00dc2a500f6006c043805d07f61b0c10193250ac91b0e164960e87f7017400d943507f6080c4ce94e913350fee00d943500ba021c16483fb033e181a1fdca3d0b6e) (q (ReplayFast.packedGroup 6 0x75c7ac4b459d5a3ac24e2c9b513892cde81d9546957f09243448222956b241c4824a9f8106465a54ad00508012a061d183a11fa529d68c092710c1d29461b88fd093cf39ac73383771cd10896901910f044924f616986649257394c1b9927113cd244e0c082350d21241e6ea8dd706ee37b47608ded25223902460cdd51bde0de46eb4201890a0802273c4e7035a142245cc46f1d690cbe2718a7527d21424010832e851b0674146445188a2128a447d26d157d1a1e9c28796830b061434342b3806e0404159488d8b4e26b2445c97d16c6035468c48838b4a169c59e4557830a155a43bd3db0a010f8e16d848507c6043c708446588da1194089485b81aa2852419cabb01aa23b2276c54709d9204e2f285e915011ece0d1819f1485185616586148f1f12242dd92530f0d1dcea2d8a50831f17940c746d38b9216a436982ac8ebf10c483e455f859a0bac18a433b8686157a073c343164d037e90e80e701be452419d474986861a0a2c7c5470e910ad62f282b48abf0d8c2df924520aa1c4c23f87530b1e183a27cc55f09f11d260d390328e430f342df875e8d07109c2dc8363091241522afc57f0abe1d22334c427079a12248434643a4962a9a319c4f1120d0f161e291450ae518962e6890889db1794276461b824a444a276c1a709d917b624695188b37464c54a965289db168c276458f8a9249722c4c7212bfd159e27894248ac307ac07c455f8e2a507214fc06b053d155eaa192810ae50d361a68cb08a6b58642a185611769146e1a18c52889716542cc844a86ab00e41aa40f988ea543407c44ed8eca223c81944e180464dfa1fdd0e725aa562a08bc0870ba613c41fd808709e2045c00d84872662130e1348db1038e5654937411789e2021c25382690036071c1698117098615243bd88771669130e99882cd04d2056c0db806b00820c5a08bd331059a3a341348479262e00f42c7858d239232ac9bd802302b607ac03485570b12045c1c744a789e2121a24bd61114e5121e0d9801a88971a0cae043e98a8e5ba21f1c10f25350f4e19e84fc878f1364a03437f834e5aba173c6df07810b66b0295a310650b26489846d05910b5ea9f846d28a90b262328910810f13c40434201891225920dac343261905b62f285e71451021e0da816d010e02bc0cb8acd015e065cb088ba712162df452e8cb3174216b41008bab20e607842cd8b6d27422cda0dac16d036a080e2db8b7b015d06d6043816d015e2e9c485820320e657fc2a881b3036a47946598cab17420064a198dbc8407065c1008baa810f021c0b680af032e2b34057819728ea5be41018bab20e652940f08566840702bc0cb8201a8c23932043c0af0ba6080483995ff0aa206cc0da82cb04d2021c8f281e919563aec86180191b7a448423896c1092e438c980420182da02bc0cb9475015e065c56680af032e2eacb7c93d911321dbc5a48ebe82db08040b68b5a840305b45848ae50b6e175c3b786c7040241cc0f08c6b15f1080657285b70bae1dbc3a180af032e2cc426c84fd067a1dbc3638b1506862c9c5a2843b0ee505b60b6943515ca16dc057819700f2175c3b786c728522914100820320e508060b69435015e065c03c8ae50b6e175c3b79429148a0b2c363826904022cd494490a5044a080e57c81e104f6129c161420196622b944d1929f15f105b610080af04061dbc4d1816d162a138428d8b268407174c8768b35010e06ca100cae50b6e02bc0cb85d3157a08045989073010e078457c8b352426175a100d3d909b22af444c8b270ede1d0ca5584fc82db22640d940af803601740578c5b129e05b46748173287a2cbc100820319ea335c21196b7117211fc949420180ba02bc00d8c5b129e05b46748ba9040233d40b9943d19ae108cb5b96e11cdd08066598ccb02e64e549b393b9019a121420c922319c105b6057805d05924c848ff816d0402080e057805d0036316c1018b2e859301740578b2f02da017405782c919ea253c441855d199657849f2416d80ba02bc59782c900ba02bc4a78b2f175233d466b8bfd1996598c06693c91036154c0b642c9803601740578c5b0407253c87680d31821080667a85cd0a6905b62cc83c6828f25a48078926826f108c9dd412b88465b8a069c76f0ef21ac436386dd2a6d02be00d812b040202bc0698137028e583c0b685e9194e4c942bb8fef07d22ad419e841908e6033420080c3233659d20b6d66507c615dca4b8ab4828f305c67794390bd24d2466e413795f250d459685e926922ca2069d0ed25821dbc3bc94352876599435886c70dba0b6ca9b90e1129902be069801b0256080410180af026e05b40a384730592173416b82d90b9a036c4ad91e109da0b4c0f091750d921b1c3b886d527b241bc67542d9981e256c8f08c1305a64dc49ec42d797ce315c4ad91e1021e3174169958b20b64f62164cc6119de339c0b982d8828f17c410085ad0406006c16482d7028e173406d92870aa617ec8f084ed0c1e0bd4108903b0c85051e10185cd003608040a392b70b9a017406d855323c2463416982f52256024c2b980a7044632d40f084192a95051e607855323c248a4169847f028e302a16bc01b040617c4164854719de05cc16b8ce705b3112c66e42d7982e0804a87817304ea223444585d725c24e043b787770ef20334358873b0dba) (ReplayFast.packedGroup 6 0x18e0008ef50176367c0558f77012a02a405180391ece380402880671ef245ec7b9804b072603f407881051cb600a400280630c620e1c37c8f6f0466041c7be40f19dea00e40518e0100ce3de407e80a90002367c04a8081010605dc155969d1d2e3b2c0788d2e82ef3d9c77a8f6f063224b207ec123024e04b47658e5b07f24d72033c0a31c02000477a808100ce048c09396491d95019e0008ef5017602ac7bb916d0cf61c2c07e8067065225e47b940fd81563ddc77a8001017645b433a90d30146380404a8064817705440a78f6f05563a5a033c0a31c0200042cb859d00fe364c01580291e46396c05e907a800b00042cb859d0106364c0f881f52bee3d92000c0671ef200146cf80ab1eee025404080a31c023bd425d80011ee203f4091812d024e396c76580bb02ee3dd421d839105ce4c6a07ec0a31c0202ac7bb80011ee2019c7bc8ef50976367c04a9345078618ea000c0010e063dca000c0ab1eee0e4c77a80a31c02019c7bc80051b3e25e438387050dda1bec86992f31cb60d240008367081603f474b43498146380477a92f31cb6025404080650782048c093843b064705dc7654067800a0c8c7b980a31c02019c7b880ab1eee3bd40548f671b3e0d247be852329b10d2602580ab1eee0e4c2b28f6f069221aa2b2cef501523d9c0288d9f01563ddc04a823102a242221a4c02d01563ddc18f8d9f0876159476584551eea4c6c37e86e50cb2348c1a445659dea15940598d2c80cf02a47b380a31c0202ac7bb83231ee60e4c6cf80950efa3c8c1de80668efb028c70083231ee600146cf86590a0e0f9232ccef501563ddc1c98d9f012a32b425683bb0a471c148698d2e8783025404092f300ca1df46d1438785a60c1419b831910b10c8e00280851b26148c8c04005800a3dec0558f7701ef12dc77a40059ef600147b980a31c023bd4028804b01563ddc6cf865901ee02ac7bb83951b3e02a47b3822d1eca0e1c38387050dda1bec29c8f750646572c6da838908263b2c21d81211d2d03de7be83c100a2012c0558f771b3e08cc32c8ef4800b3dec00280f71eea02a47b38233045a3df429c8f6481ef02ac7bb8395070e1c1437d80f7078302a47b340f784663df40558f771afe03dc7b843879b3e02ac7bb809507750016002816781463802002cef500a202ac7bb8f7b072a0f0436f8167000a40b41c38f748783367c0558f77012a0f026cfc0ab1eee02146cf8f7906fa0dec7b891011ee5368e72d80bb1ee9367e6cf851f1b463df26d2c12d216a51f26d1c0ab1eee0e5c6cf8095205a3dd402b80a90146040477a8f671c023a5c6978233008e053c8654d9f81563ddc04a8f730152028c02583931ece380477a80511a5e434c6cf8f7d0466368a6cfc0a91ece012c0558f7707263bd40518e0100a234bc31883371ede18ec38586df21a602546cf8f7b1b4a3dd43be843b264e12b48134da581523d9c77a80a31c02014404a85391eca08b46d1c63f029e36860808e969b3f028c70080ab1eee3bd4697863b0e160e4c04a91329a5f4bcc696c1051cb502ee09181271d9602ec9824d2389e20f92658c5c527f646543084c598daa3e52321d41b2665124e0ce9550869b0d347968d2d285d0d361a68cb109260674a174493a85e0d343218c591962096469793cd0b92348c2498df523c63eca697c34d0c863164658825922de348a696c34d0ba6584469694470ede0174358819721ca348a321c643069a4f8c2319579288e5844a1747b78f6e4cca321c46327c60b348b08f2c869b348c3218d2d069a1dba696cf2d2996176a1a6c6b11e5a50bc872819700ba0d32695c5c92a493166adb8c589a47303c2358c088ac30b3c114822100d61582321c64327c6344e231923099ff107494b44aba4c64cfc2554ceba50a3a9a65dc4772c0532de2d385e90be61b3c3e48197177e45d412a81e12d7132be2d2938c937316f417289b899571c54a694ca78b56471a651c5e5286132862d392a09937141c1a74c998a62323248cc91901aa2eea5a2cb451d5d320e5038b33033a2ab2639d6bf0225220e2d1888296c340a40834ad588761282419c83314a528ce7a58fa903fa38924cbc99714662d84a2f8a52946728cc5b08ad498c7065c02e4c4ba3d647c2623c16b24c531162f9941521f130e683490e68eb316f414b952f0eb107660e0947f04b2076261bd5a7201d2ffe38786b11bd211bc5ff4c2b98561992576c2e528190c463b78197062118a616d8d232ce64e84b08877b25b618a404e815304722bb258fc5a30b4e2c7a61ac531111f223c02e8c9098671b7435c86cf2a6d223e5fb8b15032e3004298852b21ca1ae43bc8c910bae43b42d98cc0811f0e3c0488085011e223a617c56d041e5712615d121057d309e805879f180d30166418b0692270e5448949e593ca275416d8a3a9803138c5fec55317f72fec284909d237a15ca5fdd14d229e15ca340c04b00ae0e6432041c982fa1a040eb81c88acf159cb228b0f033a2a224c4cab728262cf23d9c7b313112e7e5cf9613176b173c2c44b9f81c613c4aff855120e609245cf847b080657a48b18da0973f16542944b5b96b633fc6994b9b8aa214ca5c8c585172242fa548ca91255d2e667fb836c96f7169c9734b798106020417b42d98ede1db4393900905b1147e28f927096b733fc6954b499f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c37c8673025245b4032cf670ade3dda031c15100ce396c09680650252018a014c0f71c0201940338e5b025a025c0148f7100b63dbc11f81511ef6002c7ba805722f63dcc025863f21a6453419191ca81ef00a47b8805b1ede08fc0388f791ef600046c9917b1ee6012c07b8f770752553cabe82cf098e0f2207bc15100163dd402b8001013e12ec8ad8123239d00a60388f7900ce396c1f380f7000637ac01440c180163dd419080671cb600c41a386e30dce1b7c327838901b210ec091812501823b2a07bc00b1eea015c02d8f6f02a208fc0338e5b22be380404b96270c7d016e0338e5b00e23de407b8f7107ce3dec00081071efa40a48c88e0100b637ac0598eca820f019c72d80f71ee200c47bd816b0002026c1d492631eca08e4083913700b60164765813f153a38043cd90cc820f3d940338e5b0002364c7b3914d1e4605fc8bb8e0100be0f2207bd09d013503a67bc837d06f63dc48bd8f7280e301c404dc065005101d613083370d4901c67bd8001099101960338e5b025a019201fc0970053457c700400ba05a00a47008ef500ce396c096806500e2002a014cef5007e3ddc04f8075075a00a203ac09b00ea002c6c990db19860b3c07484c50bf503a666181f121b6048c019803f1eee0e4c02580751dea027c0338e5b1ab23b2c6cb80530166053423a84a302d63dbc85c8f650a7249d47be8f67047e1ab203acef5007e3ddc04f80299ef6054c25b802900ea05e2014c09b00523dc433b86ed1ef603f4377405fa1b64c5c661402980ce396c0148e01007e01940968ef4807f002c8168070805300fc000806f23660cacb0983508017019c0148e01006603a400580f71ee1002e0b3812301d20cc41d5805f1d96002c7bd815900ce396c0598f7922aa192431e8c7281d300a47008033000201bc0058f7b1ef23dcc20380671cb6017c76580b30246041c7b881e31eee03a4643400b8052380401981151ee200a4700800100de048c77a80671cb63de402f8ecb01664554326814d1b6e3ddc005816902ed04560148e010002364c8d9964106b2473a02fc0291c02000408a8f7b00be048c8e1934280bf017c7bb8f79022a3dec1d684551d063dc40338e5b03d23a5c05891550c921ba4ae6825283d304541a48f7a822b017c7bb8f790966045477a8153013e05e433d870b01d21e0a0b3c02921b6380208ac02900ea380202fc0291c02017c03ac12321b5017e1558457005238040b3805f022a436a02fc00100523804861805f00de005408c405f855600a470081671ef63de402f950d1dea054c03a822b0066330c01281f103d205ec0ad8f6503ca1a3c0fa4075896a019c72d831d06560cc47b88f7307ce0de420380748557059c7bd83a51ef2019c72d8e8320360e3c7b88f73063a3bd41f383791b81059e22a81651afa008484c40299ef2019c72d80291dea025c096816700ca3dec1558ecb08aa12947b883e706923a5ca4884ad1ab10d2622a812085573bd40b38f7b00ce396c09680651ef205dc0b4800b0c9a0aaa005c67700150ca622a9343004257620b3c0671cb63de404b8153025a12d4032817903c619dc7b886ed1e6a059a191cf2303fa3d9c2b8806485cf11dc1a740f786564bc480d40e986f6026e8168f72800b0e4c00240659eee026c0338e5b005203a47b9902d1eea0e4403286310c761b7c38583bf05ce45ec07b42e7895a40b47ba8f771ee24c6c21d82e701ef03dc7bd42e7a3020ec46b284a281d33ddc0338e5b00520e4c0748f71000b0ddc00242c18652587a093d47d2c4e194a08dd47d1d2d01c67b983a50002364c08d95c707923dec0938e01006601c498b90da82373dcc76583a500ce0004ae383c91ef6132c08d8e0100665aec03742ab80ce396c09280b31ef245540f18f708017000486183a500ce396c32f914b00163d9c89682450581002e0338e5b0166053432f81130876000486181f51efa002c129d01b1ee5002e0a6805300960e8400541f5848e094c7b381291edd078e195803925f105de033882e82cf35ec7b94129813a44c2093c4ad1dea01441cf804b00ce396c0008153012e04b48ad8179045619dc861865502c23a5c20995828237019c72d802900a20e7c02584ad016605640948ef5012e56148c2915b0cea07c4115865d0226452c21d81e31b7a32fc7b241079e6a192c8aa40fd880e104c6d08f7881e3246cac240e9800246ea063cf7d04663d9a05ec27323ea37ca05dc531069d019e000964e80c715bc7b3400581360ef4032400182ce00147bd8ef502a602ac7bb84b7072a367c04a83bb0e1219e40bc80631cb63bd400080810246049c191406381563ddc0028f7b1dea12dc1ca8d9f012a00a409694db00c9000603180671d96000470081271de90006002800100ce4c7c765806302463bd40928e5b017a4d32033c06302460004040964880c73bd40028f7b02a602ac7bb84b7012a05e40028f7b01563ddc6cf83f6800b00140318ef5000202040518e0100ce049c0968ecb1cb6031c08d803501d2041491c406780c63dc40558f77014638040548f67000a000477a80bb1b3e4d14318863b0c7a1c2ca6c8f7d00ce0aacb4e886b1d2e5af47654067815200146cf8176800b018c7b88ef51b3e02ac7bb8123012a02a40518f671c024d1400286390c76189c38594d91efa2d847b7830521b9) (ReplayFast.packedGroup 6 0x2e8c298907d171e2ea420e83431f9112ee57780d51229016683e8059062912566998c2905b631a2203c5a311190fe601081b287ef067456143c3991a10b41e143e7884a34ca1e1d44519190f068738c0e877f12dc75543bd8b8a250a1c1c3830e250eee13994bb05be463c0eb8758876b17cc86a86b91a1d0eae8728c0e875335141e88d34874f09cc6278df2874313642c7439d8c3648921cdc4d92926068c723439984b2067c3db43978c8632a21cac0d50723068c1478da719561ada1c7c5a7177e1f242f98255032e1b3cac9822087031d0c0d18d8480df01bc057433b8b6a17543bb873b26ee521424491a30a9a152ca7184bc81cb27ec2e4908101ca28ac20c834d13d24dcc1a1852f0e2628b437b959c81cb14c41a684190a5e27a4072838f0676285c51c83cd283a0d0c1b18380867727a42e4834d13f60cec502438f8a620d3407289e9057614bc20c8a31146a0d8caf78f05071e11fc25b93fb0ad63f3a1c7ca1113d228c41b185bf08a64152072c9e90a5e03944f4852f13f60d0c3418a0481cb28c450884530d05037607280dd152e55246d443898b6e526a094c15102510e1e2da91d8853f0b3c14f430f8b260c3a044c08916150d9e167951086bb059c8d4435182ce238a1a4c467234d0d1e2338c3c8673126c3054317859a0c5a187c58d061d0cde167887c866711bc1ae40ef8b8603ba002c02d00090cc621b930f09aa133c80f8cbd002a4d1a197c2bd086e24ea0ffc46d03fa07fca35432d8b760f3416d900f0f0e36543c884f32acd0caea19835286530b6c5c843238b423112190c17323ed0b6616c8b2d0a6214ac15f832109ce074400083232ae6065c5668bd70b66175c3b786b12a420a22191cd4f17b10c8629585310a0e0c84000832300ba2f640e08cf686470174517432183aa1a24a3b8abf2d72520a16cc2d90a6233b218ec507239e54d216ccb2d0036065c5668ba6856b1e7c60742ab8cca539c00042618572185212fc10f181d094e17a912a811f138ca158339011d091e5f7928f019a04346ad4237a47251cc90e4225832e02ba0face6b0bc239da0f4c7a31991078e358949282cf11c40b341779a82068c5134169a7a614f20b3c495099e12544498437004214ca0b2cc330be50586298804482434394604411d81aa32ba001ccf70006000208dc49b01b6475a08ac91915e1041e2da879e80cf1394284405fab763d22010c021006e138c01080390a110086083852b09c64dec1b985ab0a62017c80f804d17f609049448081008a55540108c3500ce44ec23896c1137a40e408481050202306c08a850927d2410c19689f8822b138c2838185106e279c15683291d722414a5b40678a62011426984d10212041408085f908e257f49458229044a047429c92830a0e0ab455a8cea8043041c80f9555251214c402284e317f616ac02f852b26f60dcc08d802100ba141c02e8549022a446c8bc8471137a45fc2688419065211fc805890712a9008608d8107009a407caaa92890a62011427185ab00be14ac9bd837300424bf4033913b08e21c8c1978507120e254a033c107009a407caaa84e3251214c4022802125fa14ac67b8bfb0a92020412085ab00be4dec26984d1151a10640848471153a25844b6898100ce57d4934411b8a62324429881070a56407c9448c871aae138c5fd854926f601740cb811508e226f4268841908fe402c6138b24822b428488d932c820f569427181070ae20454284832b2aaa0d4208ac56d2b8a30bc88d4107802e00e42718509185e5662010c0150042474c9f440fdab424dea07bd5fb1336260c0d389c081d3504451a8ad7033a2d8a06cc9971b15031e46389ab02e6159a060c4e92dd502ce2dd8489079a106c2f285a50f4e5b3415a87810c021e1c0a8809f0e3e0e5c11f964d082d026e22b900680ef1a1ca314071879e0b62037c1970c0d01b60e0800080cf25b41b1894480cb03544bb405b809a005401a8059a1fe042a01fc5a70c6d00a64d3819f1491002e23c80ae8007281c0e08bac80033bd404d80290006054c0338e5b00ca000470092f3230e18d4240865528fa3682000c02900b6000c0a9800b1eea019c72d80011ee600fc340865500b101960058f75213a3dc419080671cb6000c1cd806f1c0200047b9961b00c900060008d9300d901be19092f329aa0e22036d0190032459c03792792a0d019602d800b1eea000c1cd815300ae012c01f863e80c7018c06c4059820203f408d40299ef242747b8800b1eea019c72d800300ca3b2c01480591ef2019c72d800b1eea000c84e8f7100ca3b2c1cd8321005201b403b961b0e5d01b60b0847f0016364c203925b1ee60e9c80c8373066613ac8d28be280cb02cc092843f22aa018e97795c880b715c42b580c680b310ec090400380163dd400183991ee60e7428f8f7c8053019c085400380e23dec001802901d23dda014c029213a3dc2014c0291efa01c47bc800306f2147c7b9400380523df402d8f6f00e23dec033800100c6000c02c8237267e05a4085400380e23de47bd80671cb6011c001804b1d2e3dcc8bd8f7107ce0302031c09f013a019202ccf7b00523df41da805b1ede05440388f7900163dd402b80671cb6000432286f90c4e19cc0318e0100b200cc07b8123024a01b476581f102ca024c123825f1ecd03de0a8800b1eea)) (q (ReplayFast.packedGroup 6 0xa7c5478a5d154e16dc2eb876f0d8e1db435d842d0b6e1fbc5418a711c8655a4b3093bb16e6060473f8235029a05d405b86950d22195c6ba83b908ca412a14fc0872c2615820f5c3d907aa0f5c0f5829f004915861a685611992322c05f8cd48ac313c44fa8607068620ec2c184290bb61dbc3a184fd032e15843bc86dd069a1b1c05f808700de2a8c1678ba327be302a303cc85174210b42ec876f17422c9c0f189fa8ac30d3408b8c53022e310c05f8c5481f3152423f825502b60b3c23a8561007a03e21c3c423240a12243b68719290a1e3411f88b3070e545c1ad86fe80df18d4037862b0c0e584448146078c6a01bc31b8cf9173e181a31bc63500de151ca048b348c6b18d400d81f109e206ca31ad479161216c42eb876d2012151c2f290f928f22cb457c84afa15e12bc95f460780de0d342a386071a06535c0378b350c0f0d342a385d328f22c8c906406fac2218d40378607069a2e7c7888b3107aa2a4ca3446078a8e18dc2ed876f1846181c0cf899c80df151ca1a806e8c6f18d4278842d07c918d6b088b2c8c5718ac0cb8123015d18aeb0885470c0e11b4596461b8a220722174c2e917d1185617882692bf10f061e08b2c8c17254c62f817319d918160f581b68c03447411441eb804613bc0f585438a7e59b42a14597802a007c89243ab87562cb22c7cfa11f6e0c1478243e989b20fa2126c24d0ae515966b785fa8a47101401c93228a2b179401f44f387a223a2276c1c11f1d13ae0ce81a3132628fcad98ab685bb179c16e44d18c564fc2265c14f1b4913167ac8f5506ee3d721fbc34307290ea60d1819d15510c4eac4822880530aac0148b468557068c1fb4059857a01620ead319203a479202fc229006e562202dc31300d9016602f80590a62016c5a384d9134e41f457481c1190e40942f185932d664a540d98a4900522c742b487410e9a14542a4853f03aa3ca41bc84c51e49016e02c89a305561794298805900be5acc83e805b09962cb42449295036613441d484d909da108427581c1147a23bcafd854708da40ca276cb9507d2290a275cf931e52460497287b287532bbc64681c106c610847c691811f250aae298805900be5acc812907d164a2bcc5b18363038215a41558a5480b314c402c9295140614c40d9805f20fa0ea427580f6875314c402c805b00be5acc812907d09d632345e18bdf0b2e2f5202cc5e30b2a13cc02d83a90a62017c02c96b3204a41f494a81b30aca068c2c7852309da4ccc3a586b9275e2eba291c1a3204a148c52d8a6114d6165e1b1848908423d648c08f608b1f163c999852314c5163e0d1874b0d724ebc5d3456f8a8e493a2b2ca0909da4a544c54523834609cc0e0963689e741f481284c489cb0b3487844c5a37a46ec18ad0a7063102b620e93ec80bf14c42f1859500b60c541d480ad00b25acc812907d00be07c40d984c517c2355407482730a8e363483344c589da33c21d4c46307fa0d3202fd6b300be4a544ca405f80b602b402c96b3204a41f402f8bc517c22f745eb8a6703462ddc8ae86af201224f4302405f80b602b402c85e30b5e164cb59902509ca068c75f93af0f221abc86c805f1aa2303c172917503c242c202fc0ad09ca068c02c93af0d6e1c5418a805b0bc61654b59902509e6493402f8d1b297248e44bf89ef075235146018c3e80bf02b427281a300b23afc3c893af0d6e1c54279924d062a016cb5985e30c0a503c169866503662ae4262805e89e75acc66c44e5815a0c5402d80590bc65acc8128d491a62355424484e51fba40ac91c936d1b7d13966988d4908423232262d23920550c5602d80ad00b25acc83e833d062a14c427281b3098a2b4c5628a9b132a068c2108f46898b14c419e80ad00b25acc83e84c5015a0c5429881b320fa5acc02c805b067a13940ce92dd191a3d1c2108d30898b270c2628a3089cb2f5c6a48acf098b09cc0d393e0862b0b2c18a43319a6a2f8468d897f19820f34237841d280102b6b598b3080b35acc02c80ad1661016602c83312d6602b46664331815a5acc06a84cb12a103ae4bf80d51a3502b626296b320fa02b4075805909ca282a02cc0cd00b10c568de831a81d7033402c80ad098a5acc812907d01d6139450b40eb81d60c5407580cd204a41f492a810a81d7131405680cd20fa5acc26880010382269413985f9139a0b94085833101d656b466444c98ada0c62189d4e70d120c4a056c4c901aa02b4262902509d6132c46e44ebad6641f4272c1c100021346a7386890631132605684c5204a2d342648b2d13660f342988b2516c6515caf1941c899302b40669025098a5acc83e893b1206042c92d84d1136502b6264805ba04a41f419884711abe4a2c056805a89a307041988d5f21b6539c6e544c989922ca406a84c9190e134421384cb12cd134626284d1099614c44b444d1ad6641f426884cb11a113460e081a300024cbc7a344cba0fa1392264c4c9098a0f342f284cb13d214c44748c8c8997132406a84c5079a0f841a6907d0a62132c26884e5859a43c418d80a900b513462f2897711d22352265c683270a1e5c30282d3062a0b34b4a44c9965a1314066907d099243a416982e502160c5492d82cd059623c486f8a9c899303ac08544c5819a131402cc5310bc6165420095e907fe17e402c44c5a0fa2e84298907d069e) (ReplayFast.packedGroup 6 0x2400f82f90b52014c02b8051014e20f416a8ee5027638a2053c0c90012007c17c805300ae014416d8ee5027a38a200fc053107e21a443288270ec61b3c3cc962f10c10026029801f08fe029c00480fd107e209c3b191092c5103f600480a7003e11fc029805501fa2024175880681fb0a7c00f847f014e002407e80c90516014c02a954126f216e42de81a7110a14b441c40fd80a6015417d87ea8013032400f847f053e03f4004819281fb0a7c3f6883f00a601540f74009814e014c02a8009181e486c3638c590fb50026053829f00124044064801f075a03f436a879102163e5480787d682171f440858ca881fb014c02880550d361b1c90d87d1105a0ee2053c29f00124044064801f075a21a4402885701fa029c085c2d32042590a053c05300aa029c16340fd90ae20144348053107a0b54af680a78d8e1b5465487e48013032414f810b053e014c02a80090fda07bc41f40098192007c46f805300aa002405382f9104a0b7c76840a780a6015417b400988fe014c02a954105b616e42de85bb1da20be40b582fd049e3b3c76482a300123a0200fc055003e03f40538051027a384a0f7c80b26f206743e9419380a601543f687eb100a55042dd87f481fb03f42324139904e0b6c412410b900a215c0298055104655143f240fd8a16007c05380c9246a03f429b810b115204f4706836310dd042e0298055091216e4425935910c103f600f80a70192142c91a813d00a2015470685111bfe03f48828e0a81fb115c2ff886910ae0b5441e401f803e0e9405583c8803f14ec053829f0a7216a4120857303de007c01180fd216654748d58139032617242ee85df01f6042a053c4510a72114414f805300a214ec25b8ddf014e181a25bc4b700a601440538dc70c56377425a85c28c57014c02885e11ba1029e1d280a6896f114429d829f00a6014425b8ddb0c0f15cc12091168b87032414f85c2896f114429d829f019212dc2e1c5310c0d12de0298051096e15cc12091171b8d114602980551db2170c3158ed72b8a032414f84510c0d18ae1d296990a7e11d4590445180a60154228460780a6014402a8865117e303c3fe88b724361b2c34f93391659170e02980551db20ebc2a48dcd0192014c02a8eb70a6e12dc76b80a7814e0f2229bc05300aa219445f8c0f26b216e4232c52f1109114625b8eb6819303242a993fa8193171406491e085ef0aec76740c988ca0a7c06482f70c1a01540298edb0a7e014c02a84e909de221491a8ed30a2255bc76442f7a92a17142d4853920c205ac22895f0819311942e2829f0b520bdc29c93fb20c20324af842f788ca04f46ac935f2a72058c22b82f688cb0a7c2d484650276132414f805300ae015476a824b0aa60652264c5c523c104f62d4813b827604f42fd44658b8a16a402b805100aa383c6ec846526be418406485372c9511962e2805100ae01547078dd90b5257c412581630192154c475445780a2015415d8e0887bb0994411429f853e584c438887b00a6015c8ea88110e5a1b3c1ebd34110890c569a08822849b20fc9a0880a8417486c4224073abce013c039880b0fce0144010881f0a5e221426c8d690f9901ce21b952d00a201549878207248611fc18a807310922104425841d049a14b4429834304150c56029805700aa1fb43f987f50fd61fa49a085c30d9a5504395880523aa059c3fc42fb8fd20bae2de9540851720fc412885729461f42126c8411096014c028888505f60d8c717813b1dd101ce029805526f2069c0ce80210fbd013e039804f048f10dc02c41438042226a027c821009e200c039805100aa21549a086cb0d3e4ce417540ada3aa1c948f8404f80e6226444e804f0d9a02b442a404f809e1f1402980510cde47c4410404f851601cca81858d104209341698479059a013c134937b10aa099412380cd0112050c04942eb8042230a145c7e3100601cc65388c3033e014c02a882126f22152126c82110aa4d0436490532242200caaf87e2815b4d04410407380e602b4126888684cb48549a0424d90f6016421a826500b210d40e5872d0d9e4d04126426583961ca438e8711102e203440a83d10902507467f828b103d09360e587290e3a1c44424884b10820f3c240941d19fe0a2c42941cb80a6015c8ea8c67112102b6039805300ae22f4455805911460f445968435069a111c39686cf2682303a039c0ad110e4ec42d480590bc21774ac6805300a201cc0e582eb049a37442cc90e308ae132429e424dabee099454f824c85d7014402a8e0883972a6418a86f080e75634029805100aa01cc70496a11d9d01ceac6901100e602341758bf32bed01ce808805300a201cca9581cb17e60464afb8dd126520902039c05300a257c482683dd002e04640398dd0877314c4429428b8a5a2212056c87f110e204414583b907ae11b41eb85c500a6014484880ad268209d436486cd20a619bc8f894890fa902b62e2909100a6014442480d523e2418c05643d78f5a4d0413a86c920a652243ce43b98b525632145c5c50b52013cac6828b07721e82145d09308da014c02883d7026a0a2c33543d78b8a013c06a87f307730af416594ec85171c448298059083237cc145858707da20ac13087f2815b210442480ad10950a7e23a9230846b218c434816710c906062a38aaa816f021c03781170246))) (q (q (ReplayFast.packedGroup 6 0x2f4c0858d431a4e14bc6a294570e9e078c5ab410b9a4e10840108d3c81fb4c3c69e84211a4d0186045806103ee3cca064c6012d3d02b624e849f20a1029e15a8b2c80e7216c4d840579a9228ac0e08bd480ab17345d64053978e01b450f405186c20d94643404f8916152c9b54009809e0024028876f0bae16d4029805510961f5c4528073102d013e0278057001101ce0d1937880af14ac9ec888480a31b1c1eb8810809f21143b786c726822042004c073009e00243f3804f00121f2c085804f001201443fe91dd0cd61c4444380570fd21e8c3f993750fe9015e0278009021601443fe91dd0cd6414c44394930a622002028c009009e221c0108801261e1fa429787cb110a007ea4981a303824b22004c10b00a201540568057014e05cc3ed80090cda1a7c01087df26721f32004c7cf0216014c02880090faa47c43e64009910e10dc085800900a6014423b84cf08fe1f3406487d9003e11a4a2740c9a46e059c06692cf0fc9029e02b810b110e014c02880a723ba04cc09887db08d211bc06687d9246e1f52053c66b20a6015c05687cf110e1f349f885310fbd015e085805300a2015412c8057019208242f881330cde1b6c886405780ae06740858173165a015c0ce819f0042207a02bc259015a042c004805300a20154102869d0d42414c33791dd00ae47c4053828f106a20ac066881b003d032634f86d92219015e085825900a2015410286a10cde477434f86d90d324174056800900a6015c596880704a2208c0b388190286475409a8139102902b64438531015a03240d3819d0fbd03263e6805101922214a79881e815b013c05681b3110e013c00480510576437c6fb40ad8a62221a053c27300a2015412c819d0cb5013e00487b1027603f4027813d014e22ac43191dd0cce43649a0884c814f013c07e813b110e02b409e8057014e21944308c670e52414c3d188270fa6524c2988866814f029c234804f01fa04ec44380ad027a014c02b819311460f44223872920a61e8c41a87db292614c445b419388d2014c02b91dd02e6199c337905d0db647b4222413d80a6015c028881910162cb440b817307a2225a056c13b01fa0024027805300ae0144056881910161e945968815079e05cc44b40ad827a04ec07e804f0326035405682651099064e44a8cc910be072c39291dc815b014c02b8051015904f607e800900a6015c3de87b523aa1cb436793410f5904ee07e80090276050c09e81930f7a119c3da419388d211bc44a4143903211a43d2413d910e04ec2318431099e11fc07e8009027a1eb4234884c827b221c004804f00a6015c9a082650d9a033439592fb079611243de8863025e1b140c9413b910e03f4004805300ae04f423b8431099e11fc09d872d088a2064426813904c904ee09e888701fa002402780530ce21b3c126813b2682598498788068277014c028813b0f5904f60298057027a19ac333905320ba050c44380fd00121ef440c889501aa37cc0c9d30f106104f607e800900a6014409e87bd103247c444a413d910e00240298057261e04f43d287b50f521e748ea872920a6524c0c9413d80a6015c09e8143a3aa111c1e88890827b221c987872920a604f440a87d51056524c0a1413d80a6014410540a781fa0024029805700a2029c45887c7027a227c8ea872d0ce207a209ec13d014e22fc00487c701fa22c4234805300ae014445483d1088e1cb4338813b826a04e6066801e814f04f443f813b014e013c42e8469110e013c029805503de1cb439586cf0f2e486c425848d20ea4c3c9898138841747c440841ef80a6015c90f8874832700843e140a783261cac053419381fa00240c987bc814f1b34053419380a6015c90f87b8827b042c02780fd00a6015c028813d116221a40b9889707a222a209ec05300ae01cc8ee866720ba482c09dc87b01fb03f409d880881fb04ec027883f021604f4443819301fa04ec8ee81730cd619c433790530e7e1b6c6f9958f06120334169935f08fe45c420c9223109104f60c9816710fd03f607e813d0276215a0c9c13b01fa215a09ec13b02ce303c443813b027a1e8c412413d821604ec027883f1092477406a866b0e224934425413b81fa00242f4813b0f8e059c3d287bf0b4e4d04367813d0f6a0d342f993410d921c44443800900a601549bc87b90836491427b85310f8504f6004813b0f4a0994066946d110d04ee07e8887027a04ec0c988bf246e03341ee419382ce2cb4a378264827704f402980510326059c596813b1991064e07e805300a2227c0c986cd0cde07a68f88822832703f418a413d81fa04f4443805300a201548ee91db0cce43649a082c705a6064c40a882323ba19c439f935f08fe205c20d91708327221c3d18806827b10ec4438009009e014c02882350f5e11b440593410d9a19bc8f8813528de217a09dcc4b268103f603980fd00a6015408591dd0cce4364105410b80121ec207ec04f10ba2114029805524361b3433786c920a6204400487b1110e014c02891f101fa00840f482d881fb221c00480fd116e226c21b8cb481fb4abc3ed8887001210dc65a87d4819314bc44340a78012013c02980550f5a486c3d74073809e217200fc4772aaa10cc65d93c92afa129426791bf1bb10026443804f00e6007c00482bb00a6015c0288e1d027a3b8200fc8450192) (ReplayFast.packedGroup 6 0x433c51b80e70aed0a961528ab882231734045858b0222021c23c83592a02584458c41118b9a022c0b3858b275a2edc59e8d070bce2b3489f8197251a002c1ac80ae8117022c17680a702221734629856118022edc2c995c103c2390c60e41118b9a0bb42b0808b077a044460080a7079a17349e58bc318d20bbc95d43bd8b9a029c2c995c1180207840b4caef161e390c5804111869a022c17685cd0ac204442d781690baa1dbc3588c0119c23784177c197015e17342c995c103c217142c59057059e0bbc53d819d07790bbe7218ba882d317340538b810b9a029c2c586b10e1e0fb406a8c0118da24cc23a83590ace3782088cc01079e029c2d785d50ede1c3c39383ed19d2316c2c98111168e154c0b44111879e03542e685930aa614f41c284470882319c23f8bc309060444380827329d50bb602a85c51665015660080550b8a33ca02ac0550b8a281c2e285cb19ee099c17683cd199d0bb62e28cda84cf23a42f5839a80ab171402a408b8b8a3252030c08b00c25a9c70a41c7a2be453cafe41b981620baa053cc01014d05160a288ad029104ce998801a815b26ac1d540a78dea04cc44982ef0b9629f460084a5038e099c6d880a70c1206e405740a79802059c99a81170786099c6009335022e3a246d88167015a26ac05340ad98024cd408b81c702ce50f42528c01266a045c74485d50eee1cec13392b7015a11fc25e83b72511099e0e384a508fe30040b3834d015e065c13382ed022e3a246b180a70baa1ddc890873b0c1a566a24ed0e525762dd2195c32b2439071e23a82cd094a127c24e81c704ce4acc9be91f926761842133cc01090d071e2528c0104ce071c306847502ce56342c6853d1ab24a3c243426784ce121a252cc010ba611864498532820f532c4908949020e23da227c5bf0a390a2e0ae828a856704241594201929a08044aa44499cfa3c7471886511d65000e60085310282000c0cb852b089e33dc22484611829125e210908688c3317c67d85b903da548c2a481e12c1511260b08531089e0504224890116262c0c5b48173186e2d2a227c02102820584224852b0006065c2278af928921de436e876d20122c24230965f16691186481900f11f1113ea2487770e761dbc35890e517ce59942278c87180e313490c444f885a24846058dc3182d11262988141000614140cb852b00422cb460783ab0d5e1ae486c87791802512413a8cf718f2354ca9985b903da0784aba4445a1ca11121edc449133d0dbe57881c11361094e24f93d0835f379c129857280070dbc298805d004233b4298805d192214c402e8003035e0f6c66d93d108fe379c2a48021287e14ac67b814106c6108471c87350c1612fa1edc53100ba33ec010853100ba33b4298805d028200843058c5f19b630dc60a431d88421b0a0d7d573035e140c5fe41af828255ccaae91ba800714c40a082bf004214aca3d805d0a6214ac00141ada1ca24d20a0c26902820b2c2d585fb056e4a2a0a0c14118020584298831d214e30aa0a0d295180205840a082cb1bf200842d584e70212040c8af9535035e17ec54a847c828315542d582cb224249446008df9089e050494a893f035e06b4282808107b645fc180838d2001113e22785ab059617ec134928a889f0adc08f844f1bf206bc0d683db1802448487185550596494424b853908c1125e0b58300889f00848f294a9252a47942aa85ab059617ec8909251180237e4271942724220c0424b844f035e400224bd5352afa55ca234c5cd0d2d06ee9d5931307460b7c13986dd0d7218b4183830927de411c04e815303750cc60d382bb0f4636341a6814281d703ac1984143834e050a232cc6321c9115e1b18b3a88a3419c2c3914288932c445704151921e24c446888e711f207644b5412982a208c4094867900f90d2e86391bb0a11019e1a58066888b596c60442f3885a3322061c0c30bae16d48768cdc818711142ed85d3192a176c17992870832175c2d985af01861624a45961301ba488a179c5db21da0bca1ebc3d71839111601085d316ca11721eec1b3015d04d621381350ecd0f5e24b8afa877b27544e9806f130908362f8830b060e08340a892ec86470c8c2ba85810d4d0cee1dd8c49081e23a2004c009067501d60048074877300248b543a580125932059c00901650d96004862886c3002429343158012456a17ec0092afd0bee00489c885ef002430e41bb801206ea175c00926050b660048dc8856b002431142a3801249da14fc00921810a2e00490b684cb0024310424f80121862126c0090c8d01f6004807c8483002431f423580121902105c0090c89004600480108413002430f420580121a120fbc009215107be5969173181d07a6167847520ae4df42c696d90c1d078ea2b95e326e5072e21a80588287151c27d413d8a8e52b2048c5c5012216a4484409186a24ec404885c50285024609e9287012104f615d813c812353242e281cb012202142ad86151961072e0e585e10279072e02c83bc80bf457c02f4193a2be088a0a1c08d23c20bd4b4b413dab7e3224278834f0a5e57bc6698cc71f4e338a09dd58f01aa4e6209cc1d71f4104d61a1857d0bd613e2099c01b05da06ca098c5d70ede1ac48728c0c82170354659828f114238ea07ec36301fa34341a691cd26e503f607e8d47084a349a07eca2901fa)) (q (ReplayFast.packedGroup 6 0xadc2d585a9036603620b5c10522be2a72077c2df0d7a1b543c8904701de0c1c98993ab047a02742478314823b05ac297811c83f71cf42f98791037505ae0b58c8e80b7142c02d416b986a276408e816b276207ec10f8c4283f707ec0b58c43276204720fdc9e903f62c54643811d0a623234b6781a3067604748418b8e83f7321c08e8531191a05ac16e85a92d9e2c540d1833b05e60b3c82b81fb171d0bce17982f5023a17841818f4920fe3cfc77682db18990bd6643848919150bce21b811c843f27a408e8531191a2c7cb6781972662138410f82f304ae321c0f48af684af0704a16906b04ce0eec624833b017a095c12d854b016a0a2a10fc11d0a6232340b5850b0bf20b3c10f8215190e0dc458a8bf705b6065c26c85b90ed24abc54881ed021a1abc19e854920125084227960120da0f2c020840d0806375c49c42f3971e04742988c8d09b22c7c2dc816b05e6584caf395b5190a2c546458c89079e12145fb82db04ea3652179c937023a065c8b082f505e61e8c64242f39912047498782f285eb2c54238847319165b540b98e3f17ed0bce1e782f3165a035414786af2842303a179c17307c6321c94c80d515ed05ae08e853102d65b3c64689e907d2290c0b58c8d2d9e27a4965912883f704742e482bb03f612844f68f488173068c2dc8267038209cc16f82f3189250b419d90710a9a152c05c82ea85e70b7c13985b909b2168c939906b0f221e4c3cc81a903361ac43b086bf0ea21b742898df3016a485c18483250822053c1dc42ef8b4617cc35c873d0f221af42dc84d920264eac6f982df242e4c4c83b8ca3016a15342a582ed881e0baa0b5c16b19260b7608e853107c905ae0b58b1483d31364172827b0b72070457687590d7a1b0488f8753081a145a0b5c5f1023a05ac2988c8d073627a20b5c16b023a07a416e8b6b05da4c3c98542ed9a26047216ec11d0a62323413a89e90be24f5c0d191c483d304742988c8d0be229bc13a89e90f6647149eb416b82d607a44f4811d0a62323416e8303180a0e5a16ecae3023a118c2d48b070bf60b3447a8b9508de1d7c58b41e9823a14c464689e926661d2c35c81f12abe06cc5b585c903d22f94847833083d34ccc3a586b9291209c408e839707320b4c0de8d2a82d727a408e8c990be24ccc1cd87410d762bb457b40098846002208ec88f1635033e16d83fa811711bc08e40698ba63004299852b00d20f9408d8055069a022c061876f0e861c3c06781e9068605ac1f541e980d2030c3bc86dd0eee1cec08d8055014e332462996e3128d05ae2c1822509f9033e04580c30ef21b743bb873b00d20f9408d8055014e05ac0678b2d11fe5b8c587416b814e01a408d80551992314cb71895c819f01a41f2811b069a222406a80ce82d3249c0a2c22521c9033e02a894e8117015403480870116033c5db8bd509764d5a067c08b00aa01a41f2811b044a4aea045c0a700aa021c03483e502362cb45ac8aef167a2c3c2db8e6f0c2e412202ac08b014e01542a991e10c1e5a5c12596d7014e01a40458561180201542a991e12d2e092c8398e350bae1ddc39d876f0d62183c0b5926725120edc56c847f069a11d46b18359097a02b2045c05500d2022c06791e105ea4a1c2a980db08ea46340f483670125033e4ad80a598021bd2045c0550aa6183c23f8c0123c20bd494380db01861ddc39d876f0e1e01a41a685a1032a0eb404980cf01161cf422a85e90afe303c1eb8bf907da12f406683b7027e029494440cf80d2300402a91e105ea0b4c2a9860f01b6030c3bb873b069a4a342a98195075a029c600847f094611540678429097a0edc9448255222e4c2409f9651019a2fc458795b318d1046e21582f28117030c3b785a102d101a60458055028a030c3b7811b01b6268402a934f004211e41678337262e3a341098093007a01a47624145a69e059c053855323c2183cb4c849b16f212aa08dc1670b42046c439884f0fe21cf208dc0db134201549a7808b08f2059c8fe809302364a2431280a50bee05120d5d0cf154105a639e81692cf20dfc888418189be13740d58010811702bc04583f882d3168439e83232cf1039e061876f0d621112045c16700aa47849a792870aa6183c24d83392dae020c93140558b16164c2e6808b01ce01541768169262e021c0538021161e2bbc5a38b01083e3fac7214169811600842c995c103c2022c02a82ed014e059c51b85cd163259e40b48abd24d62b92088d56926a619f4721405580aa039c04581670b9a04440c0842b083e32242f3846705ba0bbcb088aa285df107c5618bc32dca44fa16ec05501ce060420f8111011617342c59317010e25a45e18c2901aa599a0c0c11100aa022c2e685af0b16060498b8087015e065c78f8de08303044402a85cd03020b7495d8ba885bb1734045816700aa060495d96f905dd06062c985530a7a5704088805501ce022c0b385cd0b9616bc2c58197001617ec1de8197015e0e140b385d50ede1c9c0c08ce1069211fc380888117b6352a0c0c5d50eda069cb5794512df213d40c08aa305ba2a921ded3ad08ce5162177d1e7257653ea152c6af27dd0446010808a81cf022c010808b02ce17142e685cb01ce33dc9518b3f1776345c1338a1481cf332c2e685af022217543b7808b02ce172c2c5808708f20d641f2928d054a) (q (ReplayFast.packedGroup 6 0x1b1c0d893a12ce64afc885950b02b208e404e83a30d21042e0928ce50216045c3a2805a824b3394253810b99ca029c67080e5808a016a060d0ed0ede1b1c6e780c1267902f6357900925be4c4a02dc0e5004205dc085813b1a82288c5a8930f066214bc69f805b19ce07641a88aca80b70394010810b027635049878331086e14bc69f85c1144607045a882730b4e25c40bb805b024a0b7c05e847720e204bc582413b965603940bb805b021604ec513930f012226fc2978ce702da28948db82ee8277016c085813b03d233dc1cd81fb17a107a60f481fb823a04ec08588af00b603940fd855d2caa5b9c89441fb821625d45bf83f71a1507a609d81a302162f4402d81e924562e4c67341e982165b9a09dc5a302ee016c072930f012214bc67385e502762f3c4b990bd03f504ee0488ce70bca0394987805b0736483c894412596a225c45e68d071a7e03540e080bc80b7042c02d812518e22fb409d805b01ca042c638930f170617bc0488ce70a5e277463781e918c90496092810b19c9049629880e5261e17bc12b812515fe2bac5a8852f13fe2d4c0f48b42824b0494112c52f19c5049612b89ff01ca4c3c2f58225024a1eec4b880b9122108962f58b71044a30c212bcce701223382092c0e5261e2e942dc82db04ea0492112c1a304ad049695281c1017a0494838413186860472085c94b165604c405781970216331a098c0e50262021c061876f015e065c595821d8d621d0c75f8289019a16141e98cba83ab1de436e876f0d8e55ac885821d2a6504c6072822501ca00840ea80c30ede1ac407280af032e4394098422580422d4209dc53118d9039609d853101ca2d44048822515d6339c0bb8b2d11f652bc5a14225827614c40728b510122339c47e8b2d0f4614bc59c8b5316861d2408e40e5827603942988ce081cb05dc09d809119ce08943d1852f069a0474072826f059225646648173186e3062164c13b0122339c1a1839512de1a0c4b9426f99fa0fdc4b240e58a62039450c42258276024467385e50b4e05dc19086b50d5e1ae4358874720121aec36a826f0be60b2416b82732626411c10081c1044a14bc69d426f86421ac436a86af0d76402409d809119ce17940bb8547174a09cc16f85bd26264eac90b904706120c1c14d83a302ba08f404e826f03ee02e42a74321974a04ec0488ce702ee524c4698a212a624d9a15cc2ef03f508960488ce7286e26fc29793d7179d04ee09d817780b6315a09dccdf19ca04ec0bb81d501861de436e87770e76248c4928173184a108c095937719cd05de6008ce7023a40dc3bb873b085a166c4a5817326ee334a09dc13b11f62d540b9817703aa030c3bb87792ce61cec36e8ce7191210b4b714177980259cc673413b8276065c67290e50d621b5435c87790d5e402406181d51802339c81f956b096a4afa09dc0af02ee439435886d504ea25d40b9965f0d66339c16982d5027647820bbc0af02ee25d41128c0119cd08960b98c371a49075602d8137010e2f3209dc5cd17a104c60108c3080b7016c59540fda1ea264202dc05b19ca029c67385b1044a04c202dc13b0396047402d80fd1659016e09d81cb069a047402d805908320ae419d832109e202446739563094214bc0a1832519fa4e245068d091566068c1b18f491fa613840ea432580b210640e5811d06420244673813b06760d341a1833707e20e544e8432180b2106409d81cb023a0cec19c8321069256cc06a8324869314c4618433b92de332460785312cba34e209dd30f00b503062a480c080b704ec02d8ce482772cac0578197159a2e9202dc059086e04740e5813b00b603f65a18b39069a14c42978b5116a602441a1868301f9016e298813b00b60ce46908bcd280625c219cc1cb0a62341a02dc1cb069a0af419c8bb30122339c2f2852f1a120e8455982cb00b6283219cc13b0122339c0e5834d023a016420c8343066e10bc76681a304e626fa19bc9650d0614bc4b9413b83960d3408e8b2d12de2f2c664813b1a3d0cc62988bcc864b14c44b843218a62348217ac19f2b510bce172827b0d921b3c3b886bf0f3248141b48d2085b3146428b85ff26c1090e87687790dba1a2ca7c95ae84371dec6308955064233ba09bc291010e316c121806907ba0a44057821b032e021c5668b2d168e2d6409b8b008437154c0b3923f043608541e296988487090c1488087015e065c5668b628487090c16f85b70bae1dec96d876d0ef21aec36e830704660e8c16f882902a60a5604e854f04df1b44398824d05b2012414a42438ba6203a10fc09d02a607da06cc34f08a63eaa04cc2f3043e040cb15811d05ea106406c901f01fe457c01383251b1235741378d771ad6360404c84ad048604b4a4843258bee0bcc08180d922be17d40a4962b045216ac2d480af132d0bce08e82f505e636741928d9b06f242746cc432585e60dac6ce42f3823a0bd41bd837d1b360bcc6cc42f5843e02ac8a680d90bea16ac2fb915f009a08a401a833102120bd46c88d67064a361a198c0d90bee08a42fa85ab1b1615946b08d83064b05249b142f582120bd2191c22f21890bd60818d7285e716ac2d6909485bb0df408e426fac463642121c41d192d087e06c85730aa216a42d58532842712ec5db40d98ada16ac2d485330b1614a42d58213048602a46b8826f090e) (ReplayFast.packedGroup 6 0xa2c7a983791ead0a2e1bd837d1ea10a1e1a8916484ff3e2413f8f8706f23e2a13fc37b06fa3e1213ec437099d024e0499263296909be17384d4808b30040224099813243ba12fc0990669095e04c8358848702645cc400f8132003a120c0990c4908e604c958c846b0264484422581322312110c0991b5d081604c96c083f7026482b41f781324c5a0f7c09929fd07a604c82a88377026477341ab813257c20d0c0992bed062604c95ce8307026483d4177813240e20acc099098d044604c85fa820f02642cf40e5854e07ba04dc05b01ca017464d80990ba6016c29580e500d21744010843900ba000c8509635008a4fd48bc8197023a00dc0269481223602048bf809b1182041a085c0372235039602d85d301ca300429584e300ba428408588bb0eba446c0c4876b0a85042e2838e49243a023a072c00300b7039402d811d01c6042c060c0990181042e08881590856042c9c9415980d22b9c5de947914bd044608885b70bae1de436e876d20121dbc363874300d205641a188a70a0205dc522935315f105de86781bb155d05660d58b26822316dc2eb876d0d7640243bc806916ba4a3455e842b02b1042e57290cf14b903060858086817f442c0f9953280b7038c05b80870222068402d4011a60e004202dc11d01c6016c6298343085602dc088816702ee17543b78b7d18c21d0c62a80bf0be245f462e80c117cd05de2d885b71719044608e80e300b60034072806918a610ac0da87150eee48142ec8b8c82174c5c05b40e581c602dc103808681c7016c62d8ba902ee16dc02d81370216039407183c30baa1dbc36396dd08962d3cab08c1105aa4dbcaf6410b823a042c5d4818316c62b5c1f385b7022e4aec968876f0eda1de4017819d0d8e1aec36e81111875060e5d4818303d20f0c08b876d0ef2402435d815883d30b7c0d2cb2d29be2d1a0c1cba902ef016c09b820701c9042e02d811d02ee04dc48a8aef17be2dd4069810b240905deb0980e580b604740728137122a2bbca938bb681cb316c091806901ca20745778b63167a0b7c21593fd1cde1e343ad876d0ef2054c1d190090dba53e404e8233062a518c5a34159a5a24aec01782730b6e0a6c36e85e52772541416f878d171606eca7c9047074608cc0a9850f0386027411a82fb2599039604c8159024601a407284190856046c5db8d19156e307423c81772cd617ea0bbc4790d621b1c6f08c6b03e6577426740e580d2296408b876f0eda1de435886c70d761b746f093c7005e0a1c0728bdf14ca2dd2072c309060e027403485b7071232e414d814f045e075c0888c1d18760394a82878d02db0e8c18a415980d207c41678a5902b2045c3b7876d0ef21ac436390090d761b746f08307032e095411081e122ea2dd44288c3b0b6e06ec65c878d20ca07141b0415981324c5c08d413b813a07da08bd2050b21042e2128bc2817310cc8da8cba80fb0e7412f405b890e01f408b811d0172016c0578197021610b4089cacd17a9042e0578197014e045c08592bb17bd042e0578197022e48143b786b11bc1016e08b810b023a02e409984c3023602e4902876d2012045c02d8ce881730264a8180b88217029c67a40b980fa045c0578197159a2ea2048cacd176d01f608b8b2e80b70264166826910da415c0064055839a058c22d400d801a015462b400d801a016c197807d069a003408e8cdf198e14c467080910686339c6698683044901f600694bf00b501565958055001a0244673807d0216179443c80b913fd042e112800c81fb17942d382b880fb026400680550122339c2f2805b174a4c3c3d1834d028601f4564960906b101f602a800d0122339c5d2930f0f460d3408e852f198e334ca77868319c5018e13982df0d6501566708531001b026402d8ce5001a339c02a8c012c26018c03e8625179901f6595800d19ca016c67380552c265844552406380b600346738ce500aa0a440318207016d018e02d800d19ce339402a810b0b6e584c1f08c0102462d446368acb186209d456682d525524b840d2878523ee02c4031400d99ca016c2fe800d00fa01145e68c3101fa34fc94f8a2281fb339403e810b001a016c2fe8045179a30c413d8c6d05be41cc0f082f30585039613982df29be12e4214888917164ee4a82878d01a205d41d1828a80fb0264672800d00b602dc98b807d14ee03f4525407d99ca042c006807d01ca2bac586811304b2067c0608242822726a4072d61119c901f6672810b001a016c05b847916e22fb457f93ff27e2106405e400d99ca030c3bc86dd0eda40243ba87530ede1b1c14885b10216016c091813b01ca2a143fb8a772ce6442ca8592bf02a608cc04e83a300fa0904348865d001a060c0898a7881cb3394061813b00b617f4022815901ca1dbc2f29479146e50a2072c0e50276042c672816d150a51e4586416d99ca039409d85b102da1fdc53b8365149505b6672805b01ca081c03740e58bfa039409d8ce5018605663b786b102162b2c6368c3116a2557c872827503a904ee6068ce501861de436e876d20121dd43a9876f0d8e1ac414885b100b6048c09d96732216542c95f809d02a6095411983a300fa0784b5c819721ca2caa09dc10b18ad01f616d9533058e161413f827d0226198c32b8731040a01f42a7812f8096145a092d0ed0ef21b743b690090ede))))) (q (q (q (ReplayFast.packedGroup 6 0x23e8af914f019101e60048b2f00d3000c02ec3dd00ba016c08e806918020084a24876d0e322cb459a807916622c9c3348b2880f301a40108b2d023a01e40068387165101e60348021165a50cc88d95c50a925214594406980d20f72038c96901aa3402034c06f00d20674724805b015e023c0389433023a026c88d80c32b8a1dbc2a486b121ca0a242c282e72816302a038c02100de01a40ce809b01861dbc35890e517f2039a034c0af032e01e401080690136029c27180c30ede1ac4872828f075606b40388a7280d301a40574079804202bc0cb8acd00b63004a24876f0eea1ac48798289051e15ec13b8069015e042c54185d3087202bc8509189279e016cb1a811d019a30042718185032e4fd403795c50a9215ac13f90c70092077c04a8cad00f203fc22480b723ee3bf478c815f122502de182821a80f33e6471091771e1101a60cb90a100f2560202dc0690a56016a034c5cf00d21622043c0091a32314c59e808712b901f64c480d5118d01a6295806920e602dcaff85510ff6030c3ba90f30b9e01bc088807d037a032c07c80c104aa077207cc4e1041e36f42b940cb8506167423a838d030602ba060d073016e457c114407dabfe1544a594069976a01a427485cf020e01f429a80b703ee57fc08880af044a165c1ef407d80fa41ca05bc215059e02ba03ec1f7040a085405740698a5602dc0658069205e0302034c52b001201a42448cd680d301a4295807c819714ac06184e90b9e041c1e580b700d20d340048d630eee1cec28590730aa2078406084bd076e479467a87770e7612fc25e809f0eda1c6480480090b624b0c846823f2bb6153c24a873105fa105a060c00900d2030c3b786c70d62174c6a68c0f165a0eac13a9533057231d205bc4e90b9e041c1e580c30ede1c9c0048ca5001a4b64aff948b070a2d6c220408781a6307203ec00919e901e68dc823680df002450189a30136030c3b786b108ca272a01ec5d30089002e90e800c8013002c0379613010e02bc0cb80c30ede1ddc39d8727001601bc01e800900f236c400680b715f2248460b8c0b2b0e3afc24688990886303c211807c816f003404380c30ede1c9c0658b35165223dc9df85ec80f302bc0cb8b9d18c100f6004800b00de029c584961301962f9a004c03d0012002c03c806e807b002401e800b00de02dc6058c0f2c26108c2348920801300f40048c16807b00f406080cb810e02bc18880c2818301bcb09800a807b002401e800b00de2cd403ccb652c26021a01ec009001601bc05b80c30eee1de439d86dd166a2cb4594812b2c2623da004c00b21da1db48048009257e11fc01e927f009f0c2c596403da1da43d413a81d52a3d0026876876f001601bc00481f7015e2be40cb821c80132be4607800b1816108c87687770e7612248b88921173e304c02794df05c60b8405b829110861dbc3a184c1041642ac01e833d114e5a6c6c785f125d6115c004403d981e002c0378c0b084643b43bb873b091245c4490884703d62d3a005c06f0182046c01e800b00d201bc0fb807901f22cd203cc0c30ede0bcc005819700f21d0c01e80cb0eda402436380f915f20ca42b184fc81f3030c3b7819700f21ac45ff90e51241032e0378b0917fe07dc497403d81861dbc005819705e61ac401e8b97161100f6005819701861dbc03486b12aca002c08d84f101964aac01e40cb8016065c08d80c30ef21b743b786b1075610a40738af92cbe23da01ec0c30ede065c3bb873b0e4e1c3c358806f059e0eac21480f921ca0a246c78ebf108609c413c8277068a0d0406682650cae489c006847501964f9c0a4803d17de085cb3d40f981861de436e8af92b8629b4885950b01f2003208dc00b032e030c3b786b10241002e17980c30ede1c3c034811d03f600340da8c530016046c6648cd12b863022005c2f301861dbc387811d03f600340da8c5300d201bc05782cf0d8e1ac40058b2719a2033c604430ba01e2ca20fdc06f015e0b3c0fd412182422c9a179c6f300dd0b9e60990e5166101c606a807111c20b5e11c800c80df129c03742c988b2003206fd31f001901be16b806f250e037a037c2c900de29c4164806f10260b9c18580c30eda4024179832500de168452a8abd165a12bc39e40df859201bc18580c30ef21b7417986c70e8601a42a985cd01b609045cf83d51bce46340ca81a105a6314491a95c1012a135c27780df067a13f45418a71148a068c183891d22e90b2618580c305e60c8416490cf150629c4192c6b104ea439495781d5155d0c860b38240861713c402d42f389e20bbe3b780c300b50b9e0378a8285932c2457c8b3505b60b244d142d789e20f72164d0ed0ef21b746548a44858f0a449e093f8858714c46a442b9832e006c6798b330346281a154c41d02390a9e06682a683ff07fc6dd946a83ff17c44cc93910cd619bc82986db051e07fc18542a79ab6439c08686af0c5e116a145c5a70efd0a1e1668110848703546ad41fdad0a07ea09fcfcb1f8a10fc76f40bb886e04fc05d813f08ee46d20accf5103fa38aa09fc5c5027e4c3c53a8499048504fe812805906a20a1c80f810322be0054145813f0ad64fec1688158851717141ae428789aa11e42698167050e0d44661902502064324153428786a20a1c29888c6850f0a1c145811c854f230408e428b898a) (ReplayFast.packedGroup 6 0x17c113856d04d6418462393fa815b02b4600845c815b024c09181fd0006449a03dc44f02fd003e007816d012643ac036400f801e01ec130806c80f7024c0079613023a07bc28d8c532462118c584807b208a315203dc7170d722f9c87281a313b5003e2e2853103d206cc03680db00f6159c11a84c905a6154cb3f819513e202b45f88b0f21ca1abc86c917503c20a7400782bb2d6102b6036807b046a14c42b3823f015a271c4c3856f21c902b6036807b046a14c41208253015a4f745434253847e1714298806d00f608d4b3f847f0ace047454190cf26661c6c3a586b9291243942c3849717d508fe036807b161108d60f48c5c8423060c2988b2e83df05b42988c5a835f2c245988ae513d62912088c06f0a6226b2049c06d0126036c2e6855300f659fc0ca82d10222113411a409380da024c08881af250e09040f7967f04fe47820d7c1ef2cfe4a1c2a99289035e08441d69198812701b40f792870aa6090411f80932d2508fe00181e90a6601b412087a308f907be2e6806c83c7245446b81c112f50646067809b2d0e060a049c26b0b9a46346288253225501b60f1809300da1714120819083c701b402c843500da01640f781e302125b220f1c09300da1714309853103de01640f482412d2608fc2b5915f069e04741a6810503c507be0368093048209b42b6906105e207bc23e915f2a52013211fc25f1d3d078e4838177928e233c4a7890b1292078c4a8409380da17148c68553250e59fc8f0849f047e570429e8093049611347718b7902ee068211fc06d0b8a59fc24f91e1250e46342cc823f012606ac5bc826b00b21784abb423f80da1714b3f849f23c25a3c11f81ef24cd08fe03685c50aa60904b494191ad2e1984b3f406d83d208940c1809b034a064403682bf02820614a3f86b50e8e4ccc6008264832307a40c840c1818208fc00040c1833a01b406041e98ab2172c2a288932bfe13a4771902d03d105660ac8fac84ff2a7c89a424181760084132824102822d94a52822509b207dc0b3800d0bce060c0bf816d029206941e880cf04e6531408782d50d920b12120c167001a02ec0108265030605fc120818507a206940d3823502ce00342f380bb0b9608941e382a484f3060c0d3818484ef1eac061414185960504047811e84d31bcc165923f04d2050413b8b9b0ae509de890827721ae429c1e442779b62050459b846084e303540a441ff82e607fa004c0091a2109960048cf283fb00240fe423f80120dba029c00900a50456004811480e7002403942398012182a11bc009106508960048cf6843b00244cb421b8012279210bc0091905085600496e68427002464e420f80123a2a105c0092d21080e004968883f70024b4241eb801251720eec009287d07560048bc6837b002461641b580122d2a0d6c009199d06960048bac830b0024556418380122cca0bfc00919b505b60048c5e82d30024676415f8012236a0a4c00912a5051e00488ec828b0024581413780122bc2099c009167d04ae0048bba825300245174125801228ea090c0091575046e0048ad0822f0024545411380122b72085c00917b1041e0048cfa81f3002462040e7801234da071c0091aa5034e0048d1c819f002460a40cb801229fa064c0091841030e0048b688183002453440af801224a2053c00913a90296004898081370024503409580122b1a048c009143d021e0048a5280f30024480406f801226c2035c00912d901a60048a1480bb00244b0405ba4f60aca01ec3d50019006e04e823302d90026004803d00b9002602e8069001209a411c801b026618140358041062d0026037800d00b6021c03c800918b600249c182db1821021e03481f700b901e603481f1001222d46078c75165a4e84a8f817f0249016e004805b19e901be004805b19ea0024608805d00d207dc0048c5b00ba11d400482db034a0bbc02e8069059e1ac436380ce80d3016c02e816100b60024037848719ea30445548b2f0926316a02dc05b01490176034809101861de436e87770e761dbc358808700ba029c03c8009015e065c1d590e517e230a409589268123017404380a7026e016c0048b87178624545ee8bd527b21ddc3bc873b0dba04aa02ec00901c601745b2808780f2002404a808704062f0a043c009012a016cb458079010e02bc0cb809b083e024204dc0af032e002495d82132785021e04a808700f201740048899015e065c04d8423022502de04e81288137002404a81170ede1ac40578197093a01e204ac08700f2017400480c30ede1ddc35887270e76025444c809b015e065c872828f075636c46148423073a003204dc079001205a204ac0c30ede1ac4004808700f2174c04a89270572439204ac0c30ede1c3c3588009012a051460e4095801222e4a468c28810f025404d80c30ede1c3c03c8009010e02dc49388b9185102de06180870ede1ac403c800921ce523444580c11265026e04a80c30ede1ac40048079013602dc0a28bf0816f030c3b786b100f2017405b80c101a6303c23b80af032e138414780cd0222085419593c90b32150a060c0c30ede1ac403c805d03e201bc00487c1124e43940cc8124816f1db48048009028e1ddc39d800901a611b40b992191851026e03c8009028a30ea04ac009026e01e45c3891517be02540698b74812b016c00493d917b9)) (q (ReplayFast.packedGroup 6 0x38fc61c86d50336068c0b8878b221501ee16d827505122ffca9186af0f22078483990bf00f60892070c14901c204e609c825681c30504067806d020e06b4070818302da05a416d81f704860522070c183090a17c42f78275000609940b680e102fd090e087824284a70fb476383c0849f03540ff424ba1ca085414741d5a93a0752120d5b302fd08fe66c848d200508d609080d30a2a01a2115c271035907ae0f580d2845309cc2de907081d325f448a918f1265031e2b389ab01d203dc0638940844f056482a4215815e03540644213808a11e409c826500da060c04d8169019e05b408381a1255e548c16d86af03c24024839967d0449082e0c18279051108161d796be8403009c5bd41fd804e4a720f5c0c301aa02920f4c24f0c6102e605c81dd048e00840a08265043a08dc0d98547069e084c2808f410e960adc35c811527de060a039c07302bd078e0998121033a01a20eec479050d02e606680b883b7009c5bd8182837f168c1da41a184ca068c0c1403d807a04d41ff419f83d6038c24080e6832b060c0c281070bca050a0c8c48902ae45c206ec6d501b904761bb811c82ef0dec08e4167867e04720b0c379023905661b1811c82af108408e415188764262006c45b0019051e22f800c827311d4006413588e60032093c471001904662989162817311dc05c40ef8b82419206dc3e101b503b6036816081c3106c19640b388d602ca007c00f27350376886806e81b7009c1a68467059a081400640d9828205b2062c03f013502b639f86dd221a026a044c5e500ab01b40834027842a082c1ea81dd2792009c02a85cf0416085495b80dc80ab060c02a817f0b76082c10a83d503ba118c0d280cf05ca0a9c40d407785be1b540778308804f009c112405583ba08540b38106804f07742f880210322099200fc14702e6045a009c0ab076e01b484e8033002a14bc729856b0ae2407c8a6811d22be005c0098019006a015402c801f197651c4b5183c92a8e52a406296ab18f623044828b4502a1007e1db909d006600542978e530ad615c48a6901f002e015402c81d1004e457c08e853100ee02b400f80892ce203fc06c8f3d1d423bfc7d88f6d1c2e3a8c0be80f7012e0d7c1ad81bf029e03b417b40d980b2036406d825920820d0c63e40db95a61dcc1a18f5481b3314c12c8ab881130474298841d0112314a00fc05906c603645a4841d18a6096400f40d986c65014afd8f38803f297c55b801f148d02b608e80ad06c6036420e898d08a6056206ccf591f1a3ec41918e2e815b28c44ca8a1306861074820407793fa14c401980150a5e15ac2b883b7213a394c8a6901f002e015402c807718a60364044cab91a2a067c12c86331e6d01de2988033002a14bc2b58571076e4274729914d203e005c01a805503a2457c08e80772ce203fc05680db038233c40448aaa81b74af4afd8f54815b381c77d8e61024e3a7203bc53100660054297856b0ae20edc84e8e53229a407c00b805500ee01640e880ad19e22b0c08e909d178607047b5825918b502b625683b7213a00cc00a852f1ca615ac2b8914d203e005c02a805903a204741a18cd9203e00d48af909d015a5be48be874b0d1a315417a8a60815b070400f800103b63da472e8e0501fe290412d8e9b09963be203bc059203e005c0e8811d00ee02b466c8c5501b2109c6948bc113d62b0206ccd01156227ac5d840ad823a0d344c78a0b143a286c2a3813480ef457c08e914d213a01dc4c78a0b143a02261a1904080ef45347298cd900523d647b185111e5101560e8915f023a14c420c85e1020210d421b8055000201dc66c96b10382075c5d88bc306863e7a03bc00100ee5ac41b1813880ef0d34298806d01122f741618d151aaa0c7403b82d3063231f2044c34d01122ae468d8bb91992067cb1f831c81134dcc1a1838280ab074408e853100da000402a8089147228c450990791459022608e96b106c63e8470d8fd50466431202accd9131e282c50e8a33068614447e1401583e200cc298806d0a5e15ac2b8901f229a457c0a080170026005401380350ffe533c91880550a464274729809305f2457c08e8089069a52a408c8dd302ed024e08e967704322dbc97a8a588113457c04484ad22be0fcc07f84cf2bd6055c6e980931c06461477b4093823a078c04992bd0ac6007c31940939e9a075c7d5408988a603647f28f4d1efe3f7c30d8e2680ab407c00a84370bc210d4729909d000202240b595eb0232023402a408985f2047448288cd03c5015617c80ab2952430c08c91a102d608044828fbe8067427429883b700da1724297856b0ae2407c019914d22be005c3d1930f057605043ff82230452533c1a688830bc648c420c8101061e590c995905f04960e2c9db8c1b00aa14f40b5800d12ae08041c290150dd63d247e584f712ed00ce01a80330a6206cc2e4829100da14bc2b585711ca64c3c15d85e308320404049808d045646bc05680e90112399415683192506159c0308a3f05b63c02044c101061e02ac04440ad9e7a3d0c72a8e8f1dda3d241cf80b108260baa049c2bb0b92178c080830f002e073c99581a10a7d01b6056806d01b6003c2b5901f20c24fec0099134801f003c181809300da036c9f99288812702b40ca94b1010a024c02680e1123d0656056809324620b3c298808f22be) (q (ReplayFast.packedGroup 6 0x11dc0368ad508f601643d1852f0a6224ac0d9803b018e00fe0048f5b1ec205dc0098f5e80771214a634035801204d423b806d15aa1e8c297853128f6015c0d989ab282e3caa013c06d00121e8c09a847b08ee01640138547289a2d74b2896f9154623942428157248d009e00484f108f601643d181350bce11dc231852f018e13ec0d789a2804314bc004400387fa1004752801f0006002c01d85f90ae20c4a001c3fd247a008400180090bc617242e38135204a2b540cb8059218e071c04282ff03c20dcc0728009204a016478796770432055c7e840038012008420085df000606ea010c3fd0bf2007c01085930a12408c02f40218012100408185e2803f00e401a8400801714c4004c00b00060022005c00b02da0024010806d020e061400f800b02fe05a411c8149015a064200fc0450013007c01396130011009e06780550306099401381a7001605b400490e50d5e402413a82db26ca2e2408680910b7641b423f848d01bd009e005801f030601b41328009022e032c04a8113004e081c08d402784ea403c3c886b10415007e005816d0292060c067806d020e002461982db0f3205fc2dd900f20da05a423f927e801701b400494a7004e0024134800b032a0992005c52b028201b400f80210012014c95a800b01da1d740c3804123a64804850834b010232b491d80df007e062a029c01f0012019c1b882250136014c0bf8159042e0adc7a140538012007c010947b00ce0dc4112805d0182014c0ac8f4280bb040c005c009003e002c033837100ba00f4084822502fe056410b8f4280bb0024036801f00422b540cf800b00ce0dc4112809b00ba0adc112947b02fe06940ac84ec80bb05fc0ac8fd28017002400f850700164284a15803f840a5afcaa9960a803f08940048269043a099426c800904d2080ca53802700da083c8198264801300fc036805d041e00241a6801f028201ec15b8185018a069201fc009003e00fc15b8136807f017401f8145165a002403680c326d201ec4dc82d6807f002400f8069056e01741a68009028201b403d803f00de01ac0998235025501be0b281d5036901ae926841b0e2e5b3435c85e50b02030c0899489024900fe02e8009028201b409480e3023600fc08540698012050400f806d046e07ac15b811500e600fe2f2805d069a01ec01f818280bb01740ee800880bb00840048141043a02e4036820f00f6076a00fc06900ba060c00f8197011101a600f8009028203b40d9405d803e00240a083f90699007e036801f018601ac5968133069a01ec0a2805d0369007e035834d00d200240a0806d00f601bc0ce81e30226046c2f2801f046e5274070401f8012050400f406f80f23634035834d00f601bc5bd407980d60d349b4800900da01ec16687c901f2303c3c781bc80df0d3403d87c9042901ae0d68069030600840d0807b0042099400480b901b604c443b406980de00240a0806d024a179403d8069004202e410e81dd040101a60348091079a002403681250bca4da403d834d0252327c8a1878f059a01ca02ec5a500d500260c1816d00f20174043800926d201ec1a685e90efe436465086d504ea01b43e4808b01a602fc090408b869a01ec3e493690bd21e0438a877f21b2328436a827500da022c922841b279e02fc071408b81ce02fc04a405d82da01e41a6936900da01ec107805d0191021e0b68079069a4da403d81ad010e01b4107805d8e7a1e4407c805d181d021e03d816d00f20d34036820f04ea021c167808b04ee0e3c10d80030341022e16d8cb6810f06b40fd816c80f306b40c1816d00124da403d80790d6a1abc35c874720124364067802104ca17a42f9802703ee01540c281a7065213fa03cc02104ca01b403c92af024a05b4010826500f24abc2f484ad00124da403d82db0116009c39e828b0f0217cc36a90d90e2a06c408680a501aa037404340a587de0d1c1e58579024e530c006408b8042099487281a703ee0612043c2750dba1b3cab5910b036254cc04e814d045a0974355817880f305b40108265001201b403d80f900f2084c12b80cb034e021c144874b2465021e35186dd0042048c2f28265095a069c9f581bf01ae083412c80a680f3002403d808b015d00260b68009035901ae4f980b280130024076813104c9017604381bc803f03b410e4009a6d201b403d802700ba06b40b8800900f2007c03580a516f607fc0ce815e814b17942c08165024a029420d828c80d7009c9b4806d00f607ac2f2873d0f2201aa00fc06d022608dc00f92990129037603680a5015e092c13a80be80d7009c127806b014a021ea3180b280f301b40618079010e1794a21817301b905c602e8183004208740138089845601ec0448b7a82cb17940734009965a01b407185e5004e01ec0048c9508a10176013936900da01ec0c1820f02e2034c064816500b905c6036820f26d2060c013807b02e21d9438881fb042a49340de41fb80f6009c0c1929d00da083c0c1802700f607ea0b8c06d041e4da40c1802700f605c40fe81fb83d6035416d81fb071d05c6036820f004e01ec10a8c0f0eca00848298265051e068c05340e180da044c059809481b30704301407b80f6080c076807b040600840b481ad030608ac12080ce80f7033c070812303e201b42f580d9000609940d6810705b6060c1158bff00f6) (ReplayFast.packedGroup 6 0x266009899e812b004c58740918026278a047c5e10011022e2f180088113004c520408780262a22040c013150501f60098b8c80f7004c63f407980263202039c013138d01c60098af480a3004c5f8404f9e4e1a2479d402d801200ac2f081f5005a013c73a915f237603fc728800701020214719840b00a2000c01e83ff2aaa3fe41ec91b12be639e472084b501e10146004802b009e39d401680ff1c6639440a7915f000e0aec8de8e63009601c472f822f193639640eb81c900a23412038c0092376020c01c80f503a614b48a0404f858200b6004802b03ea178473881611cea03cc72f802d1cc614c4297804f08a6075c72c803709c200240fa8e71009a02140b0836d1ce900b60048e71005607d48af8007005a058473a80f31cbe012481180ff0ada394400c8e331cf6053c04b823d0a5e004c003923506ea460c7fe95a103e21e22037c03b12b901ae01d890c80d3004c62a406780262b7ca844059a20e002201fc03f1191010609384cc806300340a383ad039900ae0158031010a431a018c0090a6200240208001009200ac02c8435245e13840d98fc706da07c47e7831f020204148af80371d5239ac70f8f07036e02c401891cb02f607a2020c009005614bc2ab402b801214c47a2802b0081017e0368a088083002402c8435020204148af8ea91cd63c1c058834f00823f1c70f8deb07524ae2015cf4500b207c40158fa322be387c0508223020204147548e6b1e0e194497b82910c7209243138001045e4452015c02b22be387a015c00903e23d1402c802b0a5e09ac1318101020a46f40268ea91cd63c1c7e38017003202c48e581cf06e218c40008fcf063e0a8a02cc0090a5e016402ec01f06e2021472240599f9e457c00480131fae05847e391bd1f46409405085310bc657a48dd85c9010602040428f0704de0bfc0e984a901f63eec7ec8ea9052608c41cf8409053d015e21a800880ab10dc004404f8006428ca294045807e01b459a403f807e2ca40098b2d008a1524a07879716121cec0c84045965a055c2449435008a12f439a900900262c240278af8808b004c1db8573161209540b9867f032100fe004927f08620a14aaa923d0b323b8c2b5853c8077331401d803f008a004c66485fd18a605cc1a6815716de4922022c06d0012004c629803f199205cc01d8bbd168209cc50b85311996068c5b786b2807f002405d803f142e0024009803b017600fc5a08b6f001202ec5de804501de14bc68d404580121af435894930a62332a01fcb27198a00fc022801d0026002462983bb091a049c23f827c808b00fc66289fb0026002462983bb292612340938437017900fe5d0803b802600246628c53007601b450b930f199205cc61b89cc8077002401d930f199100ee0098009198a055c629817300da14c4297803b22e21cdc39c86b10e3a004c0ab8c53199600fc5a08c3715f500fe0d192af0512307c0ac92c6807701b42448cd0803b00242988a108027002415e8009002600ec123834d00b2106402e801d00ae33241e68252803b017400485310012019c0368013031e00ec123834d004200fc00e80590832017c1e680550e1a1c640358045091201a420a814302b228c2035c8dd291a275a034c0090e3240240098021003a016420c9295008a1224a078985132a1434a10405f8012008400e801300da063c01d8247069a017a033c009007e0074009806d031e00ec123834d00421adc38a800b00aa017e5098a11252a0e844c640558012007402c841900a901760048013007600fc00e80590832234450589cf07e204c4021c00b1439004e00485310012019c010803f003a016420c803b00d2047c0358013067a428c1ab8f430086395402e815912f610bc68a4013801201a4010803f00b23d0400981051e8a395408e805f1e864604b61406b80120074123803b055613ac00e803b00f901a694a81b280cf019c00e81a300d200ec1a78f4080d3002402c813100ce04148af81011dda39546fb823b1d1d019e0a081b280cb04c41c8405f8172007401d80651991017600e803b00e1015e05c803f003a00ec5074055a48a4dd409888d680a7004c00440458b7216ec66c4041869e114c7e3403f801201642ee852f007e157c16b804124be2fd40a8915f2a75010600482cd063609b4272805905d20414186403f80120b3418d84e5048a01b402c830122be04140c6401d801214c44d1803b164e0024297806d008200ec1238b2d069a016420c803f16520024123803b069a0af402c8419248a1c4c3a3801d252a2912020c03b0ac62cba01fcb4716be2d8c7978489044d00ee0e58008804f3f347ed811d1fa9007e004852f06e5000e00485f9004e14c401d85e30b2a007c001835309c226da01dc0090f4614c402080270bbe00ec00f8099000500ee004852f0b3a088400483f5026a11dc0368ad50a621e8c23d84630bf20164009808f00be095401f8c5500762d34574968311f100fe24081571e2a3fec08e8ffe807700240368ad50a62016401d803f1e2a011407481731e36047478b40458b4e068c27b85e7138a405a020c00908ee2cb43d1813500120164036852f0a6200d4022804117aa28aca0b83bb1a9901062f3804107a23352022c23f1aa228b41dd8bd680832e9c4748a00806b179c62a8c7513be2e142798c76804f009c0048035026a)))) (q (q (ReplayFast.packedGroup 6 0x1a200fc029001b17f400f800d001607c4139829101be02cc14486af0d76038c077400d80160a442fe809b05be007c1398b8903e2152c2a685b90a1606cc4e98039208e485c2878511007a009c00681e11e9e006c12f96f2807b0b7c13985a70bca1b2436786c720a61d5c3cc86d51be602d4989830905da0c1a006c2df04e62e244e985a7052217943b19353004e043436a81f303f21d848c79615079610f423f8463001900e635e86bf0d621b1c36b935327dd007e139854d0a92007c01c82df2a361afc36b830704aa02da01cc00b0522070413985a70b72142c2fe85e5010e056c0e8805101c650341d386bd0d621b1c9f781e700724cf4ac5819903c207940aa853f0d26135c17d876080730a442fe809b01c6000474c401f803e002c059401f803e010a019c30900660c1a00fc2df04e6169c2a5854d0b72179400587dd0062411c90b850f006e1224246840f14561d8402a8077149a033401e801e806f393c019918e806b152c03480290a9a00ac0e089fc8067053c09d40318c5a1afc3cc86d720da0c2410f83068057136413982df0b7208a414b875902a61af436086bf0d621d4c36b94930a2e0c1c025813a8053136409e4027938202cc63589d2800303fc00040258206000200dc0c1000100660478000802f030c000401389b20b7c13985bd0352069c0cd85a7118e004c8c793130eb241646ca8e4f0f2207140a7809d0d6237cc17d86a88027136416f801700260c1a00bc2730b7a169c2f286d50dae1d8435f9217081e2342009c2df04e616f42d388cb00264eac30194f50f2207140a986b10d8e447cab882af016a37ca009c2550a9200542b94009815a23dc13988cf0012018ca5d93ef189241aca16816f02ea122c35780470466093435d86d12a36153a007c8f7119e068c4a7400980c652ec624906b285a054c023801a800f015405e400180da004c02a8000800b04c467a40018042001c009810122be009405f800101b60ac492f928305020dcc0769311299e020c03091bb001200ac00c80808003033c00980f3079200ac012915f000e04048dd804d002e002cab7800100924cac1b980c5020a0a44007808d029606340b1816b000a00a40f88de5013e00c42b68027150208f418a83a5077d00c600980570ae61ffc0c980310a7204fc4a38131129d00a600380bf006606ac03088e4804b002c003801309c202fc955805a803f035401d40198b1e047405140078042004c02b800b069e014c015806d003e013400c83710136001a00fc02b010a429c1b980078142007a002ce69000e0014733401f9f6a04747db401380a60084005802b002600d40128041005201f400f80d301ee037c16f8d6d08a60d3c7da8fc921ae05dc1b98fc2805300ac0148013802601d48de8044805300ac01a8025008201f400f800b01ee037c014803929460eec0838a4e804b431c95a90a123a600dc011802480833d1c0bb82dd1e86428c7a0403988fe123402040358042014c0158039006a037201cc00b00b200e40094059a18e00dc01181b68073014c8af87ff09a9007e01c801f011602ec06e4039803e00e42b8802a8073008400f803585ba05dc05491bd009a58347e1401f803e02ec045401f8016034c01c8b6700f2282404580130b2a164c05f937b003e016412c8adb03ee03ac04d80e1247a00d484e802a80b3022c06980391aaa28245b380bf17c2524c35a90f30346077a01cc0d3141200e402c8083011602fc89c81d080b301640e9807d817e022a02cc0d3141200e600081c101a6014c0458013017e2f2403e81590ae6147c26980c70b1d004e069807500a600ac02291bb195a00e4045859500160d3c8b195e90026000c7cb82c8808b05dc16e808b017e034c7e1801f21ae024a009c0d315aa01d4029802b02ee022c05f8021001646ec851834f214e01647e9858f008a12cc00940758042034c005808b017e03747d280b70ad6147c290802b1fa20e4c025811d1f9246ec01c8023214e06dc7848fbd2ce201d206ec571005602a48de804d1f92006408e8a50816f014c2b940ab88fe123409384ce81473ed47cf83051e05024e0bb8fc307660ec47e5953d096633ba01acfb702ee3ef2011c023010a02ac05480a300da002c010837501ce429c0498103016e0d5401a40b78126040c00180fb0809024e005808b0b2a024c001916307f9024e01080850156039c03690a700460dd40058355012603e201ac0f901ba00d405b82a901d102de7fa8e731fe63ebc7898e2d00960e4c09680b681f303e47f48fed023a3f8a07cc0f91fce05847f040f985ba05dc7ef40e7817e030c04540a181f2039c5d74045808a0282085c03b12bd00b60158103005900d606e813101c5004e00980348067004c9f9400980660022084c01303dd005600a8008820f004c0d740fb82320022049c013012503e600982c681eb004c1ed40f380260e2a078c013138903b6369800881d3004cb3b40e780264f02072c0131369003e009800e81c7004c52c40e18026295a06fc0130acd03760098b6e81b7590c00440d3a04a0022067c0132ab9032ea3880088193490c00440c780264542062c01320fd030e15d80088183177c00440bf8b92002205dc5c7001102e60098b7c8167004c4f040af8026314a056c013125d029e0098b08814b004c62e40a1802623ca04dc01305f1) (ReplayFast.packedGroup 5 0xae1c0874f255900a609884d900da28240d18038804f17040118273079a00a41338524804b0004a6e94f68047268c108806d166a005c278800d014e008457293ab0f261d449568b30803f000c01d896280370b7c6f986af0d62402435d86d527564c4c90b8307061200041d1823302ba0a52008c17d0021000e02b801b000600948dd807f0046148a00dc003004a101200cc1a3003241aa006c021001a0004678400d8002281400080a5001a0004598801985be0004a4981a307761abc031942d07461aec0a982330529001e4d78091132a151c0d393f101fa018ca5d84630962001c516401580422f72006c00100422eaa000c50b00ba15242fe8017000200640298573237a026c07880f88003000400b80190a92002c0298573237a17f404d80f901c6068c03340018002006400580588003005c006854b0a9a0064012800122be014c00d8159002a3bcc74a8dfd012e0a7a00dce571dde3a446fd80b1012e053c15a40158a1614440ac8177009e00b477881b91d25003600d800d0a92002c04a82910b72142c2fe809901ea007c044815b03a2026c0338071281a00643608f830ea60a840bb80151f01007e2b4815900d1006e006801b0b72002c00c801f135a269c2a3802726261e443a1917d067a04c44d280cb007d009e005840705be11fc244848d165a049c0648b05007e496200fc5b9294609444f581c10dae2d1c35f875102b20b6200dc00d0a9615342a4801b0b7204440e0801905be0a4428585fd0016293c40e815b03a2026c5808f83254a3af413d940d1f36096c3ac90710c5a093425a87990e660c5408780270921006e16f800d0a9615342dc85a309b2006c00f802b008e00cc36a911f133900ae26c82df0b7200ac018829904f62672015c04900961d5200fc5a309b2006c00f827b0382006400685b915fa056428b87530f2a009e989946301562cb200fc5b90bca1d8435e951a803713642d1801b00320b7c00682910a9615342dc850b0bfa0f2c2c3801f0382546c3ac90710d7a1b0435f81530ea61b5c15083070096103412d824d0e66026c57e81891f0655c46dc401f8b0e0b7c2dc801f05321b040188753009204ba00fc047006e103c4d3400d8a9615342dc85e50b4e09cc00684d9003e009c16f802b0092070401a402784e616e42f285a7001a136401387610d7a0a6c13394dd0d920f1c35786e1003e0a442a6854901ca01cc14b8299267a439487381c30a2202c40f081e50352150434983850412059c193402780320f2c01380af000600941ff40399af24fba01ac031242e00dc01986d50ec2103c01a40298262136415483cd0e4217c44fb4027879a)) (q (ReplayFast.packedGroup 4 0x9cc00d85bd22a64eac835957b000e035c068822f0f2204e40088467079e136c87d40038046004c000800500da005c0048021000600a406a8065004900a6000802311b2245c00c897e8007000c7dc402780062ee200fc0031a2900760018a12801f000c68d40098006005c01d801f001201aa002c00300de004c0118017001e01b400a958f003a1abc0029009001a4eaa00ac00100290076000802306660f340108cd8801f005c48a801d0013003c0044025800600040858023141223644e180d50035004e0008021014900060008013021100060058000803b01b44be4001802e008c00e8013004a00040138ba8804b004c0368cf4803b00a40098023003a017c0058025002e2702012c00b0fba02cc00081f1275641ac3c886b12b1e37cc46b802f01a204e40c083cf004900a600b802900be004c011800b00da2b5c03d81d917bd00a600980290016280a014c00b0052004c00b8ba880530004009802304e60704abd8108804f09cc16f80d8803b000c00e80138006004c05780270002008c2dc8029034607b460440298006004c4fd40278026000c0368cd08027005c0368013175e00042dc8023004e068c00980b903da2db2013c013002e26ea009c4d909e2008c09884d1004e00a4000802b00d2263c012906b079e006c09c80d50025) (q (ReplayFast.packedGroup 1 0x33e400b802300260004006800314620054139915320d6075cabd4003802e00340018023002604c4002801900022eaa002c5e5002e008c00089c30fc2) (ReplayFast.packedGroup 0 0x2c010802300260004001801f00da003c00b801d0032009a001c06d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31283 : (runProg 6 (evenMask 217) (s31283,get4 s31283 0) p31283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31283 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1092,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1092,Z1092⟩,⟨Z2186,(R (R Z5526 u93 93) u100 100),Z2186,Z2186⟩,⟨(R Z3232 u64 64),(R Z6961 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4528 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5234 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z5646,Z2402,Z2402⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4950 u90 90),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1605 u93 93),(R (R Z5334 u90 90) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2586 u52 52),(R Z5755 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3670,(R (R Z7444 u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z823 1),Z5056,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5434 u107 107),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u57 Z2944 57),(R Z6294 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3874,Z7600,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4307 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u118 118),(R Z5165 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2247,(R Z5549 u93 93),Z2247,Z2247⟩,⟨Z3323,(R Z6997 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z344 7),(R Z4592 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,(R (R Z5258 u38 38) u102 102),Z1372,Z1372⟩,⟨(R Z2448 u107 107),(R (R Z5672 u100 100) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3533,Z7241,Z3533,Z3533⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),(R Z5790 u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3725,Z7490,Z3725,Z3725⟩⟩,⟨⟨Z878,(R (R (R Z5076 u84 84) u90 90) u100 100),Z878,Z878⟩,⟨(R u7 Z1996 7),(R (R Z5454 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6555 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4055,(R Z7690 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4375 u93 93) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z5195 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2316,(R Z5586 u93 93),Z2316,Z2316⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),Z4672,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5278 u107 107),Z1461,Z1461⟩,⟨(R Z2479 u64 64),(R Z5701 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3577,(R Z7302 u80 80),Z3577,Z3577⟩⟩,⟨⟨(R Z700 u80 80),(R Z4996 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1720,(R Z5381 u90 90),Z1720,Z1720⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z5826,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3775,(R Z7523 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z926,(R Z5096 u84 84),Z926,Z926⟩,⟨(R Z2055 u56 56),(R Z5474 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4097,(R Z7740 u28 28),Z4097,Z4097⟩⟩⟩,⟨⟨⟨Z247,(R Z4435 u107 107),Z247,Z247⟩,⟨(R Z1207 u56 56),(R Z5213 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2347 u125 125),(R (R Z5607 u38 38) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,Z7103,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z477 76),(R Z4923 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1562,(R Z5314 u90 90),Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R (R Z5726 u38 38) u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3627,(R Z7356 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R Z5406 u90 90),Z1771,Z1771⟩,⟨(R u117 Z2863 117),(R Z6062 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3835,Z7561,Z3835,Z3835⟩⟩,⟨⟨Z1023,(R Z5121 u84 84),Z1023,Z1023⟩,⟨Z2136,Z5502,Z2136,Z2136⟩,⟨(R u116 Z3117 116),(R Z6933 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4169 u84 84),Z7771,(R Z4169 u84 84),(R Z4169 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4259 u90 90) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,(R (R (R Z5532 u38 38) u93 93) u102 102),Z2196,Z2196⟩,⟨Z3254,(R Z6972 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4548 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5241,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2407,(R (R (R Z5655 u38 38) u100 100) u102 102),Z2407,Z2407⟩,⟨Z3509,(R (R Z7192 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z4954 u100 100),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5341 u38 38) u90 90) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z5763,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3692,(R (R Z7449 u28 28) u80 80),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5061 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),Z5438,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2948 57),Z6358,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3878,Z7608,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4328 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u118 118),(R Z5171 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2254,(R (R Z5553 u93 93) u107 107),Z2254,Z2254⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4619 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1378,(R (R Z5262 u38 38) u102 102),Z1378,Z1378⟩,⟨(R Z2452 u107 107),(R (R Z5678 u100 100) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3547,(R Z7252 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z4977 u93 93),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z5796 u107 107),Z2665,Z2665⟩,⟨Z3737,Z7497,Z3737,Z3737⟩⟩,⟨⟨Z884,(R (R Z5080 u84 84) u90 90),Z884,Z884⟩,⟨(R u71 Z2012 71),(R (R Z5458 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6885,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4063,(R Z7696 u28 28),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2321,(R Z5591 u100 100),Z2321,Z2321⟩,⟨Z3412,(R (R Z7072 u28 28) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4905 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z5285,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2485,(R (R Z5710 u38 38) u102 102),Z2485,Z2485⟩,⟨Z3593,Z7320,Z3593,Z3593⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1735 u38 38),(R (R Z5385 u90 90) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2825,Z5838,Z2825,Z2825⟩,⟨Z3782,(R Z7528 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z940,(R (R (R Z5103 u84 84) u93 93) u100 100),Z940,Z940⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5480 u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z3048 121),Z6918,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4120,(R Z7744 u28 28),Z4120,Z4120⟩⟩⟩,⟨⟨⟨Z287,Z4467,Z287,Z287⟩,⟨(R u120 Z1223 120),Z5220,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2358 62),(R Z5619 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,(R Z7130 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z491 u90 90),Z4930,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1584,(R (R Z5318 u90 90) u107 107),Z1584,Z1584⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5732 u38 38) u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,Z7379,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),(R Z5023 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5417 u90 90),Z1788,Z1788⟩,⟨Z2869,Z6102,Z2869,Z2869⟩,⟨Z3841,Z7580,Z3841,Z3841⟩⟩,⟨⟨(R u117 Z1053 117),(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2154,(R Z5511 u93 93),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6938 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4195,Z7778,Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,(R Z5151 u84 84),Z1104,Z1104⟩,⟨Z2204,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),Z6978,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4555 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5248 u100 100),Z1341,Z1341⟩,⟨Z2423,(R (R (R Z5661 u38 38) u100 100) u102 102),Z2423,Z2423⟩,⟨Z3519,Z7208,Z3519,Z3519⟩⟩,⟨⟨Z620,Z4958,Z620,Z620⟩,⟨Z1643,(R Z5347 u90 90),Z1643,Z1643⟩,⟨Z2632,Z5772,Z2632,Z2632⟩,⟨Z3710,(R Z7458 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z853 65),(R Z5065 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z5444 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6386,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3882,Z7623,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5178 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,(R Z5560 u93 93),Z2280,Z2280⟩,⟨Z3372,Z7031,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z389 1),Z4647,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5268 u107 107),Z1390,Z1390⟩,⟨Z2458,(R Z5682 u100 100),Z2458,Z2458⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩,⟨⟨(R Z673 u30 30),(R Z4982 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1698 65),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5802 u107 107),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3756,Z7508,Z3756,Z3756⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5464 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4079 u38 38) u102 102),Z7714,(R (R Z4079 u38 38) u102 102),(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4397 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5203 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,(R Z5597 u100 100),Z2332,Z2332⟩,⟨Z3422,(R Z7077 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z450,(R (R Z4912 u84 84) u107 107),Z450,Z450⟩,⟨(R (R Z1547 u90 90) u93 93),Z5296,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z5716 u38 38) u102 102),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3613,Z7334,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5007 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5391 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z5846,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3787,Z7539,Z3787,Z3787⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5107 u84 84) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z5486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u107 107),(R Z6922 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7750 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4515 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z5630,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,Z7147,Z3458,Z3458⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4938 u90 90) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1589,(R Z5325 u90 90),Z1589,Z1589⟩,⟨Z2560,(R (R Z5738 u38 38) u102 102),Z2560,Z2560⟩,⟨Z3649,(R Z7406 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z772,Z5030,Z772,Z772⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5423 u93 93),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6150,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3860,(R Z7589 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z1076,(R (R Z5131 u84 84) u100 100),Z1076,Z1076⟩,⟨Z2162,(R Z5515 u93 93),Z2162,Z2162⟩,⟨(R u62 Z3191 62),Z6946,(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R Z4212 u38 38) u102 102),Z7791,(R (R Z4212 u38 38) u102 102),(R (R Z4212 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4283 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,(R (R Z5157 u84 84) u107 107),Z1110,Z1110⟩,⟨Z2242,(R Z5543 u93 93),Z2242,Z2242⟩,⟨Z3317,(R Z6992 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),Z4564,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5252 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,(R Z5666 u100 100),Z2435,Z2435⟩,⟨Z3527,Z7218,Z3527,Z3527⟩⟩,⟨⟨(R Z646 u93 93),Z4964,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2638 u52 52),Z5778,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3716,(R Z7479 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z866,(R Z5072 u84 84),Z866,Z866⟩,⟨(R u7 Z1990 7),(R Z5448 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6538 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3886,(R Z7648 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4347,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1145 7),(R Z5186 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5571 u93 93),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3378,(R Z7058 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z402 1),Z4652,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,Z5272,Z1427,Z1427⟩,⟨Z2467,(R Z5691 u100 100),Z2467,Z2467⟩,⟨Z3570,(R (R Z7297 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z684,(R Z4992 u100 100),Z684,Z684⟩,⟨(R u65 Z1704 65),(R Z5374 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2761 117),Z5817,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3760,Z7515,Z3760,Z3760⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5090 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2035,Z5468,Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4087 u107 107),(R Z7735 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4423 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨(R Z2342 u125 125),(R (R Z5601 u38 38) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z7090,Z3430,Z3430⟩⟩,⟨⟨(R Z462 u12 12),(R Z4916 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1556,Z5305,Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,Z7340,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5397 u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 Z2856 120),Z6030,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3824,Z7548,Z3824,Z3824⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5115 u84 84) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6926,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4159 u84 84),(R Z7760 u28 28),(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4521 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R Z5228 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2390 126),Z5636,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z7164,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4943 u90 90) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1601 u93 93),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2581 u52 52),(R (R Z5746 u38 38) u102 102),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3661,(R Z7415 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R Z780 u12 12),Z5040,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1820,(R Z5429 u93 93),Z1820,Z1820⟩,⟨(R u57 Z2940 57),Z6182,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,(R Z7593 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z1083,(R (R Z5137 u84 84) u100 100),Z1083,Z1083⟩,⟨Z2177,(R (R Z5522 u93 93) u100 100),Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z6950,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4223,Z7812,Z4223,Z4223⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1095,Z1095⟩,⟨Z2187,(R (R Z5527 u93 93) u100 100),Z2187,Z2187⟩,⟨(R Z3233 u64 64),Z6962,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4532 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5236 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2403,Z5652,Z2403,Z2403⟩,⟨Z3501,(R Z7178 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4951 u90 90),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1606,(R (R Z5338 u90 90) u93 93),Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z5759 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3689,(R (R Z7445 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z828 1),(R Z5058 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5435,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u57 Z2945 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,Z7601,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4311 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),(R Z5166 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2248,(R Z5550 u93 93),Z2248,Z2248⟩,⟨Z3324,(R Z6998 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4595 u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1373,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1373,Z1373⟩,⟨(R Z2449 u107 107),(R (R Z5673 u100 100) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3534,Z7244,Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z4971 u93 93),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),(R Z5791 u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3727,(R Z7491 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z879,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z879,Z879⟩,⟨(R u7 Z1997 7),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6586,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4056,(R Z7692 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4377 u38 38) u93 93) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2318,(R (R (R Z5587 u38 38) u100 100) u102 102),Z2318,Z2318⟩,⟨Z3386,Z7064,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),Z4687,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R Z5279 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2480 u64 64),(R Z5707 u100 100),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3579,(R Z7303 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z701 u80 80),(R Z4997 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1726,(R (R Z5382 u90 90) u107 107),Z1726,Z1726⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z5827,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3776,(R Z7524 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z932,(R Z5097 u84 84),Z932,Z932⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5475 u107 107),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4099,(R Z7741 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z268,Z4439,Z268,Z268⟩,⟨(R u120 Z1212 120),Z5215,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2348,Z5616,Z2348,Z2348⟩,⟨Z3447,Z7123,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z479 76),(R Z4925 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1563,(R (R Z5315 u90 90) u100 100),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5727 u38 38) u102 102),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3632,(R Z7359 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),Z5020,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R Z5407 u90 90),Z1773,Z1773⟩,⟨(R u117 Z2865 117),Z6070,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3837,Z7563,Z3837,Z3837⟩⟩,⟨⟨Z1025,(R Z5122 u84 84),Z1025,Z1025⟩,⟨Z2143,Z5508,Z2143,Z2143⟩,⟨(R Z3120 u128 128),(R Z6934 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4183 u84 84),Z7772,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4263 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z2198,Z2198⟩,⟨Z3256,Z6973,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4549 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5245,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2409,(R (R (R Z5656 u38 38) u100 100) u102 102),Z2409,Z2409⟩,⟨Z3512,(R Z7193 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4955 u38 38) u102 102),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5343 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z5766,Z2613,Z2613⟩,⟨Z3696,(R (R Z7450 u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),Z5441,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2949 121),(R Z6362 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,Z7613,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4331,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5172 u84 84),Z1129,Z1129⟩,⟨Z2256,(R (R Z5554 u93 93) u107 107),Z2256,Z2256⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4623,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1379,(R (R Z5263 u38 38) u102 102),Z1379,Z1379⟩,⟨(R Z2453 u107 107),(R (R Z5679 u100 100) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3548,(R Z7254 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z659,(R Z4978 u93 93),Z659,Z659⟩,⟨(R u65 Z1692 65),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5797 u107 107),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3739,Z7498,Z3739,Z3739⟩⟩,⟨⟨Z887,(R (R Z5081 u84 84) u90 90),Z887,Z887⟩,⟨(R u71 Z2016 71),(R (R Z5459 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6886 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4064,Z7697,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4387 u93 93) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5200 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2322,(R Z5592 u100 100),Z2322,Z2322⟩,⟨Z3413,(R Z7073 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z436,(R (R Z4907 u84 84) u93 93),Z436,Z436⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2491,(R (R Z5711 u38 38) u102 102),Z2491,Z2491⟩,⟨Z3594,(R Z7322 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z705,(R (R Z5004 u38 38) u102 102),Z705,Z705⟩,⟨Z1746,(R (R Z5388 u90 90) u107 107),Z1746,Z1746⟩,⟨Z2842,Z5841,Z2842,Z2842⟩,⟨Z3783,(R Z7530 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z943,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z943,Z943⟩,⟨Z2083,Z5481,Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z6919,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4123 u84 84),(R Z7745 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z290,(R (R (R Z4469 u38 38) u100 100) u102 102),Z290,Z290⟩,⟨(R u120 Z1224 120),Z5221,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2360 62),(R Z5623 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z7132 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨Z1585,(R Z5319 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R (R Z5733 u38 38) u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7399 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),(R Z5024 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R (R Z5419 u93 93) u100 100),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6114,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3854,Z7581,Z3854,Z3854⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5128 u84 84) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2157,(R (R Z5512 u93 93) u107 107),Z2157,Z2157⟩,⟨(R u62 Z3181 62),(R Z6939 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4199 u93 93),Z7779,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4272 u38 38) u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨Z2207,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2207,Z2207⟩,⟨(R (R Z3260 u125 125) u128 128),Z6979,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4556 u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1358,(R (R Z5249 u100 100) u107 107),Z1358,Z1358⟩,⟨Z2429,(R (R (R Z5662 u38 38) u100 100) u102 102),Z2429,Z2429⟩,⟨Z3521,Z7210,Z3521,Z3521⟩⟩,⟨⟨Z621,Z4959,Z621,Z621⟩,⟨(R Z1654 u128 128),(R Z5350 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2634 u52 52),Z5773,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R Z7464 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),(R Z5066 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6410 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3883,Z7627,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4340,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1139 7),(R Z5181 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2281 76),(R Z5565 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3373,Z7048,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),Z4648,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z5269,Z1391,Z1391⟩,⟨Z2459,(R Z5686 u100 100),Z2459,Z2459⟩,⟨Z3566,Z7287,Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),Z4985,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1700 65),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5806 u107 107),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3757,(R Z7512 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5465,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4080 u38 38) u102 102),Z7723,(R (R Z4080 u38 38) u102 102),(R (R Z4080 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5206 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R (R Z5598 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3424,(R Z7078 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z457,(R Z4913 u84 84),Z457,Z457⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z5717 u38 38) u102 102) u107 107),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3614,Z7336,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5010 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5392 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z5852,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3789,Z7541,Z3789,Z3789⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5109 u84 84) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2097 57),Z5487,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6923,Z3071,Z3071⟩,⟨(R Z4139 u84 84),(R Z7751 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4516 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 Z1239 57),(R Z5225 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),Z5631,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,Z7148,Z3469,Z3469⟩⟩,⟨⟨(R Z515 u12 12),(R Z4939 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1597,(R Z5326 u90 90),Z1597,Z1597⟩,⟨Z2566,(R (R Z5741 u38 38) u102 102),Z2566,Z2566⟩,⟨Z3652,(R Z7407 u80 80),Z3652,Z3652⟩⟩,⟨⟨Z774,Z5031,Z774,Z774⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5424 u93 93),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6154,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨Z3861,(R Z7590 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1077,(R (R Z5132 u84 84) u100 100),Z1077,Z1077⟩,⟨Z2164,(R Z5516 u93 93),Z2164,Z2164⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6947,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨Z4215,Z7799,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z5158 u84 84) u107 107),Z1113,Z1113⟩,⟨Z2243,(R Z5544 u93 93),Z2243,Z2243⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),Z4567,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R Z5253 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,(R Z5667 u100 100),Z2437,Z2437⟩,⟨Z3528,Z7219,Z3528,Z3528⟩⟩,⟨⟨Z647,Z4965,Z647,Z647⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5355 u90 90) u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2643 116),Z5782,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3718,(R Z7480 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z873,(R (R Z5073 u84 84) u90 90),Z873,Z873⟩,⟨(R u7 Z1992 7),(R Z5449 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6542 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3898,(R Z7649 u28 28),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4348,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z5192 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,(R Z5576 u93 93),Z2295,Z2295⟩,⟨Z3380,Z7059,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),Z4656,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),Z5275,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2472,(R Z5692 u100 100),Z2472,Z2472⟩,⟨Z3572,(R Z7298 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z686,(R (R Z4993 u100 100) u107 107),Z686,Z686⟩,⟨Z1706,(R Z5375 u90 90),Z1706,Z1706⟩,⟨(R u117 Z2764 117),Z5818,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3762,Z7517,Z3762,Z3762⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5091 u38 38) u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2052 u38 38),Z5471,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4089,(R Z7736 u28 28),Z4089,Z4089⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4425 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1199,(R Z5210 u100 100),Z1199,Z1199⟩,⟨(R Z2344 u125 125),(R (R Z5602 u38 38) u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,(R Z7097 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z467 76),(R Z4919 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1557,Z5306,Z1557,Z1557⟩,⟨(R u57 Z2515 57),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,Z7342,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R Z5398 u90 90),Z1767,Z1767⟩,⟨(R u120 Z2859 120),Z6034,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3825,Z7549,Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z5116 u38 38) u84 84) u102 102),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5493,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6927,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R Z4163 u84 84),(R Z7762 u28 28),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4523 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2393 126),Z5637,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,Z7166,Z3475,Z3475⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4944 u90 90),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1602 u93 93),(R (R Z5330 u90 90) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2582 u52 52),(R (R Z5752 u38 38) u102 102),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3663,(R Z7419 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨Z1823,(R Z5431 u100 100),Z1823,Z1823⟩,⟨(R u57 Z2941 57),(R Z6194 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,(R Z7594 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z1086,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1086,Z1086⟩,⟨Z2180,(R (R (R Z5523 u93 93) u100 100) u107 107),Z2180,Z2180⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6952,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨Z4224,Z7827,Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4251,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2188,(R (R Z5530 u93 93) u100 100),Z2188,Z2188⟩,⟨(R Z3234 u64 64),Z6963,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4535 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5239,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2404,(R (R (R Z5653 u38 38) u100 100) u102 102),Z2404,Z2404⟩,⟨Z3503,Z7179,Z3503,Z3503⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4952 u93 93),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1614,(R (R Z5339 u90 90) u93 93),Z1614,Z1614⟩,⟨(R u116 Z2590 116),(R Z5760 u107 107),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3690,(R (R Z7446 u28 28) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5059 u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6318 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,Z7605,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4315 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1126 u118 118),(R Z5167 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2250,(R (R Z5551 u93 93) u107 107),Z2250,Z2250⟩,⟨Z3325,(R Z7000 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),(R Z4599 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,(R (R Z5260 u38 38) u102 102),Z1374,Z1374⟩,⟨(R Z2450 u107 107),(R (R Z5674 u100 100) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3545,Z7245,Z3545,Z3545⟩⟩,⟨⟨Z653,(R Z4972 u93 93),Z653,Z653⟩,⟨(R u1 Z1674 1),(R (R Z5362 u90 90) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2648 116),(R Z5794 u107 107),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3733,Z7493,Z3733,Z3733⟩⟩,⟨⟨Z881,(R (R Z5078 u84 84) u90 90),Z881,Z881⟩,⟨(R u71 Z2007 71),(R (R Z5456 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6614,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4059 u90 90),(R Z7693 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2319,(R (R Z5589 u100 100) u107 107),Z2319,Z2319⟩,⟨Z3388,(R Z7069 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),Z4692,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z5280 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2481,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2481,Z2481⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩,⟨⟨(R Z702 u80 80),(R Z5000 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1732,(R (R Z5383 u90 90) u107 107),Z1732,Z1732⟩,⟨(R (R u117 Z2771 117) u125 125),Z5831,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3778,(R Z7526 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z935,(R Z5101 u84 84),Z935,Z935⟩,⟨(R u120 Z2064 120),(R Z5476 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3045 121),Z6900,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4115,(R Z7742 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4443,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u120 Z1217 120),Z5216,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2351 62),(R Z5617 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z7128 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4926 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1566,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R (R Z5730 u38 38) u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7364,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z746 71),(R Z5021 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1782,(R Z5410 u90 90),Z1782,Z1782⟩,⟨(R u117 Z2866 117),Z6082,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3839,(R Z7568 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R Z1046 u53 53),(R Z5125 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2145,(R (R Z5509 u93 93) u100 100),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4187 u84 84),Z7775,(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4267 u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),(R Z5149 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2200,(R (R (R Z5534 u38 38) u93 93) u102 102),Z2200,Z2200⟩,⟨Z3257,Z6975,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4551 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),Z5246,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2413,(R (R (R Z5657 u38 38) u100 100) u102 102),Z2413,Z2413⟩,⟨Z3515,Z7203,Z3515,Z3515⟩⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨Z1633,(R Z5344 u90 90),Z1633,Z1633⟩,⟨Z2625,Z5767,Z2625,Z2625⟩,⟨Z3707,(R Z7456 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z5442,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2951 121),(R Z6363 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3880,Z7614,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5173 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2259,(R (R Z5557 u93 93) u107 107),Z2259,Z2259⟩,⟨Z3339,Z7012,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z370 71),Z4624,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R (R Z5266 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2454,(R Z5680 u100 100),Z2454,Z2454⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩,⟨⟨Z663,(R Z4979 u100 100),Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),(R Z5800 u107 107),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3741,(R Z7502 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z897,(R (R Z5082 u84 84) u90 90),Z897,Z897⟩,⟨(R u71 Z2018 71),(R (R Z5462 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4067 u93 93),Z7705,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R Z4391 u93 93),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5201 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2323,(R Z5593 u100 100),Z2323,Z2323⟩,⟨Z3415,(R Z7074 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z440,(R (R Z4909 u84 84) u100 100),Z440,Z440⟩,⟨(R u126 Z1542 126),Z5292,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2501 u128 128),(R (R Z5712 u38 38) u102 102),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3595,Z7332,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5005 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R (R Z5389 u90 90) u107 107),Z1758,Z1758⟩,⟨Z2843,Z5842,Z2843,Z2843⟩,⟨Z3784,Z7531,Z3784,Z3784⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5105 u84 84) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2086 57),Z5482,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7747 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z294,(R Z4488 u100 100),Z294,Z294⟩,⟨(R u120 Z1228 120),(R Z5222 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2364 62),Z5626,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3455,(R Z7134 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z509,Z4935,Z509,Z509⟩,⟨Z1586,(R Z5320 u90 90),Z1586,Z1586⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5736 u38 38) u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3645,(R (R Z7401 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z761,(R Z5027 u107 107),Z761,Z761⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6118,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3858,Z7584,Z3858,Z3858⟩⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2159,(R Z5513 u93 93),Z2159,Z2159⟩,⟨(R u62 Z3182 62),(R Z6941 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨Z4203,Z7787,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4275 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z5155 u84 84),Z1107,Z1107⟩,⟨Z2210,(R (R (R Z5540 u38 38) u93 93) u102 102),Z2210,Z2210⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6982 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z334,Z4559,Z334,Z334⟩,⟨(R Z1362 u28 28),(R Z5250 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2430,(R (R Z5663 u100 100) u107 107),Z2430,Z2430⟩,⟨Z3522,Z7211,Z3522,Z3522⟩⟩,⟨⟨Z629,Z4960,Z629,Z629⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2635 u52 52),Z5774,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R Z7465 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z856 65),(R Z5068 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z5446 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6454 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3884,(R Z7633 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4343,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1141 7),(R Z5182 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2284 76),(R Z5567 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3375,Z7055,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z396 1),Z4649,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,Z5270,Z1392,Z1392⟩,⟨Z2461,(R Z5687 u100 100),Z2461,Z2461⟩,⟨Z3568,(R Z7294 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),Z4990,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1701 65),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2757 117),(R Z5810 u107 107),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3758,Z7513,Z3758,Z3758⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5088 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z5466,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4083,(R Z7733 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5207 u90 90),Z1182,Z1182⟩,⟨Z2336,(R (R (R Z5599 u38 38) u102 102) u107 107),Z2336,Z2336⟩,⟨Z3425,(R Z7085 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z459,(R Z4914 u84 84),Z459,Z459⟩,⟨Z1554,Z5301,Z1554,Z1554⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R (R Z5718 u38 38) u102 102) u107 107),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3615,Z7337,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5011 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z5395 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z5856,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3792,Z7542,Z3792,Z3792⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5113 u84 84) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2115 121),Z5488,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6924,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4151 u84 84),(R Z7753 u28 28),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R Z5226 u93 93) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),Z5632,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z7153,Z3470,Z3470⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4940 u90 90) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1598,(R (R Z5327 u90 90) u93 93),Z1598,Z1598⟩,⟨Z2567,(R (R Z5742 u38 38) u102 102),Z2567,Z2567⟩,⟨Z3654,(R (R Z7413 u28 28) u80 80),Z3654,Z3654⟩⟩,⟨⟨Z778,Z5034,Z778,Z778⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5425 u93 93),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u57 Z2938 57),Z6166,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3862,(R Z7591 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z1079,(R (R Z5133 u84 84) u100 100),Z1079,Z1079⟩,⟨Z2167,(R Z5519 u93 93),Z2167,Z2167⟩,⟨(R u126 Z3205 126),Z6948,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4219 u107 107),Z7808,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4289 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5159 u84 84) u107 107),Z1114,Z1114⟩,⟨Z2244,(R Z5545 u93 93),Z2244,Z2244⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z342 7),Z4583,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),(R Z5256 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2441,(R Z5670 u100 100),Z2441,Z2441⟩,⟨Z3530,Z7223,Z3530,Z3530⟩⟩,⟨⟨(R Z649 u93 93),(R Z4966 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,(R (R Z5356 u90 90) u100 100),Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z5788,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3719,(R Z7483 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z875,(R (R (R Z5074 u84 84) u90 90) u93 93),Z875,Z875⟩,⟨(R u7 Z1993 7),(R Z5452 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6550 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4051 u84 84),(R Z7688 u28 28),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4367,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5193 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2308,(R Z5579 u93 93),Z2308,Z2308⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z5276,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2475 u64 64),(R Z5693 u100 100),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,(R Z7299 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z687,(R Z4994 u100 100),Z687,Z687⟩,⟨Z1712,(R Z5376 u90 90),Z1712,Z1712⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z5822,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3763,Z7518,Z3763,Z3763⟩⟩,⟨⟨Z917,(R (R Z5093 u84 84) u107 107),Z917,Z917⟩,⟨(R (R Z2053 u38 38) u56 56),Z5472,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4091,(R Z7737 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4427 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5211 u38 38) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2345 u125 125),(R (R Z5603 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z7099,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z470 76),(R Z4920 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1559,Z5312,Z1559,Z1559⟩,⟨(R u57 Z2521 57),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,(R Z7353 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,(R Z5401 u90 90),Z1768,Z1768⟩,⟨(R u120 Z2860 120),Z6046,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3830,Z7557,Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5119 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z5494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3105 116),Z6928,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4165 u84 84),(R Z7763 u28 28),(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4524 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1253 57),(R Z5230 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2396 u102 102),Z5638,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3491,Z7167,Z3491,Z3491⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4945 u90 90),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1603 u93 93),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2584 u52 52),(R Z5753 u107 107),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3665,(R Z7430 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z814 1),Z5046,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R (R Z5432 u38 38) u102 102),Z1829,Z1829⟩,⟨(R u57 Z2942 57),Z6214,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3868,(R Z7596 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z1088,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1088,Z1088⟩,⟨Z2183,(R (R Z5524 u93 93) u100 100),Z2183,Z2183⟩,⟨Z3211,Z6955,Z3211,Z3211⟩,⟨Z4227,Z7834,Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4255 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2194,(R (R Z5531 u93 93) u100 100),Z2194,Z2194⟩,⟨(R Z3235 u64 64),Z6967,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4547 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1296,Z5240,Z1296,Z1296⟩,⟨Z2406,(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),Z2406,Z2406⟩,⟨Z3505,Z7185,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z588 76),Z4953,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5340 u90 90) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z5762,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3691,(R (R Z7448 u28 28) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z843 65),(R Z5060 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5437,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2947 57),(R Z6334 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,Z7607,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z35,Z4319,Z35,Z35⟩,⟨(R Z1127 u118 118),(R Z5170 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2253,(R (R Z5552 u93 93) u107 107),Z2253,Z2253⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R Z4600 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R (R Z5261 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2451,(R (R Z5675 u100 100) u107 107),Z2451,Z2451⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z654,(R Z4973 u93 93),Z654,Z654⟩,⟨Z1680,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1680,Z1680⟩,⟨(R u116 Z2649 116),(R Z5795 u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3735,Z7496,Z3735,Z3735⟩⟩,⟨⟨Z882,(R (R (R Z5079 u84 84) u90 90) u107 107),Z882,Z882⟩,⟨(R u71 Z2010 71),(R (R Z5457 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6884,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4060 u90 90),(R Z7694 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5198 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2320,(R Z5590 u100 100),Z2320,Z2320⟩,⟨Z3390,(R Z7070 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R Z4904 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5283 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2482,(R (R Z5709 u38 38) u102 102),Z2482,Z2482⟩,⟨Z3591,Z7309,Z3591,Z3591⟩⟩,⟨⟨Z703,(R (R Z5002 u38 38) u102 102),Z703,Z703⟩,⟨(R Z1734 u38 38),(R (R Z5384 u90 90) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 Z2790 62),Z5837,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3780,(R Z7527 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z938,(R (R Z5102 u84 84) u93 93),Z938,Z938⟩,⟨(R u120 Z2076 120),(R Z5479 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),(R Z6917 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4119,(R Z7743 u28 28),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4447,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1222,Z5217,Z1222,Z1222⟩,⟨(R u62 Z2354 62),(R Z5618 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R Z7129 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z484,(R Z4928 u107 107),Z484,Z484⟩,⟨Z1569,(R Z5317 u90 90),Z1569,Z1569⟩,⟨(R u121 Z2542 121),(R (R Z5731 u38 38) u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,Z7367,Z3637,Z3637⟩⟩,⟨⟨(R u71 Z748 71),(R Z5022 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5411 u90 90),Z1787,Z1787⟩,⟨Z2868,Z6086,Z2868,Z2868⟩,⟨Z3840,(R Z7578 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z1049 u53 53),(R Z5126 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2151,(R (R (R Z5510 u38 38) u93 93) u102 102),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6937 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4191 u90 90),Z7777,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4269 u38 38) u90 90) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z5150 u84 84),Z1103,Z1103⟩,⟨Z2202,(R (R (R Z5535 u38 38) u93 93) u102 102),Z2202,Z2202⟩,⟨(R (R Z3258 u125 125) u128 128),Z6976,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4552 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5247 u38 38) u100 100) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2418,(R (R (R Z5658 u38 38) u100 100) u102 102),Z2418,Z2418⟩,⟨Z3517,(R Z7205 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z609,(R Z4957 u107 107),Z609,Z609⟩,⟨Z1634,(R Z5346 u90 90),Z1634,Z1634⟩,⟨Z2626,Z5768,Z2626,Z2626⟩,⟨Z3708,(R Z7457 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5064 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u102 102),(R (R (R Z5443 u38 38) u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2952 121),Z6370,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3881,Z7615,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4336 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z5176 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2264 u12 12),(R Z5559 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3341,Z7018,Z3341,Z3341⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨Z1389,(R (R Z5267 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2455,(R Z5681 u100 100),Z2455,Z2455⟩,⟨Z3563,Z7261,Z3563,Z3563⟩⟩,⟨⟨Z665,(R (R Z4980 u38 38) u102 102),Z665,Z665⟩,⟨(R u65 Z1695 65),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z5801 u107 107),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3752,Z7503,Z3752,Z3752⟩⟩,⟨⟨Z909,(R (R Z5083 u84 84) u90 90),Z909,Z909⟩,⟨(R u71 Z2019 71),(R (R Z5463 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩,⟨Z4071,Z7708,Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z194,(R Z4392 u93 93),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5202 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2326,(R Z5596 u100 100),Z2326,Z2326⟩,⟨Z3417,(R Z7075 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z446,(R (R (R Z4910 u38 38) u84 84) u102 102),Z446,Z446⟩,⟨(R u126 Z1546 126),Z5293,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5715 u38 38) u102 102),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3596,(R Z7333 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5006 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5390 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2848 u53 53) u56 56),Z5845,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3786,Z7532,Z3786,Z3786⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5106 u84 84) u93 93) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z5483,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6921,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4131 u84 84),(R Z7749 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4511 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),(R (R Z5223 u93 93) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2367 62),Z5627,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R Z7136 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z512,(R Z4937 u90 90),Z512,Z512⟩,⟨Z1588,(R Z5321 u90 90),Z1588,Z1588⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5737 u38 38) u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3647,(R Z7404 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z768,Z5029,Z768,Z768⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5421 u93 93),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u120 Z2914 120),(R Z6130 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3859,(R Z7588 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R Z1070 u93 93),(R (R Z5130 u84 84) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,(R Z5514 u93 93),Z2161,Z2161⟩,⟨(R u62 Z3188 62),(R Z6942 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩,⟨(R (R Z4209 u38 38) u102 102),Z7788,(R (R Z4209 u38 38) u102 102),(R (R Z4209 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4279 u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5156 u84 84),Z1108,Z1108⟩,⟨Z2212,(R (R (R Z5541 u38 38) u93 93) u102 102),Z2212,Z2212⟩,⟨(R Z3263 u125 125),Z6988,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4560,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5251 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2431,(R Z5665 u100 100),Z2431,Z2431⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z632,Z4961,Z632,Z632⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5353 u90 90) u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2637 u52 52),Z5777,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,(R Z7471 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z5447 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6478,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3885,Z7639,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4344,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2287 76),(R Z5570 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3376,Z7056,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),Z5271,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2463,(R Z5688 u100 100),Z2463,Z2463⟩,⟨Z3569,(R Z7295 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4991 u38 38) u100 100) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5373 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2758 117),(R Z5816 u107 107),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3759,Z7514,Z3759,Z3759⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5089 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,Z5467,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4084,(R Z7734 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R Z5208 u93 93),Z1187,Z1187⟩,⟨Z2339,(R (R Z5600 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3427,Z7088,Z3427,Z3427⟩⟩,⟨⟨Z460,(R Z4915 u84 84),Z460,Z460⟩,⟨Z1555,Z5302,Z1555,Z1555⟩,⟨Z2507,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2507,Z2507⟩,⟨Z3616,Z7338,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R Z5012 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),(R Z5396 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z5868,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3823,Z7547,Z3823,Z3823⟩⟩,⟨⟨Z971,(R (R Z5114 u84 84) u93 93),Z971,Z971⟩,⟨(R u121 Z2117 121),Z5489,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6925,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4155 u84 84) u107 107),(R Z7759 u28 28),(R (R Z4155 u84 84) u107 107),(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),(R Z5227 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2386 126),Z5633,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,Z7163,Z3471,Z3471⟩⟩,⟨⟨Z519,(R (R (R Z4941 u38 38) u90 90) u102 102),Z519,Z519⟩,⟨(R Z1600 u93 93),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2579,(R (R Z5745 u38 38) u102 102),Z2579,Z2579⟩,⟨Z3656,(R Z7414 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R Z779 u12 12),Z5036,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1819,(R Z5426 u93 93),Z1819,Z1819⟩,⟨(R u57 Z2939 57),Z6178,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,(R Z7592 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z1082,(R (R Z5136 u84 84) u100 100),Z1082,Z1082⟩,⟨Z2173,(R (R (R (R Z5521 u38 38) u93 93) u100 100) u102 102),Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R Z6949 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4221,Z7809,Z4221,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4291 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z5163 u84 84) u107 107),Z1119,Z1119⟩,⟨Z2245,(R Z5546 u93 93),Z2245,Z2245⟩,⟨Z3321,(R Z6996 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z343 7),Z4587,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R Z5257 u100 100),Z1368,Z1368⟩,⟨Z2443,(R Z5671 u100 100),Z2443,Z2443⟩,⟨Z3531,Z7235,Z3531,Z3531⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4967 u93 93) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),(R Z5789 u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3722,Z7489,Z3722,Z3722⟩⟩,⟨⟨Z877,(R (R Z5075 u84 84) u90 90),Z877,Z877⟩,⟨(R u7 Z1995 7),(R Z5453 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6554 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4052 u84 84),(R Z7689 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4371 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R Z5580 u93 93),Z2310,Z2310⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),Z4671,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5277 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2477 u64 64),(R Z5696 u100 100),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,(R Z7300 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z699 u80 80),(R Z4995 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1715,(R Z5380 u90 90),Z1715,Z1715⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z5823,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3764,(R Z7522 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z922,(R Z5094 u84 84),Z922,Z922⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5473 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4095,(R Z7738 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4431,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),Z5212,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2346 u125 125),(R (R Z5606 u38 38) u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3445,Z7102,Z3445,Z3445⟩⟩,⟨⟨Z473,(R Z4921 u90 90),Z473,Z473⟩,⟨Z1560,(R (R Z5313 u90 90) u93 93),Z1560,Z1560⟩,⟨(R u57 Z2522 57),(R (R Z5725 u38 38) u102 102),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z7354 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R Z5403 u90 90),Z1770,Z1770⟩,⟨(R u117 Z2862 117),Z6050,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3833,Z7558,Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5120 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R Z2131 u107 107),Z5498,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u116 Z3106 116),Z6929,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4167 u84 84),Z7769,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4527 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),(R Z5233 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z5642,Z2401,Z2401⟩,⟨Z3495,(R Z7173 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4946 u90 90),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1604,(R (R Z5332 u90 90) u93 93),Z1604,Z1604⟩,⟨Z2585,(R Z5754 u107 107),Z2585,Z2585⟩,⟨Z3668,(R Z7440 u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z817 1),Z5050,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),Z5433,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2943 57),Z6218,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3873,Z7597,Z3873,Z3873⟩⟩,⟨⟨Z1089,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1089,Z1089⟩,⟨Z2185,(R (R Z5525 u93 93) u100 100),Z2185,Z2185⟩,⟨Z3231,Z6959,Z3231,Z3231⟩,⟨Z4228,Z7843,Z4228,Z4228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31283 ok31283)
