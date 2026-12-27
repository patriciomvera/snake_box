import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s33742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 1117015860944044084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 1130531059751780372) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 936830091722801172) (lf 2007277) (lf 2007277))) (node (node (lf 1155085) (lf 8486457120597125791768) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 918844283602698312) (lf 3557187603) (lf 3557187603)) (node (lf 1810645) (lf 1103512761596231716) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 999889283538681892) (lf 3260711) (lf 3260711))) (node (node (lf 10182981044251920580612) (lf 13690830888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231119024) (lf 1008922871877861460) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616103) (lf 1130531063375659082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 1071984262045827160) (lf 3440987) (lf 3440987))) (node (node (lf 2214846491) (lf 954857687458938924) (lf 2214846491) (lf 2214846491)) (node (lf 113263389532354) (lf 1103458883646619656) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407076245678) (lf 936849886690279432) (lf 131407076245678) (lf 131407076245678)) (lf 774702701744422923))) (node (node (node (lf 1335431) (lf 83566373699608) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 109963645616186) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967005335) (lf 1130494776270176282) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 792716003695263766) (lf 3318163) (lf 3318163))) (node (node (lf 647199) (lf 1026904285038542872) (lf 647199) (lf 647199)) (node (lf 12819308695) (lf 8486529204579442917448) (lf 12819308695) (lf 12819308695)) (node (lf 15101321375) (lf 138001058758704) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 909818389160575014) (lf 3424565) (lf 3424565))) (node (node (lf 10671562903) (lf 15033172008) (lf 10671562903) (lf 10671562903)) (node (lf 14295867593) (lf 8412724223781565628506) (lf 14295867593) (lf 14295867593)) (node (lf 57731273498665) (lf 630578720528236552) (lf 57731273498665) (lf 57731273498665)) (lf 3424613)) (node (node (lf 35736342700049) (lf 1026915281496997932) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027432077) (lf 138001058430984) (lf 14027432077) (lf 14027432077)) (node (lf 2056437) (lf 8781695088973470040072) (lf 2056437) (lf 2056437)) (lf 126450682626059))) (node (node (node (lf 10000375941) (lf 900803493190074392) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 8412724206189379584058) (lf 4228259887) (lf 4228259887)) (node (lf 12691792317210304249880) (lf 16443179040) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162383) (lf 91265370996768) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 1008900880973791272) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 8412697194487219961932) (lf 1531963) (lf 1531963)) (node (lf 123709958095056) (lf 138002266783818) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440961) (lf 96762929397808) (lf 3440961) (lf 3440961))) (node (node (lf 10330573015638421454868) (lf 918828887084269612) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 56630151028807) (lf 136354072559706) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108541542600) (lf 675614715594063880) (lf 128108541542600) (lf 128108541542600)) (lf 3359091)) (node (node (lf 12013854883) (lf 954873077803057204) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 1103463281961631756) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 7010456379322219577356) (lf 2007269) (lf 2007269)) (lf 109960223064116))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 981890278997311552) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224362949183415074970) (lf 792723702625468452) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 747687702794911780) (lf 3424537) (lf 3424537))) (node (node (lf 1204243) (lf 981886979388424232) (lf 1204243) (lf 1204243)) (node (lf 106115691405487) (lf 1035940072937799756) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 1071984267011932264) (lf 3211601) (lf 3211601))) (node (node (lf 85232590957989897410068490) (lf 109962706092076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57730333745161) (lf 1035953267077333092) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 8560027915313891016712) (lf 7315497005) (lf 7315497005)) (lf 3473789)) (node (node (lf 125355869642884) (lf 1008922871206674484) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724066449) (lf 1130514566540247052) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 8781559983183671934988) (lf 1040507) (lf 1040507)) (lf 13691314252)))) (node (node (node (node (lf 155659) (lf 15301640203) (lf 155659) (lf 155659)) (node (lf 10920940892388331929636) (lf 1117018059967332404) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1744981) (lf 1103473178237517846) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 1044916484390453268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 9887797121270329483274) (lf 954846692342661144) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1466515) (lf 116561655005256) (lf 1466515) (lf 1466515)) (node (lf 69825498701903) (lf 134702523793446) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522857) (lf 792724798580326438) (lf 3522857) (lf 3522857))) (node (node (lf 10268876933) (lf 1026937269984591912) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 1026937270387376212) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 134704133767248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463)) (node (node (lf 2080595991) (lf 981879283881033772) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 1103464381204840456) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 855758701897170952) (lf 958547) (lf 958547)) (lf 981868290710913048))) (node (node (node (lf 1597603) (lf 10200875032) (lf 1597603) (lf 1597603)) (node (lf 11879686309) (lf 8486421110491804434490) (lf 11879686309) (lf 11879686309)) (node (lf 1818774) (lf 137999044624410) (lf 1818774) (lf 1818774)) (node (lf 3514795) (lf 82469278236694) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 1035911485635477528) (lf 1302673) (lf 1302673)) (node (lf 12013854871) (lf 13422641224) (lf 12013854871) (lf 12013854871)) (node (lf 1843297) (lf 138000521019440) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1044926379994955814) (lf 3359035) (lf 3359035))) (node (node (lf 1302679) (lf 15301640232) (lf 1302679) (lf 1302679)) (node (lf 14295834757) (lf 9150593986731289870426) (lf 14295834757) (lf 14295834757)) (node (lf 66527500738633) (lf 6124985639985762959368) (lf 66527500738633) (lf 66527500738633)) (lf 3359079)) (node (node (lf 10625756950164884619280) (lf 11543593004) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1695823) (lf 137997836664840) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 6051198665889813790732) (lf 2056419) (lf 2056419)) (lf 9060728872))) (node (node (node (lf 1220741) (lf 1008889885857579032) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 16844898336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 12348751904) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 1116987273641295912) (lf 3288473609) (lf 3288473609)) (node (lf 1414197357163462682) (lf 981896877409255500) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 140752589652176) (lf 138003608961118) (lf 140752589652176) (lf 140752589652176)) (node (lf 3547567) (lf 999895880608448560) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 94565113954348) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736546106405347334) (lf 125359358771296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084363) (lf 747672307484590088) (lf 61030211084363) (lf 61030211084363)) (lf 3408249)) (node (node (lf 1351717) (lf 13422362676) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 137998104789004) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 76970511826956) (lf 8523800679) (lf 8523800679)) (lf 864793387331960843))) (node (node (node (lf 79791760605869319544422404) (lf 900803495471939608) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11215841098488869093392) (lf 1008911876761583680) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869901) (lf 1103486373316771876) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 12819325103) (lf 136353133035596) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426148) (lf 16442392646) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375445) (lf 1044946171204288582) (lf 3375445) (lf 3375445))) (node (node (lf 14698111123) (lf 8265060173910305767468) (lf 14698111123) (lf 14698111123)) (node (lf 15638012041) (lf 136354743648356) (lf 15638012041) (lf 15638012041)) (node (lf 130307430383788) (lf 747672309632122888) (lf 130307430383788) (lf 130307430383788)) (lf 3383707)) (node (node (lf 10847144904496058220550) (lf 14227767348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8265082710607389065360) (lf 1130488178797658132) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 6124994653782087483412) (lf 2056411) (lf 2056411)) (lf 14227767303)))) (node (node (node (node (lf 548883) (lf 1106026) (lf 548883) (lf 548883)) (node (lf 12550774947) (lf 126452293746740) (lf 12550774947) (lf 12550774947)) (node (lf 102762974726248130400632852) (lf 134702523662358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018081) (lf 82469277925398) (lf 17249018081) (lf 17249018081))) (node (node (lf 13758472325) (lf 119856968712216) (lf 13758472325) (lf 13758472325)) (node (lf 1387172460461703188) (lf 119860189937736) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913153249393756454942) (lf 137999849930790) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522861) (lf 855785095410728998) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 1026940568519524392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1859779) (lf 126458065109076) (lf 1859779) (lf 1859779)) (node (lf 130857454854370) (lf 134705744511064) (lf 130857454854370) (lf 130857454854370)) (lf 3375457)) (node (node (lf 6375596055) (lf 8412724198492798189612) (lf 6375596055) (lf 6375596055)) (node (lf 12249124504285601153036) (lf 137997836353544) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974899) (lf 1044909887320539144) (lf 974899) (lf 974899)) (lf 10201653272))) (node (node (node (lf 1409359877) (lf 7822194189957278826520) (lf 1409359877) (lf 1409359877)) (node (lf 15906218125) (lf 8265096210403906191418) (lf 15906218125) (lf 15906218125)) (node (lf 53332287332377) (lf 1130525562596212762) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 999881586957287446) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 136349643374616) (lf 1433735) (lf 1433735)) (node (lf 101167016493206) (lf 8043735291414593568844) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287299617) (lf 1130517867491098672) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 8560226090190170095654) (lf 3522875) (lf 3522875))) (node (node (lf 48929945346069) (lf 15435874344) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369609349) (lf 125358956118106) (lf 15369609349) (lf 15369609349)) (node (lf 13282128667113555558440) (lf 666607517547266056) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391851)) (node (node (lf 2617548835) (lf 11543756844) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 134699301928968) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763)) (lf 864785690750451723))) (node (node (node (lf 188423) (lf 7822257240352062128152) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (node (lf 104576584816600607743361050) (lf 16442392608) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326229) (lf 5906153504) (lf 3326229) (lf 3326229))) (node (node (lf 5436219409) (lf 119852807651368) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 138001460543550) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 12348751942) (lf 3260743) (lf 3260743))) (node (node (lf 101165338640532) (lf 7527109346167288709164) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729796874311) (lf 1035951068054077536) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355992207901063921738) (lf 936823494652723208) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3506553)) (node (node (lf 55528894341157) (lf 981896874993221684) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750395921) (lf 1103478675124649996) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693419988264583256) (lf 909828289194442764) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105561572507659))) (node (node (node (lf 684626317392527492) (lf 8265060162915189489688) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751766673) (lf 1026926276613275712) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305051) (lf 1103492970386636836) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 8560081973902582349860) (lf 3211553) (lf 3211553))) (node (node (lf 10403111059) (lf 12885426216) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 8412697198885266473044) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 134705744511046) (lf 15369789605) (lf 15369789605)) (node (lf 3490133) (lf 122052099637318) (lf 3490133) (lf 3490133))) (node (node (lf 14832328853) (lf 9150503889449974857772) (lf 14832328853) (lf 14832328853)) (node (lf 58829979623499) (lf 136354877866086) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 8781397851398063046664) (lf 69826438324271) (lf 69826438324271)) (lf 3539327)) (node (node (lf 15503581351) (lf 1026940568519524404) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229187940496) (lf 1130500273425743892) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893021) (lf 936830091722489876) (lf 893021) (lf 893021)) (lf 1008926169741606923)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (node (lf 12483674284) (lf 16643981364) (lf 12483674284) (lf 12483674284)) (node (lf 14832804051) (lf 137998776336406) (lf 14832804051) (lf 14832804051)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 385041) (lf 8486511163792654336024) (lf 385041) (lf 385041)) (node (lf 12819308723) (lf 1008916274808094792) (lf 12819308723) (lf 12819308723)) (node (lf 15101321435) (lf 137999850078246) (lf 15101321435) (lf 15101321435)) (node (lf 3260721) (lf 101166210547750) (lf 3260721) (lf 3260721))) (node (node (lf 1252017190694215686) (lf 1117012562409111592) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 15369576643) (lf 116556689129556) (lf 15369576643) (lf 15369576643)) (node (lf 130857387704486) (lf 5460866824533992112136) (lf 130857387704486) (lf 130857387704486)) (lf 3514795)) (node (node (lf 14966579355) (lf 1008900882987483180) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082829) (lf 1130494775062216712) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 8560226073697495678984) (lf 811091) (lf 811091)) (lf 105557411561483))) (node (node (node (lf 9463472261) (lf 774702705905336344) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 954865384040333370) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769417) (lf 134701314785312) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 90164651393056) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 837764092583575592) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 116561923440716) (lf 16711688377) (lf 16711688377)) (node (lf 12986944727638820388896) (lf 1103512762401538096) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309887) (lf 936849889374634032) (lf 3309887) (lf 3309887))) (node (node (lf 18143619751945) (lf 1032232) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026932878649868420) (lf 1035947769519194202) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 136904835915977) (lf 6051207670890045292552) (lf 136904835915977) (lf 136904835915977)) (lf 3244399)) (node (node (lf 1351843) (lf 1026926274868150324) (lf 1351843) (lf 1351843)) (node (lf 6375989319) (lf 1130531058946473992) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 666609716570521612) (lf 958565) (lf 958565)) (lf 1026915282100977708))) (node (node (node (lf 1237127) (lf 7527136356769936703512) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 112163071557696) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 138004682096672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 122052099637280) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 136347495333928) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705567) (lf 125358016593996) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 138001460691006) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1044949475108126800) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 8412580083304722071596) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 828752500516749320) (lf 7315742797) (lf 7315742797)) (lf 3375485)) (node (node (lf 94569074278532) (lf 13690830900) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912858317001) (lf 1130507969470382092) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410180968632) (lf 909804095509413900) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 13422362635))) (node (node (node (lf 900803498022609030) (lf 918817895323631640) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105564995960976) (lf 136352327729216) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305045) (lf 134701180977188) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 101166076330020) (lf 3195173) (lf 3195173))) (node (node (lf 7748434236364146507923) (lf 981896874993221672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 9150566961834990714964) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 134703731114058) (lf 15906676901) (lf 15906676901)) (node (lf 3277145) (lf 8781695125257353756746) (lf 3277145) (lf 3277145))) (node (node (lf 14765211788) (lf 8412670155297269645356) (lf 14765211788) (lf 14765211788)) (node (lf 120410416455883) (lf 1032298) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 792708307113869320) (lf 16040902862) (lf 16040902862)) (lf 1105931)) (node (node (lf 57727112241189) (lf 1117012562409111604) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698586323) (lf 137998641971220) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 7674584206371291693076) (lf 2056413) (lf 2056413)) (lf 119855828156506))))) (node (node (node (node (node (lf 155653) (lf 1117015861950873696) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 123153758814260) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728659) (lf 1130488178931875862) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 81369766608916) (lf 2007261) (lf 2007261))) (node (node (lf 9887652990688889487364) (lf 954846691000483864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 8043735289215570313288) (lf 3959840803) (lf 3959840803)) (node (lf 1810637) (lf 1130534359360454692) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 1044925280483475492) (lf 3309863) (lf 3309863))) (node (node (lf 10268876947) (lf 1117004865827602472) (lf 10268876947) (lf 10268876947)) (node (lf 140750441922744) (lf 123159530176596) (lf 140750441922744) (lf 140750441922744)) (node (lf 57731273252903) (lf 1071967769841221706) (lf 57731273252903) (lf 57731273252903)) (lf 3473755)) (node (node (lf 2214846487) (lf 8265123224305089069100) (lf 2214846487) (lf 2214846487)) (node (lf 119860593524939) (lf 1130480481410842632) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407076245678) (lf 101164197281800) (lf 131407076245678) (lf 131407076245678)) (lf 918817891967762443))) (node (node (node (lf 1597575) (lf 900803493189976088) (lf 1597575) (lf 1597575)) (node (lf 1351139265060642852) (lf 8043699252721969889338) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1818834) (lf 1130500273828397082) (lf 1818834) (lf 1818834)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 647215) (lf 125354526933016) (lf 647215) (lf 647215)) (node (lf 12416508055) (lf 125357748158536) (lf 12416508055) (lf 12416508055)) (node (lf 14967070927) (lf 1103486374122078256) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 936839987327451174) (lf 3473717) (lf 3473717))) (node (node (lf 10671562903) (lf 123153758814248) (lf 10671562903) (lf 10671562903)) (node (lf 15369609417) (lf 8486511200076538052698) (lf 15369609417) (lf 15369609417)) (node (lf 66527500755017) (lf 5534689829625983565832) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 53328528744465) (lf 126455380754476) (lf 53328528744465) (lf 53328528744465)) (node (lf 130306155323533) (lf 1103486371437723656) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267)) (lf 1105960))) (node (node (node (lf 11074117765) (lf 918817891967991832) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1008908578226700346) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987383320) (lf 16845832224) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211535) (lf 96761721258016) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 1026915279751708712) (lf 3288473613) (lf 3288473613)) (node (lf 1414197357364863026) (lf 981896876067078220) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 140752589668572) (lf 134704134553680) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473729) (lf 999895880608301104) (lf 3473729) (lf 3473729))) (node (node (lf 10330573015638421438472) (lf 954857684640104492) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12027628456416746422278) (lf 14630764634) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117020816129425608) (lf 7674521149379438624776) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424627)) (node (node (lf 15235080355) (lf 981894675969933364) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 666609718919331852) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 7453178237092054122508) (lf 2007253) (lf 2007253)) (lf 1105972))) (node (node (node (lf 79790579942186610048679940) (lf 8043681219631762702360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 119859653066816) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 1130500274499485732) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 747687704002871332) (lf 3490073) (lf 3490073))) (node (node (lf 1543675923) (lf 1008908577555300392) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405471) (lf 13691076684) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134604257418583777378) (lf 134703730999366) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3244369) (lf 936853182003937342) (lf 3244369) (lf 3244369))) (node (node (lf 12550660251) (lf 900814491930394668) (lf 12550660251) (lf 12550660251)) (node (lf 12101532535098593320968) (lf 15301689444) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15906676941) (lf 8781388844198808289288) (lf 15906676941) (lf 15906676941)) (lf 3506557)) (node (node (lf 1368103) (lf 1026937269984591924) (lf 1368103) (lf 1368103)) (node (lf 123709085556881) (lf 1103509461450686476) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007723) (lf 999876089399148556) (lf 1007723) (lf 1007723)) (lf 13690830859)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 10920940892388331913224) (lf 125352782102580) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 48933972369429) (lf 1130494776001740822) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529118) (lf 1071938082557329428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11611021453) (lf 8265123213309972791320) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 138001058676774) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391789) (lf 792724799788285990) (lf 3391789) (lf 3391789))) (node (node (lf 14295441557) (lf 14227767336) (lf 14295441557) (lf 14295441557)) (node (lf 5033746499) (lf 125358553464916) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 1130525566220091472) (lf 128108608643239) (lf 128108608643239)) (lf 3244383)) (node (node (lf 4228112411) (lf 119858310889516) (lf 4228112411) (lf 4228112411)) (node (lf 59928820162635) (lf 1130485978969063432) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 909801896486158344) (lf 1007735) (lf 1007735)) (lf 981868287690473483))) (node (node (node (lf 873787397950718084) (lf 774702702281457688) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686285) (lf 918836585679126586) (lf 11879686285) (lf 11879686285)) (node (lf 14899888278) (lf 1130514567479771162) (lf 14899888278) (lf 14899888278)) (node (lf 3383707) (lf 999881586957139990) (lf 3383707) (lf 3383707))) (node (node (lf 1433745) (lf 10201415704) (lf 1433745) (lf 1433745)) (node (lf 12819161239) (lf 136352864600136) (lf 12819161239) (lf 12819161239)) (node (lf 53332690018385) (lf 1103492971191943216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 8560199068592405823526) (lf 3391803) (lf 3391803))) (node (node (lf 1253401) (lf 1117018059967332392) (lf 1253401) (lf 1253401)) (node (lf 15369576581) (lf 1008926171754922074) (lf 15369576581) (lf 15369576581)) (node (lf 66527500738601) (lf 6493920521460625080328) (lf 66527500738601) (lf 66527500738601)) (lf 3457383)) (node (node (lf 10625756967207516225552) (lf 1116987273641803820) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436465227) (lf 1103492968507588616) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 6124985642184786214924) (lf 2056403) (lf 2056403)) (lf 8456044555))) (node (node (node (lf 1351813) (lf 1026904284635496472) (lf 1351813) (lf 1351813)) (node (lf 1450159) (lf 126456320278586) (lf 1450159) (lf 1450159)) (node (lf 104576584825608357357961290) (lf 134703730999328) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 104458302767136) (lf 3326223) (lf 3326223))) (node (node (lf 5435957257) (lf 94566456066088) (lf 5435957257) (lf 5435957257)) (node (lf 12819325083) (lf 8412724216084984234060) (lf 12819325083) (lf 12819325083)) (node (lf 1859683) (lf 134705745166440) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1071953475720118320) (lf 3162439) (lf 3162439))) (node (node (lf 101715094446217) (lf 11543150636) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736546106338197510) (lf 1026943868799320160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 792708304429383688) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633)) (node (node (lf 29140078370853) (lf 1117002666804314164) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 909804095509102604) (lf 2039929) (lf 2039929)) (lf 12482723851))) (node (node (node (lf 79791760605869320014209030) (lf 109961363914776) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215908654132681342992) (lf 123158187999296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 1130507971080994852) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 792723699068698660) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 102263037575208) (lf 10403094675) (lf 10403094675)) (node (lf 12819325087) (lf 13691240524) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777316) (lf 16845045830) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3391829) (lf 1071967769371164742) (lf 3391829) (lf 3391829))) (node (node (lf 14698373275) (lf 8412634126500250615852) (lf 14698373275) (lf 14698373275)) (node (lf 128107132035209) (lf 15301853284) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 10847144907794660253702) (lf 1117009263874179124) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 941365585509941392) (lf 137998641659924) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 6493929535256949604372) (lf 2056379) (lf 2056379)) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 868363) (lf 548899) (lf 548899)) (node (lf 12550791331) (lf 868404) (lf 12550791331) (lf 12550791331)) (node (lf 12544308436063486623764) (lf 1130507970141470742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249018049) (lf 6493992586751244533782) (lf 17249018049) (lf 17249018049))) (node (node (lf 13758734477) (lf 9150566928849641881624) (lf 13758734477) (lf 13758734477)) (node (lf 11363716796102272647188) (lf 9150566955237920948296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 105785658228184424664121374) (lf 1130514568285077542) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 101166210400294) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 1035947767908483112) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1035944470984310868) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 138004682096728) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408225)) (node (node (lf 6375858207) (lf 8486511174787770613804) (lf 6375858207) (lf 6375858207)) (node (lf 12249124504285802504204) (lf 1103472077786349576) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1007715) (lf 1071931485487415304) (lf 1007715) (lf 1007715)) (lf 10200743947))) (node (node (node (lf 2483101701) (lf 8043555118842196099096) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 8412670162993851039802) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 1130531060154433562) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 10201579544) (lf 1695879) (lf 1695879)) (node (lf 104465954029718) (lf 8265096220299510841420) (lf 104465954029718) (lf 104465954029718)) (node (lf 12986944728738600517712) (lf 134701986283568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162431) (lf 999890383050309670) (lf 3162431) (lf 3162431))) (node (node (lf 18143619768329) (lf 868392) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369674885) (lf 1026940570264436826) (lf 15369674885) (lf 15369674885)) (node (lf 13282196222757367775272) (lf 8191020976244990836744) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3441003)) (node (node (lf 3422871587) (lf 1116987274044571692) (lf 3422871587) (lf 3422871587)) (node (lf 5302214727) (lf 137997836812296) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 666609715362562060) (lf 1728691) (lf 1728691)) (lf 954857684640038923))) (node (node (node (lf 319495) (lf 8264979098121896673304) (lf 319495) (lf 319495)) (node (lf 1433767) (lf 12483280954) (lf 1433767) (lf 1433767)) (node (lf 122610245066955) (lf 16845045792) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 127550328717344) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 123151745187880) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 9150593979034708475980) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 1130514569895690302) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 127555697705030) (lf 3293511) (lf 3293511))) (node (node (lf 828746454143238280) (lf 7822257251347178405932) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535120453641) (lf 15033253984) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992209000575549514) (lf 74772696530952) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3539321)) (node (node (lf 88255274378863047984037892) (lf 1008918473160097844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101553310987325458780586000) (lf 1130500272888872972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988130267224) (lf 936849886958714892) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1008916276754251848))) (node (node (node (lf 7379382255801213173892) (lf 8412634115505134338072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864788446912544912) (lf 126456722931776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853205) (lf 1130514568150859812) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 8781442902787499622436) (lf 3244321) (lf 3244321))) (node (node (lf 12013723795) (lf 954873077803057192) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 8486484175180238897236) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 138004682096710) (lf 15906709733) (lf 15906709733)) (node (lf 3539285) (lf 8560226109981379395658) (lf 3539285) (lf 3539285))) (node (node (lf 14832328845) (lf 918828890439909420) (lf 14832328845) (lf 14832328845)) (node (lf 58829979639883) (lf 15436071014) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291503) (lf 828759097586614280) (lf 69826438291503) (lf 69826438291503)) (lf 83571943604235)) (node (node (lf 1035923583015338118) (lf 1035947767908483124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 134702523645972) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 81369766297620) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1026940570868416602)))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 12483657890) (lf 1032244) (lf 12483657890) (lf 12483657890)) (node (lf 14295916693) (lf 1130525562327777302) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 747680006213517334) (lf 3187075) (lf 3187075))) (node (node (lf 647185) (lf 1008889886529028120) (lf 647185) (lf 647185)) (node (lf 12416606375) (lf 123158724870216) (lf 12416606375) (lf 12416606375)) (node (lf 123710025195727) (lf 1130525563401519142) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873))) (node (node (lf 1252017190627065862) (lf 119855223881768) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 14295867587) (lf 136353669906516) (lf 14295867587) (lf 14295867587)) (node (lf 1908841) (lf 828739306377019400) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 12819095703) (lf 1026915280154820652) (lf 12819095703) (lf 12819095703)) (node (lf 13758980237) (lf 1103478674856214536) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 999873890375893000) (lf 811059) (lf 811059)) (lf 109960223064104))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 8265123232001670463546) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287234073) (lf 137999849668640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 792724797103849504) (lf 3195149) (lf 3195149))) (node (node (lf 927837191354318982) (lf 864785690750451752) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16711622809) (lf 9150539935839179931724) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 1130534360165761072) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 101166881636400) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 837764092583641132) (lf 48930482233365) (lf 48930482233365)) (node (lf 1026937276696379524) (lf 14630600794) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 136904835899593) (lf 6124994647185017716744) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 12013838499) (lf 105560230330420) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 1103512759717183496) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 8191020978444014092300) (lf 958549) (lf 958549)) (lf 11543085067))) (node (node (node (lf 1368199) (lf 8412580072309605793816) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 1103473179177041956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 127550328864800) (lf 3293463) (lf 3293463))) (node (node (lf 14026940553) (lf 8456142888) (lf 14026940553) (lf 14026940553)) (node (lf 11732417495893935505438) (lf 1026932873683042380) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 1071971072872398928) (lf 3457357) (lf 3457357))) (node (node (lf 50031738740763) (lf 105564659515436) (lf 50031738740763) (lf 50031738740763)) (node (lf 57730333810761) (lf 15033417824) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 738665110377365512) (lf 7315742765) (lf 7315742765)) (lf 3391869)) (node (node (lf 125355869642914) (lf 1117004865827602484) (lf 125355869642914) (lf 125355869642914)) (node (lf 123709085573325) (lf 134699570216972) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200461496) (lf 7674755338759085572108) (lf 140754200461496) (lf 140754200461496)) (lf 1008918475777507404))) (node (node (node (lf 106507) (lf 8043735262827291246616) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 12885934144) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305037) (lf 1103503965503078436) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 1044936279626416164) (lf 3309861) (lf 3309861))) (node (node (lf 1220629) (lf 1008918473160097832) (lf 1220629) (lf 1220629)) (node (lf 141300197744817) (lf 981901275455766612) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229092) (lf 138002265997386) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342681) (lf 999913472794493008) (lf 3342681) (lf 3342681))) (node (node (lf 120956615032972) (lf 954857686116761644) (lf 120956615032972) (lf 120956615032972)) (node (lf 120410282221763) (lf 136347898544234) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902830) (lf 8560081958509419560968) (lf 16040902830) (lf 16040902830)) (lf 83571943735320)) (node (node (lf 26940786663433) (lf 119855223881780) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 1130514567077117972) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 828753600833699860) (lf 2105589) (lf 2105589)) (lf 119855223881739))))) (node (node (node (node (node (lf 286725) (lf 15301640199) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 125351439925300) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569923) (lf 137998775877654) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 936830092259754004) (lf 1941725) (lf 1941725))) (node (node (lf 9887797105876965343236) (lf 116558433779736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1532083) (lf 8265096218100487585864) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 1103478676869480486) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 8781695104366632828964) (lf 3408169) (lf 3408169))) (node (node (lf 117108257235091) (lf 981901273039798312) (lf 117108257235091) (lf 117108257235091)) (node (lf 140750441922736) (lf 9150593983432754987092) (lf 140750441922736) (lf 140750441922736)) (node (lf 61029808136231) (lf 1103512764146368586) (lf 61029808136231) (lf 61029808136231)) (lf 3490139)) (node (node (lf 4228128799) (lf 8412697176895033917484) (lf 4228128799) (lf 4228128799)) (node (lf 119860459299010) (lf 1103463281693196296) (lf 119860459299010) (lf 119860459299010)) (node (lf 974965) (lf 1044936277747367944) (lf 974965) (lf 974965)) (lf 954846692946640920))) (node (node (node (lf 1335443) (lf 1008889885857480728) (lf 1335443) (lf 1335443)) (node (lf 1351139264859242508) (lf 8265060181606887161914) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14899888278) (lf 138001058578458) (lf 14899888278) (lf 14899888278)) (node (lf 3416479) (lf 101165136805910) (lf 3416479) (lf 3416479))) (node (node (lf 81605370723245044590002182) (lf 1026904286380720152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819259559) (lf 9150611991234194735176) (lf 12819259559) (lf 12819259559)) (node (lf 14967070879) (lf 1130507971886301232) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 91265371258918) (lf 3506485) (lf 3506485))) (node (node (lf 1253527) (lf 1035953265466703912) (lf 1253527) (lf 1253527)) (node (lf 13758963845) (lf 1008926170412744794) (lf 13758963845) (lf 13758963845)) (node (lf 66527500754985) (lf 666607513789169672) (lf 66527500754985) (lf 66527500754985)) (lf 3506533)) (node (node (lf 53330676293657) (lf 9150620983040286703660) (lf 53330676293657) (lf 53330676293657)) (node (lf 14832738445) (lf 1130507969201946632) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251)) (lf 327691))) (node (node (node (lf 1155205) (lf 954846689523826712) (lf 1155205) (lf 1155205)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 138001460477984) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 12348604448) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 94565113888808) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 119860458373196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564942032) (lf 138002669437008) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 1044931877553094704) (lf 3506497) (lf 3506497))) (node (node (lf 84122774184073) (lf 981879282806980652) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217785703672605851654) (lf 1117012562812010586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 675614716802023432) (lf 136355080093896) (lf 136355080093896)) (lf 3252619)) (node (node (lf 1466531) (lf 1008916274136809524) (lf 1466531) (lf 1466531)) (node (lf 14966972619) (lf 1130484879725854732) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 8191048000041778364428) (lf 8523817079) (lf 8523817079)) (lf 425995))) (node (node (node (lf 79791760533807327459983364) (lf 8265042148516679974936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416605713) (lf 9150566950839874437184) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510321755) (lf 134702523777060) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 8560036937906308562980) (lf 3522841) (lf 3522841))) (node (node (lf 1812111379) (lf 1026922976333217832) (lf 1812111379) (lf 1812111379)) (node (lf 12953575599) (lf 1117004865827848268) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 138002265882694) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260753) (lf 8560226103384309628990) (lf 3260753) (lf 3260753))) (node (node (lf 14698143899) (lf 7822338316140471222316) (lf 14698143899) (lf 14698143899)) (node (lf 15638077641) (lf 1117018059967381604) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 6494001586253917896712) (lf 15906676909) (lf 15906676909)) (lf 3539325)) (node (node (lf 10846892702916925472774) (lf 1035944469373550644) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 123709085524113) (lf 1103512759985618956) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007707) (lf 1044912086343942156) (lf 1007707) (lf 1007707)) (lf 112158642372619)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 11745468579) (lf 15435874356) (lf 11745468579) (lf 11745468579)) (node (lf 51133264076821) (lf 1103478675795738646) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544902529086) (lf 82468069965846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13758505101) (lf 8412697165899917639704) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 954873080621727816) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451407) (lf 1103486373450989606) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 8560081975002093977638) (lf 3440941) (lf 3440941))) (node (node (lf 117108257235077) (lf 116556688949288) (lf 117108257235077) (lf 117108257235077)) (node (lf 1663171) (lf 1026937271729553492) (lf 1663171) (lf 1663171)) (node (lf 131407277777063) (lf 1103509466014089296) (lf 131407277777063) (lf 131407277777063)) (lf 3277151)) (node (node (lf 6375596059) (lf 9150566939844758159404) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 1130488177992351752) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 936823494653034504) (lf 974947) (lf 974947)) (lf 1008889888475185176))) (node (node (node (lf 1089541) (lf 7084324427007554584600) (lf 1089541) (lf 1089541)) (node (lf 15906250925) (lf 112162668904506) (lf 15906250925) (lf 15906250925)) (node (lf 53332287332425) (lf 1130517866014703642) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 936831191771381782) (lf 3178761) (lf 3178761))) (node (node (lf 1695889) (lf 1116976278525526040) (lf 1695889) (lf 1695889)) (node (lf 104465954128038) (lf 13422805064) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332690018337) (lf 1130514568956166192) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 8781559997477323096102) (lf 3440955) (lf 3440955))) (node (node (lf 18143619768341) (lf 125352782102568) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369674957) (lf 8486529214475047567450) (lf 15369674957) (lf 15369674957)) (node (lf 57731139051561) (lf 666607516339306504) (lf 57731139051561) (lf 57731139051561)) (lf 3309929)) (node (node (lf 87046201075363972919787536) (lf 94566456573996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436465223) (lf 1130514566271811592) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371)) (lf 94561490010123))) (node (node (node (lf 1105927) (lf 83569997676568) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 12483117114) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 138002265882656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 104459510726688) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 105557411659816) (lf 3288604689) (lf 3288604689)) (node (lf 12550824091) (lf 8486511192379956658252) (lf 12550824091) (lf 12550824091)) (node (lf 6913040483) (lf 138004682702958) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8781695110963702595632) (lf 3211591) (lf 3211591))) (node (node (lf 828746454143238280) (lf 1116987273641361452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1646665) (lf 126458870415456) (lf 1646665) (lf 1646665)) (node (lf 13355992209000642732130) (lf 101164196823048) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3449251)) (node (node (lf 55528357437477) (lf 109959619084340) (lf 55528357437477) (lf 55528357437477)) (node (lf 53331750395977) (lf 1130493675819008012) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 828753600296828940) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 102263037575179))) (node (node (node (lf 110511187370117) (lf 9150485864056349065240) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215908654132681310224) (lf 1026926275271098432) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321741) (lf 134701180829732) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 7674638258362913259556) (lf 3293467) (lf 3293467))) (node (node (lf 12013707411) (lf 981890277923356712) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 1117004866230616140) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15638241507) (lf 134705073340486) (lf 15638241507) (lf 15638241507)) (node (lf 3424597) (lf 999913472794427462) (lf 3424597) (lf 3424597))) (node (node (lf 981886983952621714) (lf 918828889097732140) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 127557309112456) (lf 15435907174) (lf 127557309112456) (lf 127557309112456)) (node (lf 69826438324327) (lf 747672310840082440) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)) (node (node (lf 10847144907794593103878) (lf 116556688949300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1008921229322190992) (lf 1103472078591655956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007725) (lf 675621313871790100) (lf 1007725) (lf 1007725)) (lf 14227767307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456585227) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266259734690) (lf 136347495776308) (lf 102266259734690) (lf 102266259734690)) (node (lf 12544308438262509879316) (lf 137998776188950) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248821441) (lf 738672808166719510) (lf 17248821441) (lf 17248821441))) (node (node (lf 918828891648401540) (lf 981868290106933272) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716796102272647188) (lf 981894678385999944) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913288357932668928030) (lf 1130517866820010022) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))) (node (node (lf 10256524826167014998022) (lf 119853881704488) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235375299) (lf 14227947604) (lf 15235375299) (lf 15235375299)) (node (lf 127558852821158) (lf 1130534363252768862) (lf 127558852821158) (lf 127558852821158)) (lf 3440993)) (node (node (lf 10671579287) (lf 1008900881645305900) (lf 10671579287) (lf 10671579287)) (node (lf 14027432139) (lf 1130493675550572552) (lf 14027432139) (lf 14027432139)) (node (lf 1007699) (lf 909801897425715208) (lf 1007699) (lf 1007699)) (lf 1116976279532273688))) (node (node (node (lf 1409392645) (lf 8412490000317058220056) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 954865382698156090) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972287513) (lf 1130534358689366042) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 747687700647411744) (lf 3293449) (lf 3293449))) (node (node (lf 1433759) (lf 1116976278928293912) (lf 1433759) (lf 1433759)) (node (lf 104465551376534) (lf 8412670172889455689804) (lf 104465551376534) (lf 104465551376534)) (node (lf 12986944728738600517664) (lf 1130525564072607792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244351) (lf 8781695105466144456742) (lf 3244351) (lf 3244351))) (node (node (lf 48930482233367) (lf 136347495776296) (lf 48930482233367) (lf 48930482233367)) (node (lf 1026937276964864194) (lf 126458467762266) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 136904835916005) (lf 8559955857719852957704) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 6644097059) (lf 102261695397940) (lf 6644097059) (lf 6644097059)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 1126034062429536434) (lf 7453151215494289850380) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 1008900883591462956))) (node (node (node (lf 581639) (lf 837753100688637976) (lf 581639) (lf 581639)) (node (lf 1564847) (lf 109964048269376) (lf 1564847) (lf 1564847)) (node (lf 122610245066907) (lf 138003608223776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 114355115524128) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 125351036878888) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956079) (lf 1008918475173527628) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 1130517868430622782) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 130854232637510) (lf 3342663) (lf 3342663))) (node (node (lf 101165338640520) (lf 8412553061706957799468) (lf 101165338640520) (lf 101165338640520)) (node (lf 57730333745223) (lf 1117015860944126048) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 125905692565667) (lf 1026932871938015284) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396576851988690042896) (lf 134702523580428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303956185273) (lf 101164465717260) (lf 141303956185273) (lf 141303956185273)) (lf 13422362631))) (node (node (node (lf 900799099506311300) (lf 918817893981454360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 12885770304) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853197) (lf 1103496268921569316) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 101166076182564) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 1026930672914726952) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 981901274113589332) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307766132901) (lf 1103496271471706186) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178841) (lf 999910174259609674) (lf 3178841) (lf 3178841))) (node (node (lf 10335977612) (lf 8043735273822407524396) (lf 10335977612) (lf 10335977612)) (node (lf 99739700883462732043010058) (lf 1117019159881777254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 792708305905909768) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060024331)) (node (node (lf 26940786663461) (lf 119853881704500) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 1130507970007253012) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 6125057704176870785044) (lf 2105595) (lf 2105595)) (lf 14630469643)))) (node (node (node (node (lf 1597573) (lf 1032203) (lf 1597573) (lf 1597573)) (node (lf 12483674274) (lf 136347898544180) (lf 12483674274) (lf 12483674274)) (node (lf 14832803989) (lf 137999044313114) (lf 14832803989) (lf 14832803989)) (node (lf 3195139) (lf 747680007421476886) (lf 3195139) (lf 3195139))) (node (node (lf 253963) (lf 123155503644696) (lf 253963) (lf 253963)) (node (lf 12416606359) (lf 9150593976835685220424) (lf 12416606359) (lf 12416606359)) (node (lf 123710025195679) (lf 1130534359494672422) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 1044936279760633894) (lf 3375413) (lf 3375413))) (node (node (lf 10268893331) (lf 1026943867054456872) (lf 10268893331) (lf 10268893331)) (node (lf 15369609411) (lf 14228111444) (lf 15369609411) (lf 15369609411)) (node (lf 66527500755045) (lf 630578719320277000) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 14832771277) (lf 1130500272620437512) (lf 14832771277) (lf 14832771277)) (node (lf 679987) (lf 1044909887320686600) (lf 679987) (lf 679987)) (lf 112159246352424))) (node (node (node (lf 11074084997) (lf 9150359763266782461976) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 981886980462428218) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 134701985955872) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 101166210138144) (lf 3244301) (lf 3244301))) (node (node (lf 1187857) (lf 918828887084204072) (lf 1187857) (lf 1187857)) (node (lf 136902151184537) (lf 954875279644983372) (lf 136902151184537) (lf 136902151184537)) (node (lf 141302345490641) (lf 16443179078) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 1071957878195994672) (lf 3375425) (lf 3375425))) (node (node (lf 48929945329673) (lf 864785690750517292) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026937276964814980) (lf 1117012562409242714) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1117020816129425608) (lf 6493929528659879837704) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309935)) (node (node (lf 15235063971) (lf 12885426228) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 8559955859918876213260) (lf 958517) (lf 958517)) (lf 94566456066059))) (node (node (node (lf 1122313) (lf 864774698452910104) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 8265123235300205346880) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231))) (node (node (lf 14027202705) (lf 918836583665713192) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719620923834398) (lf 126457528238156) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007331) (lf 1103509464806129726) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 127555697705048) (lf 3490125) (lf 3490125))) (node (node (lf 10404224882845061103626) (lf 7822320301741961707564) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933703852041) (lf 1117015861346893920) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 7674584199774221926408) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 125355399856260) (lf 112158642372660) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085573321) (lf 137998105100300) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905574121656) (lf 909804096448970764) (lf 136905574121656) (lf 136905574121656)) (lf 1008918473160097803))) (node (node (node (lf 221195) (lf 8265096191712208519192) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 7822338331533634011208) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 1130525563267301412) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 1044925280483328036) (lf 3162407) (lf 3162407))) (node (node (lf 46732801155093) (lf 1026932871938015272) (lf 46732801155093) (lf 46732801155093)) (node (lf 141300197695665) (lf 8412724220483030745172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 1044949469739286608) (lf 3359067) (lf 3359067))) (node (node (lf 14765162636) (lf 116559775957036) (lf 14765162636) (lf 14765162636)) (node (lf 981897982156300482) (lf 16644030584) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407076245678) (lf 8781442887394336833544) (lf 131407076245678) (lf 131407076245678)) (lf 83565568262155)) (node (node (lf 57727649128487) (lf 1026943867054456884) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916691) (lf 137998642118676) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 7674593213570546450452) (lf 2105581) (lf 2105581)) (lf 123152416636939))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (node (lf 57727649128457) (lf 15301640244) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936815324) (lf 999880487445659668) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 81000834017446539126980612) (lf 9150539907251877609496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 954873079279550536) (lf 1466531) (lf 1466531)) (node (lf 69825498701915) (lf 1130500274633703462) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 828759099599880230) (lf 3457321) (lf 3457321))) (node (node (lf 14295408787) (lf 1008922871206674472) (lf 14295408787) (lf 14295408787)) (node (lf 140750441873584) (lf 1008922873220038740) (lf 140750441873584) (lf 140750441873584)) (node (lf 108203214782563847118798918) (lf 1130534361910591562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291)) (node (node (lf 6375612447) (lf 8486484153190006341676) (lf 6375612447) (lf 6375612447)) (node (lf 119860593516738) (lf 1130484879457419272) (lf 119860593516738) (lf 119860593516738)) (node (lf 958563) (lf 1071957875511640072) (lf 958563) (lf 958563)) (lf 954846689523597323))) (node (node (node (lf 1597587) (lf 1026904284635398168) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786243596) (lf 8412634134196832010298) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1720470) (lf 1130507970409906202) (lf 1720470) (lf 1720470)) (node (lf 3449251) (lf 936831191234428950) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (node (lf 12819259543) (lf 126457259802696) (lf 12819259543) (lf 12819259543)) (node (lf 1008928926708908190) (lf 134701986136112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 999890383050162214) (lf 3522869) (lf 3522869))) (node (node (lf 1237139) (lf 125351439925288) (lf 1237139) (lf 1237139)) (node (lf 15369674953) (lf 123159932829786) (lf 15369674953) (lf 15369674953)) (node (lf 57731273269289) (lf 6051198663690790535176) (lf 57731273269289) (lf 57731273269289)) (lf 3539301)) (node (node (lf 10625612834976808763408) (lf 1035922480751755308) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8707854109071898132620) (lf 134699301781512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 666609712812425228) (lf 2007219) (lf 2007219)) (lf 136348502523944))) (node (node (node (lf 11074183301) (lf 981868287690702872) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1026922976736215098) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189259) (lf 16442245152) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 114361557975072) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 11543085096) (lf 2214731785) (lf 2214731785)) (node (lf 1414197357364863002) (lf 9150566957436944203852) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 140752589668560) (lf 16443179096) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 936845485422542896) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462613) (lf 1008900880973856812) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736542807803314182) (lf 1026943867457142880) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080077512) (lf 738665108095631368) (lf 136355080077512) (lf 136355080077512)) (lf 3375481)) (node (node (lf 1859747) (lf 109958276907060) (lf 1859747) (lf 1859747)) (node (lf 16040714443) (lf 1130488178260787212) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 8781343810401557757964) (lf 8121147495) (lf 8121147495)) (lf 8456142859))) (node (node (node (lf 79791760605864921497911300) (lf 8412616101106624823320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 981890280339488832) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869909) (lf 138001058660388) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 8781397866791225835556) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 1035930175722176552) (lf 1812127763) (lf 1812127763)) (node (lf 12953575583) (lf 112158642618444) (lf 12953575583) (lf 12953575583)) (node (lf 13134604255219359170596) (lf 138002668585030) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342673) (lf 1044939574134636606) (lf 3342673) (lf 3342673))) (node (node (lf 12550627475) (lf 8043699245025388494892) (lf 12550627475) (lf 12550627475)) (node (lf 14027399305) (lf 125352782151780) (lf 14027399305) (lf 14027399305)) (node (lf 15906480301) (lf 828753600028393480) (lf 15906480301) (lf 15906480301)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 116555346772020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322191048) (lf 1130485979774369812) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 675621310113693716) (lf 1007675) (lf 1007675)) (lf 1026937269984591883)))) (node (node (node (node (lf 286739) (lf 126452293746699) (lf 286739) (lf 286739)) (node (lf 12550791341) (lf 1117019159478976564) (lf 12550791341) (lf 12550791341)) (node (lf 12544308438262711230546) (lf 1130500273559961622) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 14093884496544902398014) (lf 936831191234117654) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11610988677) (lf 981868288764755992) (lf 11610988677) (lf 11610988677)) (node (lf 1387172460461703204) (lf 8265123239698251857992) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451359) (lf 1130507971215212582) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457325) (lf 8781442903887011250214) (lf 3457325) (lf 3457325))) (node (node (lf 14295408773) (lf 1008926169741606952) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 1035944469642133588) (lf 1728707) (lf 1728707)) (node (lf 131407143526567) (lf 1130534362313244752) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 4228112407) (lf 981879285223211052) (lf 4228112407) (lf 4228112407)) (node (lf 12249124504285802504266) (lf 134699301470216) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 974931) (lf 74772696842248) (lf 974931) (lf 974931)) (lf 83569997447179))) (node (node (node (lf 872488965) (lf 7379472332187444281368) (lf 872488965) (lf 872488965)) (node (lf 11611185293) (lf 918836587021303866) (lf 11611185293) (lf 11611185293)) (node (lf 66526963769429) (lf 137999044771866) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 8560226081394077073430) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 83571340296216) (lf 1302663) (lf 1302663)) (node (lf 104465954128022) (lf 1117002667207360584) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332689952801) (lf 1103496269726875696) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 936839987864404006) (lf 3506491) (lf 3506491))) (node (node (lf 13745439023113) (lf 126450951569448) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295867525) (lf 1026940568922259546) (lf 14295867525) (lf 14295867525)) (node (lf 66527500509225) (lf 7674512142180183867400) (lf 66527500509225) (lf 66527500509225)) (lf 3359083)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 1130517864806744072) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795)) (lf 837764092583575563))) (node (node (node (lf 73735) (lf 10200973336) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 102263037968442) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357895706) (lf 138002668584992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227925) (lf 114354578571296) (lf 3227925) (lf 3227925))) (node (node (lf 5436088337) (lf 116553870114856) (lf 5436088337) (lf 5436088337)) (node (lf 1126004372998078618) (lf 1008918473831350348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 134702925660222) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 114361557975110) (lf 3227975) (lf 3227975))) (node (node (lf 84122707067016) (lf 94566456131628) (lf 84122707067016) (lf 84122707067016)) (node (lf 48933703852103) (lf 9150621011627589025888) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355992209000642732106) (lf 74771488571400) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3473785)) (node (node (lf 55528894308389) (lf 954875276826345524) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388905489) (lf 1130494775330652172) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693419988264583272) (lf 7453232280287582666764) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12885426187))) (node (node (node (lf 110511187435657) (lf 900803496814116888) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820749) (lf 137999715713060) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 792723700276658212) (lf 3178785) (lf 3178785))) (node (node (lf 14161191059) (lf 1026926274868150312) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 8265123246295321624660) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 138003608223814) (lf 15906676963) (lf 15906676963)) (node (lf 3473749) (lf 1044949469739221062) (lf 3473749) (lf 3473749))) (node (node (lf 10403094669) (lf 112161729380396) (lf 10403094669) (lf 10403094669)) (node (lf 1663051) (lf 126452293779558) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 8560036922513145774088) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 15503515811) (lf 1008926169741606964) (lf 15503515811) (lf 15503515811)) (node (lf 1008921229322158224) (lf 1130494775867523092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007709) (lf 81368558338068) (lf 1007709) (lf 1007709)) (lf 116556688949259)))) (node (node (node (node (lf 1106053) (lf 16643981319) (lf 1106053) (lf 1106053)) (node (lf 11678351522) (lf 8456585268) (lf 11678351522) (lf 11678351522)) (node (lf 12544308438262711230484) (lf 1130514567211335702) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 141303889002688) (lf 6494001593950499291158) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 253969) (lf 8412724187497681911832) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 8486511190180933402696) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12913288357382577569822) (lf 134701315194918) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 936849888703545382) (lf 3244337) (lf 3244337))) (node (node (lf 10256524826167014998022) (lf 14630469672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14295834819) (lf 1117009263874359380) (lf 14295834819) (lf 14295834819)) (node (lf 130857454854310) (lf 1103512766159634536) (lf 130857454854310) (lf 130857454854310)) (lf 3490145)) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 121510062301387) (lf 1103473177297993736) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007667) (lf 936823495189987336) (lf 1007667) (lf 1007667)) (lf 83571944439832))) (node (node (node (lf 2483134469) (lf 8486276976612030644248) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 116560715481146) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426865689) (lf 134701180551200) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 792723697592205344) (lf 3326217) (lf 3326217))) (node (node (lf 1695903) (lf 94561490010152) (lf 1695903) (lf 1695903)) (node (lf 12953526425) (lf 954875278302806092) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600452128) (lf 1103509463866605616) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277119) (lf 101166881488944) (lf 3277119) (lf 3277119))) (node (node (lf 48929945346057) (lf 16643981352) (lf 48929945346057) (lf 48929945346057)) (node (lf 954875284611940484) (lf 9150621008329054142554) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 128108608659657) (lf 675614713043927048) (lf 128108608659657) (lf 128108608659657)) (lf 3506539)) (node (node (lf 11208532131) (lf 12482723892) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 1103509461182251016) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 7674512144379207122956) (lf 991349) (lf 991349)) (lf 1008900880973791243))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (node (lf 1958063) (lf 8412634137495366893632) (lf 1958063) (lf 1958063)) (node (lf 122610245001371) (lf 134705744511008) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 1044949469739221024) (lf 3227927) (lf 3227927))) (node (node (lf 14026940557) (lf 426024) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956063) (lf 1026932872340865100) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 134702925807678) (lf 15369789635) (lf 15369789635)) (node (lf 3408201) (lf 114361558040656) (lf 3408201) (lf 3408201))) (node (node (lf 101165338624136) (lf 102266124582956) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933166964745) (lf 123153758896224) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 6493992579054663139336) (lf 7315742821) (lf 7315742821)) (lf 3219847)) (node (node (lf 125905692565637) (lf 112157300195380) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396644407632502259728) (lf 138001058463756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754200461544) (lf 7453340366678639755276) (lf 140754200461544) (lf 140754200461544)) (lf 13422878792))) (node (node (node (lf 900803497552822404) (lf 112160387203096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318457409680) (lf 1116998268758081600) (lf 97318457409680) (lf 97318457409680)) (node (lf 1810651) (lf 1130517866685792292) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 936849888569327652) (lf 3326241) (lf 3326241))) (node (node (lf 14161240211) (lf 13422362664) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 119860995244116) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638241445) (lf 1130517869235929162) (lf 15638241445) (lf 15638241445)) (node (lf 3227993) (lf 1044946171204403274) (lf 3227993) (lf 3227993))) (node (node (lf 14765211796) (lf 8265096202707324796972) (lf 14765211796) (lf 14765211796)) (node (lf 113813212455107) (lf 16643981418) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 7674638242969750470664) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 105562176487435)) (node (node (lf 22542605918217) (lf 14630469684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 134700107087892) (lf 1745107) (lf 1745107)) (node (lf 2056429) (lf 6493992585651732906004) (lf 2056429) (lf 2056429)) (lf 1117012563415990362)))) (node (node (node (node (lf 1204359) (lf 774702701744554008) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 1130493676758532122) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 792716002487304214) (lf 3252619) (lf 3252619))) (node (node (lf 385055) (lf 9150593950447406153752) (lf 385055) (lf 385055)) (node (lf 12819308711) (lf 1008916276150272072) (lf 12819308711) (lf 12819308711)) (node (lf 15101321423) (lf 134702523875376) (lf 15101321423) (lf 15101321423)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797))) (node (node (lf 10268893331) (lf 123152416636968) (lf 10268893331) (lf 10268893331)) (node (lf 15369674947) (lf 1117009264277127252) (lf 15369674947) (lf 15369674947)) (node (lf 57731273498697) (lf 7453115184498247565320) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 14966841503) (lf 9150611975841031946284) (lf 14966841503) (lf 14966841503)) (node (lf 15906513101) (lf 134702523547656) (lf 15906513101) (lf 15906513101)) (node (lf 111830139851395718072385586) (lf 1071931485487562760) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154362794024))) (node (node (node (lf 1122437) (lf 774702707247513624) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 138000520839200) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326221) (lf 91264163037216) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 954857684640038952) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261784) (lf 8265123241897275113548) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564942032) (lf 16845832262) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 936845484885590064) (lf 3408193) (lf 3408193))) (node (node (lf 48930482233353) (lf 900814488306352172) (lf 48930482233353) (lf 48930482233353)) (node (lf 1026937276964864132) (lf 119855224012890) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 136355080093924) (lf 828744803935240200) (lf 136355080093924) (lf 136355080093924)) (lf 3482023)) (node (node (lf 1368227) (lf 918844280247222324) (lf 1368227) (lf 1368227)) (node (lf 14027448523) (lf 666609718516678668) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 8781316788803793485836) (lf 2040053) (lf 2040053)) (lf 105557411659787))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 8412697187890150195264) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029609626) (lf 1103478676735262756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 828753601907441700) (lf 3408153) (lf 3408153))) (node (node (lf 936845489248239752) (lf 954865381221548072) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953575611) (lf 9150621000632472748108) (lf 12953575611) (lf 12953575611)) (node (lf 1035953273856082082) (lf 1130531062570352702) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 130854232637528) (lf 3178833) (lf 3178833))) (node (node (lf 10404368998033136959498) (lf 8265042159511796252716) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57729796874249) (lf 126459138850916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 738665111585325064) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 981901273039798324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556937) (lf 1103492968776024076) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056315) (lf 8191264172823892541452) (lf 2056315) (lf 2056315)) (lf 13690830855))) (node (node (node (lf 614411) (lf 8412670144302153367576) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 112163608428616) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 1103509463061299236) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 936838888352776228) (lf 3227943) (lf 3227943))) (node (node (lf 46732801122309) (lf 112157300195368) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115624272048) (lf 8486511196778003169364) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616135) (lf 1103509465611436106) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 1044957166320730200) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 9150539918246993887276) (lf 1302559) (lf 1302559)) (node (lf 981897982156300482) (lf 137999045009434) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040706222) (lf 101164197134344) (lf 16040706222) (lf 16040706222)) (lf 774702707851493400)) (node (node (lf 57727112241161) (lf 15033172020) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794259) (lf 1103509461987557396) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 936849887495585812) (lf 2105565) (lf 2105565)) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p33742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d463550858b8a173a841c5e90bd605b42fc8025003203ac0ec823302f940268048c868dff1d7437f474b8e9a1d2a840cc271f7a304a83fcfbd18491bae3ae86eaa0fb16f413f8290a0f717ac526507985f2309283bc27f051d41d666983b719c141ce2f5821b0432009405a8fa08c4b18942f94fbd832a3ef2838c02f00622f640b78bf4a0df04cc0978beaa0db0974835c3c30afd1d9e3b487671f293ea60548fa89e633cc45c65069879215fa833c3c3017541961e484a6a0c7080462e506184ba15fa82fc0eb1fa941762f5905ca09316f4824505d856e0bb282dc0b70afd412613f9048a0b30a847ce505781a601c21ccc3bb07620ea41cc867c9feb09542f5821d035e3fd282ac7450cfd414e0978114a0a307d40fd8b94a08b0524038503f8ce618c63a28630a04b014c0fd903ea0130a847ff9025208a302c8048183187540962f5807d1842065c8125045819a30ea804cfff181641147cf904b04864022827c051022d413609981a6a0970eec648500980a24022822c0e101ce4112824c28f1efe0b12823c7690d5141167ea8c20873317a41c18bdd0732339a821c0cd01922e42820c5bd051e3e4c2e7503f8062018a81ecc930a0a339231dc7570c753ede7db8268a07714146144fa39f46183a81cc5b71f463e52315c62b0ece1a8230fc0a50c8a187c33f81eaa06f19043aa8638a00b17e401c803b02f5186e017862100ce079c31680130c361b2c1a24fcb877e3f2a33ec3b707763392311c6d5014a188c32546218cfa1a0c30d86210c5a1b4c80250358c8a0292819c0a50c82191430d861f0c5a1b3c802d00500cd40c63a286cea05f1a0c38786d2a05b014c02a8c90a05732a4814c505204d3f2e2f48fcaa04f0c2c1a550259f42408e12a9021804a087280fc0530bd607940d7901d84aa087280dc3bb1951406645388b3202f15b4455501580c6000c08a4f45807a3d12809c0d10762401a34ac08304ce18ec3ab8694a0230efc05d500ba0160292807c7450cad403653d8a750ada29ca805c6570e8a1912804c0a50c8a187c32b811aa00f0294324826b0d37188434d5005800e0d12801c7550ca540060e7894a9f6b02947da862c9fff09647fe466b8e7619aa7fec5eb037e08727fdcfe50cdd3fe60a484269fef0bbc7af4ff5847e014c7e4cfc901493f3e7e7867c9fe7062408a4ff184b20ac27afc2671ebe07927f7c7550cf93fb602b80709fd7065c0bc4fe98eae19a27f3c1b904393f963aa86ca9fc70294322861f0d9e0d0a7f0c66f03513f267e486489f5317d42f58fa89fbf069c0528fb50cdd3f762d6805900b60ac27edc0a51fb319147ebc61f0cae045a7eac1971f413f4e08a80631fa3194c7e7c7550c5919363ab864c9f9b17ac0f04fcb87320e0a7e4c1e51f8f18843414fc5833e066c2154fc38ed61cc63ae87309f83035413b4fbf8d06029431086489f7b17ac2f48fba83c3095410c41db83b6006c0f04fbb81e205b27dcc2671f6f02943498fb58eaa19027d9c0d104ce1a4c30d8641014a0eb46794fb1894e3ebe25481aa9f5b0ee46794fab8b56109203bc05700ed3ea605580d9060e0bb27d3c5c50c1a3c242e64fa5803a00a40ec4f2f807e3cba7d1c7670c561d663ac85f29f3f3e7c7ce4fa18bd617a40b64f0b8b8a3c2a7cfc2a119993e762d584269f370adc0928287055d3dfe7bf86a88bb7170c2ed41c18382070c2da46298b7e14e42eb45d188221bc42e886290ea13e6609282b09f2f171c29185cc9f2b17143504f779eee1aa27c9c7490d3f1d7434f4f858be612dc7c2875a9f2316fc30982b90bb53e3e38b86290d8a0bd27c6cf5100553e2e0d282f49f1312cc7c3c6eb1f0b1d743894f838b860fdc240810b083d1a862f0860e8c4f1a8417a86270d813e063b38f7f8ed21a727bec2911ea717cc7a986a09ef716dc2e847438e86167a376c74d0dd9198e31486629ef31c1438c86ae8dfb1da437e4f778ed21d1a7bac5eb059e0a2c10b4f738e9a1a827b8c4831edf02340bc4f6d84aa08527b5c253042d1c5625983f18e961d3438a43e787ce02b41f84f698032009c19b4f67859e06e47b2c255042d3d767ae8d9706a2363a7aecf5d1b320d546c64f638c22151a7b0c2691ebf19f43aa86928d671d543594f5d86b60d3c6c84f5b8da2196639d86589eb302cc0154f578b7213ac7aac5f30e423d4e3a6875e9ea306ec0de85b49e9f0f141c34f4d879202ea7a5c47b074d3d262d784249e8f121c25b47098eaa1c227a2c05706d601d27a1c5bf0bb53d061e083ee9e7f015c06c80749e7b015c1b480749e771d5436f4f3984a2160279bc5f50bf2132279ac4bd0976181a799c3c107de02a42534f31975a11245da4f2b861a3caa797c05701b60d9c03a4f2d80ae036c1b380729e570e541df837e9e0b17cc179875b0eba1afa312c75f0c4e1a843ad86250e923c12794c4830c0d3c9e23485e506e215642258f258be61bf43b487589e47095c10c454f8bca15641b8854e9e4316dc2e784e51e3f1d2438fc75d0e3d3c762f284690ac23c6e11185f30d1e1cfc3b04f1988f6181a78bc5e508d20dc42284f1588ca1132789c0ef1e2303dc0bb4f0f87ba0f9405d4f0d8b6e17142f085150a32146c2b58f0b8b9e1834784c7471e0f1da43b343fb87f60ff40154f058ba216441474f038ab624ca2e6c5b70b99) (ReplayFast.packedGroup 6 0x438e01780868c930294324870f0e7a15da870c0ad04f13eb606483b31f5943761d5804f0616437286fc04f21bb0d4c1a24cc985f2332286dc4fd0af542fe85f80a4a1b31b7c1ea50d7809e0d4c1a450d5804602ea869c3c70afd43462f58257043a00a42f483c7070d430e02785eb19ee183c12b80cb2185433e11e857ea19b0f0c863c2570afd430e10e8353192606e41228c73014a07dc01990bf8c8a18c4033464b8c96029285bc04f0266045a81dc0a9016a09da24bc60f092d40ce2fc81789e7712bc79d4fc98c621b8a7d6c20706b23eae02790329a2b188c1a446b7814a191c39d86b705b52fa60998be898fb02040bc467d8cfa33cc1d98d068fa319040524497816e02d42bf8fab0336125c2ecc5d9048e092464745d9993a09146704497a18e430c2ec817f016a013c2f58497193a30d462c8d151f5a01f405286410eaa18b410e81b9190642f409f8d12892f431c861849719361764618807d02fe02dc05a804f0bd217ac10e8029035e06e41c38c7d19fa07dc1db8fbf0a0a33ba24bd0c71f56066c2f485f5092e0c143e890cd1f9230ec6478c93190e182481d4fc9816a42dc7e481fb03ee3f9a81dc2f10892299a7e4c3bd02fe013c03e8fc88fa317d47d5819b060a0ef42ec817f1842309c60e8c230c1207ec17887d1217d125e1de90c70bb2125c61085d902fe02d402785eb043a41e47e281af178e307c03d81f720763efa24bc3bd218e05fc027807d014a4334323873b0e1a19043aa86391f56066c05a85eb219e182424b8449043241e410f90b517c1433e03e80b50bd6086483c821f216a2f6224bc17f092d433605b90cb8bd243261868386a18f02d406380c9017e30fc83c8bc89f57430c7d54fbf9f7e079a862c01102bd430e2d6819f2183067415a50bf848e013c06480a50c821d54349826ca17b013c0fb803300c542ee05b90b9816a15fa85bc0b50bd606bc10e50b5805e020a859c133018e07ec11f800ea1633f1464150af81062f3a856c02f00622f3c0b78beea15712bc1eb50a982fe02a405a860905ba0bbc13c50a7816e02d47e9c50d0b05003e02790150e1e1a0c0f2800f000a3f4a80ac04f0c6a196c80a50a5877a3eb284ec04f0266046284cc73b0d6d424605480b504f142261da80a49fcf17ac7f38c629f8b06e47e2466d831601f433650858d761b52841c2f904f141e62f5822b043141be128857e8cdb0b6c0ae86b90e1e19b281bd03701494176021822f1ffb06e40ec4fd78c86029279dc0a507ae3cec3204fc58bd608a410d4c67a07e069a619c2f9056930be14f8304980b013c05f808300ca1aa6318863c8b4317ac0cb8295849e0bb20a6c5b72109017614a8fbd00ba16b42d0814d0d52065c12a905c98073e84075817c97d7098c17b48af808e010c0be48ad85a60bca42ec24b04391aa615a860f8bd6425a2efc0fb029d05367de85ad029a417c15745a1852a16842eccfbd03323eaa2d0c60f0b420ae4177804f00ba0a547de89330b5a177c2f58fa101c203ac2ec88af10aa2134456827f10ba2fa45f58c05022a300c82186a9187d30160c8818f1f2a0b143b586ab8eba1aaa601c03104fe16f402786530eaa18b4032852f210a1d243ae86ab05912fa602780c703063f5a5f3d00f0ce5217630785a1052a176442685eb10aa3ef449985df0bea2174607830504020b44824485d852a3ef42d686a985f20ad41268ffc8bb33e840758fbd0bb1168630782951f7a17e42d685f5060e0abc82f8197210605f42d085d9a0de2f9c09c8c048b4303542d682951f7a0abc7ee824f056224cc7ea802503e6009c00c85eb0b420b442ef85f5115e2154426827f058a1aa43b4874710ba22b42ec85390a6a09dc049833890bb16f4842820518cd183e14a893317d23f1442e860f05e6080484e884c8c1f17a444785eb10aa22bc2fc85df0bea1afc363875d0d921aac3b882c50b22183c24284870986226a5f4c05d1f7a3062521c0a904f10a5649985f5052a308c5218c1d17d22e340fd8c2518420a7c1518c27060a300c0998fc497d3290c84c8be90bf2015c01d905702f12dfe1518426948724cc84c8be9052a308c5218b8d0402081c0fd8c1f1866308402381b709ee0772521c14b18490a5684c8be90b560a5402b803b01b201c40a28426852b2e345219079148616b414a8c03055e0adc60e813311550a56521909917d24224848824d052a307409f8c2e852b17ac42a88af21322dfc49985ad055a308415c81f703fe22b4426908504fe3e4c14a5091926617e48528c2103ee307c0bc80d5212142961518c24a1371b9c31fc6bb0c7d3f162f5909a9487290c2f585ab049e3f141764a43a14a30cc4998c271486428c61081f7183e29a627b822903b5290e61785f90bea17ac06e8c2d183a13242588a4316ae0b4c53450a5a1322fa4499820503fe307c6108047036e08a40ec50a3849a09e2850c0fb02ed427e3a586c0a13b177c2f588af10aa21741699048a13722bc42a82d310b9426607d85f902ed425e0df825304394256021817aa1273ef47d55091846609da847c5cf211b17cc3a4875d0eb53f5e0d38fd70ce51a1e39f868698a716ac2114c1998a63062845c73b0c8d314e6298c05027e2e2a629c137026a2e4260ccc1918a604cc5d950898bea051c18145d18b6e0fd421b84670ba10fc61f884b4a10f)) (q (ReplayFast.packedGroup 6 0x1d5431683c9078a056c6378ce51a2a33dc1ba4c6f80fa062c02780a50c8a1d1436790b10a0a3f147d590dd03ee31ca31fc63f18de334281ec3af19dd31be637863f02b641bc2f48cef19e618245a14c6f8c7e334431f804f02b640f40ad85e919de324467986091f8a31bc0fb891aa07b062c1d480b900fa17ac1e38ce51922091405286410c861d543ab86390db22f7668a8375000e41e410c8bdd043e021a68ac38d20f22f7267bc04f000e019c0fb8fc518dd18fe03e804f075a0d4c31f906f0bb2345466d818d19ed345631f906f0bb20d4c1d6807d009e062c67bc0a50c8a1d143678cd986860d24184830b225240f4683463f86a60eb403e804f0c7e336c647818d19b233842ec85051a29336605c83ad02b601f41e38cd306161b545ecd0db21b91b5636687570db20dd41c68669a0f22f6231fc3ad00fa013c0c5863f0bb2029432287450d9e190c3ab866903160d4c1d6815b00fa013c86283428c7f0f1c0c580b906a60eb403e804f0bd6239c052824521860c2c83c821906862f3c10f86d5071a18fc87148e7809e19143a286cf0686062c03e830b2185056e24b85eb18a633dc0ad80bd018e03240658c45187e093c1768c4f05f20f04892415b82b6239c2d58427054232fa63ed06119c128be2f48f37094d239e0ad8cf719a1056e5178cf700fa013c63e815b21e633847ff83bb194a3364622824306ae060409f837d814a190432287550e8a18b43678065000e0d0a0adcc7d145e33dc03e804f0b5217ac1be8ce10a320eec64c8bc90d9e1d1432280a50302056c61f8c3b0a0a07ec473437d945e0df486790f1076633dc0ac85f90afe097466a8fcb19a543c65178cf721e20d5c8308cd8a1e331f4517807d009e43c405286410c8a1d543a2862d0d9e0d0c1848007061644a40338cad03f6324a878ccf7030215fc12e8c4486fb183c1a983ad18fa17a46298497145e129c2548cf700fa013c8638ce1179243c40ad80a522360df2878d0f1224131f63078c7ca1d3093c8744c7d99ee28bc8378ce1077601f424b911f224e013c64c86cf0e8a1914052818102b217e463e911299330eec0278c9906120c2c894903d221a0d22894c5e9070d449e2f5823d048e17641768c9505f20374892cfdd017532661dd804f06860d2c1ab85051931447e67b8a2f20de338488f9125009e28bc62985e9092e129c2548cf720de33841a99120a24b17a42f5903d22470e1c014885ca2430eec873834886fb0eec2f486410c8a1d543a286df0d9e0f4c1a1834907120c241be903ca23f0d4c67b8a2f20de33841dd85e918a6125c25384a9009e0c2c1a190e78d961d5436f83d6945f33dc62985a9079233845178cd121ce32a47ff8c910a3207ec88ec931126615b449c50e7892e02e42f58cf721ce28be67b8c53079233841e085a9145e335488e8cb11ffe325428c850503f624c288ec497017217ac67b8c53078228bc66a82ed05f2331288dc6450e8a1b3c884c353009e442288cc0a50c8a1d14367835322130c2c1a14a2f8c1e314c1e48a2f19ee33841e283a9017216a42f585190432087c876815b21e243fe2f58a4aa1db2f2403e804f21da32b464981fb1f6d2f261218247190d28be3078cf718a60f2467083c5078216a428c90ff221228bc83c911b03022f22517c5f90bee02041c683a7145d44262f59108945f17ac5158a2f0ada28a287fc3a900fa056c88c90ff20f2446e67b8c53079233841d48bcd179d446667b8c53079233841e283a919262f361238bcca1ff00bc185838d010a18f43a286cf21fd445e1e08ce699ef33dc06380bf0192444c61f511580b6093405d5113a0f22f22888c5e921d5443e81f81aca21b0d5c67d510b817209da884d03d1495441e1e490f2a2070f041e48d0ea1ff013c87f4cf798a617a467b90eb878a43227e5cfcb02f133de6298cf70cfa183c87550ff86a60d0a875d0ff0492062c5e69103031601f46488249009e029432287450cfe19043aa86930492013c2f58ca903f643ac1248268a20b07ec1345103849201f40c5804f014a19143a2867f0d9e43b4649903d195a07ec0f38013069543b603e804f014a19143a286cf061642bc8768342a20319043aa862d009e17ac10e81b918ba00cc100806721db0d5c64c50af8616013c05286450e8a1b3c8764bcd80fa013c05285eb04963f1483c8219043a087c0d78bcd0c821d5431c807d18de2f740198082979b01f402780a50c821d5431c8bcd006642bc85ac04f0a0a07dc7df4bcd8c821d5431c807d216a2f3287fcc5319ee341c33e860f05a217640c5807d009e029432287450d9e33cc87cc30b21f2344e1ab8d12a1f3013c1a150b18c8a1d1433f860f193a0b442ec804f216207dc0d881e499ef0f2467b90f384b615fa67bd0f321fa43e467b8ce5075643346734cf787660eb48668cf6a1fb09041228c86a1f343cc1e4818b00fa013c05286450e8a1b3c33f90f921ee43ee02785eb192232a412b821d03f606bc0f350f98792013c861830b069643de27e90f584ae160a861d0cd218543ce1e4906ea1e317ac529856d149943be1c2838907a941e612590789993125c2f5824f19920bb2814c0a50c8a1d143679028a1db14141a550eb843e086c0d781e4a1d343946275009a012322a873ccd105da0be465f50e58bd20efc06e90d5a1aa0e1a670cf9f19c1) (q (ReplayFast.packedGroup 6 0x56c24b85f90bd217ac1288bdd18b21b646138cd502da007c0758c5502b6420461385e90bd6125c0b680eb17ea04bc838804f07520f1c6698cd10616312236cc2510afe2f740ad85ab079231bc36c891b923630b2637c25117ad246e7de842a8db3183c1e382511236094424b85e90bd624540ad83c912260ea45ee8c5904a2308412286d898bb05b400f80eb18ab315405d4c59818e032c6274c5581aa05f2624c3531892019260dcfe50c592f761e1906e97b3056c24b85e90bd624546134bd782b6125c2f485eb16732454614491b82b6125c2f485eb18562456810816c9227063c0c98c1b1f7a30c236cd0db0c87013c03f862321b9056e0ad80c9018e30fc0ad80bf018e444a31fc0c9018e30fa0c6c3c918a5056e0ad863f0c86063436c8f9f1ffe239c82581fb12250636321818d0c7e056c36c88e7122a23b62f485f519c2183c64e830518b207ec17888ec922b0eec68748e7a03632ea36cc6430d970ea486346438c7e056c36586d911ce3e7c7ff8643122717a42d4891b122a15b428c891291cf1b2c0c686d904ba41b424b85eb05da0bbc027860f1f9a087464a821f035e07ec11f8f5e8db3183c36c8cd10db2324436c8b3900fa013c47385d9014a19043aa86930d96056c2f481fb0c3e33cc48d85e90bd615b451e82d304d91b664738b3900fa013c2ec80a50c8a1d1436786cb0db2327464c80b922011b664738b390bb21b642d4851902b62f2403e804f014a19143a286cf19b11b664738b390bb21b2c2f580b90db2087259cc18b03023112473d0cd0d9606342f58c9519aa091412b821d03161b660d788e68d9718fc0ad86cb0db232a47ff8c87197617a42d485050a32244c0fb82551fcd1b6636582d1031a18fc658856b078631f2365c63f195218fc652818b00fa013c3658cbb0492029432287450d9e06340ad860f197632c459c83c119311b2e0c6863f219a32c20c6c6d90319190e0fd9008831b183c0c686cb02b6190a473c07d009e029432287450cfe07ec0f246438b522f5c679418d8d96190c0c6829f197d063631f8ca920c201f41e48c9119de07ec0c68ff48c87183c36590c70c7e01f402780b90792190c6488cd1048a029432287450cfe436c87d46cb82b616a447386cb1ffe3e7c5ebc51917911b2e30788e70d96056c03e804f0b52176428c8bd917ae02925ecc6450e8a1b3c5ee4b398b5214642f48ca5190e32ec65a86090a0a2ce2473d0c70d97183c0ad85a90d9614644738bd7831633845e4c5e916862cec2b68b3491cf18fc36588e70bb22f247cf48e78c7e02e42f586cb0432087410f802900fa013c05286410c8a1d543a286df0d9e239c87690f91a0d239e1a985e921dd1b2e05c863f092e013c2f583c90d96027c0c68643193632d417681fb05de02e42f5821d043206bc10f8f5e8d9717ac05c88e7078e0d4c31f807d009e08740dc8bd718aa08fc6498c5d00660804033862d0eaa1b2c5ec4c55817218fc0278c87195a3f9c185803303ee019c624c62d0eaa1b2c1a14bd7817217ac24b82ed05de086410f83c7009e029432287450d9e19fc5eb857b1f7213f40fd90dd19252f5e05c8c871fce07dc80f48e7878e02e41a9863f00fa013c2f5821d0372239c6478ca518d608fc0fd8033217d239e1a9863f00fa013c87e88e701491b661d483ad0756432c672463f8c1e18fa321c18b031a336a31fc4970c7e190c1d486d920de093c7cf83bb19ce439433e46d987520f2c1d68a2f2079190e36c86430c7e17ac127849705da0be47ee8cc501ba02ea36cc6430c7e125c0ad85f90bd217d41e58a2f098a1b6461d8c9b179b12bc59346d98db2093c1688bcd0afe33825e6cbd70796125c12785eb05da0bbc2fc85f5098a2f346644bd7892e093c2f582ed05f2310a5e6c07d009e091c05286410eaa1b7c337815b0bd212bc5958b25035a15b430f80612155190e31f8497049e17ac17682f90c86060462146438c8618fc7cf85eb049e125c17682f9179a322a321c4970c7e093c2f582ed05f20f0c662863f0bd6093c24b82ed05f2190c65f46d9831a060462a46438c7e0f1c2f5824f092e0bb417c90db19820c2c86e85eb049e125c17682f902b601f436687570db20dd41c6907917ad18fe624815b0c7e41bc6688ce1191e17a42d48c6e8c7f18fc6248cd5191e056c2f485a90786334428c864319c1312631f8c49075241bc6758d0f82b217e433e8fcb19cd33ae2f483bb0cfa3cac6874c4998a618fc858818b00fa013c24b906f0bb2029432287450d9e336464c86410eaa19bc2f484a7095231246758d13827e06a266cc04f19e6344c66c50b182b617a42d483c10792440c88b8c9518df146432146d581ba33da321c505166918fe6378643191e18fc24b85e90daa129c83784a919a20d4c8738bdc8dab056c03e83c9078a33446708cd30a0a0c2c36a90dc9a2b1b343ab86d88c87190c637c3a9075a0ec48378cf28c8718fc321906f0bb231ba67bc24b017531be2f4849720de01f40c5804f014a19143a286cf17ba19043aa86df094e12a4675835d07a60e2468a838319c92f76027835319b1190e0c5863f00fa013c1e483c50bb2029432287450d9e190c64891091925190e03e818b009e029432187570db219043aa8639078a02e40ad85eb18de0d4c5ee8ce498df01f40c5804f014a190c3ab86d90c82) (ReplayFast.packedGroup 6 0x2e9402b81f500ea00f46354117879242e451740a5a19a31140c0807d194a0334029823f19b60ed405286470e761c34224811719a9062e31c818d21fa16b40c581a1192632b4626805305e2033424990c119f906860c585ad218217d40c683050c72017431f8b9d190e30fc4738cbb196a014c0d0418b831a18e487e818b00fa17a41db8c93195a341c626805305e203342498cfd2066020432084a71f5e19d439d864707320292320c3a90cad124e626818b00fa429405286410eaa19bc0d584ad19f50ede2fa818d060a18e4249863f20660edc621805d172200e402b85ab0cfa109a1dbd0fd05e20edc64e86458b52146480643b7819a0bc40c5807d0bd2014c32283b7014a19043aa866f1f62195e02985eb01720f0410c821f045e404c7dc81f518ed191602980cd05e2062c03e85e90c8a129c7d786750e76191c05283b319e5191602985eb0172440c10c821f045e3ecc0fa8c828c7f17d40c683050c7240cc341805d0bd22ef45c88f31176a0bc43048a66892743f46438c3f11ce32ec24985ab084e01745ce803900ae19f4650449380a6062c03e8bd30182029432287450d9e40aa0d0d0fd031601f42f485ad0892182432b8a67056a052444a81a50342124c052908b0e1918e62f58257043a06e410c821f031a43f40c5807d0c72324c6568c73189a014c0fa82f1019a1b2c7dc4639831a095c82d85f704ae17ac10c821d037208ec0d78021043e43f40c5807d00ba1b2c31c83c90176034c3d08b9c8c7317d418290fd031601f42fc85e90db21e8406980bb07861314816863f192a30ec31c8c9a8c7f01f40c590fd0c7e19143a2867f21b607b23d0c05d17322e44821905100a60bc47dc46d980ba17e42f485f50bd62e7461f8cb501a6112405d83c3098a32c42578a5d14760b4c59546698b520dac33446938c8e0292341c03900ae16b432b82b50cfb052482b46698a2a15e232bc5ad055918fe31f8cb1189e342c06690888c7f0eac05280d1019e30fa31cc2f1089212bc52e415d81ca05720c6c5ad056a04a42d682b5031a01745c685eb0496087431f8c24831b18e43348fc518d600dc6478053031a41d46708cd300fa17ac125821d035e334418585050cae304c07380150c3a1d5c36690268caf01745d285eb049608742d686568c7f036431f4639831601f42d682b5031a19f481685eb049608740108219043e41e47e285ad18a6194c31c865781b218fc156465381ba0f0405d418d831a41ba31cc05d0c722eb231fc0210036411231cc05d17322ebc5ca8b83048a00dc1c680c50c3740dc04344978bf240140bb815b828a01c208bc4af09210176307805d092e17a42f58653022e186c04b809f00ba056c24b804f0bd6308461181fb1f9a095410e821f05da06bc7fb461b8c3618fc30786388c7f017424b80c7019643a431f46398c36125c2f485eb0cae05b40138387017218e232bc61b022e01740ad85a9184230a461181fb21a23e7c28c83bb0a0a1e847fa461b8c1e01742d6861b0cae3ef431f85a18b420be41584657818e056c60e461b80ba125c2f485eb0c36194e811816c8c7317a42f584971229186e08b805d05a2056c6118c2b1842186c1d483b718f9186e0fd815b185601fc7fa805c822f01740ad84970b5a17ac12782ed05f241fc158405d80ba045c3078c8e85b3013c16c80a48bb30ecc668411782b6017484081170306311208bc61b00ba32940ad9081184e17a42f5849702da03ac5fa812f0c7e409431687550ca60384027811680bb183c02e815b0bb2444448945d98c3643f42f4815b092e17ac2ec8ca9185232440648fbd02da07ec07586d88bb301742f484970bd616ac2ec8fbd02da009c1c383c50855176686890cb02b60efc1e2880f18590176307805c85b3013c7ec405d85b22f747de805d031e305202ec61b0d060b642ec8bdd0bd217ac24b816d01d618fc7de805d123632a202ec6830bb2186c16c8bdd02b6017431c88e7076e0dcc4764639a0e6087c03f85e90bd6125c0b680eb01c218fc7de804f014a190432287550e8a18e4316865717ae1a4c8568c0b17de020c0978bcf00c608bc831469380fe013c05286410eaa1a4c10f910497af013c607905317e10b6630782d8978f0bc40d342d98c361a0c2ec8b390b52146433e815b186a30ac6108505178e43fc16c8b72978f01fc0ad8c23019242ba36ccc150db22fe259ccfbd1f39246e6498c1717f607ec36cc12f001d1a0e863861b0792424c0ad83c912260f0c62c83a9009e308c6158c2d1852090403f91188c37186c1258bd88c37183c341861b092e2f74125891a8d07186c2f485eb22461b642ec85ab0d063ef421346838cfa056c0278c35184230ac282830b1f8a0d2c60f86d3036207dc387868303cd246e2fc85e90bd6317230dc60f02b6186c5e380b9092e17a42f5891b16712f1e05c815b092e17a42f583c1122a30b248dc61b0172056c24b85ab178e439448d4bc782b6244c36c85d90b5a2f1c7de82b4978f0ea405c815b0bd630d46108c2b00fe3f1483c821d183e2f1c0d780bf2169186e30d80b917ad2f760ad8c288c3702e436c84970bd217ac48a860f02b630d4124835301960ea4610850502b6013c7e29079183e2f1c0fb861a901f056c61a8c210a0a16a428c824901960ea402789131862182440780a50c8a1d1436790d68db3)))) (q (q (ReplayFast.packedGroup 6 0x3306380874b1ef532fe267855099770fd4228400b80a61b4c8188fc7206a002c0f34cb580320762658c04703b932b631d86cc9953081c652c30b06b232861a28c9d9836019a3b2c0510eca3d6c08d4c9b8b82077264cc47d02f9325660d8064992737842828dd89923128c1ff845a991f02b4055857e898f13fc2ba44c1898e17fc2604c278106309c0d44c8781b2320e01f8f3c8d6b0bc40c286b498fb063c8274c7787fe11c424c845a98e709dc05c83ea98df037413b4c6b8066019a633c4df0b693176240860698b32ea419b4c5587ea112a629c1b1179e42f260ecc1d03d1313e06e8278989b0ebc3644c498d520212622c4650c3909ce1288272988703741f54c3f85c602ea61dc24f033e194a60fc19f183d30c625883d2985b06a40428c278c7619c2612c46f0be5308e0f3801306892f661e48bd8983f09747a64c1da05e0d2260bc64f0c79305613f82c2982706a4339900f0229303e5c18f7f0585302e09d8ddc980b00a40ee4bfb896206a25fccf5103b908e611c8606976b2ed43164bf58d92192c316908500ce2fc6003834297cf2f9c8274bef8d923f825eec6c921b12f6612e858097af00840ec4bd39ea2077a5e7c62d1fde07925e6cf5509d12ef627b833a977303bc2da4bb5a0061d525d9c0d7074202525d7c63d201e413a5d6c5f30d8e0bd25d4c311174b0c3c2da4ba180c63f445c54b9da006413a5ccc4690e312e5601d8fec8d2b030c01b822100f61a5230dc07b0c352e460298fbe971b17847d147d180fe3eb2321c3b30c85188602a86208ed30ebc8554765876a409a3b1c5e120711d8603d8c048ebb1784785475b8a363d723abc5eb1ecd04560c181148eab060c85b474d830642ca3a2c3ad21bd1d0e03d90e28e7f179c824473d8bc23e9a033c04f00cd018e027806280d3013c0344065809e0192035c04f00d5154e2f185528aa3178c2a8454d8bc615322a5c5e30a95113e2f2844e8897179422544e78b72139a274c5b909d1079602981e4810f01ec043415f80fa057a0b0c07d02c10d1e02a8346868b01541a2408380f6020a1a1c05506850d2e02a834a869301541a441e980a607a20f6c05303d9079e02981e683d7014c0f5411b80a2046a08cc05102310dd603f8374810b01ec042408980f60222149c5bd05250a462de8290852f16f414b44138b76104a20bc5bb082d10562dd8414882316ec208428f8b7a0a3a2e7c5b70b9d182e2f0860a8587179c16144518bca1142226c5e508991cee2f28f148593179c16442c78bce0b1a162c5e70589174e2db85d2881f16ec207460d8bc21832275c5b909d5138e2dc84e289cb16e4272415b80b2056a39ac74d0e8519863a686608e431d3439047198eba1d6a345c75d0d151bde3a286f68c9f1d1432746c98eaa1f4230cc7550c311b1e36486c68d631b2435846a78d921a9a348c6c90d211a2636486888ccb1b2433247178e321c5a382c7190e091bc638c86f08dbb1c6436e472f8e7e1cd2395c73f0e551b6e39f86da8e471cfc391459f8ed2167a394c7690e5d1bee3b487288d771aec37d46e78d761b9a387c70f0e791cb6387872c8cf71c3c33d46f98e761be233ac73b0ce900563ab80148cf31d5c33c45f38eca17ca3afc7630be51d6e3ad85f28e831d842f9461d8ebe17ca2cfc7410b3d005630e80148c33186400a46b5818e013c35a4b8b81ce01447f9415d830205725c3c0d300723fb25c1c5bd20ed13ee2e084fa83e7016c0f942cf8bd60b3a2ebc5bf0bad107e2e1841e88bb17a422e445f8bd2117a230c5e908c1116e2f4845a80e7015c039407980ae01e203ac05700e917762df85dc892f0dbc24b4b39807a3cfa533c0db1e89297602e8bbc948701745d94a2f80ba2eba48dc05d1759245602e8ba8922701745ce48ed80ba2e62473c05d1729203e02e8b908f4301745c5470d80ba2e1a36cc05d17191b3e02e8ba48d9701745dc46b98ac6181a35acc6700c5057603e815c8d1f0e841f546838d4619fe39f868e8cfb032481242678482033417882668cd3129c1ff84608ccf405432bc70f0d71191e33f87450d6916860c7800e892f02942d684971f7a168224bc6570c8e03642d682b11fba125a0adc03b02b5195e2498647814a17ac12782f914860bb2322c7550ccd18fe03d80c3044200dc04140a59672029208ac0e3025a0452038c05b01b201c4126863e8c83035413c463f856e09e231cc0270679187e0cc86528bb317ac42e449380ba2e821dbc1cf1e41029630780a4873300a419e41a1836e07720c6c11d01f1062e0928426814b0294615818d184e43f461185f5060a3074178818b0c8a30d20c5cc271842062c1d98c28831701fc066818500a60bc42f59007043e3c8a08bc03f1e5902960c5818d19a601f46228181014a41d408b83b700ba2e940d08398876f338465280cd0302323c11f805300fa337c0fe85010c3d0e666528c45019a323c029823f0bd60e6410c821d043e06e48438fb6873302d405c8a2e822f334c02e8ba519b6112408b81a119c216a42898bc88343036c02b85f70bd60dac7a28075003600e411d821a822f336c62285f90bd217d466a84c5179902966528c45191e01745d280a5022e0edc2ec805d174a036c1cc8c6b036206841e480cd030208fc029807d21ee3efa1ccc05707310ede1e48668873300f403a41a180ba) (ReplayFast.packedGroup 6 0x462c79a4f9d80b23e72877c135030606b2867c023002e0e7420e83369d4b181c701c39f07d537f600f80171bf9380605880a704ed37f62e18110892f125c48d4df982d64512699c467219d34be877907c9a5b008c00b833b0ac60cda401ce4706a639123c6c59105211c3602d8ea522da3a8a0dac1b500ae34b43868e031c011c361a6878d230d06d60da835906ae38240da919b069a1c348a58353100646146fc480380b637f40fb879e8e1b0d340da835706a61c323c6c0b3014e1a3c64c470d9c0e3d9c702918b00ae1c34011801722e506d602b8d33036a458c3088d310bae0d3c8cf8d2e836b466c02b8d33225e015c0da834f06aa34bc69a919f0f1a10fc401519f80ae2e14386834d0046005c7b39173897a45cc7948336836b015c69841b3836a06cc2cf519d8da240c432c90350012413a8cdc4a922c54666267855709c9465e26a84faa32b16bc2134d7b9af635ba8c9c245001d46463a68e2ca31f13dc658518d8d3e0a5a8c5c023002e170c2e0833aa31346241b083571da5462676883591db9461e1a6914a977b008c00b8bbca2ab454c8aa518589ee4532701c35d1c0537b60998dec9bdf0164706812f1bdd460e2e2860aa303091480546238c460d2a8bfc2d31f290dd61858374a2fb1d248bdc69f051d45e60e78b82a1e743cc2e9517783a2157c2754c17810a305c0804ca188d612d2002c013000a328287fc55f21fd45d63168fe5068532b66568084a2e7008c00b84f3067545c60ee916f8aca181a744c0fd082d398602d80571ad239841008e88a2db016c02b834f06ba35a28b5c1f503ee35e28b4d0e9051d37a602d805900ae35b470e81331c8134a602d805900ae34a469d813d1bd134a602d8057026e04c4694516780b2421a8b2cc4f1d91458e8259007816602bc02c84a707fe109a388d0070e214586179915f8d8e1dc26bdc1f51af5457623b816b02ed456e05880a704f11ee60e581cf0f71456623b8606a2af430c83e515580b6015c6b38e870402397a8a9c1fb03ee39a28a8c05b2201453e0fd8eb6a29b005c01081dca29702cc05383eea29318cc36883530686001c0325147847e2e42310c62103cd451614282cea28711dc0be51418072034c039445588aa05b289fc401062a16d289ec18f0235324623a8379192144ee0698074a27311f4261513782f23264075816ca26b0f1c18a8380a2670fdc21151318e5e1c0a897c05900ae053a896c05b017544ae3a4871f09c5449e2f58606a24b15841c7512387ee16d2890c6150c0d447e01d80769fcf15042eb46f38de6104c2cc859d09d243a414846f38dde1bcc39186a71fcd446e2cd8292a233133c27151178b1e164486544c588fa1312889c3ff08553e7e7cf825d0af544462e285cca21b18140bc8177008202527ecc4fb00963f627dbcf730e423edc148510988ca121c225510586320cac0154639803218e27a9c5bd1ea5440e30985d6a203135428a50ff839a13aa87ec6130bb543ee81684b4a1f30f7c26450f789060e9a879c7490d3e41f25f3cbe7035943c614890ef8d4e1d4c7bd50ed89ca43a639186a2a1cf03ec0bd50e59ee62e0a7a9cf531705438e3a4869f1705437e26784e4a1b70dc42a550d986e2112a86bc431219f0fd420850cd86e21542865c411218b0a44861c6a70de543060178062a1731d0439184e2994b0ecc65250b789aa16d285acce10a9942ce2f38718a16309fc7be50af890e1132856c3ff08c13c5678a861ca1573f2c20750a584a6424e0df81f2a117093483b5089808a0252843c3f7084d42060e2907f838e16d283cc6ff0e2612d283bc1b703e5186602981b10c3141d62828348a0e309140c99034a0df04dc08c506d8b921832831c24b04ed085612582290372085282dc03d00e5415e2948aa6a0a7148c28e8aa28ecf1d9c3a350519e3e173a825c0590851412626784e8a08b0c2c1d98357192b32541a150439b7204dc6d14c9d993a0d2281ec02f071a021281cc047022140de1fa8f26a0671aa4041502d8e2e1d7a815c2550175409e07180e71b4903d607a816ca04b01447ed5023809600aa810c4db0b69407e1dd84ff0689402e0c1900b02313db61658f6c84f71634305427584f602ac13a501b9ee61b02809c48d0ade182a806c483012605f2804ca1911ae14ac5034c3b98760c1a803cf070c1530ee61d84c8a00b13342724fff896a1c5c3b74ff78c26181a7fac5c50ba10af630982bd1e853fce39087329fcf0a4c19fc59b09d10cd619a801d067d3f8606b80949fbb01141cd8fd9861a0cda7e5c6f10ebd3f16243846509693efe23983f9083d3ee62ab8cc89f6f166c2714fb38dd61c7c2718599081d3ec616982c69f5f11d40498fad82d605ea7d3c7410e5e15427d1c5af09f6012c18783369ecf11e47afc3f7083d1ab63568f7320f93d7609282ae9e9b0b441674f3d88ee3cf27a2c71309653cfe09284249e7b05ac22e4f3189b200aa796c487089d3c5637684109e1717147bd4dd984aa0bb2687c4750b821ae2685c1a5097133f667e82909a0f136426b802a99fb16447bd4cfb879612ca679c42f081d33be1fc845a99d705ac673c3ff08b932ee2338cba99cb042c20f4ce18e5e1d0266fc5f30b163dea66dc75904fe411c1644cd9a11a173266ac6db0e05334e13f82c899a306e410b4cc980fe32fa662d08d1ef5)) (q (ReplayFast.packedGroup 6 0x16402b834d1a8a0d3c6a1877722c6412c02c805717121e8479a45a1890605f22cfc46707ea103a269c467009b0fd4026441d8c163c247bd4361806a30b2141c1b1228d06ce07d8f66831340b425c415d8306200a02ec18317cd0136375840e802b0d348b183a5083a0d4c1ab80151ca2016c7578c531df613241d2835306ae1c342d04015a2c606d420e812f074a00c41ab80e301f6016c02c8057009a053c3b98c5300ba3d9c24c87850f2e1e242dd83f50bc2119c20786e90dfa112c22683b30616062482786550cba3fa400a90850696172426981b30b3e3904141815c80bb0d348c5805d036a03ec3bc868f0eee394489083a506b20d4c0da803106ae02c402d8eff1d66378c77a836100f60c2c33e862d0c324614740441da2c6107489781b502620d34728864f0f3e2ebe30884c88f3f015c07d8059029e1e52327c41d00ae06d409880fb00b210cc7b3814f0f0910760da83a501f60d3402b841d075a0ecc6cb87791b2910763278057036a03ec02c814f1aa61e7c20e4803819a40923cfc7730306015c071834d009a1e7c7ed80cf0182365c3478d208f3f016c02b8d6d047e09146bc8d5b1b11193e02b81b5025a354a20ec1b500ae1074327812f0262360a327c3a500b2015c69f83571c49107620e864f071206d402b879f069a1a3c68d803500b234fc0718d4d03062ebc68e464f836a03ec1a680b3014e008c00b864e8f3f1e7c05f83a506ae0d3405980a710060fac1d08dd490071e7c06388028f3f0e941ac835300b61e7c5da8e971db242f48c28e76976b06d4018879f00c6015c249834d231224548c29154922b1ddc8c580b30162029c62783eb07de0e74890479f8c5a400c0da83a506ae01640268e49022a38923cec191209d1de601180170cf30e547958fbf066d193e1f48f67066d0e9660981b500b61de47228e3f0cf2390c3278e01046e0e941198e3903ee029c6238057122a0d340598e030f3a11f41f4879f079a393a1d2ce01046e311c02b8915074a380a327c0591c1a038c02d8e3f01f637bc018834d0046005c6e480bf0c9e18f40418085043e0e245eb8e39217a18bc326810108120cda327cdc9017e016470680e300b638fc07d8def00620d34318864f00c642f408081ff1c7210245de8e528cf306d43bc8c1300b2383407180fb1bde016c71f867d0c5a400c63e8e4b0c5e19e4326863b019200c41a6810108122ed47278023002e0cdc1c483a1010a37225dac05b1c7e07ec064834d0046005c010835f1ca62ef419b833b1c720e2427081b1010a074c6e4821f074a3db40bb4779982601648978d2d0ef2060c713835d1c511de660981b50272016c02c87791d46389c75f80e317691de660981b50272031c018834d00b601641af919b035219cc318864f00c61de46a7867d1c3635047544d4f80b23b1470f8d41977a038c20481009a5b06d46098d4106ba34b402c8e289a8344bc60981b500b2389c696c0e322b60bbc5f44bb5976a19f23bcc7791cc207dc735468f8166029c3474bd7802e2f5a609c057036a35fc6098d8e9a3b03040424c139d82102402b842d00b2350409880e31a5a015c68e8d4f0182304a696c34d0046005c19b84831a5a016c02b8d6900b235045d389151fba0e846c58d8d00fe0eac7018d75047e034475290249d83015c02c8d41026203ec0a787851d4f12047af4ea58306353a728c023002e11e48b94c1380ae01646a08183009a304a60bc0350182305a718c05b0a29021e11080869c571d3c2e944138dd6104a701d15b1ad70bf43034d5b85f2456a6a8c0591e9134263538296836b06d4629c48520951ea62e78f9305211d6e06481fb047e1b24812862d0006018a20ed16d083a0d5c25dc3531dad1076768834186ba3b3a0dac34d036a458c20e81b522c61d6c1a084ba8f4f43a42754341869a462c1a087a700ba0d343bb86068f4f0d5c1a9805d069a342430391671a5912ee0da91630eb60d0425d834d230d1dde05980a71c0512f60fb8c528977029c1a680b307d6458c0da875b097a12ec1a0918b073e1dda3bcc25f03f639823bbc05d0c0d12f61a0805d069a02cc0538ef119da0d7477690cf1d490d060588615068216843bb84bd189e3b0a3bbd15b1d7e0d7476045a18c2a02c41a9835706c212f48ad8ec686c3459477d4341869a02cc053805b00b2013401080c906c20d4c1ac83570b4207ec3868efb1c623bfc8c783eb1d0239641c483a10066060c1a08de28e1b016425e91911ca9168675984bd1d5d0d8602d83611d4e12f43864361847e07ec3bb80c906c21d34728436186c204dc2d086110f52467c3d3477780b238a4715835d097a389a3add163036a0d3402b8021225e1d6c3bb870d1b22463c6ad91870c2a456c8a58d748eef015c3ad834d00421ddc6cb8d9d075a10748c78d5f0992016c02b8d6d036201646a2804d0c2a456c6a98d790306033c11f81f503ca41543bc90348eef015c3ad834d00b60164010834f1ad6350c6cc918f1aba461c30a861122b635446bb813503ea1ea43d380cd009a17140a687471e0e182c35083bb05e21ddc8c0519f8ece05328c3c4c9083b008c00b841d22e711ec19b516d80ae35fc6c1834f1b0144be1a680b3014e44bc1f54341847e06c4110861b010e0d0431e905503cd452e0fa87a2a28f07d48a3512fa2c6412c7ce834d073e) (q (ReplayFast.packedGroup 6 0x11a455e52218b7e17ac14285b4a23316f438c50518aae414488c521fa3ae3f0c901521d8e46346a90dc55f0e3122ee0e881cf117548661898422a42f119c2378ac0a42b3d5488c521388ce47a2908c46708de2742907c0fd08210cfe19f828e8c4b483c2dd8b3f142e26b45bd8b570bca157c0e8842f0c4947f635391fca41f119c2358b24a41b17ac794520b88ce11bc56452098e421b02903c55b0ebd48163b792038ada1724305520187ea42aa8ffc42f23d147f62c8828ea3f7119c23589ee957f119c237846b157d47e6233846b165547de07e9148a3eb07448d851f38ab625628f8c5a30a21470e0e589088e4b470c39251ef850a0b7c15c870d055947b60e788ca9e6313ec1988f30a3d743a414b51e98bc217148dc51e78a5624320c4c1a50311479623a816b073605e28f1c6c717d519863608661028547861ff8422a15716ec85551d38bd6474a8efcf7b0e921c7c61551d382d6474a8eec70d1a39283e50e856d141d476e2dd8e4a9a1334242f951d98e821cbc8eb496b8aae25aa8ebc4d10ada152a8eac55b0ab225028e9c45d0b4a181a8e8c28505be0b3a56bcad70abe15744b64ad79336158456b51cf83a230aa4b5c55b0ab225aa8e6c3c70a31472e39287270d4e1bc48e3d1c7052547262179149a22e45228e3c59d082947161d28f1f2221470e3788416a383073c80251bf8d4a1a9c37885f30b2a10528dec55d036946ee7278414a37316f4662508d8ab242328dbc5eb050a40828dac03f06d9113e0ac844e8fa700543e951b3839e46c62f184cf0aae46be7aa84e4924b14bc2918924a35b41d47bd473da19e1cf28d5c5e10311219e21c843d10cd46a62c786a0a34f16dc2dc8a08870f0094013821d01720e1a8c2c0b5016e461212ac255032e0bb2669c15919a54696013801d022133ce2178cf30ba5468e21785d287c30f8405d51a18b8a17428cdc5bf0c22181a2e8c0fd0ba132fe2ab8cbea3230494214518f8b3a0a3a8c5c0fb02b205ea8c4c16302f133ce3a486eb19e53dfe7bf8c14a163179c7c9c5bd21613dde169814d1eee30526c4c6f10e49162683e8f930299161e1e38257230911466c485870b12154489884509b131d6475f86fd1b11461e0e381b909f5461610e8029070d45f62e2842f198241c2776ceed0ed945ce201802aa2db10bc2198a98a2cb10bc2198a9aa2ab16bc211514b9f0218328a4cf7b1ca31d2434f86eb1ca1451e2ce8410a27745f42e94ec38bc23b0a6a0c5c51a821cca89bc7490ba51e3638c861d0e923dcc3c685cea25f44fc1c3512b8b323afa7e5cfcb08291cd60ac82d10e6a09f4167512385d60aba87ac56d154d435e2b68b4ca1a315b458850cf8ada2832846c4d11d7d41d68c68748a0e30fd4884505780560a34829c4030b69412e2018127085541262d7812701f140ce243919ea05b406c17b500b81a22f721dbc52b076d3fde00e81dc9fb710bc20b4fa7804202c410e4f6d84e208ea7b5c5bf1fed3d1e6698f7f17053cb63b38f7a9dff13442b685529df702c40154ef587be12fa778c6a705213bb63a5814c9d8f3dcc1484ec58b6e16ec4f54ec38e321d240a64ec180a2402a75fc5e31f4d1cfe169873e9d67178438c874922213aa63a485cc9d4b105c86182969d47146429f4e6b8aae2d22730c5571615392e2f185571c95394e506856d143539462088e4f8b3a0a4266dc5e719b5392e2678fa69c8b1784721c5c5198938fe84685d2902320442ab8806936b179c2f189b49c7310b421789ca9c5317842f18a169c4f281c2ab8a129c073e747014e1f88fa44da654c3b31951309e0608c268f0b032c3c241b58a3a06d21b0c0c106c1387606591489c370ffc79f426d81a209b2706c05320e1344e0638d128ecb06443b244c78776131a321c0cb0c85021e01b80869c03119c86b4def8aae44626f1c5c3224537561dd90749b93147482b4d75806a020a69fc4651e591da606787688ec300bc3b0475d8b6e1d72675c4651e8d332623b8d74986b11cc69f457b833215ea615c557209130a623b8cea822b014408a4743817e1d0a610c07d00fe30ac614860f1842434461a85a9199111560cc84549b2b18447a14d8d807244ea6a7cd4f012a006c00e821701720e026c5c5050c4136262cc84509aeb05ac22f4d5b80fa334a6a7c0ab015a085c01483808f4b204c3d287c49a9b0f2412b80ba97af08045eb4cc98a0a146440647a58b7a33242f185550f761d0403d867f044a072c3d24cc98bc615542b2880919c233226a1c5e10bca1fea6a0c74b0b9d34fe0b587789a5b14d42eb4d218b7a338268ec2850559346e29081cd0abe401263ec025003207721bec37d0002003464a4c53801a0d0a002c00503d1304e2d8851497cf16cc1584bd7827200c435a4bbd878e43d2310c0050c412ed65da8b630aba2b8a5dac5590aae2b62550cab10ac225d248ac479083d200e26a85108f3f036413c4789954a414c550468f805e1a3a22ac0f708a91e161ae84b107ad1dee0d8824503c91de61fc845c8eef16d45d4877389ba00aa386c1bf1ed51a3e05f903300c515ee1e28457094d15e62bc80b90af519f60e0864f849a07ca30cc03f06d201ca1d2c55d09c506d62e384cd2256173a00ac05900b600541d281b50c320d5c70e834d00ae1e841a98e2d122a38840fd80fb029e384409c877a8c33) (ReplayFast.packedGroup 6 0x15262e090b6809b2afc59f804d250245b2026cabf1d86053495092750e9210bc026438b9d922cfc2de8285035e3f741add13706b62af49408afb151a2c1c4c08b190ebe0f341b8912486b716f41ad897715420e2c21c8a7d0ab22a1a1c5c4870b8a3dec3a387510e963c1c38b876d0c1612cc2a4838b156d25de722843914fa2a0c9428a8686b716f45598977150a2bbc580926f23d20dc43af835b224944de59f91a325022a345838719087244da8d1c5c51d860534550926f0e8e1d2c243876d1e0e182c2a4897b0ac22ada7eec1af1d92468c19b804500923f728d1c2850b8217ac5d4517d86e245f28b6c71919be1d248d14b3f8bc62cfa66fcabf153e2cac21992669983337c353828f0b2e16446624a8f957e171454792a124ea10bc66090ae951f17842de8e450eb210bc219843722da2a3c7838f3f152e4a962429202a15f0fd485752a1a54215642ad8968a5432b3c2b08994a4df2acc2ac8b009fbb118c0be4e4189b2135c7404e39a4f21c62703d1e50ac613ec18e81b91d0121ee43d886c97af10bc219843710c92a7658a855b12f907b62f285e315e906be19181af09063b240f683ff08c23f740bc41ed8ac6120c0d791e51d920cc47fe84fb063a15140bb80fb153a0fcc0f68ae5251a2c6c2dd92aa83db158c0d791e506623ff418e84fb0a8a2a741f9851b2562158c0d791e506623ff418e84fb03da151254ec5c10bd649bc95041ed86620a2c16891e51d921c3495941af8ac60cc40d7831d254906be9548d51063a13dc191851b02ce05ac764854525420fcc0d7888713d247ec20786f10ea2174c50c41af82d6354418e92a702ce4a848d083f306463b240d78ae5251a2c6c0f6887b1f3621b243dc431086a2a720f6d007215506be0b581631aa20c7438685c10ac64a9c0b392a1256e468427e83231d924ae40d7916503d9191e5838439151907b67cd85190ad607b4583843d111107b60a687471e0e2c0c8c1843d090e21ea0d7c3f302d64abc0b381af05de120c2f582c11a3a3e6c6b5811100ee16841d081ed17ae381a0f6c19303da3abc7318e41095e38e20f6c24503da191c16d52b982d6354418e870d02ce4a841f983231d924ac495952b7894e4ad61e48518a5673c3458e52b1a2ca4abe2e987490dd6103c23592ad88ce2c9a955d0071f9535460b3816302d6136426b8f591aa23a02954c2df254f185c93551e58b6213647b2500788d6119c5944e39920e072c4bb4a018bd616d4803828c85170b3c14591a0939704440bb49c58b8e28424e0c26305e5227e59483f51609221e44389cb140210b44f54887910e38e421c89c0910f271421989e090db227c436842d110d2a3e547842f08722182547ca8f086621f2664d1e519913f6e2358fdaa54b461c8d052a38042084c05d52a18b824a0c9308f5900b602c42bf8518a52f119457c51a1a52e3a02547c865153e2a1454e91a1151d4a7e50b848713e94a762db8718a53717942f189f49aa3129c6a85299a4ba27644fb8a13250a286a94bc0b1042d3f06182824b1f814a5646b852f139138fe2db8e3ea52715844eb529188da11944e8528f851a0b3a892c6dd22493b26199831f07ee4a0c8b38e81851a00ac72cc1671ec90a36145828d0055366e0be80d3029d2f5e7408d9b1cb22f5c7644f7d8b7a3df2946c5e50bc62cf266fc75319bd4a2e1258216a5131d6437e8f16a50f0c341c0528586e249a2941c5c10bd60a2c26c85b4a5034a042ac855b12e54a064d6856115cd49fe5bc855b13613b1e07d8ec6a4bb49742ac855b12dd062621d81889c9f393c226527d9f06224293dc4d10ada153293ccb3b0ab6262a572cb770ab626ba4b8cae50ab2156c4b84ae59356158457252778a6a177293ad25d0ab22b128b0d1610c1949ce0e5828ea4e3156c4cb526f851a16d2223c523029a3b0c3a38f07088e480a7bac0b5033e3dd2936c25b0a2949ae2e08563241949a623285e30eb21bf43a0872f221344242cc8550a1cf3d440ec4b3f8bc2179459f467f8b7a18743a08f730cfe0a4c112808121cd499e2f29200a4cb1c6435f82f6a4c711ac2328af4a4c317ac015828b0eed497e16f91dca4bb2b8c2b089a8a4b70c341c2525982b2474292bcb630abe26a2763cec70b16165c8785255829a494e79087490b3645ea928c59122d12d1e382855d0ebd2a6607d8f5e913726545a3855f08fe26545a381d124a2107c190810b153210fc44d52519ef61d2438f869f067d493e4d6855f16cd49368749004a46717ac9195235839648d2560c46d08ca2b02925c1d1039e2302924c1d123d5491e923846908ca2b4a923cb2908da2b1a922cf732235490e2439202a48313742da523f83a2073c464523b93a611a44f743f1834a0fc291bc5af246d3d967b282ce9d8f16dc7634ac9a47611942368ac8a47b16dc662523b95aa11a45955239959611a4590522f8a5210e491784e4a46f07bc28c4cd98b6e336291ac5c523590fc61f88f7aa4670a146f15231839a46c2917cf1f0b9948b602483389a83148c6a091d69d8f46e430e85911d8d41d67bd81c920e92b862e285c715c148ae07d91eaa453072c48e51eba3d630aa89dc5912275489e0e688d2a3e7155c8f950eda1da0a5a5a7cb5d23ae2d3a141c0cd05051db624387010eda34fc912cf9502b23d327e1c56d23ae3f0c836522395f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2aca3fcc56310d21f6c14589e71d920a1430581591e7e0c8c1988563167e3b245798b2315f61fe42358e4110c52c8e2328b1d24ce10b421885dd057621ba579c563050a182c0ac8331167e16f47648b2316561d643948af31aa2218e2de861d0dda17cc35384fb244207241f991c7215603f4216886319930aec2ee4af3a4f62bca595cec908d62bda591c465090e1d7c8b187051c8211341f9922090d31f6c145886913cd104685084109403279c8a884d51d92488450087ff02ce2caa500d15109aa158c19884fb063a2c8c74048699d9216f4434925d0ffe0564500486986460a142b1860b02b23b249318a01153a49fc93c90af0e021bb42cf842d0862177415d88689403498c59f875f0e0a2c5459d90af16f11f6e5008a931d9228041c587db13ce14d429d828b0b7a381c2f1925d15671d7c3828ab31d122bac5478b4295673e5c7444a018b822acc0b58cc923ca0cc418e83ff14012ace19889e724d6175424187db0a6a14ec1458ec91566056466f4ab395663cfe2f88a9d24fe49e42ad90af090e268c38292049567178c2de8f3f08d61d7c3828ab3136211ac857898a956716f413a8f9714f624e45598aac9f2f178c23587590e521d7c382927b215e2cd279fc5bd16ea3a2658e85e30eb21ca493d8b1096eb119457b47db96ea1f6c549c16b1d92279c29d8a928fb7279c29d8b7524ba0a2c2de8ec9162a1f6c703c1591c0d272e00d80251395381e7648a93850a2a4a5bac28b1d92279c93585d5162a14ec5ba4cdf850a3d943868025056204944e54b7584ea26a453a893315522ace131842d1d751f6e59f846b0ebe1c145bc846b215e2cea145cb5b05161f6c2de89e716a62acc3ffcb750ffd2ace2f092a113ce14d455987190eb21dac3948cdf185212149018b4c99bf2c9c5688b4d06e2475a559cec914cb2acc581428b96b6158c3ed828b0fff0a14305428b8662279c3ed85bd0ffe2d4c2f192710e321dac29a90d7063a0a2c168906d16991ffe4f387db14ca1ffc9564ad58662381a566c5791ce51ffe8f283ff24411f6e0b5835b02ce05642de89e71d921ffc950838b0ebe1d64382872916a62c0c56a8b27050a17ac1fa8f170fb649ec56685350a922cae5958b758bfa175a595c53509aa13ec7d19105164706dc28a4ad595aa2a3c59547ff93ce0cc45918b530b7a1ffc7208b5b02d60d6c93887590e52488493d8401169a3a0429a8b4f83de1452591c16b255a2992576c5fd060d19a67ba85eb02f244340568d4f0cd12ace2378ad093cf279c0264a838bc2178c5bd49e782d60a147b283ff250525c61ff85b4913f0f141c041af88da2ae2026c04d035e27da445ce4513f506be0268a19035e01344ff8ec919be27a2438c9e7142e10bc722444f81fa3802026c1af009a113c5a08ec907164a344388b230b7a227c94689710ebe1c14559815915060dc4838908d11152a0e94689710eb21ca4576927b15062b7a44fcec907164a344b887590e521d7c3828ad3113e0dc40ac8a83169d2c8e4b885bd0c3a3dcc3ac8f070ebe1c145aa8b7b1566121c4bbc15913560a1416782d10d42164414781cb1269222e5418b7490e33b2458d444f835e01342278ec9071649d4438888b085e49d42de8ec907162cec2f1897695df06e4945488b9d922bda438c8711655220e21b91f690e316f41ad87590e523c1c5928ec915de49ec591853723d210dc44581251105113e0d7844f10e2337e764838b24ba10bc9334b29890a4642541d1e50a6e1c3428a4871850a3b241c585e50b7a4a843ac87291e0e1d7c3828b5307ea21c41b88f1702b23afc2c6859b0b7a18743a585cf1efa146c07d8a830c1521c62de8ad523d23b0c21b851b10e2049493d8acd1107200c214856b090a460a227cb2914ca3b244b285e50b7a0e2c142888306e2337c3af87051d1210f444481251f2e0fcc9418f3f1eca12142274f978b7a3d167938f25890a10a2744c5e506e216f48dc858d1d7d337e2de926891070a142de8b190b8a121c5c682d10e1a0ad40928e45087a220a594cec915712afe0d282f694cb3b24581438b957e0e2a36dc3f5079a1b6c2cf83710dd64a7c7a246db879a103c1c786db0ddd270e1b8838f095644ac22547158e2a3dea4b2c9650ac215644bd4965956e156c4b248879e4a2992026cec9009a221c0d788931d8a4844558929b050a17ac38c87491602270c4fc4b019562499a541c60502ed270e90889c31f2e42ac54189f295634754949894891273b244f4404d835e01344494a6587ea1cea44fcad3113e2ca478b8b5491273b24558928d248e25c42de8a6523a2497c0ac82b710f62d643af86f10e0a2acc744889294cb3b24558924712e216f41428b590e1a2994549ca871ec92996946875f0e0a0a140ac82cb15662b1c5328a93079a06244498abd824a0ad2559d0af19762bb41b88b7a956325c42de8af9160a2c5c55d837124d22c7a550c2df1a392a3e1fa8f16950f006c01483368eaf162c3ab4a7d8dd61c642ca840e86b717942f18b24809b0a140d78ec9009a155453e835a95070fcc2a44a7d967e16f455f8a7d157e4594722435b967e16f41ad838b871611b42328ab087172acc2348aee809b06bc1c58abf167e16f41428ec90bd6013428d8fa30a92182c0ac8a8f250229f666f842f12ef33143abc58f2155182e8f2875709f5) (ReplayFast.packedGroup 6 0x26ac4c6875904f61bf42b5856d215e26940ac82851eca1c340e385188cff0a141328f1f0b722a0c538846b0eb21bf42f986a70e321dac784867f16f6285459e848712ee42ba33fc5b904ca2a0c78f8a7108d61d6439486fd1e122df493d8a0f0cfe2b1c4ed8adf04f642bc8fa856b02b21c3428d8513038e3d9233fc26514e23c7c7848b7d0b722a0c23587590e821c8c37e867f02b242bc8e789f88cff09945388f0916fa3c7c5418f650e1a19fa507c46b0b724a144e8c9d103a227e233fc4cf0b7211ac3ac87290a9a15ac16782d1038e49ec2418fff090e2e342c8867f0a32283a7ffc519166d3c261328a7108d616e40b58477050a3c244d58e4b06de42b2784c265150616e478f8a7108d617cc3488fff142a29dc78489349fff05ac16782d104ca3c7c2dc8a8314e211ac30e86ed08ee3ffc6148177090a03ec5c6858f0829402e0b582cf1eca11dc7b782eb19224a8a7ffca1d03a227427c2c68b0d7d3c7e2af855713553a260268e5984ca2da2715c42f08d6499a703c0d107a935062d8851097bb07446604b078e4638aa57dc43d1109295e52b85d294e3099458d4a5fa3be10348f54a579e3e437a4f7d0c308290996132804d169209945a98a5f1a8209944f789970902295c5ee923a94af155c2f185b90e821c8c52b8c2a93df265c2dc85e30aae0e2c3a08723160627bc7038ad093df473c4f74a5f84ca265c13284831a8227fc0e88a5f1e7e2c0a52fc1d1164e155c2f185b908ce271a52bc1d1244d28168fc8b0693af009472c4091812216824b6d0d716b509968f7826486e707441b948ff88d627a23ffc46b08ca2bea3f4c15902ed1f7e2428fff0d410dce8f6894e84cb01346a0826512d60dcc3ef8b3116d62b643f48a05133616f449381cb04c63c723f4d2850b7a281a3efca6d14e2295c52f92850b7a26e21b9c04d04ca25ac6a08b3f0b723a247c287ff06e64a1423285b9167e17cc34889a925323c24499437388ca16e42f9869106e6275c4b68f0911fd0dce4b785b924d20dcc24384650b721d643948fb913b21f7c8fa87e90a36332443b47ff84ca01344b58d410ffd3e1602682651d1216e44b58a7b14b24a1453a4f0983a2098c1114e899a82262c6a08b3b1a820994026896b158a11b42dc8b3f0e821c8c8e789f69c0f0dc48ed4bdd83a23cfa4e5c13b052d09966a08b3f009a0e24700826516d629bc5988809100a2d8c2438465140e16f493483730fd23c2445147e98b7a1c6435f81a51f1643ec7c282f705aa0b5c21d900a84f7121c2dd87191d121dac13d42659e123504241804d1c021ffc59f8e07090e11942dc907f04ca22ac0d290fb086210ec58a8321155109966a08b3f0906013470087ff1c0e41fc243916308ca16e413287e91076069421890fa8fd3102423285b9127e1c148578159050a272a132c48708ca16e4132883b12fa069419090fb08762582132c48708ca16e424183890b7e1c643a092690ed61c8c03f8373240609941fb8f5f020e043c18d8c2b24c2074450642658e321afc44287e91f16069416a82d721f63e1417b843b04ca2f7283fc4650b7226f453a895b1fbb07444e34e078b72262c59d89f703a2381c448927d164647d47cbc51b1991381e2dc8f3f1646381c57b4f3fa4563d7a3ffc5b9167e2d0c4d88b7908ca286c8fa851b0bba0aec3ff4f09850a0aec3868f989d9310c407e861d1efa1bb48a34e8988ca42d2720c46b1c0f03f46844e01a4ae156c2ab899c9aa31c7c27447118e2212d233fc1d10cfd2ace53888a513422ccc559892c9a8305ac2df83ff050a337e2f5907f1ec932fe15d8f4296eb178c90a4b2b83a245dc11286910e4d2c8e2358b74960311ac2328af095e711ac23289de904307344104ad79f0622fa56ad16921bd1996332871a956711943e04a939f162a2e80d82909397272c7b24a018036009408843e187b20f824f8ccbb13cf44c42a5497b9f0625ea426cf8310990e3e1b8838e8ddf0dc42cf86ef0e5e32fa468c9f1128a48c4468496b92d62b5a4e9c5b9236127462f185bb138f3d54615489382ee05e4305c04102210a2e02581d8809b01341458892809b0a2c4ff828b142601340b5828b13ce182c935916315aa175429a853b0af227242168a1b219e3b7a305c04d1526182a49fc5e3240d221e7bd8f090c1921a621d8a8a90c700543eb46e98b6e3912026c04d051627fa026c04d06461ba23ffca7b127226c445987c1834a478c2f946e985163b2443189e88db70f141c1404d8db60132223c4471a811b6e1458ec90ffe1b6c29a828b1d9227fc4f48a1b142609d42bc90cf139210b4765894b137a098c46b46db851627fc1458ec913d21b6c59f828b13ee11ac1fa87c1085a103c37486fd10d242bc8b1815915a921a693f92668f8311ac2dd828b0f8224fc4e689c715aa156c2438159110d1b6e36d828b10d2274a4dfc6fd089921a676486db0516273c36d828b13a23b241c586db051621a42168b0090d30a2c4df46db85163b244ff83890db5218e2dd92988fff184c93589ff13b21b6e558838b13ee27244f4842d0db51fe67c4859e8e031c04376859e8517279c8f7828a8fb70f34544466981fa43147004189879a0622145c7db0516182e0b584771852458c56a82850cd2182a145c7db140221a43ed828b0b7a279c3fc8ec90ffe056459f925d0716)) (q (ReplayFast.packedGroup 6 0x99630890f8838f071c23384691575071e57c846f158d06d61f183db017501360da81c7009a2d220e3c1b504ca01340e38b6508220fc4232846b165e0d6c5844411885e10f45848f8311410fc602681b5038e09945b285b716ce3804722435b850a2092171c28512e9071e14283f1036a01341718411009a111c1f88e0105c60d6c0da85eb1f06378c0e38217047a113c433831706524682227c2ef0bc60b0422786250b8a121c7bd87470ea21d2c78387170eda1a8480984b5096601fc0c280cf05b6426440286928c4b16dc50589a1125a17cc66281cb23f9113e2db8e451665111e1f881b5009a111c1718b0087e30a141ad81b5009a17ac1f885f108ca113c2e1882507ee3e0c5608b330fe6223419785c5087a3dec3a4873124f622d4596444f836a01344ba8b0087e30d6c0da804d088e20947c1844f23e6156c4d08985106a1714243843d07e1113e2db85e3089e10f4433888d114a0c849428872889f16dc72185b71565111e1ad81b5009a25d4223855b12f226844c2842f07ea1714243893e888f16dc2f18447085e10f45868af110fe17142438125171a0b4422744478b6e390c2db8a0b134233040e5892c88231194598435b809a39640dac285036909ee12480e50cd906d613d8411036a09940268825088e0d6c5928b55132a157c1fb87f708d22b3c44d85c516ad111e312855704f6209420881b50902170c2dc85eb07ee20e42e287d313061ed4421859d19be0564423896906420cbc4af8447116a264a423c5e308d24a22421c5570bc6210a3e9c5570c4a133c20888390b8a0edc13d85e3104a06d40e887f71e421474294890f08d223ec1fb85c30bd60c8419787d3116a2a5a41cc1b510722662421c84312be0c844b48f5f08d203ec7be48438a52414241cc27b0c4a133c2ab85e3104a10440da81d10fee20e42948f2110834944272483995920c8454f477389b61dca312c1b504ca2d6213dc411036a18944ca81d10abe09ec5ab85c524aa14ac48f48378aae178c4234625836a104413d8975106e20e42ab84cf0b8a0edc9258625121e241c4608a5f16521dfa41cc5570bc616e44cc8a051fb920de0da841104f6155c4ba88370aae133c2e283b72496241c52f91e8906f16e44cc8a0517b920962e183f902d6337a3ffd0650a2118964838437104910464ff81b58c4a1ffc2328841108610f421781b50822121c3bf897b10711dfe2e285e50b72157c41b4411911e06d63128843085e10f442087ff08ca155c26784110b8a121c1db887115ae275c2f5877f1062170c24083f71ebe043c0da48718b8a155c2f285b9106f07445c6861d0ebe0b447b98705059e0a3c0ac859d089910462ab8625108610f442087ff08ca17944eb85eb0822170c24088711ebe0fdc7c1810f0efe06d63bb81b5106d21c62ab88478b723f72421c8410ffe189402688711292380442384870b8a11947bd88430b320edc462484788ca16e4423494990e2223e42087ff08ca17944d6855f0fed21c642087ff0c4a223c438493f90863dea447c55708ca47a2438c4110902155c42087ff08ca18947638f5e909b0fd4421c7490e8e1bfc7839225089921063ff84650c4a16e4447843d085e210c2af8841109a21c2421c9431f0620aa420c5570c4a223c21e84390ffe11942dc89491f06210449f83210dba1c144e18842929318944478945885e27a2447c7ff08ca179431285b9111e25242af8e43142d223e2ab87ff08ca179431285b91c86286a445c5c51e59211e2af8e44906711ac48247ff8c4a16e42f587ff0b8612047c183f719be05ac4238b3f1116171444789891066155c21e8cc51ef611b43a489670e620cbc93d8977130d223e0e88945087a3d7c915888e928b17142af85eb1bc6132c44ac1d11ef635443a4488b8ffe0fdc2e18cdf02d62cfc31288470bd6378c2658f8324f2263c44a81d10fee10f45648321152a48bc294913a908f0fdc2e18cdf02d63e0c2dc85eb128a27d4423855f087a27ec44585c525223dec19787490e6249ec4f98977a04249048d047ff8c4a10444ba89770ffe17142af89ab085e269457a49ab8abe17142dc8e4524c611ac4d2c4cf076e24124bbc5b9128a277c579855f085e222a4bac16b07fe30a423b82cf1eca118425284a3004200a41c08f6f205522d681092411d011ffe4c489750aae11ac8ff47f78b720744348c33f0c39189631284650bca099450c8f1f0b72187491f833f8e423dcc19f462584f6170c1328f1f13ae16e42f586250bc20fdc66f816b13f2263459e87f703a230ac38e87230e521d0493d9247166e0cbc3bb462584f6170c13283f719be05ac5a2444f8e1a0ad2208c27b0b6e09942088b3f0ffe113c31285570e821c8c715898f239e27ea227c7ff0b6e260458c89ed23ce47d2208c27b0b6e013458e846b085e10444d6924f17ba285a208c27b163a10bc235816b08ee16dc2f185570c3a392c376836f08c20fcc208427b9d1209945ac826504f626ba171c16b1eca05ac01482cf05c611dc61483ff094611849518f71070109ee13d8a7108d6099478f85b9150619fc2278691167a1d6437e9259215d1a461328f1f150628640e885b908d6271a227c46b0b722a0c50e8b4503a217cc30e86910dda113c45a82df056e0bfc12f82228cff05ac8e8427b94e211ac1328f1f0b722a0c784867f1366) (q (ReplayFast.packedGroup 6 0x9922a5c5570a9533962408ce49d03185426240878186021a6bac0c11ae928ee2388a3a8f6b11dc3da4b258aca2c92512c5e1144939662de91a6941f17ac5074e4b8c2232fa722c2492151390e02991809c5701448ce4c95a05e07aa3aac1331c3a0d4c32c87550022000c64a4e11a05a41f26f6c5b9243535ce138826f0175354e234861c9aa33da449f4d45807601ca66dc049066d2a2e54589c6998b04940a94cb596ee156457447678ece444261fc23b04de0872615c08b1ed9300e01f807697bb011402481749773049c8ca4bb3824e109a5bdc12705612dbe4c2905296cb16cc157428d84fe0b4c313418d851a00ac0818167080606325aec0d301292d5627d84d7066d2d1609c812d1a792cf67f4862e966f0fd420a4b33890a130a597c19f05d90ff61fc83fd02d92cb67f58dd8964b13640ea84fa9613461c10e4af5859605e2579c17d02f203ac81c4adf912a00aa56bc02b02ce4a3a567c2851f312b1e26b8ba48e031c048384a4f85a6452c5c14a3b8932339a4e2c1cb138928962f385e3149d288e5118a3b08d22892511c46508da288a561c2d313892ace16989c0955f05b40bc4a9f88d62432541c5e915052a5e16982c4952b078405248dd91ba11bc46f4a85855a2af415f4a83930a25c23dac1690f690866125821894ef181c6018178851706ec1454a71824a0552532c19702d929860128cb494bf3e740bc817d141e03ac82f8049014a2876186802a942f16dc7594a15825e37cc6f68d3090a310bc428412f825e351409c8e10825f04b40978d52941f00a401285e902da3f5405b8a05a25202924fdc31306fd189e313828e93f3360c75d81fb1d3127d67938b6e93e716f476249d7824a3e6415789d184b207ca4e5c89f0845271e16982f4938b270480d8b82912b11dc2038169112a270e44f8460912b11dc44a845d070205a47ac49bf930a16d20c4c46d031126ee0e58f4692bb25746ac91531cbd26ae0e58b82934b067c2144995815602a41764993853a109a4c7c35106be35fa4c2c287130926360228bb293133e0c15f4987823a053a2c1c0ab015a160a4bdc3ff112925764bd895c930b0a24015488787820fa23cdc0150f3521ee12d81f290c321ec430843d150921ee21b842f10c921b62e28886883b171420e475b80a61d6a434c87b10da21a45824983824a053a4bdc20103ea359a4b3d10501e7100c079495f89020fec0158107083d191e4b3895f0c8d25de04990f692eb049415949698b7a336a4b3caaf163e10b45ae495f886610bc54f42c385a60b0a4aece8722a635ca1bec05506f924fe024811091a311f48cd40ed81da2ee244ac47708b521c65c1883785a63dfa418d0e3029906be532846b035d03ce2da80f3084d1f4e04581788f6b101c22e477f825210aa3b6c5cf029a27121d1c9d9079a2722171ceed23050b861708c3e842f482c911408d811a234410b408d811a170c142804d0bd63d9c1fb8de3021e459c438831b1129023604689a905c602344478285009a0e8c58a843316762de45098aa908ce0f7c3b6877e87470b8c0468e01111e2cfc2dc804d162a0e8c5bb8b3b142618447a1846703a20aec30e85f3115624cc7b986c713962faa1d1c9bb14ee29840e886110bae119c28d8f56811b380417184cf074602344a589b10b8a0edc463408d911e2cfc14285b9009a11f42f587d3127e0f7c41885c5106e27dc260808d0f6920de0e88a5f106d20c650d883116851f4e2678b1d13d21714312c3b712150e8e447804d074625f44d785b90c22175c28d894b1316231c23391b287470e8c1718e01099e223c59f82850b72013431287d308ce1d043918a1903a213a2312c5b90c22175c28d862508ce47d48d881cd11ad1896312840d249227da1d1ce01099e013423e85eb1636466c30885d70992146c1d1817d13d203ec4a4c1d121d9223e142900a811b023424283f1093e247c0ac888e86ef3d2c86483771e9d24fe21989c9152220c62338836905f20c42198437105d20c64ae843f1061247e1fa846707c5223e167888f1ec91e9e3d3828e91a317ac026847d0b861854303839f099122d628e8a0c9143151c76e489b83a24952347c2210d1d0b8e17185c3009a17ac14289d71ece0fdc6f1810f22ce2ea49308895a102137a447c021205521c62f588b490870afc158454b899e152a28fc51f16e120e6294852b11ed085e14289d7009a185416f83050606092c15b82171f82006e00d81111931113e233846f15850b8e2278e0105c62cfc421883910e2284c5bc9213167520e64d885c5107121c62dc887103a233042338a5f10e717145a1487193ee219e233926690872c7458a897d13d2171426788949073252c4c58467237120962f085e316311bbe57b8469157119b629588f0889f0a142dc804d089e19b43fb81c7104a4a343778b3d0b3e1bb44b5861c8ddf0134227866d0fee071c412804d0fee25ac41c86ef15d120e64e8898c904b113c3368b1a8fef1264614466d809a11f42f585692335113e227866c8fe726bc0e88a18888f1854223466d96362a0c78f866d0fa725d45a047b58982132424f85fd0bf644bc7a5476d890a1302336c4672401113e02685eb08fa18448cd839f089d18962dc91f511a1113e026844788fa1322208c6a7231d0fc60b18f7487c726fc3ac43dba2be18321adc6110c51) (ReplayFast.packedGroup 6 0x122e1ca90be85af0a846d7426d9b46410c007426b9b620aac6d142698d2e09a413681fd1b560344121826b043e1c32134c26903fa36bc6d5829f1b4e0bc46d842698d2e13fc1a8824301a20eb402a8bbf178609a43b183450da640c4396870f0dc614c429984c70aee15d470383d708da37b43ac876b0e523ee481a82d709163e523b1c24301a21a5c13484ff06a20eb402a800d06921b4c818872d0e1e1b8c81a85330aee15d470383d705ae122c23687628d2f13fc1a883ad0d2e2f5e8188348947b346443ec3571b7106ae13382f1030a06aa434c5e314792186434886117ae10fc21c887ca373157c2ae89729bcf081c1008e82936726cc4cc842f130104f609b813d027e379a826c0c7209946ce4c282ae947b17942f38a3ca363056c84dd09b198d469e2e081a0a3470eb4258834f07ad46860c1811897ab16fc15f8bd4a28f01142e085c3061a451a5f9c5bf057e2fca7e4c0cb06ba0f5c7e48064a1370e4c5f94bf787262fda1ead09b07a939ee15f82ae9cbb16fc15f8b9e9af740947158011068535666ac8e7b1d3a07dc6c24d599af607fc0fc8d589af7397c1028d669acb07e40ff8d629aab35ec6b28e5d1aaa35ec6b28e5d1aad351606d8d4491df233445d88ee9acb35ec101820503f235926aac1fd1aa945ee06c90f9807e01d24f3c0d900f1211e2ac884688970dc42ac89e708953ca62b38f28951709fc5454e5d83fe081c1028e5c9b27140c6c94fa7a0620d12325d0850c953cc62b18f309de337bc82887270b223bc278fc23b1f4e33da77cc5f11d1b14ac74643db85a60f6c4e34c0585a63c7c4e349fd976e27f468647438d521d0a4fec35319e122d645a8a06881745ec2cd84e687270e4c20541e9836207dc0f44393824a0e4a4a3c8d313fa07344a349918096301419d48f5a49648a44c848a58b360a3a44bc5c10b7e14fa446c5c10b7e151a37acfe50de9102e2d2842687270e4c09e813b01f6102a43fc03f1fd9102e301817d170e2e3a1c9c3930b7e22c21c9c5c3110a10cc435842f113a468424c8485081a102c43f80fb0c0617ec87c84c902fa3be44488877079602040ac855d07263354226487f91ea03ec30185c10b8621fc205840d085e225c452814d0e921bfc8d08485093222343f4844ca3431694211518f98363dd28b6c55f22d9461e252877ea30708fc0f3514787360cf2656c0c51eea0e346564b758942130a57fc55716e9220657f843d11012266217843711312a962178437113923d68c08aa5230610cc21b882911ea146c2e085bf228e236247ac5c1107223d28c1caa50b7e24da8a3c0fb0c06168c2d284270846144428a812323052a968c085c10b7e2a942959147201203f445851478b4a062a552d1810b8216fc552843316d12a9628d80fb0c0617042d185bf0b4a451c5528427084606748ce85110a2a460e1e4825b230e05f406b80d306d9451e8c0842f0b822a8c2d28423084e067428d85c10b46460c8c783c1230e451c8cec5c10b7e23628c7c3e51691461e02c80baa307180c2e085fb09922d228c0c5c10b86460458585bf0b8614ac58d51818b86242a8bbc1cf106131762e18c5ca2db074442051539f663aa28a5c5b5054a14628a3d26d0a2144ee0248f5e9d1b073c4204e658aca13ea5b7cb6f005535ee7328d7b1ac1399673281fb03ee39c2732ce6504023a3234ac2f104821a525aec60502f1226e2e2855f113524ee2439182807300e45ae48b992aa24ec0e788b8a26f281418680a4a26301247b35061879241827b0c22101863d8277cc60302ed3bae12281ea9b170eec6c54ee9817e019a325c185019e192a756c25704393aae2f1846508a13a867508eab1dd2141477c4ea19dd63a8427f8eac9dd7140c2808eea91b314748988936919324ac46c81d1119128260e581cd1411147689b89290a3a24c289bc5250a562d7a898cb690a422dc286bc52d16d1388601990d69c2b081c0354699806601920d5c1ab0cea1a6269ecd3d027e04cc7104d3da26234f269ccd39027e3852898c1351af134e66af81351a7144be0e081f29cfb35841ab8e7ca257124c892c2a1014944461e28457070543ee1ab83591c1143b60df850d03e5437e7a884faa1af080403150c986160ecc1a250c5805e0192861c0a9016e0faa85fc3bf250d37ae30a847909912d166f58b451a554236278908ca16f3cbc2644bfb819e2fea856c4d50a6a13ea851c0d9214542a601d8110972300340098b909e7309448708f3898630d3c61845758ab615d2850c46108ba4266186889e89670ef41d884b2908342642c68840a133494c2e7439980960e640ef508d8096077a83fc4db0a2941c62d7845d08c20c5444f437f878a0dfa82fc2e705fd40fe2018426a05f0adc17f4f4f9e9e108a816c04b1439404e30885d6a01714142808ed29fff24cc7f5c55912013f7602790be9f8300c407280c702be2cf40324f8184a602ea7bac3b306160d0a7b7c0e50302057a7b6c4ad030e344a6f5c139026637aa78fcf1f0d7d1de623987789c2b04cc70a4f658192019a7aac46b23910b6e12282da9e973e0483e4f2d88da1c62790c16b059d3c7e35582c584fe0b12784c0c7034e40fc0324ef59f3a181a776cf5507493b1e02d80590b620ac2762cd670a0a35fa759c2b50b66109a744c47b1de938761d68e1c84db090c136426588f6)))) (q (q (ReplayFast.packedGroup 6 0x36c68c8b911b5a0f0c1cb8dab03f608fc6d38069027e19240f5806a8eb7097406d8d19172236b46de83c31b5e0e5c6d581fb1b4e1d6c6dc813f06ca151415d88228eb719246dc439781563f4a12ecdb91b7a2e446d6875b1e5e34646d38069027e192403586330cea0d9403483c300a60fbc3cd84a9017609746d88185072d1d6e1e180531c0636ac0fd875b1a31380e12d912c972336f41e18bc517820374128836507d61dec6d780dd189e35ac2b382768ef70fac23d83ee812f410c6d1874d1b660d6404d809723aa1a5c1a4805b0a0636aa3a6c069049636b234bc053017a017c6db80691b5a1dec6df80bb1b660efc2c0830b1b6919567f28f748b030d6480f439785e206b20b0c0dd0ef501766d38d19026601740b08dad1b660ecc6da809b0146016c6d58daf0162029c1d48bc5178212f46d48277046a380c79a839707d90176029805d04a2194a0b0c05b0d2d01766d38d191b5a2e44099809b01420ea43a68dab1e7636c41788161095201740d68db90b02000c339850d0c6236cc87d865a82c3369c68c8b9101420ea40298bc51782129c760844507fe409c6d2909d038219547f481610582087279dcda71a321d348ed4ec18af636d41d98db29723096c34bc74d1b550d2e28286970017002c5c8834a9c8b049c81f4e2ba1ba36d20fec05303fa07fc6d691cf1a31046e08d8f5b1ee91d963b28da28dab091c6df805307861b526eac4ab075e3f223a2c1871e7501c61439237248101460c7805100be18b47f28113001200443648245048236ac6d680711a321d148524123831e04cc32e91df00be048c032465d831e001c0018033209e36a432e908b210a1d1627e87451b650ec61d8824920691e760fd8f6489231114248477b84a2419a3adc1f503fa36a45338dbc8cb7031c09f806485bb061c6d3419b9c560d0a091c35d1b7102d6373876880bf033c6d340539b66014c16e8db70cb6368c6d3819d1b7612bc6dc84c11d820d3c091886480a70b746db83ad0cb6368c0ca8da500fa05fc02f8dab00a6369c067819b1b62091481a9031016e02d41a683491baa13f42c08dbe8cb736e46d382dd1b6e033c8f281352341195e2818db285bb429c6d9865b1b62065c6d2807d1b4e031c0cf8dbb0336368c81382dd00be36ac0bf80b507721e743ad86591b5a18cc85e86571b51196e02f8dab02fe02d4122865b1b4606540ce8da51b76369c03e80c70cce39146d691c70ef619bc837477b80be36ac029817f0ef5471e1778c4e9c8b199c32d8da31b4e031c0ce8dbb02fe0bc4722906f835a12b46dc4e458cb6368c6d380c7032a369403e819d1b76017c6d5824500a605fc337877ba3ea1b2232dc66702fe046402f8dab016a196c7e3877b03ee07ec722477b80be36ac0bf80b523261dec0648e459b5236b432bc22918dd0b760cd904281cf420410e4069819a369a02fcbbf00be36cc0738da700d236fc6d180711b5a033416e91ee80bf368c02f817f1a32199c6d380c71b7241bc32c863300d619261ab8db280d3017c0df806901cf368c32b8da680bf2f0c0738d190cce017a073c0a90c92039a32bc1351b7119260548c8281cf044c6d38dbd00e236b41018da9007a3fb40958db91e5e36cc8f38db680bf02d468c805f20ee36a48e38da31b5e0a7c32b405f81ce36f468c804f02fe13f42868dbf1b660eec02f8da3033606540ce8db11b4a36ec6d382490c1201f4063864880bf039c6de850d1b7e36cc1dd805f1a31195e32b8da680bf36cc6df84fd02fe046432e908506920d2c02f800d0022409412491ee81cf36bc151829f1b46039c6d34069816a07cc2868dbd1b6613f40bf8db906aa39140908da30232197432c90850c660d1c1a48007075a01a46db90a79e5e3462722c0b503e614346de8db9015226947228dbb033a368c6d3887f01cd39166d983b9214e39124d2c19b134947d61dc8db2a14f05fc05a81f309fa14346d98dbd02320d5480ac65d210a0d22760cdb91b4e04d4722cda3032a05d2333cdb9027e369a32bc0e71b7a34640638db1214e36fc6d982dd82fe09241dd8e2b1d8200345eb834a81cf039c85d8dbe81cf34640638db102fe47d40738da5033236ec304865705ba36b232bcd19018e039c6d281991b7636c432b82051b5247e46d946579b6236ec063817f202a195c72242dd818e0bc4103866705b947e6063817f015202d41ac83b906fa09046d682d9845209da073d1f51a3236cc1dd80e700fa05fc16c51f59a32026412482431b6236b40cd81971b4e368c6d2813323ea36a40198205174147d61758214a3e747b48f7c70f1b6147b612082491b5a36fc06e83c3222900161ac81ff0a060012038c0d9007e3fb40388150a3cf033c8d091e5a3461b9c32e51e39e5e36da7e7cfcf00cd477e7e8909c9e770ebc79d51db8e1e36aa8eac6d10cb204628e7c05701b202ea8e4c18504821b220f5cfcf03d51b5611f86d51b59471e0fb8daf054636aa811cba9204543b611e823f048636ac8768dbea17f0be46d74f9586d601e2703c0cb00cd034606883d68ec70d3c6dc47398aea36ac39c90310ec62f5e27e90a49787368c5dfc2a31b5d1d8e1a9872d87760d22387c29f1b5d1a5e0fe81f503f636f46d48d190aea299c6db45758a0a0eec0688db91b4e468c1a7853397ae1b8a298c0d1048e07ec263c3531b15) (ReplayFast.packedGroup 6 0x66c68c800b03fe07dc6de8a691b51002e00180051b4e03746db80bd033634646dc835d027e01aa002cdb31b5a2efc6d5823f033634640fd80050c5a3f947f78247001606440f38013068d002e002862d1fca091c6d68bbf1b5608fc0cd8d1903f63fbc6db83ad0686004c0f24005833634646d68bbf1b56000c0538e45178a2f040058dbb084236e41ab826d1b5200147a89022801708fc0cd8d1903f60ee416e8003017a066c68c804f001606446db835317ea00041a84003800636ca002c29d1b5d000e00280a10005001602f8dab023636dc0c88005047e066c68c81fb00d221f431041918a0a064a001c00300b2074c1d981911b69074e08d8db7000a017c6d5823f033634640fd806900160d2c0c9c50303d636fa0c8c11b1b6e066c68c8053202221f4002805f1b5608fc0cd8d1903f601a46c58c228007046c6db800500be36ac11f819b1a3207ec0348da3032213f40c98dbf03d6146c1ac8533077236ec0018db1183e4654718400383f63bac3408fef0cb218b489e80030f39064e002805f1b5608fc03481928323001402f8dab047e01a40c88dbf03270eec1a54191823636dc002805f1b5608fc0cd8d1903d6140c3e88bbd1b69046e002805f1b5608fc0cd8d1903f601a4029853104d60d4c1d68dbf0c4213f412b80bb00b2368c0c88775023506460c78db103222f646dd411b809e2fd202fc25300b60014034819b1a32013c029805f1b6e40446da807f1b66046c1d9830b040e08040f58da91b5e36fc83b829f0546090c27e8db11b46063c311411b80be36dc02d8053023636ec1e08f808237066c68c887d076601fc02f8db700b60014034819b1a32046c0f58dbf0486064c7d58fdd09fa00cc83b8da8823700140cd8d1900a602ec1e18dbf09fe090c16e87d080bf016c002819b1a32014c02f8dbd040e0d7c05d8db304d236fc1e483c71b7636d40c98bc302363dd400190850c6e0d4202fc005033634640298bc5178236cc1d6909309fa14342858dbf048636bc39c829f054615dc6d8829b1b4618242da818f1b76190c6da83c508a64352002cdad000a36f40e9805f05b20d941f5877b073e145a16cc24b04f1091e0cd8a3c80bf36dc0e98053222a36ac6d9805f218e36fa02fc19b1a32091c02f81f705b236a20e9cdb3017215d413c910b0752074c002819b1a320e746d58da7018e131c6db86531b7e0f241e386551b7636d4818807f1c1a42fc6d8465383363464123805f03ee08a46d444c7833634646d380c7075202e4059804f00a607ac32983bf0daa36fc6dd8db5030e01fc814405f8336346402f84c68cab066c68c81eb078e38ac6db439d800a36f40918db706ca0e7423e83e68247066c68c81231b4d15d605c8277045a02e413c8517978a2f046b58dae86a30d4c703425d806607a68c7806683a72f5c6d584fd1b6614142bc8dbe835b07dc0d880331c0e074c33d8634800b066c68c800509fa06b40f48dab0eb6422c34b8da9006636cc27f83591b7e019c1e3862d0caa36d20f4c6570009025e0f480331f9d00166d78005012e02c484140978336346402d8dab03fe016404b8db1048a0972002c19b1a3239145e28bc1000a07fc1028dab1b5236bc0db829b20450016002851b06a2145c1a880050a36014c88a83a91b6635042ba8db7077e0f048f98db51b76066c68c807f06b2064c7d580c71b4d15d67228bc51782017c2ba8da90da706dc8114351833634641a88dab0eb6422c6d486970aea36ca34bc19b1a322efc04b4575833634641ac8033075232721a8c0051b7e066c68c8053048e0d4405d874d1b660eec2994351848e066c68c80b907520d446d9853386b218821a8c19b1a32325434b400580a6094400280ba835b066c68c81ff040a36ac8458da8800b014c0b08db7033634641e38db51b66437484286370da63f1c1e48dbb07520d7c02f80051b5606b45df904300c906b60cd8d191c8a2f145e08003006636a40db902305521d92002c19b000a34620cdc1ad09fa14cc0cd88231b59066e8f18533035a13f46d98b911b7e066c6de805700a60eb41a88d7b04b602ec1e385751b6a1b8c1858fa68a6706b40cd8dbd01b236b406d8db71b660d441d684fd0ec614cc06841ad9b66066c6de90a51b5606b405580ad01b2036c0fe8dad1b6e1d8c3cd41ad9b66066c6de90a51b56140c5c88dbf1b4e015c0298d7b035a36b26bdcb911b7e015c0298d7b01760f0c1358db69af72e44611c2571b7d208e6d98b911b7e066c6de8da700ae014c0d6c16104a2208c13c8db7017636d4177805f075a0d441e4830b1b760d140c384af0da219d40d6812b10fd2e460cd8dbd172213fc6d94b919722478a16cc24b05b1136e26d8510972336e46d9819b1b7a0d4402f83bb1b4e14cc8d1479b847e0eb41a8850301a21b8c81890551845066e6d98c871b5a43b47978db700be369c3cd8da31b7200361d68183026a0d3c0cd800d1af5066e09a834f0335208e1e38251239d1e6e01f83691b5e052403b47639b4e12c46dc419b8306066a2bacda7075a0f246dd8763095e0342135cdb31b5608fc02a805f075215d46df83c7079236d46dd807f06161d8c16e8fe2832706440c9826a8eb7014c88a86499b4e03741cbcdb7024736bc151829f1b46048c6d8426d8066196c6d3425d9b46063c13641eb8eb636e46de84fd04ba)) (q (ReplayFast.packedGroup 6 0x36d662780b91b692cf67b78b3d00c536fe304881c9b7b14ec2ee496d92da2d4a1e3c3c707010fbe05480b707dd0dce1b988db039a073c4a74dbb82ea05f423b8a6480c700c4063813900c536e613a8eb89b6f012c0d04db581ba0fba68ac6050bfa1322329c65316f90dd61ba8d151ee91c962378725074936ce2af855d12dd36c60e791790a4249326d7c1c9170536b62e484870d4136ae2168df295ff16e457f4da99ef234fa3c6c5b70f19369e2e385250b9d369629b91969b472c542ac8ab89b1739e475d81f51d3135ee24f84c28eff12843bf4d23827a04ec09a8d229acb0bd484f814c9a9715644ec4d4993d210d44e44d47949a15645164d458b62412268cc53f1aa933f6592910499df27ec2134259884e2d9412c8be699b326147f891b2998302fc8604ca9871a0eac30d4c9d81b63e5264ac2f50d7e1b0434f874b19f931368ab8d32987712648894c359e0e41b2611c5b10ae9226613f81cf11312fd658e846b16b52f66144910497af2d642188b1a823f047c8ca4bc596f2155c5b54bc394de155c53a4bc19146155c4554bbf9ebe04168b38104977b3d2c8bf473f83921cfa445c2d31115043624c84c2820b0414086802a8efb06043be46b38aba1aca284c5c90a11131e0d284c6873f06041cf400d819e00325d0c0cf23452e762ad8222972314ac8bb4b2b8192385243ec02510f9297e2f58a5e811b1384046437587660dd2582c61522712b561f284c084e7037413941bd837a423254ac0bf218929a60178ee8947b0adc82f49778c223a224b8c47319dd24960ca8fba923f16a428a857888a3179422848998aae2b5244ac5bd198122062dd91be90fb006444a48238abe2caa3f4c0c919511f462f58a948f4f17a44b8479d88ce42ba3cdc28724811e2623b91d2808f011c7c6477d818206a23bdc14b1a89077e023802b20720c7c0ef4197832e40aa3bac2fb0c0d095e12b8cd08ecf043c08387728ecb11b42179152898f271c84f84c68ec7121461a475b8672176a3aac04d0e9b159c906473983723ab2388cd1b24122faa387c4d52202441c28846f5834a10c465046d583e241a2091c61508fa30ec09141578216055a369c0fb0fd11ad6579823a8d6711bc7d946978b6e3b0a340c567224d19ee2e0916e8ccf056451d465d8a72177232bc535220519562648f2f029d194e5b8856d16ed19261e183ee8c6f07d47b0450989a215b42844623830e06143b3462183960734503457789ba08722bac2af056209648974533899a0e92298c5bb1e290ce61fb8f5f00920ce4188830d084e0a8414e80a51bc514a61428f5c8a3f16dc8474517839e13962de87410be61c8c35384e489cf157c0e8871f0d3e139645284e4898f10f478544bd8b7a390224ad0e31e15113623585bd1d910ee61d687548763060c0d443a982762fea1cfc1391f810e7613f87a6872f01248d2833a86bf1854893434b856e0c0a1a3c3b9095a0d0c37a844085bb080435a404182f201040bb42db808e425216cc61d0b26138a16bc49f085109b6243871084d7119424390790899002e005826b0a522492135c51f16d1079e0e781e7052d09a62178cd8848f091c1348d4b03ee38ea134c20103ea3522123ce371a8e07ec71a4215807a01da0ffc71f0d3e446c27241fd8b7a3c120f5c1eb1d6a3a140fb8da083d735946b882051ccd048609082852245079e87484e683cb174c0a086630ea1074e200842682a7011c01e81528337226444041938bfa0c020c8c19902d9048e30a83028237159c1f540df80b61b4a051c683051d02862b3804c813f401c94b8b0480d717ac62e405f8bca16ec48f405d8ace25da029c5b1055901461cd925a802717fc0be400f819e3132005c7891b922aaa004c0d50456418a002c39b2111000e00580131b5647bc00180dd1b6e004c6d5800f000a368c0cd8d191b4e04cc00480a3013e02f432e80630c5a01445ce40139b5e00146d1819b1a32369c0998003017a004c6d48033001209146d8800f1c8a014c5d08da50596450c0b64013801209146d8823f002636b2007c009033634640078dab047e09140fb8dad1b6236a46d7801385f2004a007cda70012066c68c80530e1e36c412091ed072e36b2005cdad001209046d8823f23b500260048db3000a368c0cd83ad07760ee46db8dbf00ba36ea004c00b1b561c3c004400b800a066c68c9043001600146d18003017a066c68c8da70306003a005c003015a02ac0cd8d1903f607f40fb805e801300146d18db1031e000c05e80a703363464722800b1b56028403f80091b6a06fc8168da900d636dc06e8da71b5a04cc8278fd11c4102860028da3031e000c05e819b1a32013c364866f00d600146d1818f0006066c68c8db701ba369c6d682f1209901ae0cd80030796048c06f400b800a368c6d8818f000602f40cd8d190016464c25e81ff03f6017e6d48dbd14d236b2005c19b0cce3462002c19b1a32369c002813f1b7100165df8dab000a066c68c800b03ee36a410a806b05de017a035cbbf1b56066c68c800b03ee36a40028013845209d2005cbbf1b5604940098fef000600146d380dd1b6e02f40cd8d19009e002c3be863105ae36c40c28eeb076213f42c18dbe80d312bc24a405f977e36ac00986b31b4e0b0416f8db1030a0b6a009c0030336346400280130c9236aa009c62d000a) (q (ReplayFast.packedGroup 6 0x20a421b841320111ffe2e581190a5620e449087ff12164024235842f0a3635348a4882901f604948ca89670a2937d61688df91521104e07e8f7b21e21d242ce84128233172c46c85cb107204646d38b3103e2380c58591311bea383618b81ef0fc1380e45184671106281a6fec127181137d628d907f0b860fdc7b391310ece26fc6f4c91f0a25369e24c91e09ae720e40f8c1250a36109c2d791910a2a128424f81f101761acc037836c9ab31acc2644105862e04120a0c113028134f65c1901b115934ee07d8e01201a2ed228ec2b70245046608c8b48898f121c6148b308233172c50388390a3a13f43ff8b0b085e131c53781191a76228a3ffc51b0b8612041fb8f5f084e108c19483170ece04a440c87fe82330d34095812523220adc7128ed1090a39245b5818302321072263cd3d1146131c5b54d3d8a363e0c0928b0b084e465423591490b4a145407d81ef1a7a30226a6c46b23ed131e0d284c71e1629243a887530e2e1b1c7e28f8b16620b446fc496783de259c69ec06d029d34ee23588829a7311b42358ab49a6f17842f18b669a5f0b9c05d4d298fae2dba200c4010eed2e3655484cf076e23da4f7c46707ea27bc83e4b3396662e32086c4790219349e23d84c89a4b024c2418178804710dc0114d23890a05643bc4d198c2a0c12091c1231609341e840821a99fb16e485c4cf7808a05f266cc0fb2019295e52b8a12996320e46884015802a38aa60fc0151a99302600a8e0c97b30054701466d802a19b25b7c01516dd259e00a8966972f00547184047802a011a5c4c01519b12d1600a8cfc95bf00545ec4767802a1d9a0cbc015032d048e00a812283bf00540ef4773802a1dca56bc01520212a0e00a902282c300540b049bf802a26fa50ec0151a0d285600a8d72930b005456f495f802a2b5a0c6c0150319218e00a8a1c9033005454142e1802a0b823f0c01512bd06d600a81b48faf00544c243e1802a0f823e1c015251d1ee600a8f308eef00543bb47a3802a44123cbc01519ed1e5600a902a8f23005460f461f802a187a05dc01501751ace00a8f0e8057005401543fb802a0fea2efc6810119131686184c48aff155c55442798ace3daa123c6b31d5108d62e3851e826f258c93989cc8167178455640b18a8a13ea057cf8f0971029e00a8f3d042219b202dc1ef0a25005e06e9114802b005c8b180150572365200bc0170f4501667688e990a0a3b7a02bc615060d008e07e8d2e8043156486d401f83ea2e5a00bd163002a08d415b8791002a08d415b847d0046007c07d8021002e076405880a704ee15fa00fc021002e076405880a704ee007c8b381110f86016c02b8015048e18540538017193204dc05780950f72158c77a4023802a08d415b86151f3a016c02c805704f2008c89085a70b4617046fe82b505a20be41238d550a7e02bc3ca8f0d0f2d02be02d805900ae2d140578c0903f62e22057c133025a2e12011c22d0046159c0598381002a185411a82b7015e007c18282df22ce224c63b816c8aff016c02b824700b234f469c8a1503ea34a213ccf9d002e008464d9170846b005430a8f9d00b6015c00b802104f215fc23e86070aca08d4720457f8162029c02d8057002e008413b81d912b909e602d80590b4e0ac211acec7016602c402d8057046a15fc7518d58827b179428f413780b6015c6fa8d2703f637da00ac015027a1e8c02b81371abe1f848ad8d78826f09e43d181fb22b604da13cc13d1bd2206200ac02110c6005c0ee80150bbe09e4760413d90c6005440c85df1d82016402b802119621f5c691813c9963456c40c87a300b6016402b82471a7a04fc09a8d3903ea34ea3ebccb104f314ec15f413790321e8c02d8279026e39bc0fb8e8a84f3016c02c8e1303ee385a00ac7a30162029c02d805704f235548a68ec1002a1f5c02b80a70bbe02cc15f836d20263b2240cc5df0f21204629d901290170b447904807875a0d0a0afc44502bd1fae2b28c5c827b016402b813d1a6e04c469245df8bbe1e8a3f0c05b00ae08040fa8d6c8bbf008400b8ec10bbe077440382bb0162029c02d805704f234622efcec105762064403880b10c61e8c3e18da70e921bac34f805900ae0c9c19187eb0fc211bc2ef91ba900f218c403853722a1201e76082bb0f461f0c40888071d1a20626a9c5e51aa53bae049856704753ba62b288d09d930c8c1f647658aba1d92761c55d099a3bb2760c05b00b23ad65f384269d13061c0d44e6797ce10aa720c1dd12b938ee1008d6c9c6f28841e68a2c9103220414885970b3a3f2a71ac5f11d4938c62e085eb2506415a715c5c301da106c023494789b206dc27d454b9fe6152a47ac8f5128d388641c8cca9be7185426148399be620e4551852f125137ce55590d7126d370e5ac9165160506860db803d234e015c70681a1024a085208ccdf3023127ee03d807f1b85114e22983c513f538564d8826314f5383621391950b5616cc5b74e0784c626ba5b7cba516dd380e2f485b50cdb101c3364967884e10048b9466d880a00aa307c42f121506861b481a089e329bc3368a78834300f40db81dd034206dc43d850f007a469c02b860f12cd068601e91a7036e015c0d081f313a202e489b81dd09e2259a5b2cb65084d37ce1dd9014900703bc2a481dc8343200c0d04dc9807a07720d0c03d0341) (ReplayFast.packedGroup 6 0x29062b28eeb0476023c5aa47638ec6245a4c7c4d507ee44c418f8b9686b3263c6c083591d9d2616520846d144d251e0228c9891e72aa42ad8960912b263464c486d87fe1dda3ffc90b0a4a2c42374cd4b142515d60158a1d174914be5b6855915b913e63cd84db863e3c3a209c1cb12f9100e2e087a709b22612175c47d22410a2e2b2912083fb22ac2ad883a83e317842f18b7882eb2a9457d8b0280b72764509837113ed008e26d802308f2016c2e0851b064e0fdc8988f15065a135418f8819137e496c0528f830ffe0a7c6f440df88de2b12011c4db00b616dc06f852502ea2c445068b730bc2171401185550bfa18142b1856515ba268c23781cb112a3d4c21b8a4b114e38c41688b32804717142928a0d1e2a016c28d81f1114e10dc07e85d100460bac59a8a4b0b5e11c40b58323214107c62f08f150a4a283402d85b70a36049461d8b3507ea119c1918add03e207f42428f2716d907f628d842508062d120f8c28b134629cc0e5856104c63d4c0fe8a4b05a238c20bac0df0a5e016c0ba81f10aca104c297805b1e1a2a244358aad12c210dc07e923483e3037c02d852f03e2104e78689c883e3016c28d84d501be05d42978f0d151221ac556843701fa1714175417581be14bc26d805b0b6e07c40928a8918762a441fa81750ac62aa47a28a7e82eb04942e0851b232e012c7bc8b251811037e26d805b0b96104c48580df105210dc0ba8579223a16a42e08edf057e185423e84ef0c0d0bae83a84fa82eb104c46b890b01be20a407e843700b6170417585f701e615e449f817485d7016c2098f1506560c8c27c85c10f4e242c06f8829086e146c27d925b10da0b4405281b916dd05d688e8e0a81bf037c0a7c125232900e601c817c81bf13e402d85c10aea104c78a84db11ae0c8c49980df00b63c54191804b0b821e9c09284db0a360b5c0a78f2f00de068479b84c118120bac07984a1164a0ba401c816d02e9037e7f587a7167e04940e485b701f60a5c16b869d0d4e3c1c2f982170b8a1ba41689137157a03cc06f46e9a23a18322bac05b0a3604942ba8655a32a39922bac41309b6251c2ba86050bfa049432a45758826235c27c89470bee23cc092805b0b8203ec56f85af1e9228742ba848501d60adc66f86e911e12b7e07d841311ae13e44a386050bfa17dc47981251e2a136c02d85c116de147468a88f109860b5c1f2848509424a8c374494791e6136c78a81251876016c28d832312663fac27d8f49143a12140818d4502b2242c02f891691e73c54195805a8dd324e45de88e889f3104c78a805b092b0a1c56f441380b63bb427c84131dda016c28d89471c8a2d12209ceed0dd2104c302905d15e5104e374882911e63bb40e4805b0b82146c02584131f463d2c19b44139dda016c37485cb08260afc41488f30392136c2e0847b06be1252209c6e910523bb410a88f30392016c26a85c108260c3c7a5d1b70929104e02587d70a36124c4df8413100707bc5b746e9a52a016c40185550ac61ba2401ceed00b613542e0851b1ec2200c7ec8f6922020a7c14d80a501bd200e28d805b1dda3de45928f6100960c743eb802b1e96146c02d8b25201a200c0a58a429ef3146c4a34f619dda016c28d9101034229c2776c05b0a36465c2fb8eed06560c643eb84d50b82146c5b781ef220103be077893e91e710dc21f88f28e1f465c30285fd0e1e130a374cf4b0dd13bb67768f4b91ee10cc4854eed80b6146c8cb85630aaa4a54374c9011272242c23791e889b71ba426d8f15064e016a374c4db1e2a016c18c832b064617043748f6110322ee450e46e980b6136c78a83231dda3d2c49985e31fd61ba2776ceed0c1f183c4904eed8a4a2d342178b10892b235c49c849511d121b649c911d10d91ba63748eec9ec314945b68add16222dcc5a6917d16693d6e2e38b729e973cec2928b1108d62d3279dc92108d6242a781cf03118d3cc65b6855b13453cb605580b907d93c5678a88f70a4a2a9a78ac52f0a4624c226dc05b09b63c3628d910103de1e8c387904a89b73c5402d851b09aa39940eb8b2509b634a61fb831f176600aa26dcf1500b6146c26a8e6503ae159459285c10b963c34601886109b6290c18e8d289e2b016c28d870d220123ee47d890a9e1f13541998d4c9e1b016c28d81250e1e10a24a3c04b128d370e21c8dc29deb0fdc3bf4eeda47a163c2e390ab16253b2609382b4928f07644a39100930f040c4c34ec7a54210bc4b2450f8fae378a145c2b70a1e16c414547b9863a1ee2145c28b09f5143e4eb89471f31136e2e083371f4641fc26d850f08453b062ac837123b104160828fbe9d530c5c3f04e498aba3cb2718c2851c61390623886069c63429455e4e2b88de2bf2712c3ff230d385e0a88155021201d247cc46708de23e247dc46b08de23ea709c0a9015a129a701c5c30b6a17e420f4a038b8617a41fc85b493bb27742368a029ae744ec0154d4d8b860fec4df42eb855a052415a42e985d20bac05d49678b660aa4215491f890216bc3b3841e8a1f143c213812905521e9c83247ff8b86107c89d911f092626fa295c5c508ca121c38a44138b5e145208cc19f0175016e2e588d9023214ac2e5851b0ffe20e4209890b23020fdc8989087062e049c3eb802b0eee1dcc0f7891f00b5104e08c852b0ffe172c49c85c51ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b4517807f0db20eac141466d950e0cdc18791b7212e12ee7568518854b143c1529075009a01c6199831f09aa17043eb8a0324b61f4403842ff8046405447d88ea854b143c26a85c1128e01346a68f6920be0bfc18385f50bfe19b425d82a51aa119b68448045191e0cdc187914a854b3da454384bb02f20424729816d10c619b4152845b20c214626a6c5c10a1e251c0268f6909aa0adc601893f148612ec8448045191e316414d8518843717ac1088d4c80e3086c79180708a1f172c7ea850f0aca08ec0478d069d93425c7328b25203a014a683c31f0fae412484b85451cca2c94815901d1d91143e2e59075009a17042a2850f0bfa17d427d85af1a0d143e2e58fd50a8a120483885f7063e0ccc277850ea0eb346416f81e0a0e3170427d85a90c0d41be92d80a49fab172c7ea854514813f567ea804d150e086a834c545008a2d52833c2df20393f562e089479ed211f402b8d1920ba224c14c893f1faa251c62c505d856e015a82bc12502a11dd63ba8d6b055941565388860998b0adc6624a71856e29c2829c2850f4d234e2b089b0919f234c13488cea09b11b434b504b86560c644af5049863e0ccc10887e0a08740fc7ff851ea07f248423689009a530ccc6945035956227dc6a989d8a05b11f430a82eb160a111c85b83c107d60d943654b519b46167c5a8502b8aca136450e808f187d40a62ac8b78a04f0cac18c818c9ca3445c72885cca047165471f501b81b208ea80ace791b06080475d50118aca08ea475c6971c7e179c475500793fe10e44e447438e86330250bc40f12ca285c58e4e2b841a13042108b2f0569382e2da9125084d2c662e987490dd61cc420b8fbd1b4615343ae8b1890932124705843715112a362a2911f0d96394a437ce2b151a10dc4374f858c2a39026d9c4330b3d230e6d988c29bdb17142f0814d0a3e1d244618ded0aba22f2461c8c30ac223f2703cc4f08b201724cbc99708d625f26ddce07126d066e0cd8e3e846b36ec499419b846a066a116c22d1a31381e7038a788447088c7c289c09d570dc47554c679ea2319a428c43d10a13fbe7f7892890a710dc4294ff384de35627f8c55d15713fbe2ae89009fc7231c2b089009fbf20ec2b088769fb32ddc2ab8b689fa7146c7694bcd8b722f327e8c37108a13f3e2b08ae89f972d242ae8ad08a07140c435435180660d4256dd1b915b522a611a869711512c8e516846f146d12ce522846b146d12265918b2708ce2c0a20ec4b3091210727e3c55d0be502be0d280ae95b72b6c2b089a09c7738ec4d74ee786ca1322054c8611dcd02560be8095015205b27e0cb1b08ce2d027dfcfbd08d625b27decb1d1f77434458a4fb38bd245627d6cf9f16d13eae00e802917b20e0a7cfc55d15d13b5643b855d114539062f48e409da716e48d748258bc22092586c42f16193a2e58e842f16b5398e3298f9e97af2f5c4584aaf955e20ea71dc55f16d12abe2af88a292ff15e46b48ee08f431dcc28c46d98302060c36c8fbd0f410fbe24183a107de2aba49ac0dd07820faa481c1f71d5d20f648189348803414c200802a905f20bc4bf8435107936ee2ab89289b2724841e689008977004c6dd830486830d0425d45038a0622726b8cd931acd35a67d58aa88a070f3443b45019ad214042818ed49ad33a4c27f8e9e95df2bbc6b484ff1ae112ee76884bb1b05364e74983531d2d36166c2916b1abe07ec7374d859d1638ec7314c7380920cea577c5011b2508a61148aee8a97152c8cc491981ba31ca1acc35912310d061a08d81069e35fa1a0c357068124666c28ed906a63b4a481c90306e224627d5d0f515593e9e1e68ae89f3b3b5474f85031dc13e564e882b09f1f1a1c1054f8d8d0a082a332c665028516662dd87410e46138c2cc90aa9b8745946e14f81824a30ea6e1cdc315111bbe2f484770cf5037e06f86ee9ef32874287477987f21de47b0c30d08c13d4e2e385c515bd3d2e775824b01cd247e48f923285b3173c3a4874b0e3e0b627a4c59908292c8623b816b20e10f461e88fde9603368c38c4afd95fa2c042338b209e8b156c4a549c39b1a321c11d439186e20e423bcc3f913861de2424ce0b10d52116422842f10913cde4e089a89e4f13546f14f1590fa05ac449485d90ba08ea788d141223e05f249ec86300b922ee45d88ef039a24f24adc55b12b53c3e2ac88768bbf120c2ef4069875e01a2618c0cf18610ee606383b8883714dc88040ef883603ba679c4771f5921f6013887c94bf17e452f49fb80fa27ea31bc46b19e508fe11f86369e1b178c85a42d98b720b62136c46504d909a6235826885bb00cc16e4eed819a4722007c187001d01a60c38068812f07dc04b41ab819a06aa1fec3fd19c9112e234844a98630eb46184edf8bce3d4a560cac124713986024833c9ca716d45d4841b19b538ae219843f1111370e2e58dc29c1710cc21f888490db17a4436442b814a43ac2154de9944a38fa57ecb0115f934e630285f70b6a03b47884d1588d6247206fc46701bd2ef64098fb9101105a60b48a3a972f394c5094b579cc22c525a8cac51627156459d4af196a615645684945928a27fa55acc1b219128ce90b8ab508d22bc2513ca3308de289a57dc3f521b12b2e69c8e2b159522a65898437115120962f18825085e2d5a56fcb13085e2d42552c72924f5) (ReplayFast.packedGroup 6 0x473209bc46f08660bea077c09501de047608e925d0046086418786971d1503be08e925d004603bc51281370bb2370a09bc5b70d2e187428f8f730b222c74219813711ed03be2e085eb050a013423e80ef18b103e692e80f8823b008c08e85d9035d047692e840f24ba369c59f8e3e81f3174c3a486eb2046285a058c8d312e5025607c8327012a014c85280f9035a047405881751c8a0cac18c87d707561e8a0d6c095080603e208ec09500a6172c1c580f90b820cac10d81ad1cca2c9408e421b80a60e2c07c832b0b82172c10d84d9023b047450e421b81f20cac18c80950aca1f5c2e0821b14862dbc07c809500a64294195831907161f5c1d5c20d024a10a45978abc871702c404a80530b96185c377838b01f2008c2e6802502ce412c16883ab035a39942658b1901f635121d5c09501f217340129026823b16c485283fd023a407415a409581f20c9c04a42e9839639a204ac0b1009a008c17481af01290c3e187838a85d3289492e83aa81f3125c2e582e90902008c2e08f5f06660c7c08380f8892f3e0c174c5cb0162014c011861705d21bbc1c58dc30ba61d243758b3f092d0ba692e804d144a370c1d540b181620c9c2e580b11f06008c7b39131020e0c7c2e080f98fae287454640b180a6172c05880f905d20c6419587d7214a0afc15689a51bb10ba617480b1080717042f585cd177203ca07cc05301620ba407c865485d3143c011925d05d2289420185d91151100e1748a2524ba008c6d38b290b6e037c34b851f0b1e171c57089f510e50ba6058832b050a170417485af143a059c66f42e988fa0ba42f585c101e624fc0bb80530b960afc16591dc85d302c492e802308fa16dc6d38125167e0b5c71882d105d22b546cd848501f6467c10b84028a1f193c28780530b9602c436c81ad057e3b220d6c21f069a13841b48365057e39e46c18ed7035a429474c46d98162193c28780530cab049432a812506560c643eb85c106ca109c60490a51c55193e28780230c9d03e623e80f90b9b08443d140f9850a059c081811d1e2603e2287c0530162008c2e58da70b9a143c14285eb0b820afc76e84ed06ca16d426090a508422f9a287c47d024a0b5c71882e901162bd2077c10919ed02c62e580230a1e1b6407780b1109103be6d380ef144a49744249191090a0b8c10b8f5b0a3d1b6628780230b96193c2b2847d1ed202c449f906902f9193e512925d1c7e17666d380de8b9b2cfc92e80df1c7d143e14285eb08fa17045d48c5919b633da20cca2d08d228fa201c78d0e321d243b643fd824e0afc20142fb8b6e29f43a487570b9907862f385e3146902c62b2814f0161066e1698a4a812b3d4c763809481df3ef42198d68812b209428f405380a6066c26a8537065636947328219009a078430285fd0bee0c6426a85c1069626fc3eb80ef1a7205dc4368094843314dc387419b80a60c9c1fe821908320be409181750336086420c82f902460bec37782df0046143a20cc19b04320b7c168856518560ff401185c104762e1c852902d02ea008c2e98d850e921aac4748c1514261cf446d42198336159420c83fd02ea014c0cd85650046086420c830f0a1f174c3a486eb035e289424bcb511c7d10662e082eb1f0a41ba10cc19b00a60844825419b84320b9c16f82e507fa014c011925d144a066c35984468433125c1fe8053004608640d781750831125e68c804d144a0ff4011925d033706bc0cd430f86560c641874419a4ba103e0268de887fb014c1fe8565056e17040928a710806086a1fec05307fa0b9415b85c1024a29c4201806f043609dc57643fd87fa40ba201c5af0b52308a1fec2b712ea3e6c327421b86d213ea10cc24b0c2a40ec23e8d588197041c141405380a6172c06583fd043209c487c821b20a90866065821907fb111c49a8b04854b0fdc5d9828386660c7c7bc40cb804617042e580cb054a159411d9049212e023c18f87e10fae13641fe914108060f9c3d3925b0506341a201c5651856170481643fd890228f408583fd02ed0a962408f5f06660c7c08387d7143a3de4501925b0fa1032e02980230b960a942b2823b019630ac047807520a90a9602980230b96032c430804d03c240ba065cd19160a41741688485233e21ba029c2a50b96014c065821ba09208ac2b2827121f209bc10d85451611032e06582a50433013410c430f8fae100a065c2a500a6185424085c122f610642b291210dde496c05282f90925014e1528023092e2a1c28781af00a6289471f85cb054a125c2b28a8700a630fc0478337061e1704834827121f2143c01180cb198a290c81081af07ce368c37488830a0620a46cb8e7f03ee3b5c14d8eae819728940d780fb1c7e368c72886e880a7172c1528497150e143c01185eb050a0b7c8e8867f0012056492d80530a920fcc054c1af0ba61d2437586ff081e2c5455c8f1715ed014e1f3856504e243e410f8579214a15147328b5500a600b415b80a91b3a37947808e5b1dee3bf4124804f01960614654450f8aca17042ec82ea892f49740118419009a06bc6f44419854a246422343ab835e38fa10dc56509aa1704199831f04361f5c61f90971406496c24b908108321dd2152c0230b82143c26a82a50aca30ac11d808f1b1a19b4824831f212e1f5c501925b205a0f9c141c4fd1bc6244c473891b101e)) (q (ReplayFast.packedGroup 6 0x1e8a176c5670126120c53b420d850e2c9429a90a505620ab4108820d02520bb23dcc31d1c8a2c9401581d70f711c3e093870f171207ca439c33307f521be2438f891a6511d62f4847504f121867e28f871a652156775805290a7106c0f785370b8246d46fe87a290a32dc45be8b4115d208dc5bb42af82260aba225c4d1089521362f482a487f30fe42f485c30096439a065c5db09023d7c2fa80ca9093256c53a484589f6012c5b74833941e224a415c4830ac629da35cc4830d7120862dd85bd13d1207e18e83310fad203e46c853f1ce1201613a88390a8e39c23c6c5b91c911e265ac846b16351de6190924684d70fd413544c58abe1312380c05d06de1c0225ec1d109791dd63ba890708ce243a3bac46510651db60e789d28ecb23fc4ff475794d611ac52d475184c6252a173ca13039e0b9a3a2c1cd2002231a0e6c1cd03a2235a39ec28722763aa238ac55f118d0b9e50981d111890ace1738129056517662ec881f039e20aa387c28916f51b6689f83848da708ec0dc90668d6f0ca4754466d85ce0c0a32ac5e70bc62152327c5b908de3b0a197c31b065e1f82325c55f03a23b4a312c4851c35188e5ac8fa7155513162f084c48bb3074441044c583a216e426245cd953e248a2d5c2850eed163e27088ba8a9b433c509452b89023d7c08787671c1a1452287d01d212e0ab225ac0930906403425a817889f3030461644c78d5229a2262c61d248a3b4a25ac0eb127d058685d816121a6017224bc109012111ce4228437087a278220ed1fb13d1103e2a38d10880700a47fb43fd90a2214c51843d1a0fa1b4c162423984722bca1dbc19909890eae2af894a8717401461a871c820b170c1fc879b02090b662ae85b705b216342c590b88347068c50342fb8b7e2e92171c4730ef10b86233884c846f178c76041ff819e1d120d9c17d01d629920d1c55d13b104768b688c681df1cc42a640a78396267204ac023014e025408e80ef1d1a24e2077c55d15d5029e04a805316d5025608e8053029a1d2438f8095014e2ed40d180ef209a0e2a0d1cbb51692413456c40ef948a2e4449040a7812a04740298bb501de029c2e285e10346133c1db9042834705343a4871f05f624ca053c2ef1f062b64160814d0ea21c5c5a48809100a228c053846d087a467c171841d096a092431181a30d6d03be0298095023a03bc5da814d0e921c7c0d982fb120106ce5da814d0e9217142f0830f0366133c31241b3829a1d242f0830f162903be02980ef15b22c2c5b18b4922fa2cc423b8f1481df014c56c812b00a62b2c1778b0b029a1d4438b85c51692202440280a7085e467c17184b50e2a1074124818507a1029e24284c7169102560a687490d561a7c08e80ef00a602545da822d014e29240d988e8814f11f430a907d01f632640bb8159058a0b4468c823718ba16ac48a4095829a1d2438f85e1023a025405381ff061e0e2a0ffc90b1722073c8cc8a34814f014c5da8ad90d2e11bc5854095829a1d2438f811d00a62ed4053809505c224040e7919903fe21d407e8ab685c3047404a847d1e2a029c0298bb5029a1d2c3a485e105c10256053814d0e921c7c08e80951202073c8cc8ae2812b03bc04a80a700a62ed40a6874b0e92178408e82e1861e16dc7468d531209029e0298bb508fa17142f082e11e2a029a170c05301de2ed42e285e1012a029e519851e812b11f430a809522ba05ac5ae81090fa608dc0538d1909360b82187c46f061d0e2e4808b91039e4664515430f8aba4462116c61500d60b7c116411d9436014c2e5900902390bfe3a4821b8e3e37ba08ec11d029a08663a4871f1bde284a0d6c3cb0a5504760298a0681df014c08e80ef035a2b6c011916d1d1a232a0d6ca1b01df047401180530b8a06b410c889b12d603bc45e8b91076e2544265923281df014c10d802311360bfc07788c085ff014c4b58023029a1d2438f82fb839e13aa10dc96b0046226c463814d0e9206ce0e781b303fd086608e88d71296008c17f41ad804605343a485e1023a014c10c889b035a230c10d41ad8046226c4b581ac8433086401182fb05ff0534123c7490e3e43fa10cc023029a1d2438f85c51282250c2ae824705fe10dc28e882a823b014c5b5802300a617842e2814d0e921a7c4ce896b140e147c10c811d13560eaa10cc0530432008c0a687490d3e1d2c30a80530b6e0e2c47e8d53021a244210cc023029a1d2434f830f04310eae4c2867f15810e2e0e581b3052d0c3e4b58697146619fc51389ab13aa11bc4f142ff8eca23d427542fb918617840a687490432086c44d88d6843722f445b88bf08de446210cc8fd121211bc6f641ad9d1a1a5c4a1846f1281047648e88fd01df11b46f640a98c960d0a04ac16b0f123ecc24285a71e9a467a038ca13039e24ba029c5cb00a6025403880a909aa0ccc18f85650fae36947328f271386262424940a98152025426a80710aca36942e08a8710ba011433640a9812a135403885651b4a399401185c10bd60a142a48e5313860fcc2f5828518b2260c424804519e62f7464c8159015101c604a80ef09aa48cc03840f98b8217a41fc84f881df025408e8023012a03bc42480f90b82135406f8c03043206b43d342198b82008c029809509aa03bc2e582bf24ba212407c80df20a609d417f41ad98ee1264186838112ce) (q (ReplayFast.packedGroup 6 0x17042ba420d81662aac4a8820d14aa27240598aab029a1d2434f874b0b6e170417681c9170628842f583bd14fe0fec17585551aa619fc54843fb95360ef453f820d14aa02cc555814d0e921a7c1768aa90a120fec54845098ab205343a487310dfe0dc488443fb939207245c1867f14410ef61068a55139202cc555814d0e921a7c17681c9170628842e085c50906158c1af8a9b009a0cb45448dc30c6e46b41fa80fb1f5e2a42176c9c901662aac0a687490d3e014c1768a210b1203ec8068961135623da176c0b31556083452a814d0e921bac2e080b31556014c241856306be2a6c1968a891b863f6c2cf80fb22ba2a42106c0b315560bb410683bd05a20b4c51082851bf20b3c548816702c60fec0298509065a2a24479852988ce1a5a284c20f04220cc40da893c87f711f416882d314420a140dc82cf02ce17ac2e088af0ae90ef610682ed08fa12a40598aab029a1d4c36387490d561a7c3ec87d50eba467c6b282f304860ef40c380cd17de2aa40598aab05e6097c87a88f7138225844e483d1144217ac142854910aa07240ea81d7052e0fec4b542ed81662aac0a687530d8e2a6c10689c911ee170405982ef0c2e1d1c7838aab05da25842b286ef1522121c8bf8a21050a01ac1708a8885db02cc1778617155616dc0e5826313822acc1688a210eaa37e453f8f1d152108360598951155504362f991fd0a3d032e7bf907c816727240868a9b0a5221ac1068a55034a189c05980cb15460bb42848a2103a22584108832e841b02cc313852910d6032c55185bf0c2627242ef8959144102ce544810d153614a4435866914aa0694235820d01962a8c2dc80b30afe2eb2334c10d153611ac313852910d6032c55185bf0166184c4e485df0afe03f47c98a208c4f3e4453f810d153614a44358a55034a11b40658aa30aba08342dc80b3175914a64e480cb154623dc15d810d153602cc7c185dd1512146c235857f0a2d1426556810d1536083417a86270d7a164413f8f0714421a842428487117504362df86110a12032c55185df02191426284810d821a2882284c0cb154629fc2ae847d0c22083455680b30eb6404c3fb851b01be16e4599858d19f90f6e240875a841b0b440658aa3041a28841ed886b139223dc0e78509151203f48f58aa88a13032c55189c911ee073c91984cb01962a8c0598aa90afe3cfc2ff84631fa6175a1edc28505763d72106caad05a63e4452a40cb841a0b44065886b07b62ab47ae82bd050a29541698a20841b2ab4065886b07b6142465f82bd24ee295447b8aa70cd21724350876b0ee21a7c36389c112c208344e489d120ae2b3c07d907d14411426065886b07b614242948a208a13032c43583db0a121a744e4827f052203ec82b4509819621ac1ed8aad0df625d42ee927703c6146c5538509155119a62428aad0c222a6c24391e11521032e4e48aad0cd228844228a9b1f2229540d280cb05a23e2c35e8f0712e613545538d6920d9032e4228a9b0cd228847c88a55034a0a141ed8aad01962a2407e843110c23c8454848bb98522a42422c3db1b2919a61ed8d9504fe0f6c2df80b315360bb452a8613108a2a2407e846b0cd23df454885551f65211617690fd14a90bb6556827f05a6069454980fd1512120417643db955a272415c82bb14aa21ac1ed8a2105a6256413f810d15122a6c07e8a9287b70f6c26a82bb10d60ae452a89c9108a2a6c0d28972908b256c1edc9c905720f6c4228a9b0c22295455688f712c2098c0e58d3d144217ac55385c90b7a22ec53f8aa91ad208dc6fa9160908b0ae452a88f712c2072c15d886b034a231435f869f052e03ec07e8ea715110f6e2b28aa7139216f455685bf07b62a6c308810d1c82288454885eb117629fc11b8aa887b715945568aa70b920ae452a82bb10d627242de85bf034a21142ea8aa91ad213441ed8a21224e118c78685590e9a29fa4b9c285155a16fc91987a715122a4407e843110c121162b282bb18062c945568aa70b920ae452a88f70b7e15e46b483db14ba288414290a5108a07ac26b891d024e0ad416882f522be41b24a0c69f0dd625024b5c0fd1511256e29a901292b312040868a9b155a3e4452a81a505db2a64545410d9b2a043415c8a54821b18442df82c111ee27244ac84791dea043455682d3138a258470f84c909860bb4045849f07d5256655689c91c9621ac54480fd106f20dc83e4951955a171455189c90afe2e324a3c56d0aae0e2a4a1c1c901292506148859d241d1a0e131868289b717042f584db050a3162341c1cb173a1a0c4d54935916e29ba497c98b04c6245a462c8c511ed248e2ac91d6923b075c0ea802a808f03a45d48046847f146c80941f5836208fc0fa9182923704ac48848ef82fa05e407590a88b1f163c47789b90396256248cc42708520ffc70949138476092c3cf491186d2300a487d0910f2d242629a8e64920f25e48e189e291ff210452b45ab8bd616aa47ec0230b8a147a11bc469046d22ee2e088ba91f716f468448ed82163262475c175093211c46f948db88423d42465c8cb105a098c41d48d392fa098c52d48cb84c6217a111c263044523165f58960918702e487048c1993a2eba45fcb87203601e245ec07901b6132245dc5631e310ab67f681a11f520ab245bc92904c62672454c57914b9226e19583190e1e) (ReplayFast.packedGroup 6 0xc067498e9901520e841ca8dcd1d2a0d841808379828a045a1b0c3951d2a38f474c83890812003c70c836106aa3a7408583570c32359a1b0c30b01520d1c7ba83751d361b4422283c1094e19640cc8351971638ca180cd6705e30d5c153c30b076645d454a40a9815238f2111c00f10fd07fe74a8cad1d2506be03080b281e305d45eb40d5818a0f5404240d38cbe050a054c12b001e088c6b380a91c3204b45ca8dfa8153088c6b3800f1d3204ec0ad8dfa808f0e341868e94801f03c474b8047001d02260118442801f022400785b3084e0a9c00740899c7a3a440698d67007e034c6b380d91d0e09040448dcd00f6003c18080f11d2e3a4c3eb8055061202a2069c1850112373418080f11d2e00bc74c84b1017b196c31986751a25022618080f11d2e02f406980d51ace3a1c71e82f1030a3a640448001035d0226258813f221e196a007c0f11d2e003c023c3ad1d25003e74c80891ace38f409f80f11d2e12c47e48e3d0112359c00780f11d2e32246458031006637ec72f8e93077238642108046835f013c77681ae81133a4c0698dcd001e03c474b808907120e3484c8e94811303c474b83ad1c7a3a641808c310dc61b84818863b17e2034c6e680bd010901a671991111d29003e0788e971d36003c2558e98801f3a6c749800f1b9a38f403480f11d2e0ebc18081ff1ace036474383610dc61b84818863b01123dd474a4089817a02ac1a880871cbe334410f808886a30e2418683c683ff061c0788e97075e0c0405e80ad03fe1b8c38583d307120e3474a8491070507fe01783010c620de2034ce9f1c7a015418080f11d2e07fc3b486e30dbe0d44384857300d10d4618090310e5907fe71e807b01e23a5c18081fe801f3a4c74d800f1d363a5406a80d301e23a5c05583bb06a208bc66843519ace25741a88e5e87770c2c0788e97075e0c048ba400f81aa3a1c0788e97075e0c040688e3d00aa03c474b83af06021b8c36f90310776314c00743bb81aa3a1c0568c8904863a7c1cd8381226a3eaa1bcc65b1d310d8618080f101a23a5a180c0f105733a5c140ce9904df0d3c74940f1817a037406b80db1b9a359c017826f01e2019466089f904af0d5c74940f18c5e18ec0788e9f01b6359c06b8dcd005e037474380bd010618fc10f82571cbd09be06d8d671c7a088e09f8e9881e30374743824301b6359c02780d71b9a00bc03d8e3d017a32246458e9307763a641ab865b0c5a18bc77686c90c763a440c3818103063a6c7198e1901e218fc72f40f181e20a9c46d8a82835f1b7c3c2416198022ffc30340a383962b0a04fc765013e087c02680a3013e1d5c25981610d063cea0c9c263039617c43a487530d161a7c140822681df37e41688222814706bc07780a30046027c10f804d0bde17c40c9826f0b9a1714467916d106234544834193832603be07784890572027c10f8fa509aa17041b042b9891203bc26a85c1014608341b042718b821ae2077c0ef1e75064e05184b51df21d92077c09f043e01342598bf50146027c0778b4d0a4a05343a4869f13561d92077cbf51f7e028c2f8846b0ffe2c440a681610e92134407740a38eca028c3c484890bd2170430986b9035d028e25a848908c617a40518f6b0f11028e3c4809f03a2087c02684b304fe058405182d1181d028e051825f0572064a137c8e308d6237a051c27f013e07440518b9c838b2e74872868c82c32c542358b52813f11d40b0809f0c3e06bc4cb81c5083a2bf20b0c61f0cfe06bc4cb81c508ea118c0b085a50bf6168c18082b704de0fbc84b82711d463efc46c8d1684e3168c28c426f8126159c138826f1a4a2bcc0b2849706f23c7a180c0930ace19b41808c9114290c06369830082c3118c30f867f0bd206bc4cb80930ace1dd40b085af0b623d2c7a8850e82c3118c30f8997035e159c04985e90eea19fc0b081c508ea425c28c8ea31f7e1bca3bac2b71ad61ad223ac997035e187c23a848882f7334c0bd441d8be21072206cef11bde1034583441d883a3a343ba47d599b243ca3b8c023233d187e4cb8489035e187c39cc16b1a49187e30f81ae8d132c9429d8a868c3f118c3ab84b30c3e11ac5ad82c513fd187e4f482c5163912d6585846b169105861f7825102c10fbe39c8eea86c30cc440c431d83b609d47384281a4e60a5c14082630d8e1a244e08beb041604e40c28c1708d60d82073c5c10126403469280eb01ce1d3479486ef1056299405b913681cf403469280eb01ce0c7448e40e7a01a349407581c51dd6039c198831d005608441f740e79dd6092c69285f5038a17040b58e0701cd125e241805d0c3e116a1f7d09102d909e62f591851f4107163dc84830b82024c2b2832d201a349407584b5092e0c8c18e8a5f00560bac13c8211038a1514436816d07de461487b473fa01a03ec06542c585a6024c39f86bf0d3e1aac83e918b05891cfe456825f1a4a3bac0ac873e87c316ec440432587c20c9449e475d87c20172149c29323961a9427486fb8de23d22379c8d91dc119a634f86ff1c9d18de2de90b28c4f031c5f7423998fa22bc11c883303b915fe07e8e350de508e611c81da8aeb160c03c437f88ae0dfa08cc3c102310fee1fd88c88a1322bc0ec43fb87f6282491f894c87f724ac504899e877b025441e420d863a014a059c0b31556008c1068aac85db)))) (q (q (ReplayFast.packedGroup 6 0x1c6fd800f00d2359c01880c70cb603543178633048218ec33a8e87183e00440688dcd096208ac4c68e9680d300d474f8e9b000e003c60f819d02a2045c74d80351d3e003c0348c1f033a386474c80a91d2e12c405a8e9280d3033c7978e96802306140038dfb015200446ba80cd034e087c74382ef04e500d60448e91030a3a640288e9500fe001c6fd8249018a373401a80c1002201a40c180d5809e0392034ce9900d2095c6b34069818a373400880071bf603040448e910492061474c80511d2a01fc749805506aa3f5c74e863b14ce01a46ba40c59d36003c6448c8b018a0d341408e97078226341d080d4818b02247488249030a3a640288e9500fe001c6fd80c51ace013c01880c701cb3ed432d40c581123a441248e991d36003c6448c8b1d2601540628e97078226341d0836701ab046c79a83e8818b06140288e9500fe02a406784b117dd022674d819f001e02241e0879481133a640038dfb01523a5c25880891ace00c47e440899d323a5c0078e9b0f223a7c1408e9300a23a5418580c51d3a0da404440c5818a407a044c0110111031681886e3174102266c68dcc80a302240288dcc8113001c00780810112004474d80c51c66066456b85a119323cb2062ce3d000e37ec00880e50302044c3388f2b1fd2057a044c36f0112001c0a2801081133a6474a80071bf6359c01880a90916375474b4085800e37ec01880a9077e3a548228e9280d3087c72f82211d0e092c0078276808f11e419a4011802235c40088d67000e37ec04480e51c663a5c01a80a9010a0e241c68e95061a0dfc74d80691c79004674b800f0022012c0038dfb00ea3a4c1d68e991c7a0d3401a8223008e0352008c00f1cbe004410f822120c63a1a008ce97018a001c6fd8035010618f481881971d3a040401f8089002202a40078075069a38f474c8e930962309c1d68345030a061c2808e910f223a6a0cbc101001e320a080c1971ace02a46b8876081133a5c0038dfb006a02a474c81ff061a09bc0448d67010a2a543b083890c5e087c32681010812065c0258399066e13dc1b64197843e003c831819681133a5c74c81ff04de001c6fd803501520a9c1c480890202194435d90991d3612ac22040899d2e07fc18682a7071200fc204833706d20bc474e8e971d260eb474c826f018a02a41eb86e30dee0222178c3af1d310a9e74b8e93075a3a6413780071bf600d406a41ff9d323a5c0038dfb006a02a40078e95071a0a9c6b381ff069a43e20ffc0071bf600d40ff8e96854f0d740424223875a001c6fd8035069e03541c68e950712031405484b117421b9433a81a90efa061c719837f1d35065e6b38e5f01523a1c4ae868e80a3001c753804507360c3419e819700a232243da8a1d1031065e1cd909880d312bc0344113800e3a640898d67028b0c3401f83670cf1044e0038dfb03020ea474b8f2b1d2611141ab839e819b03345e340d18152067470c83b11c79001e0688dcd1c7a05bc7198181000e044c0a281839e5e359a0a2ce93095202a406381a90ce618c40a28e5f0d320d5c74c4145845e2632089c0d11b9a38f40b78e330302001c25480a91d2e033c0d486770dce3a4c1d681131ae20f5a089ce971d260eb471e8007095202a4067800f1d320d3c0a240d1800e12a40688d671c7a060c74b811300d302fc0548a9500d218cc74d86751d11060e0c18e331c7a03446b380071d3202fc25480a9001e3a4c1ab8a950c6619d40d48f6d030a3a6c74883c1032d060e040800708fa05640bc411386ba3a62068ce3d02263a5c00380d1001e3a6425480a91d260d3c1d68145816a056c70c40b583060ec405a866e8227001c068800f095202a41b38379022e38640858e3d076219cc807822306a103460608e3c810b2a5405f8c48801b08f405d4007801a001c1a680a906ce359c74980851c32034474a82a71eea3734368865902de0d42068cd671d263a641788346810b00340078085072a0d82042c007001a3a4c1b38d67069a02a474a808502de0a9c6e64085801e001c0068e3d1c6606047498e9507660d9c6b380c71d320d3405480851d360f040ce80bb047a0df2042c3011ed9003674b8e99075e3a6474b8007069a02a40078e3d019e02140ad8e931c320eb40068183047a02d433786df21de0344177879f1d0d02d67f290030686004482740859ace3a5c71e80b51d36001c1a6806902263732034c0cf015200bc54a862f0c6618ec33a8085207a1df41c480688227359c74c8e97015205bc719818117f619d470e8e92816b3a6474b8007001e044c70c815b1ace38f41a68f6d016a19da089c1131e49001e7498e990776359c0a2838905e23a5c71e83ad06ae30c437190310c620d0c003865a85e302a41d083951b9a0bc474a41459d260d5c0a280a9001e336c1868e9505e23dd46e686d102de19d471e8e331eda060474d8bfb110e3a5a1ddc049001e01d2180cffb1ee9088e02480eb1c2e04420a2ce931d320c0474b9087075e3a641808e97069e088c20480a910ca11040a286f91c3a359a111c223069a3a641808e97081202a400783f71d26339430c8d671c3a1be422083af896238f2111c10b0602088c1b64347801e0d82180c301001e0d1c1b0c3bf07d90d1e1b0834d0602003c7498e9908123a541a38e9b07820fb21a3c30b01520d1c71e436187ce) (ReplayFast.packedGroup 6 0xaec0d381a911ae0fdc4998929046a404c28d85c308fa245489d80fb020e3edc6f787330e4e1a9c83e88e90b5624c493d8938835303744c441a7a026230429a82a5223a22a20d1c2df045a3464945821318de37aa06ec939160a128422383c1090a3e4449b877105a2037468c41978d2e24e20cac5bd0e321d240c08f91126d061e6ca8936830717ac26a85c10aca2c9408a8285080104362db810c8303008c0a6402189a200820bdc5592199057e70a893882bb232c4144151807624c20a5c8c32122037606e8796828f230c6214145839e098c2738f8c827b2df41698a78823f0afc7ca411d865a014a008c53b0021046e23c875a822f11ec3404115809613ea089c5c922c104462b0861c820b0dcc49689a10396282a036c5d900d9040618d8d7281e7083c19240e38046173a067ca13019e038c6a540cf819e27dc00a89e908ce286c01185c5027903be2e0828a819f033c3748023002a27a44ec846f0d2e286a067c01513d2033c4a284371f02213a067c0cf01de039c44740ef8046174c3a487310d5626dc50985e3002a27a407180ef06de15442c6859b04d20b2433389fe81df284c2f1801518ee286c04f88fc81cb0b4c4db4015804603bc50380e513b200544ff846d02022ac408289b70bce03ca082c101002a0132080c0e501de281c02985c303aa075c43981010bd60a143f084d70b6904060778a0701ca276400a89ff08da26dc2f386e901e738fc193900681df008c00a89ff1f06213c21e82190ba5005600a80cf940e286c2e2805b9426008c8284015819e039402984d51ece0c7c27b80150bd2008c02d925b1a01033e50680e513b2033c8de884d140d033e50685c701de11e407285b713ee033c0298327063e272421f8523109e173c5df874b03aa40d2067c0e513b211a42f285cb141a171c0d180cf0a3d03be07789f701e603e407289d901de27dc50d8f0b0e921cc43a38f07141a04044b892a5142504061b78923142503ce503802301e626f42e987490d56286c01180ef13ee03944ec91c50996166c5018285136e222c6918a9681e7008c50380e5034602540e488fe81df03944ec85e508d2286c2e280ef034648f2077c0e500a6286c22285b71e161d2c81a81d51a51039650d80230b8a284c1969051140d038e5098e2701ce3d1206ac75111ad0346241809302f5033e45a8a18818b11ec8cd40c19b0e07ec75e40b59d8a361a055c215117d02a60e490ac8133075c1764089a00a1c9c353828f0b2e1392036c8351096072c4134035811200d40ed8275013224d44ce8929140e072c03682bf1cde38047c18b0b085e04945a48c3b166214a45b54099811200d43a28099129638044204099806a022404c80a9048e053450d40a9806a02248b64099823a235a044c023006901b613a893505d224a201ac9af04ea36ec0ed83fb1cd20afc01a900918c238ec72c84f1126e3c6c5be8d3d14a23e0c0778fc0806b076c6dd83fb100a01b45b489af1b7609d473482bf1cde12a41a68a1914f224dc2738b7d0d0a1afc69e820b04122fac4e08a5103c60b440c28285056a051c01a8df680db09d40ed8dbb07f639a415f880518c6203c044806d16d1022604f81050ef101b613a81db1b760fec6308e3b09ca2862034d27116a50146034841b00a206e444d40698b8201a426a8051036e00e424980f30f4501a602881b7113501461918053002224dc028841b1b4a17dc19585c109aa0c644df85b3100501461918053007200440288069064e071a028c5c10bd20ffc329857903d619f402840698646014c008832710422142028c05100d236841008e8480d3081c1018d6280a33b346be82051ce500e6034832300da01440a4814b232a13ec732860500710146036832b00d200442e0887f01b20afc03180510bfa181485b830505422462036c069013201b404484fb023e2872044c36710a601a404c806d09de0c641918053002217045b88819031646441f984850ca6022204cc099170e01a443f80d920221c3204cc0690646014c008841b10fe2dc405580ad0afa00ea044cb7715d2112c5a04085970e23ba034c06903721e8a034c03d0b82018e0128dfc8077001c8058f9c8023391480985dd002200ec48c82bb10fd00ee2ee83270bae004401d8149170e004a028c4fb0656287201dc03b02960442008c5d70bea17f419385dd202601448aa842909f600440a3903880a30cac191836d0b820f041f689190f46287421090de80232d142eb836d06460cac7f08012801f2cec5a9848716f1001e0038e3c801b0b2c80e4007815200440c380071d2e033c25781a90ce6001c74b8e93001a0d3c74c400d80a23a541859031000e201c74b40078022061c0038dfb0152003470c8115201e19643398633001e08f404c81a705de3cbc6b3808900c5003e008800d1c32001c6fd80e300d20d340288e95076a061c03f80a9204a05740638e8722f6359a006cf2f1ace02d471981951d32031c02780511d2a00441da818700fe02a400784ad010a003431340b59ace031c0038dfb009e014474a8011076a061c03f80a908922cf47b7866b0c8a1a4c337823d034e0bbc044c261189e3a1a034ce990022061c0038dfb095a060c01ac031017900460288e9500220ecc749401180220ae474c801104ae060a008c0351d3e022474881851d323a6c0288e9500fe)) (q (ReplayFast.packedGroup 6 0xac18b831b0b5a0a0c1fb8343021644cc213816f02520aa414e82e320ca1e842a085dc86870cac143828900ee00ac2d6828306820c5c7c1914106360afc19bc3e70a8e0d6419b832486830cac143828900ee00ac18b8f8322820c6c2d6828307ee11e42118339093e022c6ca83eb09920d041928f63066d01de14283f700ee1dfc6d38e1e80ef0fdc1958287051200ac213829d02020c5c1f38f8300ee0c1a080c47f02010cde6098d410daa259a195c48122750c96005853d12fd0c1e1a080b282170fdc4c9810a8603450480d807285fb1d144ce411f824e0a24012811f1cf50bc67a28a1284c309844ff41fd953a220c0fe42e9842201320d4c32b06321f5c2e0853709aa06a420042d784b615f2164c5c10a6e018c0d487a285873f6465a80e715c90af661783068573229c29088a2856b40e453080e718f90abe1ae80b2854f0d5c059429388de073c2ae829285173c4430280aa850317e47888a4284ff31f481c42798522284a13bcd55015109ce35388a484df03f41f042698b2e193a130cb831489095e2ac85e308d20dc42a78d0319c1092e266864a848f1644071423d81ce014a11ac1cf052e079c37d86a4845b074c427422b8b7a17cc3588c1483cb14d40c141d3839e02a20dfc71f039e102a0d6c43b086a2c0a0cac95d0151042e7af85ff0bb5040e23e867a8153040c49c80a91fde178406e810911d240fc480819501f6235c2de8f7d0e821d7c2ce872f0de207fc485893324f6247c49840a981ba0424474804d020624cc7f585651272178406e903f032a03ec46b85bd11fa1d0430e89370e5e3dcc93d8297015224c2084c0dd020640fc0ca80fb11ae179c13f8fff1ef9040e46b810311d209fc0ca80fb20fa1a748238109126e042c30988f1058624e2085c103021224dc65f8103021224dc2df88d7032a03ec474827f0bce0374414810b035a242c04f8c4d122e17a47948f031ef906b6414810b0206042449b81950906041c2df83f7065a0c842eb810112221504521879a821703744908431087608d4485410991d2065407d88d701ba24847aa8023121643cc085843d1051040e06e81ad03ca24dc49c88d711e2065407d8921050a08b4485809f047a445c0818829034a2184115891705a20ffc3ef8f3c820706b40ca81e5126e040c08482bb050a04947cc81d3037e00aa11ec0dd124210c4216882901660aec32e90a51f3108b606e81ad127223c40ca8921021620a4116843b046b0c84059422d81ba24840ca810b1052069446b80fb04560b447c58a930d7a1b142c88f070e2e1a847e2876284570a140ca80fb11ae03744908df9059e245c0ac8465090e3f14334871283cb235c478819501f6037449085cb1eaa242c0858829057e10f40d28c9505a20a1401182af03c906b606e80a10bd6120c7b58937127206b4485860f1e161d24375822c835b037405085eb09063dac49b81951242042c083810f105210f433f804d122e08440d6893c832b06542408f5f032b037404f8195126e242c30780230ba61d24375823522ba08aa11ac9370046174c3a4869f11ae23a431b8b83039208d40298fee846b235c49b802311d21f54781422d8cfe08ae2cf8916832b08ac15e81950456184c49c85bf01ba027c48588d7124220a407e84310022175c314892917fa146c49884cd0e4a13144808f29118d08ae46b88f11272242c06e8921045620a407e8431034a2184545891722ba23a2115c195045624c429c8cc8845706541158011125108ae46b89390bc2037404f890b124208b480688c70e2a1d1425e822b09c908b627088d701ba24844808fef0c9e1134115c51b199220a20cac2091216037449080b3085a16fc04f88d7105203f411581a511e2184c49c8195122e21bc6268d930eaa23a20cac5e1032a235a115c22b016506567d98555032908ae414890b11ae03f406e8dab1241088e2348afa819b061406640638032018a10cc5e904f1082615d905683ff11bc20a415588d205520e3c46718a906a626e8b4e834f1354484419788ce2cda0c3c0cf1431055e17e8ff282ab15641c74121869a20ba06ec197030e055c485812110520374478893902aa06043a486ab1fea245c51d87f702b23ec4474415581fa235a090c939032e365449b85c5034e008c46b81a901f61ea42c4827d11d204940aa806f1f32096416b8121225906a60cb9056834f065c6ca8937038e02cc0ab890b127217140d34157832e06a40ff81571b1a23b20ffc1a9016607fc49b8197105210fc0118209065a3b7427b8052841307fc49b81a9016620a421f8197004622820d4c1ff035224da0ffc1971b2906a646b80231ece0c9c07d89291de224ca0d3c4331ef6134c3a4419781ba23c40d3890b0352065c46b81ff126e184415d882901fa24e4104883711d10826046926b125107fe06e81a9034e172c15f89390046242c781869708ce071e7c08916832f235c0d3890b120206a47f18197126e0aec41489011fc6071a0f1c0110165065e2378023032d06a60d3890b035224dc01181e301ce240449c846f1ffe1a5a0f1c1a9126e008c0d388d7125224dc4858933081a2bfa0d4c1a7121611f406e88f10b7e184415d882911ae24cc07e81a9046a071c480874d11d20b1449c41c781fa11bc1f041a98bc611f407385650dde3fac89380df1f2623a20d3c47d0352) (q (ReplayFast.packedGroup 6 0x1fd465d8f270fd9037603f8eff103901ee03d8001017b060440e407b8f9e1d243988bbd017a1d2434585eb0b820a1416f87c5102601ec3dd821101ba075c563895e81bb08f4000407b80f6156c05c8224817b1f2c3a486ab1ab6033c00040b9839602a205bc263015102862dc8fc6801b11c48cd400380fa1f2c7d887ce8003206c0f5800100060134006409d835a02ca009c0fd16050036006800300fa028400987af0f5a30140fa80fb0139028600187b10f9201f40504013801a004c3e540a18f7e3d1c0e5879880270b4c009409d8f6e1ec40d282090f01004e03e82c70d561afc5598108801b000c3de87cd00fa1f1c4dd87aa800703ac001809d002627ec492800d0851004e00180eb0b0e004c6ec80bd001a000c075809d00fa01fc03d8dc51b8e3704304800b01b9004e00180eb23090036075809d001a02dc0cc819d13f63494677400d81d6000c04e800d0db616fc03f807b17c227ec0b680f508aa00942da84a700f601fc05c83c90aee0864406400d8ace129c1e283c121ed000e0018d250422059c04e80eb000616fc3aa800d127a0124009400d872a028403f807b21ee27ec108820f02c60034835875d1bae378479981708007027403f807b0006059415d8dd0800703ac92d809d00f6043c00180eb00fa01fc4fd82cb1bae08740be8dcb08c612040c88173045e1e2c3c187870f1e156402f417380fa01fc03d86091bc20f0c6ed84af0fba1fc40b987fc843b027403d807f13f60b2c6eb816301d60872117c07f00f6302a087c0eb013a01fc03d816513f60b2c0b18dd7021e087603d807f218e129c6f081719b7e377a087c5eb013a27ec0b882cb02ce083c10882cd043a257c087809f0f4a230c35a421d80f601fc00e82fb0ee620342bc8219992607cc6e74165a4b603ae04e847701d605ac0bc40eb88ee027403e807b0f9e03ac59682191b8103ae3e7809d00fe01ec0b280eb1bb2375c10cc81d05a61f2a0c8cd43013e01f403f87fb0fca1fbc2dd8cbb0dfa1d642ac881481bb1f343fd87ef19761c1c3588d5b0f8d027604e80dd00fa01fc400881d0fea064469f87030e0a1cbc3b7914505a208bc5de8dad034e203206ec09d100211dc40e87cf011601f406e87cb1f621abc38b800b19ce128c71287ed090a02ec37a87930576049412c40dd813a024c23b808f10fa00a42028f60813b037404e880102d61f3c3e5881d02de01f47d886af0e2e002c4bd87ed090a1bd41048792813b0274400819180fa01fc3e7881d0f961fd46d48fb0813b02742fa85bf011e0b3416582111752257a0b9c55908a10376049857b01b903ae2bd84590845037603e88010fc611b406e88130f9615644b487c481bb05ac90c8384813b05cc2df809d0462181a000c001013a18440058282817b46141c3816c813b01fc03d85eb0bd2308404e821917c102766108a0f0bd217ac049800d043a029405c8382800300048398c20800311f45d788d1051203741f2847d0c2212a4261910d112a05bc000836b0bad00061a6800108ae0dfc18a845301d648840c840018002027403f807b1bba372c05e8d1e8513099406ec7c511a2404c27990130a3623443d2861100f603741c4846f07b61f9c41187b281bb1f8c30885bf1012177c3dd87cb00fa3d1c0e580dc84330e1c10c42838b7e234479487a50fda11bc3f141f58d5a356a0f5cf91103505462e5802322da061a085c50503e901de1728d2e80eb185c3f5403b837208ea014c2110055002e1fb807700763e0c0058321062e042c2f48385014a012c213828905420ab2005cf830b860fdc03b8073007600a414180750016150c0a3c2150d9501d62018c66805300ec02583f70b8600a40398bf9007500a67c1803b00e60a0c1fb814700763e0c10a849300520a7c89b402980763e0c03b828300e601d401485a90bd612ea03ac3f7009616a42e18147140a44a403a41478bd216a4056905b0926051c14f82a30855051e2a3851480773e0c0a390a507ee108c0a8828300ee210c01d832121320fdc19483171d4e041c01581510b8642042f58289014a26540ad415182a200ec1fb85c321021ada0a8c07707ee17dc2d48e031856109c0ad8288828f00ec190807707ee170c2139133028e16a42f48e030db6382c052912b1f52056a0a3c03b07ee170c3cd86b6807712041fb841f00e601dc1fb85c3053217dc6f1803b0382051c5d484de828f01dc14c85f70ace01cc1fb85c3028d00ee14c85670bee01cc03b83f70b8600ec0a3d021245900ee03982990506159c29e86050076447c6aa83390af2054201dc07300ee0a642fb82830ace14f4302803b1b4e0f9c88f833903d500ee2e186d90a7a447c01d8095057e051c0f5c359064900ee2bc8b710ca600ec75081eb077a0afa14cd08700ee0fdc2e1812700920c041448ba9210200aa144c5e922560c347a74073854a0c9c19980e70bd201dc92d807280eb382c2498fa900e901ce05283f70b863e0c14484931f5201ca144c5a91c150a0e03b810b0bea16a42f485db0506024c52f428387ee170c92d8e0a821712041fb913b00ee170c5d490810fc101de14482870b5a0cac431807700560a0c18d83171f0645041a0810b1f22100c04a83e70a8e0cdc3118839053a0a6c14c8d991de63b947778e571c5e3ac4063807f076604cc721410b86820cac143828900ee) (ReplayFast.packedGroup 6 0xd945db40c3806e0d3403885c10bf616fc01980c3194e333c10080c900ce18d434d8305048a311a061c03706ca08bc66e405586ca344201bc1270b8216fc05982ab081e049c03885c10b8604845cd8ba3174e090402a8335072a0e841c48bab17020ecc01b80c30442186c0c28b8e824302cc03885c10b7e170c3008357194e0cd41d08201071208ec5ed82210e8604ac09042ab972631b41ab8c7884cf0e4c0b042518402131c043424f80e2032405f8bd0848b099c10f8034845f2edc0198071196e08041208c57030a08bc1d98cff228e1a545f1422f976e01c465b80c9045e0d5c688422989fa23620d9c5c10b7e20e20d8c5c10b860c341ca833c824f012c03885c10b8618040ed840319360cf41d0803a8137081c05440978a2a2362038c2f904a2093c15581b30562049c094812505de01c427e85c10b4616fc2e185a508464ad42a3834d060608a41c98097127e2fb204bc033012e30e4646813f030a3c2204bc1b103ee025c04d80c7183a311a114cc51192e335c63c80c7048a08a2181c5c1142a076a17cc2ab00e2168c28a425185560ac409480710b46169428c842304a24ad48e782b1024e04942e18bb1072624fc5c241b38562093c17c81b3173e03648d841b3849e0b7c17c82b1024e049462086030b7e170c663909b027e182c45888eb03650ac6155824f0b4e30cc15842ab8b4a109c155824f0bf60a8c18141498b4a109c0a491b0849f169c2df8315049e0934542431580e217042df8035189e19043cf821f062a13f42df85c30b4a0d340c582bf1cba2f546208cc3197a0eb41dc834918221b34093863b127e35d45f943158166151c41c89fc80e317042df853f00e10c0630185fb16e901c62df85c111b201c42df85790ca6345a114c1b103ee2f3c63540718b82008c2bc8d17045231fc03882ff00061d2438f8def1426073c88e42ff96c615b45b540718b822d7c011822918fe000c3a4871f1bde01c217dc02305fe000a172c43100f50b8e23e82e280f7121c03d42c98bf233341648a5c85c717ac8cd42cd8be202f40e7916885930aec78842c7874627fa156c2d307a10a9630a86ef033a040a086c7190bda178c0868a12847b10cc11e429d80061d2404f929c853726ac05440b18162255a0fec0030e921bac01181fd1c7e16540f0920f0ca90a664348e3885271ba45c18d468507002c02642578bca0f8a112c069085e2a720f6c09f08e63b7c1fe41b3836605e20d3c09f11f504265778108821b008c086418d8bca31120a3c01d028e17ac1428549228a1d240018565031a14d458d418d89aa14547d1829f03fd051e8a282d1003a1d24001876b0bd6051c04f8da31f7a2c74306906d0b0a16347868b0e828f3ba47de8b7120da2c7a00ec2850b82007459087a6803b051c0eb8053003a0e140d385eb0af23ef40c68ee915762c5c12b8af8831b368c0f68292828f063414184cb03da1cc42f581471dd2027c11285bd160108964e7822514250a4e04f88210e3106361418a1d09ae13640d385cb031a047a141c2850bd61704141805303aa2dba141c1a70e620a142f585c10b6a0a0c2de829915762c5c2f1829315f2101c202802885330a142f585c10d122dba149c55917310a0e2e089eb139e2794509868909a22f64112c17b13bd069e07c81a703ca27aa0d3c0f909aa0a142f585650b8216f411281d7034e36946d18b171ca601142f187191932027a112c5eb050a084426a85c10801051e55d8b1702f62be207cc21109aa0a142f585c105062dba071cf7d0b3a14c2066c1850482033433a82248163156c526406380061d2401185b70e321a5c2f28b42802b0a4c4f640038046038c2e3814d00c6002c00189a7142245b45b08327023a0a947c184f7028d000e031800b004605344d8800300c6008c0a6801522da2daa001c0630016008c0a6832d064e047407c81c9168602c45408963139a11a400140b180c6002c01185d3029a10fc14d8299129e02c4086429980c60054001c0e30b16008c0a685b700060a6214dc4691f0621e214cc11115d50a263b68b5280c7008c2e9814d00c62c7421980b28507075c198805280c7033c1418063004605340548bc51d190a0e0318023029a2daa031c2830b8203d4031831912390a0e01185d301c6171c0a685cb0506008c0a682891b4e2d0c2338b1c8527119c5a142898046053493f80cf01c6162c2db861d1ee6008c0718591029a26c493980a88507191c56f89b3059205445868b4b02a2266212cc995226d089e2f882f705e6089c0c284f8848f0bac0bb8a0f0a11000e7b9874b00050436086858b0b2e410211ec439160500060008626846300045f7422f80023f72112c0010d25087627b8e76843338dc52241ff8a6e01420fac5a9226e473405241eb9df607ca0d6c1cf0aba0a4c2cd859d09d236240ff419d81ce41ba0c8c92f14c506060e480f482e7064c28f417193ee262c8b68b3082db03f44a04165869e02ca087c03b1b9104266b78d910a0a368207ac32300a503ae21a80b281bb11f430a8179076e387a068c093193102f629091c080ff03ec068407d8b76309203dc4d30e021c4c67d4003848e0a3a000c813000600040118fb90e661c846f740039026000400187330e9602f2001c00100f60bbc06e880d00fa01fc404881d03021d2435586ff000617ac142854907fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca01fc98b168617844488061007e007c05980710c2211f4809800b0a362bdc21a82810c0e3ca402285550142166201fc06100e22d0c1ad80a72026146c005803e814f024c2b3897707be0dda050c8f91209026e4e280a8812f0b4c115406180c2262c04b8b3100e23ba440886111a5a15e45e482c8812f2cc403881e300c2262c0738ac516260184038898b01ce0d341f38b27158a0f345a185e10b7a062444882bb00162bdc2168ed680c301845a1821f05de064405481cb1a7a013451f40619686087c03882ef08fa392c59888911022064413a80a90166072c0308d3d147e0b8c7888d5709ea404a04ac1cb04c616f478d4087809a288a038cb3b010e2d0403880e700061d242db85e3158a156438c800b01bd021e5a080030e921c7c0118b3b1bde2cc2038c9f7167e2d042db927900061d2438c869f004605c4038804d013e28fc6d7811c80e3262c05c8b41167649e400187490e6201c459a927b168501c65a0807100061d2434f8b83147e298c4c582970952008c0b88b3f0b6e49e438c87530d8e1a2c4c78af701fa03fc2378191044d01c65a0807100462d0c2e29051167501c6598808716822d0c2db8023029a1d2434f8097058227dc41881c9012a0474038809f0531025e5988087001228fa043cb411686008c59d80e7158a15640a687490e6249ec59a8b4101ce014c0e489f71686008c4188a3f09ee060a00dc55d0bc22f3413980a080130b7c02686151a3247441a5928b0012059c0d1801a80e3007c23d8563131602a41af89ab147d019e00f811680ab05b43894045839e15fa01fc5e1158a2cd43278af6806f155c93d401f806e0154022801f0c0617042fd85bf0b8616941b491f111b2332c85b8ff901e100de2e085bf111a20e401b801f007e1dec02a86030bf6180413340558b8216fc02a8cb1111a015600f83690b7e34442e088d9008a01c46598d11003e168c28981a118f2080c0544045803e180c2e18085008a007c2d28ff8808b011402a8067003e01bc0a44067998e16fc2e180f080ab011400f8055007f007c30185c10b86180401f833506760c346c683a680ab036c3244045808a180c2fd84c8808b007c2e085a30b7e00dc1b58ccb012e00dc12d83010d6500de2e085bf0a8e16fc2e08e20806322cc017c0fd1639007e00f81b90096326a00fc02f015200c400f8b9303f6316a00fc201003d00c60388b9b18be07dc642402fa14a17042df802f03b600c45c98033830e02a43a280a6806300bc02285c103b61694054820116fe3192017c5a5005e2dfc5cf402f808a00bc0548201006231b2017c045006e13f401780710c0201542868d0d13fa00c411d8c7f228e00cc0c2806719fd015602284fd005e17042d185bf0a22151c1a680710c0200c411d914700aa31d467a8033156a061202ac05519023414019818500cf306c86e4055848602a41008c7118ca190c14f82a318d2063c6034045806e13f40178071196e32bc5cd850d194e32e402a8bd1193e0a7c1518ca3181a09240c786430089015603880310b8217ec2df8601010208ec15e8034806f00c403880371736317c10280a8808b451c6554037813602a41018b930063012c8d3402f805e00dc0188cf8806f451c1ca817c806300bc5d880711966049c63c803319d200dc3f484fd00cd00be0388121008a00bc0bf80c7187900be093802f006e030c2e085c3010e18e4022812100aa05841a68031006606140cf86330cea2fdc06b85c3127e04ac62382dd1eda333c08c8cec8063032406b804f02c20d342e18c6d0766067c0188bed127e04ac61b8b2b019a18cc634867502323db463d402f808a048409380370186093c0bf81ab18da2f2c017819e83570d3401981850c5e18ec0cf863f17b5067e2e085bf04521fa20bfc127006e01c42e085bf194e317c102803304523292043c0450242049c01b80c300aa05841a6807107120f641d0824f010e329c62f820504b9021e1278207010e31b45e5802f03d1021e01981850c5e18ec0438bdb0fd213f427f857d17c9011609080c3069a049c038804507120e541d08c71195609445ef40458242049c01b80c300aa05841a680710b82170c0cf80d7228e01146718c7119560cf40198185061218b43198fe50cea160468283c307da02ec254817f1a26312a0cfc121024e00dc061834d049e01c40be8c7119562f7c1018c6b0d5218fa0bec6030b82170c186817c824300dc02a81610c0617042e1812117560c348a3839502fb39840be41618a36168c12d8511233904860b0803700e22e6c0938b930406048430185fb0362035c4c683ed0176087c2548b8f098606ac0cf8ba28363030c5d38127172601c45cd834d006e17042df8b810c7e18f48188229219105860618ba7061604840938b9300e22e6c02a834d006e0e241d08b81010e18f4818901f21922eec27e82d6818706cc01b4067a33a00da02ac0370a3617042d185bf012d00de0618055006e030c093816106ca019a0c2c2011ec9019e1a68071196e31fc6788201019200cc033862d1fca43242458cfe82c300dc061834d024e01c430185fb0c02061465b8c7f19e208040648033072607a40b08cff009206c20c2c4fd112d04862d283c1084500de01b85a5084e0a845cf40c3824e17042df8547176e31fc0908d10806f049c01b80c306ca31fa061c0370186) (ReplayFast.packedGroup 6 0x294a028c0df00a20004039821715d60004814806280a30004001874b250200fc2db8d5315d5013e3eb8a1d01fd00e64d489ab1499000606f85cb0002014c027805703aa075c01c80b300a217ac14280f902c20bb40a7811e80a3037c02981c90046033c418814d0e921a7c2e285e1052628b409b851f146e03cc20c4039809e037c00080530046172c02b81d703aa13dc028849500720afc365898705d9013e027800181be0c8c06f80e7019e369c01f832d0ac60e2423e8023029a1d2437585c50bc212a4054814b01de04840a8811100022a740b98a5a80030a14011814d0ea61b1c3a786870b8a174403082e11092156c247848d1e6e098c5f582d50002082a088c0b3007e039c19687490dd604420a8c0b30152072c088414b8166008c0a687490dd61a7c05489ab022336cc4be40ef8162018451b404f81be033c011814d0e9602a42db805324ba0724418804f007e03bc6a9896e81df00fc92e8023029a1d2c2e285e10b6e147c6a981930832002452c404f819e008c06f8053039220c40a6874b0bc216dc07980ef145a2c8c08889568003013c00040f381be01cc1fc811c81bf008c054805b01be052c0a687490dfe0544079815723a219fc0ac803f16921e7400e415781e6037c0a5802300b6033c524814d0e921aac34f883100fe250a079c0a901be052c0a88023029a1d2434f805b009a03ca0a8c023029a1d2434f805b00ae0024079c0f3140e26ac4ce414b80b62daa091c80b007d037e2e580350246054401f856700061d24355869f00b6172c5038b6b00fe03cc06f8285003a185c17084d3090a10cc69284c10166052c01d415180061d24355869f00b6281c03f873901e5048e02d8b6b176a000c3a5812302a200fc02d85b71aa62b620a8cbb500061d24355869f0046016c23b8a0715b20ab434b80f308de0072091c05b14dd03ce02d8a4881df11dc0b582db1ff9016e09180ef00061d2438f80f309c22ed4011815109c6016c07984e1176a000c3a4869f0b26166c2678a2b15ce23f4227915d01f609e202dc0030e921c7c01183a50b1a164c02d41518bce03bc07981510b8a016c17d8ae280b7000c3a4830f00b50546079802301de0bec573846f05b103be0798ab901e63fc4001874b01de16dc0a8821103560a1423b816b164201040b8415181e63fc400187490b6e078438c89e91d1a237400187490d3e1aac07781e10f1a2c0c02b8a5b01e63fc42db871913d23a3423182ad1219048e00580ee81e703bc80680cf00061d2407d81d3231900ee0b181670126159c01d80f281df054400187490e3e008c3a291991351037622d803e80c31114233806280af11f430a80610aca03bc07386ef0242048c06e82a502ae08cc82c805682af3e4423e806101de159407380530246147409086150dde03748a082a51162124c0a3c2a11831048e30a80610dde039c23e80ef0aca3e440918da500a6398c0ce412380c20c9c23e80ef0a3a2bcc119814680c3048c68c815700c2111c1e083e500ed055e03081231a323a041f283dd00ed051e02b90591a31048e030847d02462c14250815680c3002c0308334822b457401f40f78d7e1af437f8f0723521cea062c5bd0eb10076006800b161500360d88073001a0d3400e8b03018a2c4426880f71636008c00185c70e921d3c3a38b1d1f7a1cc43958f0724f6141c49d855906ea154a07bc073018a2c4429d8821163a039c0d181e2818b0a142f58549042203e41918b1b0f46195c07b8146803b01cc4088b1b01f201cc5888b1b00061d2458e873124f60c8c6d1400d836201cc2b285eb104206cc0e081151622003458d80030e92039c00e400d818a003458e81e3957208dc01f41158aca17ac07c8b1b018a04520e0c1b100e606cc2f181c103ca2c0c52d80b31622084458e8fbd0b92078c442843b034a09b401f80e702d6051a0f1c2850576275a0e0cb03013e17ac58d8023000603e46e18e3f0e8e2c747de86171b463c1c49d8d0f007d06ce0398f911636000c07c87491622151458e873124f61ee46d141b196c601cc58a40cd8906024c8c485eb019a0ba407940cd8ace11ec06641ab9aa600fa08dc1cf016614b41c484e11e5e046c2a380b31cfa3a0a08dc3e70c22046c19a41a78c0a08ea023c6111a4e011c5d741a390fa2d1208ac56509aa14d4592811509b5067e01f85e9023101fe03f907c832337e401f401f803e091a0c7c01f0471062600f8e0a830b007c89f4183803e10020bfc01f05d505f600f85de82e3007c5ec4161803e2dba0a4c01f0ea9049e00f874c8243007c1af4119803e3ca208bc01f174903fe00f87a681e3007c40c40ed803e03b206fc01f2419036e00f912681a3007c3bb40cd803e4482064c01f0381031e00f86068187007c2da40a7803e264c2da4071953a1c62033c01f00962f4a030c01f0c2a159c03380d11e52024c6928049141e077442e403f807e3e44038403f94c627dc038803f1c9601840538f83013e2bfc59d40a79f2e01c201fc0611122029c0d2803f018607442af8beb067e1b02061c03f043e029c2548891168606940e8828d009a2382053c061164e01c423e803f03a2138410f889105de404c28d81db032209d42738e6f0d7e0bdc09f8baf193a355a050c40901fa069a01fc03f00c22c9c448898b00162d0c2f08af7089a155c59d40458876)) (q (ReplayFast.packedGroup 6 0x133c02d87330e6e1bb436e819701be11a41c8405b82f602c201cc173007d00a603a847d02f201d423e808f011600a40d1819d00b500a601c803f030200a203ac0bb003e000402984cf00ea043405685b901620dc475f40759a4a026400f800100f601d404685e108ca16e45a3407580f60564046807500a501ee0058167011a02c40a48617019a01cc23281d300f501d61b88d3f151e002c581402182d6349200fc5eb00ae039c0a8818d004201d404681870b7a014c087811f01ea007c058410f8162014c03983710bd606a4087815701e3121c04c4021831a05440c385bd00a6178c07380570bd612a40108193016211a42f9875f0d8e1b7404685710ade03c4077800b035201cc0d98609091e09bc0aa82f503c608c20c9c187016211a42de85e30eb21ca42a74021831a061c02980e700ae047c07a81930bc600842348d20832713442de8f0d08ce002c06f418d82a217ac0b58175033219ec30b819d034605e4045805a82a3054405dc16b02ea066410787d3031a064c05d4157838e33540aa4151a3a2039c029805702a202c200fc37102ae007c90f415182b205420fbc1af015106ce81b8072833305d40b58199007200fc1898041005106660b581750365053e23780eb082d035e266814f049501de58280fb0c2a01dc1828c99088e11f40bb81990c2a35ec06b879680ef326422380d70c2a11f46bd807683db374c75c82211ced07ae18b831b07cd07a62dc869083cb146c80988d8815b119423480ac81bb05cc06e4065869a0192059c3630165078e1e780b283c30d4c05941d986aa02ca0ebc5270165075629680b283a710b405941c1888a0e1201fc45d007d06ce22f803e8363118401f41ab86f600fa0d1c49b007d067624e803e8327128c01f418d894a00fa0c5c499007d05ae0b5803e8303101401f417588ee00fa0b9c3ff007d05c62f4803e82d3120c162416188ce21ba0abc4d10b921784010837107ea1ccc4f887351f8505462348fd0829f17c44a4414d9b1a08ea0a5c9550396239209ec857015220d4341885a800300045b44137800222c2090c0010279047e0008b70823b00043f9411180023f3a087c0010c4504360008f9e81ff00047d640f9800236ea07ac0010ca503ce0008fd881e3000440b40ef800229e206fc0011575033e00089da8163000457440ad80022b4a04cc00116b102360008b7c810f0004528407380022c6a038c0fd2161018e15b905680c30004046926b16d1016e10780ba80af0004161405380022dda028c001135d013e165825480731ed401f402585fe2d7a011c5eb050a030a00fc4871605003e6c68b39021d000e4d1826314e5000600780f3007e037c007811d0392000400f832d00061d2434f82610e9616dc149818c803f003c0008282801f033c06f8001013e003c00f82b7004600940fe8025144a013a013c8571706213a012c5eb009a0a148e880e70422059c04c80528047003c00f82b7000205d200fc00100061d2434f80df003e08f441280b303fe016c01183ff004a039c02981c90526062c0f64025813e16dc11287188047037c000801f047a02cc0ff805b104a000c3a4869f013e16dc011833100a607240eb80248047037c000801f104a08f405981ff00b6009c18c8022804f08f405980030e921a7c04f85b701ea07240ea802584c210bc0384023803e037c000823d016607fc00c800f03d63d6415984a71cce04940ba4019804a0064013870e803f000400782ef01be008c01c803f00ae016c0288181003d013e00187490d3e027c027405b801e429455040578002037c0ff805101f20132028c03f00061d24375800f05de000406f8023019e007c0e4805301ce054200fc0cf00061d2434f82611706294c00f8a368073003c00080030e921a7c04f80df004602a433f803909aa07fc07f805100a60f9c0e480cf052618dc10c821d1db1014640f80de807319fc04f8051144a000c3a38f070e921a7c04f85b7019e00e438c81fd24fe3cc4312920280a319fc51280030e921a7c027c5b701ce014c0e482930e31007e21780030e8e3c1c3a486ff0dd634cc819893b04f61e72007c00101be007c00785650b96185c00187490d3e1d2c2db86ef01ce00fc02981c9009e01ac0c68260809f172c30b86ef167e0a72007c01f00061d2434f800101be003c073805303920a4a007c5cb0c2e000c3a38f0700b603e400e8285001e15640a486ef0a5e2bac5689243007d003e5bc86ef007e003c170401f8b96000400f804f030e2124028804d016101460118f76809f172c0c380df0046007c0008697009e014c04f81c9106203cc043404f8002027c19680de803f000400187490d3e037c05485b724fe007c0778719065a027a00fd27f00061d242db80530392043402981c913ba015c5644015815a17ac12c400181be0144191805101be0cc4059805101be0cb4000807324fe11ec2b180230152000c3a4869f0dd6007c106804f007e36cc4c089ed002a26ac0908a38809f05a4027401580061d243758389007e018c6d980151302064c52d401f80061d4c363805101be0cb4000807324fe158c05485cb1f4a29840ec8a1d0fae06dc078803f003e2a1403082d11302270452d401f88f6007c28e82b481df165c2f189ad24e638a2039c05101ce037a028cda700a1015e00187490d3e2e0c14b80fb22ba) (q (ReplayFast.packedGroup 6 0x27a2035c04100ca03ec025806b02c2296c0d28e5480d701940358175009604ac72a81a51caa224c04280e101d2365c5f48e2c80d7010409581750056012c0b7808515e6365c73f8e550266069471688cd0546240a032c00100560aec42740638cca12e2030ce0f1caa04c409a8df080b704b4702404b809627fa02bc0eb0165012e0008611009618a44088a0703ca0004506861108fa12fc2428a132406086c3b5404b93d2000401582bb0095014e80980008097213c075804303ee365a021c00108fa184445e403d808226f2016c5dd000100ae00085dd015200040158e7700c214ec32e85791db600940e78b9680570004030853b18fa100c025802b036e06ec7cc800100c2015c42780a900b6087c029853b00c6073c73b81b903ba00f401680431b02374c05f80830d520192031c0571145014e031806b1db2015c054806100a62d1415c406b8002197403040638002018432e801880c30004020806124ee3d0c2fe80631b1a003c48980010082018493b80631e8617f40078e771b1a365476b827511ea07b40e98067801625f2007c00f03b5018e76b8d81054e3b3a030ced71d9e0a9c6c08d8d1dae07641538d811ba643e476c8c871d72160c2a08edb043a042c852800680bf002c4c8405b80a6015e02d8d8100ae391a02dce4702563b5c09a813b1c4637fc074800b2151015e09f8ed680a701040ae8db880a336540004033890a121c0ba80328027004c4ff40419f22000200fc16b059d002607e816d01a50016076893e8003002c0208005010e179c004809f008201cc2dd80570be61a9c358800100fe061a000c009003e0004043809f00ae061c08e8ede803f015c03985bb0082021c004809f01ce179c02981868013061c004807700e6007c0438b0513de062a020c0a90082087c03980b108de015c0c38075010e01c4858813701f6018c0044041830e01cc058846f0b76015c04685e10be61a9c0048051039626ac14b808700ee0132004c0090119001603080048013061c07780730012015c02080870242016c058873f0136014202dc5e100fa1a9c35882ac8083178403a800500c202c4237804080a718747b9829b00a10126005809e806b06c444f803e803f007c0c3800b00e600d400285bd009a181401c80530bc6158c2fe805708ce1d7c38284c3090a088c058403982e6062c019c16b007d008e2ac8a748017008c722800b065a0fdc199831f13961f447bc4023890200e47af80331f063e4407d800b07ee008c28d805b20261d9c0de831109be013413a89350af200940e18e731d1e017c0fc88d4804700e450380391ebe00cc7c18f9101f6002c011804d009209d449a805f03b639c2024cf5f00663e0c0058023009a00e47c880fb0092076c488805f11cd012601183f70016019c7af80331f06013401c8f9101f609d449a805f1cd2175405380c70ece012202fc9350b1e23d403681a51c22052a011cf5f0066008c2d487672026002c46880498a820c842b44023801600cc30881db1b2a42dc01c8f5f1f063e4407d83f70046012409e80a711ce163c082805f11720b4c0a386ce80bf072c47280cb05a6163c49a81c480932d9c4cd8a4714da028c493403987ee00cc01c84cb00b6133c0248a1280b7146c2ee85d70bea029a024c0390b363d7c07d800b05221a8c39184cf1c020b9c27540398016076c01c8f5f00663e441fb82751f06016c02485a90ece0c4426f80c900be447c2a0827680bf00e4005805b009a26d41d5832100be1d145e6405f93fe11b44ec404980660fdc0248321062e1cf406185f502e2176c0e0818880933e0c42789ff1ebe01241fb911f008a290c06182870fae0cbc0f582c706723b5a02dcf5f01f602a40e781e723d6146c0ea85210a562db201cc0330c22404c6ca80391dce0ce201cc00b006618447af810700920fdc1908fe7063604043eb80d103de3f340fa40339ebe03ec00580530002061c01991ea801b13840064009801200e42ac8052801305d42f28463090227cc3ac86fd001200e4039822300a500e624180b0801311f40ba80f10119001602b803900e616ec00284670bca0a1400482cf05a2007c8e880ef01f23c12004c05b050a17ac08b800880b7059c0ac8035143a0cc402d400982ce058c0ac803900e6001400f80350bd601ac13880090c2e015c02f8485066200ac10981b5098101ae0ac805b80a6001401c807307ea16ec42380b08073061c01c80b900e900e603a803900d6044201cc01f0bd600e402d407b8bca16f42f9841104ad016e002806b00b611a4058406b865a00d202dc06b0c2e00142f28f6701f623ec0c3403580b600d4030807b011900d62f5817f006901ee002807b019e01d4000807b00a617842af81d103d2119c06f922b1ecd01ee0298469000201d40e684cf0bc2157c5e640618bfa007c0304075803e0142020c095015100160b58004807305fc026400582ea00140b981b0800b016c01c8175003e001401f83f102f201046a78f7103561e543e1400580b600e40ba801f03020e047b8800502f100e60ba81a30071016e00f804c806b007c01a402983a6219a00fc00b041e007c0008075005205ac079805b00a6058c0ac85b9108e01ec233807280f7133c2dc8ebf06de02c40da805c80b70fd403940298016349403a847d02f205dc07d8081003e03fc014800100a6) (ReplayFast.packedGroup 6 0x244282808f1ad902466c7808f801603ac27e8fba80b7002c58a864f0232045a003c05b0152023c0eb800b0ada13f42b5802d162a153445580fd035e001c0e48215052e34d435282b50de2053c5714007962a22ac05481af01fa075c27e8c031ac2042469a81cb000e29044d4408f8022016a02ac1a508620154650405b801602a402d856d09fa009458a802d0a9a014c45581cf01fa25b48c681a508621afc3898ca10c123e2a02dc0a90016021c02d81d7011a00b40d780eb18063672046c02d00f9016e01e800b00a6016c016807d010e10c407e8011010214840e78e83011709fc7044041802203aa003c041000d0216046800680df0a84003402b8056001a02fc08700be4992032c15904d605aa02fc08700bb02dc4be401d803a2222028c08712fa02dc17b404f835e34c469580eb01a100ce0d2803c805b023c003402b811e03ba00cc08b0aaa11f406d4017a01a01741868c72801f188417e4003800602a2003c007001e0444852400f801e006406581db002d00668528006802f003c00380650bea00b4028800b0196142c0f7801700560f9c086812505520e5c0488182802f032c036810502ca3adc0768e74801f006400380650bfa00b48528071001e02c40d0814c801f003c003803301a6005c18340338016001c0168033214a032c77583348033094c003400f825226945b24007800e26940948eb2800f002c03285ff000e021406f8019000e002c03285ff010a01bc0ad8eb4800f006405d800f01522574201805f001e02a44ae800b003202ec02781c913f20444016851b00a2001c2f0809316922c2c21888a28127027c02cced30a2e1334506404f803202ec00780a912ba100c4fc8065009e17fc028800b00be01647e58ed508623fc4585405f9f3204940a987d680b3024c579404f803202ec00780f88033014400c90f90206300a00cc02d0016003c0198194801f014400780c70056040406980d8801f00b428d80510016027c00385e10176003c2e480a9015e02cc05a8059003226dc28b8a488033044403285ff0016006402f8d1d009e224a05ac0b3015202ec016851b00a2002c04f80070bc2020428b803c816702ec05980af001e001c2e480bb0222097c03285ff0016016405c8a490032017c05a889280b3097c00382d3115a1af402c862a8173155c057811104be01942ff800b000e006402f8893149a02d60ac8d1d02d60b4424380f705e502be05480bb005a146c028800b013e27fc1448b4880b3121424381730845003e05480bb02222d7c088802d0a360144005809f141a1db45b64007800e003c08880cd00b24294028800b16b6017c45984311639017e4ba8acf01710166007811116e6001c05690a500b1003e05480b51436003c0658b6b039e017c73c400f80a2001c063802b016a02b40808b73015e0162003c007005a01c4032808b001617f406580a9020e003c087400796e64294016800706d202a407f8d8b016b002c0288106800f15e40548007018202d4282914e822f2b8c575856d15b90446038802c821f27e46db9014820b01942fe802d00e2032c082800f9d7636340078e79047603b63a280e881b30364076410d92323d04214410b8116130a083cb5b03a62c72080c101020b360c0f08ed08207049448c4101855e05946bf40ff89ee150207cc1db032900161cb84ed0009011e2ff8084808309340f9808f1401008e0208022802b010400a4001808e0002001c041000503d61718000809f010402740f38c520002078c04102bd03be020815c81db010448740e9808224d2070c0410639037e104800081a7010446140d18082234a067c041119503360209090819749dc00040c991820002063c0411b69030e0208848817f3ba400040bb9b7a000205cc041052902ce0208bc2816301043cf40af8082428a056c0411e71029e5d7800081470994000409b92ee000204ccfe70001023e15d8000811b1754000408b8c220002043c04114b5020e0208a5881030104537407f8082216203ec04110bd01de0208a7480eb010453940738a6a0002038c539000101b6020827480d714ec00040659e860002030c0411059016e0208a6a8097010453d40458082287a01fc5d7000100ce27b899080230044000401d803a2c0c0258033007e010e2ab8b14807f00fc00e8b03009600ce000804100560aec58580a9110a20440d7803311a609d44be8d77039608547364033800218440198102807f000400e8b030056012c05481cf05762214270803f035e010c4c88d5c807f00041ad8b11017a1c74394927b162900ee11f800080670a2c517401d8082000452d804b00560aec00e82d1110a06940198f8a803b000401582bb110a010401d84a9013e012c52d85bd034a02bc68591ab05a61c6c3638abf015201044698a37162a155c00e403b8056012c00082bb110a010452d81a5008a00cc4e38abf0152010412f88d3146e451401d8b1502b205ac6d18eab157100ce02084a9013e296c362871719d612dc0b98175090a00cc01f8159180a28da025c9e9000200ac15d884f00b6012c2188ee30082012c02d84a9013e26f4000802b0576213c21882d31a161c4c37f89b7050a0b3c0ac879d02d5016e01582a100020104032804b0056016c52d82bb109e0694030405b800200ac15d884f0862018402d8e2c80cb012c032806b0862)))) (q (q (ReplayFast.packedGroup 6 0xa5c00886a3035e3e3a00dc0a90066007c00385e109fa00040178037002200b400d811305a20b4c01e885724d606447ef8467012a20ea01ec0eb007d006e00884fd019e006c02081af004100de017801f002a000401680e9007a03f401b403d802a228a01bc00d00da00b40ed8001001e0a5c737869f00b61afc09f82f6805f00bc00f8007000200b401b80fd00f900de005806d002213f400080370392072c03080eb035e00f400d804f1b3e3614500887a806f01f4005806d002213f407581af007a006c0278d5f140229840ef402f802a020200fc0a9001600bc00f8a370066002c0438007002a13f493581db120e01b402e8acc805f002c043800105a627144be401f8002009c017801f00162592017c00b0826000200fc00b010e001c2e48a4f0bc2017408982d1146e25f4142809508d2007a013c00b157100560058015005e3fc40058015010e009c00380010b9202a40e78a4f0a4200bc2f080bd0a2e1c74166872904fa010c01b8ab68087002c591855d000e02241c58469024500be0548033001600540438027000e17240008521039e293c017817d023228d44a3854b05a20dbc052402f8066002c00a8087004e001c00085c9039e293c2f0817d001614840438953005a01e442b4027802a002c58e4015800202a400a80fb01fa00b40138043107e00bc8068878805f000405481cf0a4211bc0174043806600b40e785210abe346c6d8872710ae1a9c0be828f04d221e2013c033005a000400a80fd015214842f0802702fa193c43b40278086001c2e4802d0002005407e80a9039e215c0138a4f0d4648740304043802a03ec80680070b9200b4000801501fa02a40e785210086215c0138a4f0d4601fc39185328087001c2f08001002a03f405481cf0a420a1402180f50aaa0e2c7ab82d108ce007a021c00b013e1784016864f13a621d2019c085001900be2ae8088804700b44594015800202a429084cd03cd00060548001001a00bc0398a0c8003000400a8011140d005600a800714350056005803309fa000450389e9002a00b4011884e806713f40198a1b000e00b4427803f835e00f601e80ad13ce367a01ececb0aea35e201ac541001900ce006802f001601ac0168d49109d00be50380019436002c0178033075601b427081db007a035400680850a3617840078e6f006a03cc0e98f5713fe118c233833500020e540c580dc806b002c006803309c2003c2f083ab010a146c2a0805908c63b9c04f40338016003404289e9006a00cc233819e8067003428d8032807700340428126806b002c4f4800d0a362764237803395fe284a017c00b13d100ae038800c8053121c3fc4023801a01ac2b281af01d602ac010c5791b3d006e015891b0019004e233818b0215003601680530036003442788b3002620ec05480ef039634f402688568027002c009800d1166178444e8885013e213c00d88ab01ce3c3c04b885700960044014401b801a01f2009c00b001a213c4598885114608b4009887708de006a009c00b001a228c42788b3045a178400980ef155e038401d809f03d1004e005800d1146213c459822d0bc201f42b3816910ae03d404f900d01f62f0447d400d80a6002c01785e10046008407e80870b7a027c00981a5001a2a7402f400d8016008401180fd010e004c0d2809f005e17840198b0b01ce003451b8da3012d00ce00580a9013e178404385bd039e0a3451b828500662eb416882cf003e0564243807a8067002c021402f8016008c01780208047014c4ff8033001627a401180351436039401e403580a627fc218802305a20a1416780651435008e005802100a627fc4f48431007a0694095803f008e3934037812e8043002c01180a9143627a401e8021136e00d40d780eb00a219844e340358016286c01e82d30bc22084029809f13fe06945d680111c4d00860058023007a27a450d8035050a014c4ff81a5086221840104051834a014c4ff40358016014c04f802313fe002c50d85e1007a20844a580a905e21f02011c053004500860ba80210069012e0ba8285006b17ac0b9816b0362061401a40218016027c17280208047002c025808700d210c404f80a9004602040e78ea48047002c025808700d210c404f808f00a2008c073808280a3002c025808700d210c404f80c3011d012e005804b0bc2014c04f808b00a202a400880551616073c5ab88fa80ab0694218805510c205b424281730cbe050421240518116069402980a9002f002c04e809f035e00240a180630cc60f2c3ed86c500a22ae407380168117014c034c04b0bc2024404580688123002c0548b03013e023c050809d039e00445a4408b8016014c0548b03013e022c0488b490127075411a409180a6039c578408b80a600447358b528097002c0258053013e04ac0548b1d16b610c40d2816d00121afc0d78abf0022379c103808a811f038c2ca85972195016e4888d56802b1d4401e4007805a001c042851b0ada13f42f08a13002a01ac0548077115600940e78079135221c483d805a80f30514388813901ad005603c856d14260054003851b09fa01dc05489a9035e098c0e5820b0d0a1a1c34f86c3052e2afc07d80fd12da3d9c7de4079805a405a00ac02d09fa406427e8007002a02a40d790a5011d0056016808500f22e1c10a89e7002a069c33d8098811f) (ReplayFast.packedGroup 4 0x4006851b037e1b5c0e7801d0be2118c024846709d60e74053872707961a9c004829701f604540168856803b003428d80931a76145a005c01d000202a400f800d08fa029c00080a9039e146c003802d004203240d7814500ce002c08d88e70046009a00fc00d0a3601243b6801e801700cc005818e804700cc08c40218016221200fc00b1629006e0058b10802b00b44514009835e015a003c0010102001c054800d0066146c0be8045113201da003c00b0102021c0008083015206b407e808c800b005400380810016001c04380a90022006c0068001005a023414580fd035e03ac69882810009001e01680070002006c00a84fd001a00d42bc8025003e00245b5401f806604641b48a5c80132ed4004801d08de2b6200ec00b1615002669b80c5154a2d8a003c00b003600440038009003e039c28183e7003a074c44e401f8aca004405584fd017e15e480c8a5c8013002c003801b0aca004427e80eb013a02ac05f8fbd1151001e00d85650022007c05480110002006c01181af09fa0024003801105160082004c00b013e00440d78b5b034a002458e40239166002c0198023013e0044442889d01ce0a0433d8503005205d2011c5650022007e0558a43017d006e00d89b10002005400d80a9005a03c40e5800b001a146c0188b6b0046)) (q (ReplayFast.packedGroup 3 0xac0028b73000600240038001000a00ac008800e8027028c00140118012000c00680a90a3600ac00d8b5f01fa05140d689a315ba05a401d8a4a801f00b4453400b83362dca004c011000700b4004800d00e60014453800b0012003403980a9000a06bc00d80eb08fa0a0406480bf000601b46bc400b801200340398005169a0024016800d00e60004054800500ea006c45380fd034a005a004c1f100160004004800f01fa0052007c0090026002c003800116d6007445b800e803b007c00e8ad8803f00ec0b48a48803b0e245da83e0801f02a4005800f03b601b473780eb0029004e005846300260122004c0a90016) (q (ReplayFast.packedGroup 2 0x400380fd003a04fc545801f00261afc17a800b16be006428b401380121c640098bb4803b005c00080fd0039007e001847d08ce11bc0c58039013628a200ec003001211f4051810b176a062c233808e802f001400d8005169a002400380170092005400080fd00a9005e002800e802b00145b940118006) (ReplayFast.packedGroup 0 0x1802b000a006c0078009000a16ec00b800d0152146c00a85e10022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33742 : (runProg 6 (evenMask 217) (s33742,get4 s33742 0) p33742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h85 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u21 := (R u85 Z1023 85)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s33742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4663 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z5401 u90 90),Z982,Z982⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6164,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7153 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z247,Z4863,Z247,Z247⟩,⟨(R u57 Z1245 57),(R Z5662 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6398,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3503,(R Z7561 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1654 u94 94),(R Z5770 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2620,Z6668,Z2620,Z2620⟩,⟨Z3737,(R Z7851 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z707 7),(R Z5276 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5954,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6843 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4752 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R (R Z5529 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u107 Z2228 107),Z6244,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R Z7244 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z315 7),(R Z4890 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1373 91),Z5693,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u107 Z2434 107),(R Z6496 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z7612 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u91 Z525 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u98 Z1749 98),Z5817,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2670,(R Z6727 u108 108),Z2670,Z2670⟩,Z3778⟩,⟨⟨Z775,(R Z5302 u127 127),Z775,Z775⟩,⟨(R u98 Z1963 98),(R Z5992 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2950 121),Z6883,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4787 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z5566,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2264 u43 43),(R (R Z6310 u28 28) u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3382,(R (R Z7419 u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),(R Z5066 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z5726,Z1447,Z1447⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6548 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3616,(R (R Z7714 u99 99) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z569 u28 28),(R Z5197 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1771,(R (R Z5835 u56 56) u120 120),Z1771,Z1771⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6757 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5353 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),Z6030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6923,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z161,Z4839,Z161,Z161⟩,⟨Z1187,(R Z5628 u117 117),Z1187,Z1187⟩,⟨Z2346,Z6359,Z2346,Z2346⟩,⟨Z3434,(R Z7494 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z387,(R Z5107 u84 84),Z387,Z387⟩,⟨Z1581,(R Z5746 u127 127),Z1581,Z1581⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,⟨Z3690,(R Z7768 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z625,(R (R Z5255 u56 56) u120 120),Z625,Z625⟩,⟨Z1838,(R Z5856 u127 127),Z1838,Z1838⟩,⟨(R u62 Z2792 62),Z6804,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3877⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5375 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2069,Z6080,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7026,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4542 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4683 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z992 u28 28),(R Z5406 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3231,(R Z7168 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z271 u14 14),(R Z4867 u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5669 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2409,(R Z6410 u28 28),Z2409,Z2409⟩,⟨Z3515,(R Z7581 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u78 Z477 78),(R Z5151 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1659,(R Z5775 u117 117),Z1659,Z1659⟩,⟨Z2635,(R Z6674 u108 108),Z2635,Z2635⟩,Z3750⟩,⟨⟨(R u7 Z716 7),(R Z5288 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u57 Z2936 57),(R Z6852 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1103 85),Z5537,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R Z6268 u99 99),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3337,(R (R Z7274 u99 99) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),(R Z4897 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1381 91),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2454,(R Z6508 u99 99),Z2454,Z2454⟩,⟨Z3589,(R Z7616 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u98 Z1753 98),Z5821,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2680,Z6735,Z2680,Z2680⟩,Z3784⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1977,(R Z6004 u99 99),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6887,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4792 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1149 7),(R (R Z5574 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R (R Z6324 u80 80) u99 99),Z2310,Z2310⟩,⟨Z3388,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R Z5071 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5731 u127 127),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6560 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3620,(R Z7727 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z580,(R (R Z5204 u90 90) u117 117),Z580,Z580⟩,⟨(R Z1790 u43 43),(R (R Z5840 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2722,(R Z6780 u80 80),Z2722,Z2722⟩,Z3859⟩,⟨⟨Z864,(R (R (R Z5360 u56 56) u90 90) u120 120),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z6044 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R (R Z6939 u80 80) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4371⟩⟩,⟨⟨⟨Z165,(R Z4845 u117 117),Z165,Z165⟩,⟨(R Z1205 u56 56),(R Z5634 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2356 62),Z6366,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1590 91),(R (R Z5750 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2585 u34 34),(R (R Z6638 u99 99) u108 108),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3707,(R Z7821 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u78 Z632 78),Z5261,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u98 Z1860 98),(R (R Z5860 u56 56) u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6811 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3881⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2078,Z6108,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7040,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4577 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1054 85),(R (R Z5411 u90 90) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z2159,(R Z6194 u28 28),Z2159,Z2159⟩,⟨(R u126 Z3302 126),(R (R Z7198 u80 80) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4880 u56 56) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5684 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),(R Z6424 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3534,(R Z7588 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z490 u90 90),(R Z5166 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5780 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z6694 u108 108),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3758⟩,⟨⟨(R u7 Z723 7),Z5292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1949 u34 34),(R Z5972 u80 80),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2941 57),(R Z6867 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1112 85),Z5544,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2255,Z6284,Z2255,Z2255⟩,⟨Z3353,(R Z7287 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4901 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5709,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2472,Z6516,Z2472,Z2472⟩,⟨Z3596,Z7625,Z3596,Z3596⟩⟩,⟨⟨Z550,(R (R (R Z5184 u56 56) u84 84) u120 120),Z550,Z550⟩,⟨(R u98 Z1757 98),(R (R Z5825 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2689 u56 56),(R Z6744 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3803⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z6014 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4816,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5584 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2320,(R (R Z6334 u80 80) u108 108),Z2320,Z2320⟩,⟨Z3420,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5080 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R (R Z5735 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6576 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5224,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1824,(R Z5846 u127 127),Z1824,Z1824⟩,⟨(R Z2744 u21 21),(R Z6788 u80 80),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3863⟩,⟨⟨Z882,(R Z5365 u90 90),Z882,Z882⟩,⟨Z2045,Z6058,Z2045,Z2045⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6995 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4852,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1222,(R Z5642 u127 127),Z1222,Z1222⟩,⟨(R u126 Z2377 126),Z6378,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z7520,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,Z5762,Z1614,Z1614⟩,⟨(R u98 Z2596 98),(R Z6646 u99 99),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3713,(R (R Z7827 u99 99) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u78 Z685 78),Z5266,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1879,(R (R Z5866 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2840,Z6817,Z2840,Z2840⟩,Z3886⟩,⟨⟨(R u91 Z961 91),(R Z5391 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2082 u120 120),Z6128,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3191 62),(R Z7077 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4722 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u98 Z2167 98),(R Z6220 u108 108),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z305 7),Z4884,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1368 91),(R Z5689 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2428 107),(R Z6436 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3548,(R (R Z7593 u28 28) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5170 u84 84),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u98 Z1741 98),(R (R Z5785 u117 117) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6713,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R Z5297 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1954,Z5980,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6876,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4780 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R Z5550 u127 127),Z1121,Z1121⟩,⟨Z2259,(R Z6298 u80 80),Z2259,Z2259⟩,⟨Z3372,(R (R Z7404 u80 80) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),(R Z5059 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1427 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2480 u64 64),Z6530,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3611,(R Z7692 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z557,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z557,Z557⟩,⟨(R u98 Z1761 98),(R Z5831 u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2700,Z6750,Z2700,Z2700⟩,Z3821⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5346 u90 90),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u7 Z1995 7),Z6024,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4230⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5605 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,(R Z6348 u80 80),Z2339,Z2339⟩,⟨Z3427,(R (R Z7483 u80 80) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5086 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1569,(R (R Z5740 u56 56) u120 120),Z1569,Z1569⟩,⟨(R u121 Z2542 121),(R Z6588 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7761 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z599,Z5241,Z599,Z599⟩,⟨Z1828,(R (R Z5850 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u62 Z2780 62),(R Z6796 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2057,Z6068,Z2057,Z2057⟩,⟨(R Z3119 u123 123),(R Z7016 u99 99),(R Z3119 u123 123),(R Z3119 u123 123)⟩,(R (R Z4503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4858 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5650 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),(R Z6386 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R (R Z7527 u28 28) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z436,(R Z5140 u84 84),Z436,Z436⟩,⟨Z1637,Z5766,Z1637,Z1637⟩,⟨(R u98 Z2605 98),(R Z6658 u108 108),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3729,Z7842,Z3729,Z3729⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5271,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1899,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1899,Z1899⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6835 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨Z974,(R Z5395 u90 90),Z974,Z974⟩,⟨(R u121 Z2115 121),(R Z6144 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z7090,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z983,(R (R Z5402 u90 90) u127 127),Z983,Z983⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6172,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R (R Z7154 u99 99) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4864 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1253 57),Z5664,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6400,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,(R Z7562 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z467 78),(R Z5146 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5771 u56 56) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2623,Z6669,Z2623,Z2623⟩,Z3738⟩,⟨⟨(R u7 Z710 7),Z5285,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5956,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6844 u28 28) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4756 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5534,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),Z6252,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4891 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1375 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2438 107),Z6498,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,(R Z7613 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5177 u84 84) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u98 Z1750 98),Z5818,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2674,Z6731,Z2674,Z2674⟩,Z3780⟩,⟨⟨Z776,(R (R Z5304 u56 56) u120 120),Z776,Z776⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z6884,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4788 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5568 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2267 u43 43),(R (R Z6312 u28 28) u80 80),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3384,(R (R Z7437 u80 80) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R Z5067 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5728 u117 117),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6550 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3617,(R Z7715 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R Z572 u28 28),(R Z5198 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1787 u43 43),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2716 u84 84),Z6759,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3837⟩,⟨⟨(R u65 Z853 65),(R Z5355 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),Z6031,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6926,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z162,Z4841,Z162,Z162⟩,⟨Z1193,(R (R Z5629 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2348,Z6360,Z2348,Z2348⟩,⟨Z3437,(R Z7497 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z389 1),(R Z5108 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1582,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1582,Z1582⟩,⟨(R Z2581 u34 34),(R Z6630 u99 99),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3691,(R Z7787 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u78 Z628 78),(R Z5257 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1844 u34 34),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u126 Z2815 126),Z6805,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3878⟩,⟨⟨Z917,(R Z5376 u90 90),Z917,Z917⟩,⟨Z2071,Z6094,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7031 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4698 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z996 u28 28),(R (R Z5407 u90 90) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨(R Z3232 u64 64),(R Z7169 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z4876,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,(R Z6412 u28 28),Z2411,Z2411⟩,⟨Z3528,(R Z7584 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u1 Z1672 1),(R (R Z5776 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6680,Z2643,Z2643⟩,Z3753⟩,⟨⟨(R u7 Z719 7),(R (R Z5289 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1927,Z5964,Z1927,Z1927⟩,⟨(R u57 Z2938 57),(R Z6863 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4019⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4768 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1105 85),(R Z5538 u117 117),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),Z6272,(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3341,(R Z7275 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1384 91),(R (R Z5705 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2459,Z6510,Z2459,Z2459⟩,⟨Z3591,Z7621,Z3591,Z3591⟩⟩,⟨⟨Z546,(R Z5181 u84 84),Z546,Z546⟩,⟨(R u98 Z1754 98),(R Z5822 u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2681,Z6737,Z2681,Z2681⟩,Z3789⟩,⟨⟨(R Z782 u14 14),(R Z5308 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u7 Z1981 7),Z6006,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6888,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4793 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5578 u56 56) u120 120),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2316,(R Z6326 u80 80),Z2316,Z2316⟩,⟨Z3390,(R (R Z7454 u80 80) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5072 u84 84) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 Z1487 85),Z5732,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2507,(R Z6562 u28 28),Z2507,Z2507⟩,⟨Z3642,(R Z7729 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z586,(R (R (R Z5205 u56 56) u90 90) u120 120),Z586,Z586⟩,⟨(R Z1791 u43 43),(R Z5842 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2740,(R Z6782 u80 80),Z2740,Z2740⟩,Z3860⟩,⟨⟨Z875,(R Z5361 u90 90),Z875,Z875⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨Z3071,(R Z6940 u80 80),Z3071,Z3071⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨Z166,(R (R Z4846 u56 56) u120 120),Z166,Z166⟩,⟨(R Z1206 u56 56),(R (R Z5635 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),Z6368,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7515 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5114 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1591 91),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2586 u34 34),(R (R Z6640 u99 99) u108 108),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3708,(R Z7822 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u78 Z635 78),Z5262,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1863,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1863,Z1863⟩,⟨Z2825,Z6813,Z2825,Z2825⟩,Z3882⟩,⟨⟨(R Z942 u27 27),(R Z5380 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2079 u120 120),(R Z6112 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7042,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1060 85),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z2160 u34 34),Z6200,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u126 Z3303 126),Z7204,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4881,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1312 u28 28),Z5685,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2425,Z6428,Z2425,Z2425⟩,⟨Z3545,(R (R Z7590 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨Z493,(R Z5167 u84 84),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5782 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u123 123),(R Z6700 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3759⟩,⟨⟨(R u7 Z725 7),Z5293,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1950 u34 34),Z5974,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2942 57),(R Z6868 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨Z2256,Z6288,Z2256,Z2256⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5710,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2475 u64 64),(R Z6518 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3606,(R Z7627 u108 108),Z3606,Z3606⟩⟩,⟨⟨Z551,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z551,Z551⟩,⟨(R u98 Z1758 98),(R Z5827 u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2691 u56 56),Z6745,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3805⟩,⟨⟨(R u1 Z825 1),(R Z5312 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1990 7),(R Z6016 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6894 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4819,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2332,(R (R Z6336 u80 80) u108 108),Z2332,Z2332⟩,⟨Z3422,(R (R Z7472 u80 80) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5081 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,Z5736,Z1557,Z1557⟩,⟨(R u57 Z2522 57),Z6580,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,(R (R Z7752 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R Z596 u108 108),Z5225,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1825,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨(R Z2745 u21 21),(R (R Z6789 u80 80) u108 108),(R Z2745 u21 21),(R Z2745 u21 21)⟩,Z3864⟩,⟨⟨Z887,(R Z5366 u90 90),Z887,Z887⟩,⟨Z2052,Z6060,Z2052,Z2052⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4486⟩⟩,⟨⟨⟨Z189,Z4853,Z189,Z189⟩,⟨(R Z1229 u84 84),(R (R Z5644 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2380 126),Z6380,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7521,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z427 65),(R Z5128 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5763,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2598 98),(R Z6652 u99 99),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3715,Z7835,Z3715,Z3715⟩⟩,⟨⟨(R u78 Z687 78),(R Z5267 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1885,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1885,Z1885⟩,⟨Z2843,(R Z6829 u28 28),Z2843,Z2843⟩,Z3895⟩,⟨⟨(R Z966 u84 84),(R Z5392 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R Z6130 u28 28),Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7078 u80 80) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4723 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u98 Z2171 98),Z6224,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3318,(R Z7220 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z306 7),(R Z4885 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1369 91),(R (R Z5690 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2429,Z6440,Z2429,Z2429⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5171 u84 84) u127 127),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u98 Z1743 98),(R (R Z5786 u56 56) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2666,(R Z6721 u28 28),Z2666,Z2666⟩,Z3764⟩,⟨⟨(R u71 Z748 71),(R Z5299 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1957 98),Z5986,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2946 57),(R Z6878 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4781 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u94 94),Z5559,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2260,(R Z6300 u80 80),Z2260,Z2260⟩,⟨Z3373,(R Z7412 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5060 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u91 Z1430 91),Z5715,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2482,Z6532,Z2482,Z2482⟩,⟨Z3613,(R (R Z7693 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z559,(R Z5194 u90 90),Z559,Z559⟩,⟨(R u98 Z1762 98),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2706,Z6751,Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z5348 u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),Z6026,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6898,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5614 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨Z3428,(R (R Z7484 u80 80) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1574 u27 27),(R Z5742 u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7762 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z615,(R (R Z5244 u56 56) u120 120),Z615,Z615⟩,⟨Z1835,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1835,Z1835⟩,⟨(R u62 Z2781 62),(R Z6799 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5371 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2058,(R Z6074 u99 99),Z2058,Z2058⟩,⟨(R (R Z3120 u108 108) u123 123),Z7022,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,Z4526⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),Z6390,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3495,(R Z7529 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z440,(R Z5141 u84 84),Z440,Z440⟩,⟨Z1641,(R Z5767 u127 127),Z1641,Z1641⟩,⟨Z2608,(R Z6660 u108 108),Z2608,Z2608⟩,⟨Z3732,(R Z7843 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5273 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1902,(R (R Z5871 u117 117) u127 127),Z1902,Z1902⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6837,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z3978 u84 84)⟩,⟨⟨Z976,(R (R Z5396 u90 90) u127 127),Z976,Z976⟩,⟨(R u121 Z2117 121),Z6148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R Z7097 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4647 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4681 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R (R Z5404 u90 90) u117 117),Z986,Z986⟩,⟨(R u121 Z2126 121),(R Z6176 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z7163 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4865 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5665,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨Z3509,Z7566,Z3509,Z3509⟩⟩,⟨⟨Z470,(R Z5149 u84 84),Z470,Z470⟩,⟨(R (R Z1656 u80 80) u94 94),Z5772,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2632,Z6670,Z2632,Z2632⟩,Z3739⟩,⟨⟨(R u7 Z713 7),Z5286,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5958,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2933 57),(R Z6846 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4761 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u21 21) u30 30),Z5535,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6256 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3331,(R (R Z7253 u28 28) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z317 7),(R Z4893 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1378 91),Z5696,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u107 Z2440 107),Z6500,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3569,(R (R Z7614 u99 99) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5178 u84 84),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u98 Z1751 98),(R Z5819 u117 117),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2675,(R Z6733 u80 80),Z2675,Z2675⟩,Z3782⟩,⟨⟨Z777,Z5305,Z777,Z777⟩,⟨(R u98 Z1968 98),Z5996,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4789 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1146 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,(R Z6316 u80 80),Z2295,Z2295⟩,⟨Z3385,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5069 u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R (R Z5729 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2504 u80 80),(R Z6552 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3618,(R Z7716 u99 99),Z3618,Z3618⟩⟩,⟨⟨Z574,(R Z5200 u90 90),Z574,Z574⟩,⟨Z1788,(R Z5837 u127 127),Z1788,Z1788⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6760 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3854⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5356 u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u71 Z2018 71),Z6032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6929,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z163,Z4842,Z163,Z163⟩,⟨Z1196,Z5630,Z1196,Z1196⟩,⟨(R u62 Z2351 62),(R Z6362 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7499,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z392 1),(R Z5109 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1584 91),(R Z5748 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,(R Z6632 u99 99),Z2582,Z2582⟩,⟨Z3692,Z7789,Z3692,Z3692⟩⟩,⟨⟨(R u78 Z629 78),Z5258,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u98 Z1856 98),(R Z5858 u117 117),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u126 Z2816 126),Z6807,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3879⟩,⟨⟨(R Z938 u27 27),(R Z5377 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2074,Z6098,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7032 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4699 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1050 85),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z2149,Z6190,Z2149,Z2149⟩,⟨(R Z3233 u64 64),(R (R Z7195 u80 80) u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z288 78),Z4877,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 Z1280 121),(R Z5671 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2415,Z6414,Z2415,Z2415⟩,⟨Z3530,Z7586,Z3530,Z3530⟩⟩,⟨⟨Z481,(R (R Z5156 u84 84) u127 127),Z481,Z481⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5778 u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2646,Z6682,Z2646,Z2646⟩,Z3754⟩,⟨⟨(R u7 Z720 7),Z5290,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,Z5968,Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z6864 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4022⟩⟩,⟨⟨⟨Z35,Z4771,Z35,Z35⟩,⟨(R u85 Z1106 85),(R (R Z5539 u56 56) u120 120),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z2253,Z6276,Z2253,Z2253⟩,⟨Z3351,(R Z7283 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z322 71),(R Z4899 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2461,Z6512,Z2461,Z2461⟩,⟨Z3593,Z7622,Z3593,Z3593⟩⟩,⟨⟨Z547,(R (R Z5182 u84 84) u127 127),Z547,Z547⟩,⟨(R u98 Z1755 98),Z5823,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2682,(R Z6741 u99 99),Z2682,Z2682⟩,Z3799⟩,⟨⟨Z783,(R (R Z5309 u117 117) u127 127),Z783,Z783⟩,⟨(R u7 Z1984 7),Z6008,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4795 u90 90) u117 117),Z88,Z88⟩,⟨(R u71 Z1161 71),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2318,(R Z6328 u80 80),Z2318,Z2318⟩,⟨Z3413,(R (R Z7457 u80 80) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5075 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u85 Z1490 85),Z5733,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u57 Z2509 57),(R Z6568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7732,Z3644,Z3644⟩⟩,⟨⟨(R Z593 u80 80),(R Z5206 u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1818,(R (R Z5844 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2741 u21 21),(R (R Z6783 u28 28) u80 80),(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3861⟩,⟨⟨Z877,(R (R Z5362 u90 90) u127 127),Z877,Z877⟩,⟨Z2041,Z6048,Z2041,Z2041⟩,⟨(R Z3092 u64 64),(R Z6961 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨Z182,Z4847,Z182,Z182⟩,⟨(R Z1207 u56 56),(R Z5639 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2362 62),(R Z6374 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z7517,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z421 65),(R Z5119 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u127 127),(R Z5752 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u98 Z2589 98),(R Z6642 u99 99),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3710,(R Z7824 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R Z651 u69 69),(R Z5264 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2836,(R Z6814 u108 108),Z2836,Z2836⟩,Z3883⟩,⟨⟨(R Z943 u27 27),(R (R Z5381 u90 90) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2080 u120 120),Z6114,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3181 62),(R Z7049 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4579 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4719 u117 117) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5413 u90 90) u117 117),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z2161 u34 34),(R Z6208 u99 99),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 Z3306 126),(R Z7211 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4882 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1313 u30 30),(R Z5686 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2426 u43 43),Z6432,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5168 u84 84) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1704 65),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2663 u99 99) u123 123),Z6708,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3760⟩,⟨⟨(R u71 Z742 71),(R Z5294 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1951 98),Z5976,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2943 57),(R Z6870 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R Z5547 u117 117),Z1115,Z1115⟩,⟨Z2257,Z6292,Z2257,Z2257⟩,⟨Z3357,(R Z7398 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z330 71),(R Z4903 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5711,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2477 u64 64),Z6524,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3609,Z7632,Z3609,Z3609⟩⟩,⟨⟨Z553,(R (R Z5188 u84 84) u117 117),Z553,Z553⟩,⟨(R u98 Z1759 98),(R (R Z5829 u56 56) u120 120),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2694,Z6746,Z2694,Z2694⟩,Z3806⟩,⟨⟨(R u1 Z827 1),(R (R Z5336 u90 90) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6895,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5595 u56 56) u120 120),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2334,(R Z6340 u80 80),Z2334,Z2334⟩,⟨Z3424,(R (R Z7479 u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5082 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1562,(R Z5737 u127 127),Z1562,Z1562⟩,⟨(R u121 Z2535 121),Z6584,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R (R Z7753 u28 28) u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5229,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1826,(R Z5848 u117 117),Z1826,Z1826⟩,⟨Z2772,Z6793,Z2772,Z2772⟩,Z3866⟩,⟨⟨Z897,(R Z5367 u90 90),Z897,Z897⟩,⟨(R Z2053 u56 56),(R Z6062 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3115,(R (R Z6997 u28 28) u108 108),Z3115,Z3115⟩,(R (R Z4501 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4855 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),Z6382,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R (R Z7524 u28 28) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),(R Z5132 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5764 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2599,Z6654,Z2599,Z2599⟩,⟨Z3725,(R Z7837 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5269,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1893,(R Z5868 u127 127),Z1893,Z1893⟩,⟨(R Z2848 u56 56),(R Z6832 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3903 u84 84)⟩,⟨⟨Z971,(R (R Z5393 u90 90) u117 117),Z971,Z971⟩,⟨(R u57 Z2089 57),Z6136,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),Z7082,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4639 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R Z5417 u90 90) u127 127),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u98 Z2180 98),(R Z6236 u80 80),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3319,(R Z7223 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4886 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1370 91),Z5691,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2431,Z6448,Z2431,Z2431⟩,⟨Z3563,(R Z7595 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u91 Z522 91),(R Z5172 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u98 Z1744 98),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2668,(R Z6724 u99 99),Z2668,Z2668⟩,Z3775⟩,⟨⟨(R u71 Z749 71),(R (R Z5300 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1961 98),Z5988,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z2947 57),(R Z6879 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5562 u117 117),Z1129,Z1129⟩,⟨Z2261,(R Z6306 u80 80),Z2261,Z2261⟩,⟨Z3375,(R (R Z7413 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z334,(R Z5062 u84 84),Z334,Z334⟩,⟨Z1439,(R Z5716 u127 127),Z1439,Z1439⟩,⟨Z2488,(R (R Z6542 u28 28) u99 99),Z2488,Z2488⟩,⟨Z3614,(R Z7696 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z561,(R Z5195 u90 90),Z561,Z561⟩,⟨(R u98 Z1763 98),(R Z5833 u117 117),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2713 u120 120),Z6753,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3824⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6899,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4834 u117 117),Z141,Z141⟩,⟨(R u71 Z1175 71),Z5625,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z370 71),(R Z5104 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u27 27),(R (R Z5744 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2548 121),Z6594,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R Z7764 u28 28) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R Z620 u14 14),Z5248,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1836,(R Z5852 u127 127),Z1836,Z1836⟩,⟨(R u62 Z2789 62),Z6801,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3875⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5372 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2061,(R Z6076 u99 99),Z2061,Z2061⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7023 u108 108),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,Z5653,Z1235,Z1235⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6392,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3498,(R Z7550 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z456,(R Z5142 u84 84),Z456,Z456⟩,⟨Z1650,Z5768,Z1650,Z1650⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨Z3733,(R Z7844 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5274 u56 56) u120 120),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R Z1918 u117 117),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6838,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z3979 u84 84)⟩,⟨⟨Z977,(R Z5397 u90 90),Z977,Z977⟩,⟨(R u121 Z2119 121),(R Z6156 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),Z7102,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4659 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4682 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,(R (R (R Z5405 u56 56) u90 90) u120 120),Z989,Z989⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7167 u108 108),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z270,Z4866,Z270,Z270⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5668 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2404,Z6408,Z2404,Z2404⟩,⟨Z3512,(R Z7578 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z473 78),(R Z5150 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5773 u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2634,Z6672,Z2634,Z2634⟩,Z3741⟩,⟨⟨(R u7 Z714 7),Z5287,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5960,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2935 57),(R Z6847 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4762 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),Z5536,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),Z6260,(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3333,(R Z7273 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4895 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1379 91),(R (R Z5699 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2451 u127 127),(R Z6506 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3570,(R Z7615 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5179 u84 84) u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u98 Z1752 98),(R (R Z5820 u56 56) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2676,Z6734,Z2676,Z2676⟩,Z3783⟩,⟨⟨(R Z779 u14 14),(R Z5306 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1974,(R Z6002 u99 99),Z1974,Z1974⟩,⟨(R u121 Z2953 121),(R Z6886 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4791 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5573 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2297,(R (R Z6322 u80 80) u99 99),Z2297,Z2297⟩,⟨Z3386,(R (R Z7448 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1471 u21 21) u30 30),Z5730,(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6554 u28 28) u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3619,(R Z7723 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z575,(R Z5201 u90 90),Z575,Z575⟩,⟨(R Z1789 u43 43),(R Z5839 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6779 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3858⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5359 u90 90) u117 117),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u71 Z2019 71),Z6040,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6931,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z164,Z4843,Z164,Z164⟩,⟨Z1203,(R Z5631 u127 127),Z1203,Z1203⟩,⟨(R u62 Z2354 62),(R Z6364 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,Z7500,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),(R Z5110 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1585 91),(R (R Z5749 u117 117) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2584 u34 34),(R Z6636 u99 99),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3696,(R Z7792 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u78 Z631 78),Z5260,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u98 Z1857 98),(R (R Z5859 u117 117) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u126 Z2818 126),(R Z6808 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3880⟩,⟨⟨Z940,(R (R Z5378 u90 90) u117 117),Z940,Z940⟩,⟨(R Z2077 u120 120),Z6104,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7038 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4707 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1051 85),(R Z5410 u90 90),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z2157 u34 34),Z6192,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3234 u64 64),(R Z7197 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4879 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5680,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2417,Z6416,Z2417,Z2417⟩,⟨Z3531,Z7587,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z484 78),(R Z5165 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5779 u117 117),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2652,Z6688,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5291 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1945 u34 34),(R Z5970 u80 80),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2940 57),(R (R Z6865 u99 99) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4772,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1108 85),(R Z5541 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2254,(R Z6280 u108 108),Z2254,Z2254⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4900 u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5707 u127 127),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2463,Z6514,Z2463,Z2463⟩,⟨Z3595,(R Z7623 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z548,(R (R Z5183 u84 84) u117 117),Z548,Z548⟩,⟨(R u98 Z1756 98),(R Z5824 u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2686,Z6743,Z2686,Z2686⟩,Z3801⟩,⟨⟨Z811,(R (R Z5310 u56 56) u120 120),Z811,Z811⟩,⟨(R u7 Z1986 7),Z6012,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2319,(R Z6332 u80 80),Z2319,Z2319⟩,⟨Z3415,(R (R Z7469 u80 80) u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5078 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1496 u94 94),(R Z5734 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6574 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7749 u28 28) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5207 u90 90) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1823,Z5845,Z1823,Z1823⟩,⟨(R Z2743 u21 21),(R (R Z6786 u80 80) u99 99),(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3862⟩,⟨⟨Z879,(R Z5363 u90 90),Z879,Z879⟩,⟨Z2043,Z6052,Z2043,Z2043⟩,⟨(R (R Z3093 u28 28) u64 64),Z6965,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨Z185,(R Z4848 u127 127),Z185,Z185⟩,⟨Z1210,(R (R Z5640 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u62 Z2365 62),(R Z6376 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R Z7518 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z422 65),(R Z5121 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,Z5761,Z1606,Z1606⟩,⟨(R u98 Z2592 98),(R Z6644 u99 99),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3712,(R Z7825 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5265 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1871,(R (R Z5865 u117 117) u127 127),Z1871,Z1871⟩,⟨Z2839,Z6816,Z2839,Z2839⟩,Z3885⟩,⟨⟨(R u91 Z958 91),(R Z5390 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2081 u120 120),Z6120,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3182 62),(R (R Z7075 u80 80) u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4721 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R Z2162 u34 34),Z6212,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7216,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5688,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2427 u43 43),(R Z6434 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z7592 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u98 Z1740 98),(R Z5784 u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2664 u99 99) u123 123),Z6710,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R (R Z5295 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1952,Z5978,Z1952,Z1952⟩,⟨(R u57 Z2944 57),(R Z6874 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4779,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R (R Z5548 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2258,(R Z6294 u80 80),Z2258,Z2258⟩,⟨Z3359,(R Z7400 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5057 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1426 91),(R Z5713 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2478 u64 64),Z6526,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3610,(R (R Z7690 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨Z555,(R (R (R Z5190 u56 56) u84 84) u120 120),Z555,Z555⟩,⟨(R u98 Z1760 98),Z5830,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2695,(R Z6749 u80 80),Z2695,Z2695⟩,Z3808⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z6022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6896,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4823 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5602,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2336,(R Z6342 u80 80),Z2336,Z2336⟩,⟨Z3425,(R Z7481 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1563,(R Z5739 u117 117),Z1563,Z1563⟩,⟨(R u121 Z2541 121),(R Z6586 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3653,(R (R Z7759 u28 28) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5232 u56 56) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1827,(R (R Z5849 u117 117) u127 127),Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6795,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩,⟨⟨Z909,(R (R Z5369 u90 90) u117 117),Z909,Z909⟩,⟨(R Z2055 u56 56),(R Z6064 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3118 u108 108) u123 123),Z7003,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4856 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5648 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6384,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3475,(R Z7526 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5765 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),Z6656,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3727,(R Z7838 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5270,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1898,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1898,Z1898⟩,⟨(R Z2850 u56 56),Z6834,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3923⟩,⟨⟨Z973,(R (R (R Z5394 u56 56) u90 90) u120 120),Z973,Z973⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6142 u99 99),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3197 126),Z7084,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4751 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5518 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z2185 u108 108),Z6240,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,(R Z7241 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z314 7),Z4887,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1372 91),(R Z5692 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2432 107),(R Z6494 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z5174 u84 84) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u98 Z1746 98),(R Z5788 u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2669,Z6725,Z2669,Z2669⟩,Z3776⟩,⟨⟨(R u71 Z751 71),Z5301,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1962 98),(R Z5990 u28 28),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2948 57),(R Z6880 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4783 u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u7 Z1135 7),(R (R Z5563 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,(R Z6308 u80 80),Z2262,Z2262⟩,⟨Z3380,(R (R Z7416 u80 80) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R Z5063 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5725,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2501 u108 108),(R (R Z6544 u28 28) u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3615,(R Z7713 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z564,(R Z5196 u90 90),Z564,Z564⟩,⟨(R u98 Z1764 98),(R (R Z5834 u117 117) u127 127),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6754 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3830⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5352 u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u71 Z2007 71),Z6029,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6900,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z4835 u56 56) u120 120),Z160,Z160⟩,⟨Z1182,Z5626,Z1182,Z1182⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3433,(R Z7491 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z386 u80 80),(R Z5105 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1580 91),Z5745,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2556 u117 117),Z6596,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R Z7765 u28 28) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R Z621 u14 14),Z5251,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1837,(R (R Z5854 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u62 Z2790 62),(R Z6802 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨(R Z915 u90 90),(R Z5374 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2067,Z6078,Z2067,Z2067⟩,⟨Z3124,Z7024,Z3124,Z3124⟩,(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5660 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z6394,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7557 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z460,(R (R Z5144 u84 84) u117 117),Z460,Z460⟩,⟨(R (R Z1653 u80 80) u94 94),Z5769,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2619,Z6666,Z2619,Z2619⟩,⟨Z3735,(R Z7849 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z705,Z5275,Z705,Z705⟩,⟨(R Z1919 u69 69),Z5890,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6841 u28 28) u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3982⟩,⟨⟨Z980,(R (R (R Z5400 u56 56) u90 90) u120 120),Z980,Z980⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6162,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7132 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4662 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33742 ok33742)
