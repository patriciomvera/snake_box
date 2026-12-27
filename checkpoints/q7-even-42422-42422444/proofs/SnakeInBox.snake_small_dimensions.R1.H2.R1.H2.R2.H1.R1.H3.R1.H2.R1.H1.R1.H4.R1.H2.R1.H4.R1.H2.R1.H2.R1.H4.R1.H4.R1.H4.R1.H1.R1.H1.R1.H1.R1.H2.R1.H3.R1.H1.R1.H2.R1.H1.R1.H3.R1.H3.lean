import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015861950873696) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 9371927868729675431980) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827027) (lf 8191029983444245594120) (lf 1827027) (lf 1827027)) (node (lf 1153061708849987774) (lf 999907975907491910) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 147337511018500) (lf 9150593950447406153752) (lf 147337511018500) (lf 147337511018500)) (node (lf 105015642841255) (lf 8486340043499488362550) (lf 105015642841255) (lf 105015642841255)) (node (lf 192422991355994) (lf 882780299124572168) (lf 192422991355994) (lf 192422991355994)) (lf 3522869)) (node (node (lf 10268893331) (lf 14227767360) (lf 10268893331) (lf 10268893331)) (node (lf 13356277955) (lf 9371900862525073948744) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 6494001592850987663380) (lf 135805189808295) (lf 135805189808295)) (lf 3539301)) (node (node (lf 1008894837821472912) (lf 981886979388424232) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514207752328) (lf 1103472078725873686) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023651) (lf 87967910199328) (lf 2023651) (lf 2023651)) (lf 15033524320))) (node (node (node (lf 1335435) (lf 116558433779736) (lf 1335435) (lf 1335435)) (node (lf 846773498580074636) (lf 981886979388424244) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1843401) (lf 720650712538939400) (lf 1843401) (lf 1843401)) (lf 3547567)) (node (node (lf 1695883) (lf 11543150636) (lf 1695883) (lf 1695883)) (node (lf 16644513944) (lf 9372062982216054931510) (lf 16644513944) (lf 16644513944)) (node (lf 53332689952801) (lf 6124985642184786214924) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 101715094462601) (lf 119860458373196) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530236715013) (lf 8412724216084984234060) (lf 55530236715013) (lf 55530236715013)) (node (lf 13282128667113555558440) (lf 5903651740395191353366) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3449251)) (node (node (lf 55528894275619) (lf 1026932871938015272) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 1103489671851704356) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 8191120071929467584550) (lf 8121147495) (lf 8121147495)) (lf 126453166161960))) (node (node (node (lf 9463472261) (lf 1116976278524985368) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 981894675969933364) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961290) (lf 7305658325498614562824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162391)) (node (node (lf 1812127763) (lf 13422362676) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844155546) (lf 8412724206189379584058) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859747) (lf 891789697402585100) (lf 1859747) (lf 1859747)) (lf 3391821)) (node (node (lf 155037179789339) (lf 139652607492186) (lf 155037179789339) (lf 155037179789339)) (node (lf 125908377182341) (lf 9372063007504822370404) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958119) (lf 82470352060438) (lf 1958119) (lf 1958119)) (lf 3441023)) (node (node (lf 2751782947) (lf 94562295382060) (lf 2751782947) (lf 2751782947)) (node (lf 14966972615) (lf 134703328395332) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 891803992664358950) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 981884783653765174))) (node (node (node (lf 40134926082057) (lf 7379535382582227583000) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460461703204) (lf 1117009263874179124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321755) (lf 792708308187611144) (lf 6510321755) (lf 6510321755)) (lf 3277089)) (node (node (lf 10182981044251920580612) (lf 125356540198966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551866527) (lf 1008922871206674496) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099004218327990436) (lf 6051252713483388846100) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162463)) (node (node (lf 12819095703) (lf 1144008871808172072) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 1103463281961631756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974965) (lf 828753601639006240) (lf 974965) (lf 974965)) (lf 1138728)) (node (node (lf 26940786647049) (lf 9150422824656682041388) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728659) (lf 6493920521460625080328) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 999906881764573252) (lf 2007229) (lf 2007229)) (lf 126452897726528)))) (node (node (node (node (lf 548899) (lf 1144039659006836836) (lf 548899) (lf 548899)) (node (lf 103915728511147) (lf 9372062976718496792620) (lf 103915728511147) (lf 103915728511147)) (node (lf 2023647) (lf 6272586614173472079880) (lf 2023647) (lf 2023647)) (lf 2105599)) (node (node (lf 95117487743109) (lf 12214255656) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010591510958326464662) (lf 1008906378532094006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603743) (lf 8191246156226359771144) (lf 17114603743) (lf 17114603743)) (lf 3522871)) (node (node (lf 12282159251) (lf 15435874368) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 8412724213885960978504) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 747678908983590932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342697)) (node (node (lf 11208532131) (lf 123151745286184) (lf 11208532131) (lf 11208532131)) (node (lf 181425458995266) (lf 1103486372377247766) (lf 181425458995266) (lf 181425458995266)) (node (lf 1859763) (lf 747687705076613156) (lf 1859763) (lf 1859763)) (lf 16644137080))) (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (node (lf 909361) (lf 1116994970222805044) (lf 909361) (lf 909361)) (node (lf 1646745) (lf 6272631650169745866760) (lf 1646745) (lf 1646745)) (lf 3227913)) (node (node (lf 927828394321723526) (lf 109962706092076) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11585104751532957909018) (lf 7527172404258653405242) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321437) (lf 7010429357724455305228) (lf 15101321437) (lf 15101321437)) (lf 3342661)) (node (node (lf 10805780629) (lf 136353133035596) (lf 10805780629) (lf 10805780629)) (node (lf 112713432342723) (lf 9372062994310682837068) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040681643) (lf 720658409120333846) (lf 16040681643) (lf 16040681643)) (lf 3187075)) (node (node (lf 55528894341157) (lf 1117009263874179112) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551661581) (lf 134702523793446) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647)) (lf 1026915282369413164))) (node (node (node (lf 10000375941) (lf 8412490000317058220056) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 1117002666804314164) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350219) (lf 747672311913824264) (lf 122610379350219) (lf 122610379350219)) (lf 3326231)) (node (node (lf 14161191059) (lf 15033172020) (lf 14161191059) (lf 14161191059)) (node (lf 12685099180) (lf 9372062984415078187066) (lf 12685099180) (lf 12685099180)) (node (lf 59930430971973) (lf 6124994653782087483412) (lf 59930430971973) (lf 59930430971973)) (lf 3260753)) (node (node (lf 120409073868947) (lf 139653010145376) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670170696942895236) (lf 1103464381204840456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911055) (lf 8191075029336124031002) (lf 16040911055) (lf 16040911055)) (lf 10201686040)) (node (node (lf 127005875298467) (lf 981879282806980652) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750395977) (lf 16442523728) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 855785096081817648) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 900822189384204346))) (node (node (node (lf 9740205152083657170948) (lf 1143997876692058136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1499191) (lf 1144034160575987764) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 909828288926007304) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 954846693886673028) (lf 12482773050) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650796044446) (lf 1117019159478976576) (lf 139650796044446) (lf 139650796044446)) (node (lf 61029942616103) (lf 7010483405318030360596) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 1318945) (lf 123151745187880) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1103473177566429196) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 882806692772347936) (lf 974899) (lf 974899)) (lf 12214919222)) (node (node (lf 10920940892388331929636) (lf 981879282807078956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132995625029) (lf 7305577260705321746440) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438225983) (lf 1071965575314260038) (lf 69826438225983) (lf 69826438225983)) (lf 954873081225707592)))) (node (node (node (node (lf 1204357) (lf 10200875032) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1008906378532012084) (lf 103915460059277) (lf 103915460059277)) (node (lf 2023575) (lf 8191047997842755108872) (lf 2023575) (lf 2023575)) (lf 2105569)) (node (node (lf 774698310208405636) (lf 13690830888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651826838) (lf 1144014369366474806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070927) (lf 8191264170624869285896) (lf 14967070927) (lf 14967070927)) (lf 3506491)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 8486529204579442917448) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 101165002719252) (lf 66527500755017) (lf 66527500755017)) (lf 3359091)) (node (node (lf 11476983971) (lf 918844280247222312) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1103475377931894816) (lf 13758980291) (lf 13758980291)) (node (lf 958565) (lf 792723701350400036) (lf 958565) (lf 958565)) (lf 9328558120))) (node (node (node (lf 1409359877) (lf 83566373699608) (lf 1409359877) (lf 1409359877)) (node (lf 516135) (lf 116553870213172) (lf 516135) (lf 516135)) (node (lf 16711852233) (lf 7305649318299359805448) (lf 16711852233) (lf 16711852233)) (lf 3195149)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (node (lf 103916399648923) (lf 7822338323837052616762) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 666609716033650700) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 101715631349897) (lf 125358553464916) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973564586) (lf 8191102048734865047574) (lf 15973564586) (lf 15973564586)) (lf 3416479)) (node (node (lf 125905692565637) (lf 1117015860944044072) (lf 125905692565637) (lf 125905692565637)) (node (lf 120960038027460) (lf 134702926594110) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743)) (lf 109960223064116))) (node (node (node (lf 13221666949) (lf 1008889885857579032) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 1008918473160097844) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 7010528434717234380808) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 12013756563) (lf 17046683700) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1035937872303685696) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076773038304280644) (lf 7305586274501646270484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597)) (node (node (lf 981886983751221386) (lf 136354877866086) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1468229558448218178) (lf 1103475376321282056) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 17114718415) (lf 7010510430214329516058) (lf 17114718415) (lf 17114718415)) (lf 837753102903230488)) (node (node (lf 126456052375686) (lf 6863008545114027376684) (lf 126456052375686) (lf 126456052375686)) (node (lf 184724396580936) (lf 6272523563778688778248) (lf 184724396580936) (lf 184724396580936)) (node (lf 1007725) (lf 96764003221552) (lf 1007725) (lf 1007725)) (lf 1008908580441292858))) (node (node (node (lf 7379382255801213173892) (lf 8412616101106624823320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512784544503578646) (lf 1117018059967332404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853197) (lf 7231979435594699227144) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 116558434312324) (lf 119859250413626) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028272) (lf 8265060189303468556360) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 720657309608706068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440993)) (node (node (lf 158336117375009) (lf 139646432870440) (lf 158336117375009) (lf 158336117375009)) (node (lf 57729796874309) (lf 1103469879568367636) (lf 57729796874309) (lf 57729796874309)) (node (lf 811091) (lf 999900283084193824) (lf 811091) (lf 811091)) (lf 1138752)) (node (node (lf 102815948431523) (lf 8486403088396713525292) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262509879316) (lf 5682272789415183171592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544365527102) (lf 130854232637544) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1008916276754251848)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (node (lf 846773498580123812) (lf 1144014369366392884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1843413) (lf 828750301493461000) (lf 1843413) (lf 1843413)) (lf 3260675)) (node (node (lf 1187975) (lf 15301640232) (lf 1187975) (lf 1187975)) (node (lf 16644513974) (lf 9371900852629469298742) (lf 16644513974) (lf 16644513974)) (node (lf 17114587295) (lf 5534689831825006821388) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 1261025489527668744) (lf 126457259802696) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 55530236715075) (lf 9372062992111659581512) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500738601) (lf 891794095449096212) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)) (node (node (lf 15235113123) (lf 1035937872303685672) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 134700912672800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 90166933454884) (lf 2007269) (lf 2007269)) (lf 116557561364520))) (node (node (node (lf 2483134469) (lf 900803493189976088) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 136347495432244) (lf 1450033) (lf 1450033)) (node (lf 1117015867118911640) (lf 6494001586253917896712) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3178773)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 8412670162993851039802) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 828750301761896460) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907571875973) (lf 9371954915616207143002) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315497005) (lf 7305793441184017317910) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 125355399856260) (lf 1117019159478976552) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960037978252) (lf 134705074077790) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023655) (lf 7453340380972290916390) (lf 2023655) (lf 2023655)) (lf 126453166161972))) (node (node (node (lf 1237127) (lf 819738699360550936) (lf 1237127) (lf 1237127)) (node (lf 12550824099) (lf 981901273039798324) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253801626) (lf 765686708812726280) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326235)) (node (node (lf 46732801122323) (lf 112162400469046) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705591) (lf 1026932871938015296) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304034852) (lf 5903651739295679725588) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359067)) (node (node (lf 14966595743) (lf 94562295316520) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 1103490769484300296) (lf 127007486189767) (lf 127007486189767)) (node (lf 17181819056) (lf 891797393983979546) (lf 17181819056) (lf 17181819056)) (lf 1026904286984699928)) (node (node (lf 57727112241189) (lf 9371765739143089799212) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698586323) (lf 630578721601978376) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 104465953521726) (lf 2105589) (lf 2105589)) (lf 1144016569262653498))) (node (node (node (lf 1155211) (lf 8412634115505134338072) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 7379535399074901999670) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 8191210127429340741640) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 152835740336151) (lf 136351925076026) (lf 152835740336151) (lf 152835740336151)) (node (lf 4765294659) (lf 8043735289215570313288) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 828752501322055700) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)) (node (node (lf 88521290481808) (lf 1035927976698888232) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512069) (lf 1103475377126588436) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 882793493264105504) (lf 2023669) (lf 2023669)) (lf 14228185172)) (node (node (lf 837764100167843978) (lf 9150503889449974857772) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916741) (lf 7231799291609604079624) (lf 14295916741) (lf 14295916741)) (node (lf 140204310388927) (lf 891820483728162884) (lf 140204310388927) (lf 140204310388927)) (lf 1144024265575612488))))) (node (node (node (node (node (lf 286725) (lf 1117015862219309152) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728711) (lf 675614717875765256) (lf 1728711) (lf 1728711)) (lf 1153061708313116862)) (node (node (lf 147339658502148) (lf 9150611964845915668504) (lf 147339658502148) (lf 147339658502148)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321435) (lf 882780300735184904) (lf 15101321435) (lf 15101321435)) (lf 3359031)) (node (node (lf 100615985504407) (lf 14630469696) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624713411) (lf 8265123239698251857992) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 828753600833699860) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424615)) (node (node (lf 123156108083344) (lf 1144016568389681192) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663051) (lf 1103473178237517846) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 6494001601647080685604) (lf 2023635) (lf 2023635)) (lf 15301959780))) (node (node (node (lf 1597579) (lf 119856968712216) (lf 1597579) (lf 1597579)) (node (lf 401451) (lf 1008908577555300404) (lf 401451) (lf 401451)) (node (lf 2040033) (lf 8191075019440519381000) (lf 2040033) (lf 2040033)) (lf 3383707)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 1008908577555349562) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348688) (lf 6272559594774731063308) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821)) (node (node (lf 10268893321) (lf 123158993305676) (lf 10268893321) (lf 10268893321)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757233557544) (lf 6125039690877872898070) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3473785)) (node (node (lf 29140078370853) (lf 1117004865827602472) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140421) (lf 1103490771363348516) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447)) (lf 136348770959400))) (node (node (node (lf 10000343173) (lf 1143997876691861528) (lf 10000343173) (lf 10000343173)) (node (lf 11879686289) (lf 1008916274136809524) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961242) (lf 7453232278088559411208) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211543)) (node (node (lf 10134659219) (lf 13690830900) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 9371954898024021098554) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876069) (lf 891789699013197836) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 1270064576834265106) (lf 125359358771296) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8412670172896167502018) (lf 9372063008604333998182) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089199) (lf 999881587628425238) (lf 2089199) (lf 2089199)) (lf 3506559)) (node (node (lf 6912548903) (lf 900814488306352172) (lf 6912548903) (lf 6912548903)) (node (lf 16040714439) (lf 134703328591940) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 91266445082662) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1035927979182309430))) (node (node (node (lf 1188972293469052932) (lf 7527109335172172431384) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1387172460461703188) (lf 1144030862041055284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869909) (lf 855785093397463048) (lf 6241869909) (lf 6241869909)) (lf 3326241)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833759) (lf 1144030862041055296) (lf 140200551833759) (lf 140200551833759)) (node (lf 134155788124324) (lf 6125039689778361270292) (lf 134155788124324) (lf 134155788124324)) (lf 3211615)) (node (node (lf 14966579351) (lf 100059182432296) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1103464381473275916) (lf 1646665) (lf 1646665)) (node (lf 1007735) (lf 828755800662294560) (lf 1007735) (lf 1007735)) (lf 11543863340)) (node (node (lf 57727649128485) (lf 9371783753541599313964) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569923) (lf 828743704423596040) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 107764488405060) (lf 1810621) (lf 1810621)) (lf 126453166161984)))) (node (node (node (node (lf 1161964990027153412) (lf 1117019160754192486) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390292621) (lf 837769590141796404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1826967) (lf 7010456377123196321800) (lf 1826967) (lf 1826967)) (lf 17249067233)) (node (node (lf 112709673787525) (lf 12482723880) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651925158) (lf 1026920777310011446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 891787499989942280) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 12282224791) (lf 16643981376) (lf 12282224791) (lf 12282224791)) (node (lf 14161600707) (lf 8486511190180933402696) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 792714905257377812) (lf 66527500755045) (lf 66527500755045)) (lf 3244397)) (node (node (lf 11476967587) (lf 125351036977192) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 134700241387542) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 6494019616045590200356) (lf 1728691) (lf 1728691)) (lf 17046757502))) (node (node (node (lf 7158066364012550996100) (lf 136349643374616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352295) (lf 1144016568389681204) (lf 352295) (lf 352295)) (node (lf 2039961) (lf 6493992579054663139336) (lf 2039961) (lf 2039961)) (lf 3260681)) (node (node (lf 9731940489) (lf 112161729380396) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 8412616119798322495546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321377) (lf 7231790286609372577804) (lf 15101321377) (lf 15101321377)) (lf 3162439)) (node (node (lf 101715094446217) (lf 139651667968076) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907571876035) (lf 8412697198885266473044) (lf 125907571876035) (lf 125907571876035)) (node (lf 15235375275) (lf 720658410730946582) (lf 15235375275) (lf 15235375275)) (lf 3219847)) (node (node (lf 55528894275589) (lf 1144030862041055272) (lf 55528894275589) (lf 55528894275589)) (node (lf 100344827939109294114947140) (lf 134701315129382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114800375) (lf 891813892429758502) (lf 17114800375) (lf 17114800375)) (lf 1035922481624170540))) (node (node (node (lf 11074117765) (lf 9371720692151699734552) (lf 11074117765) (lf 11074117765)) (node (lf 3959857203) (lf 1144024264971190324) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350171) (lf 8781397851398063046664) (lf 122610379350171) (lf 122610379350171)) (lf 3408153)) (node (node (lf 10403111059) (lf 15301640244) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 918844280247222336) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 6272568606372032331796) (lf 59930430971941) (lf 59930430971941)) (lf 3342673)) (node (node (lf 837756402512576650) (lf 126459138850916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 1103469878763061256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114718415) (lf 720660609754202138) (lf 17114718415) (lf 17114718415)) (lf 83571943735320)) (node (node (lf 100066766635142) (lf 1008900880973856812) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791060552) (lf 5460866824533992112136) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1040507) (lf 101166881767472) (lf 1040507) (lf 1040507)) (lf 918836587625283642))) (node (node (node (lf 1188989886728962057) (lf 7527172385566955733016) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 34638307581975) (lf 1026943867054456884) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820749) (lf 101164197216264) (lf 6241820749) (lf 6241820749)) (lf 3408169)) (node (node (lf 116558434312338) (lf 109963645616186) (lf 116558434312338) (lf 116558434312338)) (node (lf 139650796011678) (lf 1144040757645852736) (lf 139650796011678) (lf 139650796011678)) (node (lf 57731273252903) (lf 7231844334202947633172) (lf 57731273252903) (lf 57731273252903)) (lf 3342687)) (node (node (lf 53330676293657) (lf 125351036878888) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 1103475376589717516) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007715) (lf 891813892027105312) (lf 1007715) (lf 1007715)) (lf 12214951990)) (node (node (lf 10920940892388331913224) (lf 1026915279751872556) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51132995624981) (lf 666607517010395144) (lf 51132995624981) (lf 51132995624981)) (node (lf 14093884496544902529118) (lf 111063023288394) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 954873081494143048)))) (node (node (node (node (lf 1335429) (lf 94568200896536) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1026920777309929524) (lf 103915728511141) (lf 103915728511141)) (node (lf 14161600663) (lf 693629116385280008) (lf 14161600663) (lf 14161600663)) (lf 3162371)) (node (node (lf 918813498284261508) (lf 14227767336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 909801898499457032) (lf 17114587355) (lf 17114587355)) (lf 3522875)) (node (node (lf 13745439023113) (lf 119860189937736) (lf 13745439023113) (lf 13745439023113)) (node (lf 8338874188302428700867) (lf 9150611991234194735176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 855765300040679444) (lf 66527500754985) (lf 66527500754985)) (lf 3391859)) (node (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 101165808132128) (lf 14698520779) (lf 14698520779)) (node (lf 958549) (lf 101166076461092) (lf 958549) (lf 958549)) (lf 102263909990440))) (node (node (node (lf 2483101701) (lf 819738698689347608) (lf 2483101701) (lf 2483101701)) (node (lf 909351) (lf 119852807749684) (lf 909351) (lf 909351)) (node (lf 16711950537) (lf 738665111048454152) (lf 16711950537) (lf 16711950537)) (lf 3244301)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (node (lf 103916399583387) (lf 8412634134196832010298) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 10805780617) (lf 126458065109076) (lf 10805780617) (lf 10805780617)) (node (lf 125907840344261) (lf 9371972926716181774420) (lf 125907840344261) (lf 125907840344261)) (node (lf 15168258218) (lf 855785094336987158) (lf 15168258218) (lf 15168258218)) (lf 3441021)) (node (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713499443340) (lf 134703329247300) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783975) (lf 101166210678822) (lf 17114783975) (lf 17114783975)) (lf 119856096297012))) (node (node (node (lf 13221798021) (lf 1026904284635496472) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 1026932871938015284) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 7231889363602151653384) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (node (lf 4362592311) (lf 1117002666804314176) (lf 4362592311) (lf 4362592311)) (node (lf 107598678076773038304280612) (lf 675621313334919188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473749)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (node (lf 1468229558448218178) (lf 134702523547656) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 140203773452495) (lf 8191102050933888303130) (lf 140203773452495) (lf 140203773452495)) (lf 83571943931928)) (node (node (lf 1035927981061849222) (lf 819749694476828716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 891817192172601406) (lf 1007709) (lf 1007709)) (lf 1026922978950807610))) (node (node (node (lf 900799099506311300) (lf 8486403077401597247512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091763) (lf 1144039658134208564) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 7305766411889671651336) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 8412634141893413404744) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 8191075026037589147668) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490145)) (node (node (lf 1297089473536073752) (lf 837769590141796392) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 44535120437257) (lf 1103472078591655956) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 101165808025632) (lf 811059) (lf 811059)) (lf 13422878792)) (node (node (lf 11611234467) (lf 9371846803936382615596) (lf 11611234467) (lf 11611234467)) (node (lf 12544308434414017740820) (lf 6272568599774962565128) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304358953199) (lf 891817185193279550) (lf 141304358953199) (lf 141304358953199)) (lf 1026930675532202056)))) (node (node (node (node (lf 1335431) (lf 10201071640) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 102258876825652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745097) (lf 7010483398720960593928) (lf 1745097) (lf 1745097)) (lf 3318163)) (node (node (lf 1302673) (lf 15435874344) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 9371954895824997842998) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161129118) (lf 5682263784414951669772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440961)) (node (node (lf 101715094462613) (lf 136352864600136) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 8412670172889455689804) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139051561) (lf 891794097059708948) (lf 57731139051561) (lf 57731139051561)) (lf 3375481)) (node (node (lf 8338730055520019054755) (lf 1117002666804314152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1103473179177041956) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253)) (lf 119856096297000))) (node (node (node (lf 4630618117) (lf 918817891967893528) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 139646432968756) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 1543675923) (lf 12214255668) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 9371900854828492554298) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 9371981937213971415130) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639370194458083372) (lf 891795194960723990) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3359103)) (node (node (lf 1026915284114751620) (lf 1144040757645852712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 16443179112) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 8191210143922015158310) (lf 16577781943) (lf 16577781943)) (lf 136348770959412))) (node (node (node (lf 1368199) (lf 7379517368183718068248) (lf 1368199) (lf 1368199)) (node (lf 12550824083) (lf 1008922871206674484) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 8191120055436793167880) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178785)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341879) (lf 1117004865827602496) (lf 8523341879) (lf 8523341879)) (node (lf 125909316706469) (lf 6125012668180596998164) (lf 125909316706469) (lf 125909316706469)) (lf 3391835)) (node (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 15503794375) (lf 134699301863432) (lf 15503794375) (lf 15503794375)) (node (lf 1949872) (lf 84669375315994) (lf 1949872) (lf 1949872)) (lf 1035911486239457304)) (node (node (lf 26940786663433) (lf 837764092986343468) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 5682263782215928414216) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 891820490707484740) (lf 2105565) (lf 2105565)) (lf 109960223064128))) (node (node (node (lf 1269899) (lf 9150503878454858579992) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 7527109351664846848054) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 855758702970912776) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 152835740327954) (lf 139650460008506) (lf 152835740327954) (lf 152835740327954)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 7231862348601457147924) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)) (node (node (lf 1008894837821472912) (lf 1144014369366392872) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514274869385) (lf 134702523645972) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007267) (lf 882793494874718240) (lf 2007267) (lf 2007267)) (lf 14228217940)) (node (node (lf 1417261) (lf 9371864818334892130348) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 7305586267904576503816) (lf 14832804037) (lf 14832804037)) (node (lf 140203773386943) (lf 891820485338775620) (lf 140203773386943) (lf 140203773386943)) (lf 1144024265844047944))))) (node (node (node (node (node (lf 548869) (lf 1035953267949748324) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 9150611975841031946284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728663) (lf 6051225685288554807304) (lf 1728663) (lf 1728663)) (lf 1148553160883421374)) (node (node (lf 1207006484530044932) (lf 11543085096) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 100617327796375) (lf 9371783759039157452854) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 7453376393276635529224) (lf 123710025195727) (lf 123710025195727)) (lf 3408183)) (node (node (lf 12282175639) (lf 15033172032) (lf 12282175639) (lf 12282175639)) (node (lf 14161584323) (lf 8486484168583169130568) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 7010510426915794632724) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457383)) (node (node (lf 2885984291) (lf 109955995140136) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360156401730) (lf 1103475377260806166) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603)) (lf 15436177510))) (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 401447) (lf 1026922976333217844) (lf 401447) (lf 401447)) (node (lf 1843353) (lf 720650714149552136) (lf 1843353) (lf 1843353)) (lf 3178761)) (node (node (lf 1695879) (lf 102266124582956) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 1035930175722225722) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457348640) (lf 6493920523659648335884) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3195205)) (node (node (lf 12416393367) (lf 125358016593996) (lf 12416393367) (lf 12416393367)) (node (lf 97926090784102505085681668) (lf 9371972922318135263308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040878283) (lf 828750302432985110) (lf 16040878283) (lf 16040878283)) (lf 3506553)) (node (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162629) (lf 134701180911652) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800679) (lf 792724800862027814) (lf 8523800679) (lf 8523800679)) (lf 139647305891880))) (node (node (node (lf 11074084997) (lf 774702702281457688) (lf 11074084997) (lf 11074084997)) (node (lf 11879678096) (lf 1026930672914726964) (lf 11879678096) (lf 11879678096)) (node (lf 104576584816600607743361050) (lf 747672310303211528) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227927)) (node (node (lf 10403094675) (lf 14227767348) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 9150620990736868098106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 59930162520133) (lf 76972793921548) (lf 59930162520133) (lf 59930162520133)) (lf 3211601)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (node (lf 7822338331541218279556) (lf 1103458883646619656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958095) (lf 6125039693076896153626) (lf 1958095) (lf 1958095)) (lf 3539327)) (node (node (lf 56628540153895) (lf 918828887084269612) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040845519) (lf 134703462613062) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 101166479114282) (lf 206716307161204) (lf 206716307161204)) (lf 1116992772475125814))) (node (node (node (lf 1188989885655097348) (lf 9371783742546483036184) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11363716796102272647188) (lf 1008926169741606964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869901) (lf 882806691161735176) (lf 6241869901) (lf 6241869901)) (lf 3195173)) (node (node (lf 117108257235077) (lf 136351656640566) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015844192414) (lf 1144037459110920256) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892455) (lf 6272613642368306118676) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 14966841503) (lf 4295393320) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1103469879031496716) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 828759099197227040) (lf 974947) (lf 974947)) (lf 1105972)) (node (node (lf 57727112224777) (lf 900814488306450476) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 7010429355525432049672) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 108863999836230) (lf 140753864720572) (lf 140753864720572)) (lf 136348770959424)))) (node (node (node (node (lf 1106053) (lf 1144040758518464614) (lf 1106053) (lf 1106053)) (node (lf 103915460059301) (lf 100059853537332) (lf 103915460059301) (lf 103915460059301)) (node (lf 2023623) (lf 7305604282303086018568) (lf 2023623) (lf 2023623)) (lf 2105593)) (node (node (lf 112711552868493) (lf 524328) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925142) (lf 1035927976698970166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862863) (lf 8781541966586139164680) (lf 140202833862863) (lf 140202833862863)) (lf 3391803)) (node (node (lf 6715326495144419672198) (lf 17046683712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235342531) (lf 9150593976835685220424) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 855785094202769428) (lf 57731273498697) (lf 57731273498697)) (lf 3285391)) (node (node (lf 12013838499) (lf 126450682822696) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 1103472079396962336) (lf 13893214411) (lf 13893214411)) (node (lf 1108019663920054450) (lf 828759099465662500) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 17046790270))) (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (node (lf 516139) (lf 109955995140148) (lf 516139) (lf 516139)) (node (lf 15101239497) (lf 828752500516749320) (lf 15101239497) (lf 15101239497)) (lf 3326217)) (node (node (lf 10805715085) (lf 116559775957036) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559963) (lf 8486403096093294919738) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304993) (lf 7305577262904345001996) (lf 15101304993) (lf 15101304993)) (lf 3211591)) (node (node (lf 10268876937) (lf 119860995244116) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289283) (lf 9371927890719907987540) (lf 117111747289283) (lf 117111747289283)) (node (lf 15973761226) (lf 828752501456273430) (lf 15973761226) (lf 15973761226)) (lf 3375485)) (node (node (lf 88255274378863047984037892) (lf 1144034160575987752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 134702523826218) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791)) (lf 102263909990452))) (node (node (node (lf 13221601413) (lf 900803493190074392) (lf 13221601413) (lf 13221601413)) (node (lf 3557187619) (lf 954875276826345524) (lf 3557187619) (lf 3557187619)) (node (lf 121510733373595) (lf 6494019600652427411464) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 12013723795) (lf 15435874356) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 954873077803057216) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 828744804740546580) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)) (node (node (lf 981871590588432522) (lf 136354743648356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167501956) (lf 1103472077786349576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114718439) (lf 6272640667264605274138) (lf 17114718439) (lf 17114718439)) (lf 83572212170776)) (node (node (lf 126455045701766) (lf 1116987273641361452) (lf 126455045701766) (lf 126455045701766)) (node (lf 184723389907016) (lf 5534653800828964536328) (lf 184723389907016) (lf 184723389907016)) (node (lf 1007707) (lf 891809488611885104) (lf 1007707) (lf 1007707)) (lf 954865384912748602))) (node (node (node (lf 84122371432581) (lf 7822320290746845429784) (lf 84122371432581) (lf 84122371432581)) (node (lf 65425170161687) (lf 1144037459110920244) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305051) (lf 999900281473581064) (lf 15101305051) (lf 15101305051)) (lf 3457321)) (node (node (lf 954846693886673028) (lf 112162668904506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019321196298398) (lf 1144050653250650176) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 61029808136231) (lf 7305631310497920057364) (lf 61029808136231) (lf 61029808136231)) (lf 3375457)) (node (node (lf 158333969637400) (lf 126450682724392) (lf 158333969637400) (lf 158333969637400)) (node (lf 44535120453641) (lf 134702523580428) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007699) (lf 909828290536620064) (lf 1007699) (lf 1007699)) (lf 12483387450)) (node (node (lf 1400875) (lf 1144008871808335916) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 8191020976244990836744) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529086) (lf 12348883024) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 981894678989979720)))) (node (node (node (node (lf 1597573) (lf 10200973336) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1035927976698888244) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577716375) (lf 6051252706886319079432) (lf 16577716375) (lf 16577716375)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 14630469672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136901614297241) (lf 9150485880549023481910) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967070879) (lf 74773770665992) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 18143619768329) (lf 123158724870216) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 9150620998433449492552) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 7305793440084505690132) (lf 57731273269289) (lf 57731273269289)) (lf 3424627)) (node (node (lf 15235080355) (lf 1008916274136809512) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 134702523744288) (lf 14698537163) (lf 14698537163)) (node (lf 958517) (lf 891802891542118436) (lf 958517) (lf 958517)) (lf 9328656424))) (node (node (node (lf 4630585349) (lf 837753097467265048) (lf 4630585349) (lf 4630585349)) (node (lf 909375) (lf 123151745286196) (lf 909375) (lf 909375)) (node (lf 15101141145) (lf 738665112659066888) (lf 15101141145) (lf 15101141145)) (lf 3260685)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276715) (lf 9150503897146556252218) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 666609717644263436) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 12416458905) (lf 136353669906516) (lf 12416458905) (lf 12416458905)) (node (lf 112713432342661) (lf 9372062998708729348180) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693645) (lf 882806692101259286) (lf 7315693645) (lf 7315693645)) (lf 3473789)) (node (node (lf 125355869642914) (lf 1117018059967332392) (lf 125355869642914) (lf 125355869642914)) (node (lf 120960038027404) (lf 134703463465030) (lf 120960038027404) (lf 120960038027404)) (node (lf 2089207) (lf 1071957877524906022) (lf 2089207) (lf 2089207)) (lf 123154631229492))) (node (node (node (lf 7231862348606289805445) (lf 1116976278525083672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388643) (lf 1035940071326974004) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 7305676339897124077576) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244315)) (node (node (lf 7748434236364146507923) (lf 12214337590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1144024264971190336) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678058756990325784612) (lf 8191029990041315360788) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490133)) (node (node (lf 10805829783) (lf 139654620758136) (lf 10805829783) (lf 10805829783)) (node (lf 179227241021511) (lf 1103486371437723656) (lf 179227241021511) (lf 179227241021511)) (node (lf 17248936113) (lf 882806692369694746) (lf 17248936113) (lf 17248936113)) (lf 900803497418096664)) (node (node (lf 26940786663461) (lf 7379517379178834346028) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 7010393326728413020168) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 104465953325118) (lf 893021) (lf 893021)) (lf 1035930178205564986))) (node (node (node (lf 900803497552822404) (lf 9150485864056349065240) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101717107957927) (lf 1144040757645852724) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7453340364479616499720) (lf 15101305037) (lf 15101305037)) (lf 3522863)) (node (node (lf 1252030384833749010) (lf 125356808634426) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 175926222913568) (lf 9150503904843137646664) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 720657311219318804) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 123705863954585) (lf 100059853537320) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 738671711003901972) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 1071957877122252832) (lf 679987) (lf 679987)) (lf 13422911560)) (node (node (lf 12550774955) (lf 7822338316140471222316) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726246480931749908) (lf 828744803935240200) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141304358887647) (lf 891817186803892286) (lf 141304358887647) (lf 141304358887647)) (lf 1035937874786959432)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (node (lf 846773498580123788) (lf 900822184887795764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 2040021) (lf 7231844327605877866504) (lf 2040021) (lf 2040021)) (lf 3449251)) (node (node (lf 1695889) (lf 16643981352) (lf 1695889) (lf 1695889)) (node (lf 136351858475160) (lf 9371972910223507357750) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 88520954929289) (lf 139651399532616) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505183301) (lf 9150539935839179931724) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500509225) (lf 909808493958610964) (lf 66527500509225) (lf 66527500509225)) (lf 3408249)) (node (node (lf 1351717) (lf 1144024264971190312) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1103475378200330276) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 7010528451209908797478) (lf 2023543) (lf 2023543)) (lf 125353654517800))) (node (node (node (lf 4630683653) (lf 1026904284635398168) (lf 4630683653) (lf 4630683653)) (node (lf 4362477613) (lf 918844280247222324) (lf 4362477613) (lf 4362477613)) (node (lf 52232909905947) (lf 7010510420318724866056) (lf 52232909905947) (lf 52232909905947)) (lf 3227925)) (node (node (lf 1812111379) (lf 12482723892) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221098) (lf 8265123232001670463546) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892579) (lf 828755799320117260) (lf 1892579) (lf 1892579)) (lf 3260747)) (node (node (lf 155035032051730) (lf 126458467762266) (lf 155035032051730) (lf 155035032051730)) (node (lf 117111747289221) (lf 9372063002007264231514) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 8191246163922941165590) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 125355869642884) (lf 1144050653250650152) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 12349038696) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 855775195645329446) (lf 2023607) (lf 2023607)) (lf 139647305891892))) (node (node (node (lf 1630343) (lf 9371765728147973521432) (lf 1630343) (lf 1630343)) (node (lf 837769598262853778) (lf 1026937269984591924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999919527894007962) (lf 828759097586614280) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211553)) (node (node (lf 46732801122309) (lf 119858981978166) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911309471) (lf 1144026463994478656) (lf 105015911309471) (lf 105015911309471)) (node (lf 134155788370116) (lf 7010456383720266088468) (lf 134155788370116) (lf 134155788370116)) (lf 3440987)) (node (node (lf 12819095707) (lf 1008900880973791272) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 1103503963624030216) (lf 15503777987) (lf 15503777987)) (node (lf 17181819056) (lf 828752502127362080) (lf 17181819056) (lf 17181819056)) (lf 1116976279532273688)) (node (node (lf 57727649128487) (lf 7379535393577343860780) (lf 57727649128487) (lf 57727649128487)) (node (lf 1794259) (lf 5903624711100845686792) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 909834889216999492) (lf 2105533) (lf 2105533)) (lf 119856096297024))) (node (node (node (lf 1400971) (lf 9371864807339775852568) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 7822257256844736544822) (lf 101717107859607) (lf 101717107859607)) (node (lf 192420978090074) (lf 7305793433487435923464) (lf 192420978090074) (lf 192420978090074)) (lf 3473717)) (node (node (lf 87421443301523) (lf 13422362688) (lf 87421443301523) (lf 87421443301523)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 738671709728833556) (lf 135805726941351) (lf 135805726941351)) (lf 3457381)) (node (node (lf 123156108132504) (lf 102258876825640) (lf 123156108132504) (lf 123156108132504)) (node (lf 13490512009) (lf 1103503964429336596) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 891800692518862880) (lf 2007251) (lf 2007251)) (lf 14630871130)) (node (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295802005) (lf 7453160220494521352200) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708850118878) (lf 107759119499332) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 1117012563684425818))))) (node (node (node (node (node (lf 548883) (lf 1117018061242564708) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 9371972904725949218860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827015) (lf 6125012661583527231496) (lf 1827015) (lf 1827015)) (lf 17249067257)) (node (node (lf 147339658756109) (lf 426024) (lf 147339658756109) (lf 147339658756109)) (node (lf 105015642742935) (lf 900819985864589366) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862875) (lf 891787498379329544) (lf 140202833862875) (lf 140202833862875)) (lf 3424567)) (node (node (lf 10671546515) (lf 15301640256) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 9371927884122838220872) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 8191102047635353419796) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309929)) (node (node (lf 6644080675) (lf 116553870213160) (lf 6644080675) (lf 6644080675)) (node (lf 181424519471170) (lf 134702523662358) (lf 181424519471170) (lf 181424519471170)) (node (lf 1859795) (lf 747687703466000420) (lf 1859795) (lf 1859795)) (lf 16644104312))) (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (node (lf 516145) (lf 1035930175722176564) (lf 516145) (lf 516145)) (node (lf 2040009) (lf 6125057697579801018376) (lf 2040009) (lf 2040009)) (lf 3211529)) (node (node (lf 1695903) (lf 11543248940) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909034) (lf 1116994970222854202) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401323032608) (lf 828743704692031500) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227973)) (node (node (lf 88520954912905) (lf 126457528238156) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681079912863791333380) (lf 9371981929517390020684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040878251) (lf 7305631311597431685142) (lf 16040878251) (lf 16040878251)) (lf 3539321)) (node (node (lf 55528894308389) (lf 1026937269984591912) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 134701181108260) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 855785095410728998) (lf 8523800631) (lf 8523800631)) (lf 900814492802809900))) (node (node (node (lf 13221568645) (lf 7379472332187444281368) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 1035937872303685684) (lf 1466419) (lf 1466419)) (node (lf 122610379350227) (lf 8191102041038283653128) (lf 122610379350227) (lf 122610379350227)) (lf 3277079)) (node (node (lf 12013707411) (lf 14630469684) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 9371981919621785370682) (lf 12685107373) (lf 12685107373)) (node (lf 59930162520101) (lf 5682272796012252938260) (lf 59930162520101) (lf 59930162520101)) (lf 3244369)) (node (node (lf 120409073901723) (lf 136354475212896) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412634141899923931268) (lf 1103463281693196296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718439) (lf 828750302701420570) (lf 17114718439) (lf 17114718439)) (lf 10201653272)) (node (node (lf 10847144912192706764834) (lf 954857684640104492) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1071978770998051014) (lf 134703462809670) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 206716307144808) (lf 891806190077001770) (lf 206716307144808) (lf 206716307144808)) (lf 102263910039610))) (node (node (node (lf 1188989886728839172) (lf 954846689523925016) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1387172460461588500) (lf 1026940568519524404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321749) (lf 891813890416492552) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 83572884127876) (lf 139650191573046) (lf 83572884127876) (lf 83572884127876)) (node (lf 139650796044470) (lf 1144039658134208576) (lf 139650796044470) (lf 139650796044470)) (node (lf 61029942616135) (lf 828750302298767380) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 8191210140627843104918) (lf 109955995041832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 1103472078054785036) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 855785095008075808) (lf 974931) (lf 974931)) (lf 1138740)) (node (node (lf 57727649128457) (lf 954857684640202796) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 7231790284410349322248) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 108864000032838) (lf 2089087) (lf 2089087)) (lf 918844284475113544)))) (node (node (node (node (lf 1138821) (lf 1144050654123114616) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 954863182198259764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630359) (lf 7453178234893030866952) (lf 1630359) (lf 1630359)) (lf 17249018081)) (node (node (lf 112711552835717) (lf 13422362664) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 1116992771199598646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862815) (lf 909801896888844296) (lf 140202833862815) (lf 140202833862815)) (lf 3440955)) (node (node (lf 1253401) (lf 112163608428616) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 9371954905720602493000) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 891813891221798932) (lf 57731273498665) (lf 57731273498665)) (lf 3482023)) (node (node (lf 15235063971) (lf 139646432968744) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1103473178908606496) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 7010555471708161441828) (lf 991349) (lf 991349)) (lf 94567328481320))) (node (node (node (lf 872488965) (lf 774702701744554008) (lf 872488965) (lf 872488965)) (node (lf 909355) (lf 112155286831156) (lf 909355) (lf 909355)) (node (lf 16711950549) (lf 7010501413119470108680) (lf 16711950549) (lf 16711950549)) (lf 3178765)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648939) (lf 9371846811632964010042) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 7453151215494289850380) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227975)) (node (node (lf 12416393365) (lf 123159530176596) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 9371954912317672259668) (lf 125907840311491) (lf 125907840311491)) (node (lf 15973761194) (lf 828753600967917590) (lf 15973761194) (lf 15973761194)) (lf 3391869)) (node (node (lf 125905692565667) (lf 1026943867054456872) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 134701583564842) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 101166210482214) (lf 2040055) (lf 2040055)) (lf 9328656436))) (node (node (node (lf 11074183301) (lf 918817891967991832) (lf 11074183301) (lf 11074183301)) (node (lf 3557187603) (lf 981896874993221684) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 828755799051681800) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 14161207443) (lf 16643981364) (lf 14161207443) (lf 14161207443)) (node (lf 4362592315) (lf 1026930672914726976) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 7010438369321756573716) (lf 59930162274341) (lf 59930162274341)) (lf 3391829)) (node (node (lf 981886983952621706) (lf 139653278580836) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 179225227747394) (lf 1103473177297993736) (lf 179225227747394) (lf 179225227747394)) (node (lf 16040911055) (lf 828753601236353050) (lf 16040911055) (lf 16040911055)) (lf 774702708119928856)) (node (node (lf 1035927981061849222) (lf 1144008871808237612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184724396580940) (lf 6051162634893771505672) (lf 184724396580940) (lf 184724396580940)) (node (lf 1007675) (lf 891809490222497840) (lf 1007675) (lf 1007675)) (lf 981886982677020730))) (node (node (node (lf 684626317392527492) (lf 8043681219631762702360) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503578662) (lf 1035953265466703924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 101164197412872) (lf 14832853205) (lf 14832853205)) (lf 3522857)) (node (node (lf 116558232961156) (lf 116560715481146) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356162593) (lf 7822338331533634011208) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 7453205263087864905748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)) (node (node (lf 158336117121048) (lf 136347495333928) (lf 158336117121048) (lf 158336117121048)) (node (lf 57729259986953) (lf 1103503963892465676) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007667) (lf 101165807829024) (lf 1007667) (lf 1007667)) (lf 1105984)) (node (node (lf 3959775267) (lf 8265042159511796252716) (lf 3959775267) (lf 3959775267)) (node (lf 12544308438262509879364) (lf 666607518621007880) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14093884496544902398014) (lf 122058139566174) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 981894679258415176)))) (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 1116992771199516724) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568218308758) (lf 6125039683181291503624) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227907)) (node (node (lf 1187979) (lf 15033172008) (lf 1187979) (lf 1187979)) (node (lf 12416630936) (lf 9150503894947532996662) (lf 12416630936) (lf 12416630936)) (node (lf 17114587343) (lf 999873891047030792) (lf 17114587343) (lf 17114587343)) (lf 3375425)) (node (node (lf 18143619751945) (lf 125357748158536) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734143692867) (lf 9371981927318366765128) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500738633) (lf 882786897804951572) (lf 66527500738633) (lf 66527500738633)) (lf 3506547)) (node (node (lf 12013887651) (lf 1026930672914726952) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 1103489671583268896) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 891802893152731172) (lf 2040053) (lf 2040053)) (lf 109960223064104))) (node (node (node (lf 1409392645) (lf 83567179005976) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567661961254) (lf 125351036977204) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 16711753881) (lf 6272640657369000624136) (lf 16711753881) (lf 16711753881)) (lf 3326221)) (node (node (lf 792721505079361672) (lf 136350985551916) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015911276699) (lf 8265096210403906191418) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 8781316788803793485836) (lf 1876195) (lf 1876195)) (lf 3162443)) (node (node (lf 12416393353) (lf 139652204838996) (lf 12416393353) (lf 12416393353)) (node (lf 125908377215173) (lf 8486511200076538052698) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693613) (lf 101165136936982) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 1026915284114751620) (lf 1144039658134208552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 16443179088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783927) (lf 7305766428382346068006) (lf 17114783927) (lf 17114783927)) (lf 125353654517812))) (node (node (node (lf 1122439) (lf 6863008534118911098904) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 1144026463994478644) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 7453250292487068925960) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 1008918473160097856) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076771388835266596) (lf 675621314945531924) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539285)) (node (node (lf 12819112095) (lf 819749693805658152) (lf 12819112095) (lf 12819112095)) (node (lf 179227241013314) (lf 1103489669972656136) (lf 179227241013314) (lf 179227241013314)) (node (lf 2097390) (lf 101165405372442) (lf 2097390) (lf 2097390)) (lf 918817895927611416)) (node (node (lf 22542605918217) (lf 8412535047308448284716) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745107) (lf 630578719991365640) (lf 1745107) (lf 1745107)) (node (lf 1711434936395595868) (lf 999903583229689918) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1116994971498381370))) (node (node (node (lf 900803498022609030) (lf 9371846792941266337816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101717107957911) (lf 1144050653250650164) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 855758701360300040) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 152833727062034) (lf 126456320278586) (lf 152833727062034) (lf 152833727062034)) (node (lf 1597507) (lf 9371864833728054919240) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567)) (lf 3539297)) (node (node (lf 123705863905425) (lf 1026920777309929512) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 1103473178103300116) (lf 57729796874249) (lf 57729796874249)) (node (lf 111830139851395718072385586) (lf 7305793446681575456800) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13691347020)) (node (node (lf 12550758563) (lf 8265060173910305767468) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262509764628) (lf 7010438362724686807048) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304358887615) (lf 104460584615998) (lf 141304358887615) (lf 141304358887615)) (lf 1117002668079775816)))) (node (node (node (node (lf 1204363) (lf 112160387203096) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 918836583665713204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1745049) (lf 7305631303900850290696) (lf 1745049) (lf 1745049)) (lf 3514795)) (node (node (lf 1302667) (lf 17046683688) (lf 1302667) (lf 1302667)) (node (lf 136351858475160) (lf 9371981917422762115126) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690051105) (lf 6051198665889813790732) (lf 53332690051105) (lf 53332690051105)) (lf 3522881)) (node (node (lf 101715631349911) (lf 116561923440716) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042054213) (lf 8412697194487219961932) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757368004680) (lf 81370840432660) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424633)) (node (node (lf 55528088969251) (lf 954875276826345512) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388921869) (lf 134702523777060) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 7453250308979743342630) (lf 8523817079) (lf 8523817079)) (lf 126452897726504))) (node (node (node (lf 4630814725) (lf 1035911484024356888) (lf 4630814725) (lf 4630814725)) (node (lf 4362477609) (lf 954873077803057204) (lf 4362477609) (lf 4362477609)) (node (lf 52232909840411) (lf 7231871349203642138632) (lf 52232909840411) (lf 52232909840411)) (lf 3277077)) (node (node (lf 5570207763) (lf 524340) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844221082) (lf 9371927876426256826426) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859779) (lf 101164465848332) (lf 1859779) (lf 1859779)) (lf 3342667)) (node (node (lf 155037179535378) (lf 136354072559706) (lf 155037179535378) (lf 155037179535378)) (node (lf 125907840311429) (lf 9150621013826612281444) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523735143) (lf 891795196571336726) (lf 8523735143) (lf 8523735143)) (lf 3408255)) (node (node (lf 1368103) (lf 819749693805723692) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 134706147819630) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 891803991053746214) (lf 2039929) (lf 2039929)) (lf 837769595577647158))) (node (node (node (lf 1122313) (lf 837753097870065688) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1035944469373550644) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 7010555456314998652936) (lf 1810525) (lf 1810525)) (lf 3244321)) (node (node (lf 10182836929063844724740) (lf 123157516910646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551866551) (lf 981901273039798336) (lf 140200551866551) (lf 140200551866551)) (node (lf 134155788370084) (lf 693635713455046676) (lf 134155788370084) (lf 134155788370084)) (lf 3490139)) (node (node (lf 14966579355) (lf 1116987273641295912) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 134699302060040) (lf 15503843527) (lf 15503843527)) (node (lf 2097328) (lf 738678306798600224) (lf 2097328) (lf 2097328)) (lf 1143997877296545816)) (node (node (lf 57727112241161) (lf 7527109346167288709164) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 6124985639985762959368) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 107764488208452) (lf 2007261) (lf 2007261)) (lf 125353654517824))) (node (node (node (lf 1663115) (lf 9371900836136794882072) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 192422991364191) (lf 7453367386077380771848) (lf 192422991364191) (lf 192422991364191)) (lf 3506485)) (node (node (lf 100615582834835) (lf 13690830912) (lf 100615582834835) (lf 100615582834835)) (node (lf 5570617411) (lf 9150539933640156676168) (lf 5570617411) (lf 5570617411)) (node (lf 131407143297191) (lf 6272640663966070390804) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 123156108132496) (lf 954865381221548072) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490495625) (lf 134700107366420) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 891800694129475616) (lf 2007219) (lf 2007219)) (lf 15033491552)) (node (node (lf 26941055131661) (lf 9371900847131911159852) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 675614716265152520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708850118846) (lf 108858631127110) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 1035951068658057312))))))
set_option maxRecDepth 524288 in
private def p28744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca63128e8101ed1c86021806e8e33045475342918b7a0a4a144c2890b0a0a4238ac0c101f517be2e585ee8e2301ec3e6470f8b9e3a22386c5cb1ce11c262e58e628883173422044d58b22135226bc59109ad09962ca826484c7165413142678b2a099a1f9c59307e50fde2c983f687eb164c1fa43f18b260fc2130c59504c117ae2e585ea854f173c15344458b9a1112221c5cd08851c1e2e68e128557173c15542a98b9e0aa22e3c58f0b8d0fbe2c983ee8bdb172c2f645f18b9617c226cc59109b113462c884d089a71644269411f823e3bca381c7210e291bee39087028d0f1c8434346f58e421bea360c7310e211ade39886c08ce31cc433846178e32185a31ec7190c79184e39486128d431ca435b42378d4208da34fc6a10d3d1a4e35086928d031a8434046738d4219ca337c6a10cdd193e350864e8de71bd437946df8dea1b7a36ac6f50da91c1638787048dfb1c3c37e46198e7a186234ac6950e111bae34a86ea8d971a5436546a98d2a1aa2374c6e90e0d1b9e38686e68cc31c3433046158e561852352c72b0d49199639586648baf1ce42eb47178e6e175a388c72f0bad1c2e39a85d68ceb1ccc2eb45778e2e15da30cc7110aed14ee385853a846f19d411b400b8c32002a30bc6170015185630a800a8c27184c0054f0b815601040374e8d8b2a3a3271fc04f1c7d0e6603f8398812b01e404a44df8b32137a70ac05b1c29072e02d81ca839f016c0e741cd80b607320e8c05b03a107e603e81f886c301741b0410d80b20432038c05700e101de02b8076812701e4049409180f2024226ec59909b9138e2cc84e289c3166427043ff8b360ffa039c05700e517262cb85c89c1b01ec706414d80f605320a5c07b0295054603d81509c3f011470f4e23808e388a0e9c05b03a53c260fd81b29e0f02f409e4f05897e00aa781c15502f1190631287290c823b1a780c6c3079d3bfe24d8efd87ba116a77dc5430c07182430146bf8d2a1afa720c0451c81194639486509df302ec08880f49def009c1a54ef5826e3902779c05b02aa09f40864ef182aa02a2777c18903713bb602b804500e538960228e249dd7234c16a88e88c7f1c3431f4ee98786105a773ce7b0c493b9632986ac9ceb014473a4ee38d5a1ae639586b89dc301f40544edf816a05e276ec24301513b6e05a817a8d571aac39486c307a13b6602d80a89daf0dcc1e54ed587360f32769c02f01093b4617e8ecf86da0d42766c36d06a93b2e057855e9d93026c1224ec7822a03da762c2cd02d93b0e087817c9d8318a436347138e621c4c2bb497385a225ca75fc2d111cd3af60eb803300c53aee25083d09d73045407c4eb781820a94135813d1d4e3ad632286548d4f1c6435346b58d2a1ad2759c18b03653ac674c82f49d5f02bc1224e7d831239f2756c90705a223d2755c08100ca3aa631486329d4f030407a4ea582ba0ba2749c58f1d253a8e12082f49d430b441784e9f8e7e1a36398868c9d3b191432f4e9b8d961a5431b466980f202bc10a86689d331c7c34d45c38b863a5e2eb871d0e621cba74ac67d0cdb1c3c33645c58b1e0f5423185c48c3f187c36a4e499c921292749c59f0b851b6e39886da9d2308e429e85588e3f1c8438f46cf8e621b3a747c5950496098a746c24b04c13a2e2858e189d13094416c82a88e771cf439d8e6a9d0f0f1424d4e7f815639fa742c05902c209ec08646298e3218a2318c1db0c611a2e39e868a8c6300c403146238e5618c22f7c6230bdd39fe03c8e7e8d5f1c643574e8385fa0d5a322c7190c893a0639486409cff01040484e7d80b609e40e546578e1a195a333c7290ccd01be02b806e8ca71cac3294e7b8e521aaa334c04b012118ee32087290c49186e395863a837b186c33441b5836a004c0de414f80f6053a73cc09b05d939de02d8189039501d602b80749ceb0ff40764e7381360ba2738c59f0bda38442e0472d802a00a40d946238e76188c344c72d0bad188631086889cb7396c3454e6f832606542c645c587e21b542e2861f8c3e1c92736c5a10a221702735c59f1cbd395672a868a9cd31c7433cc7310cf1187638f861d0d360bc2733c23905e13996718802a9cc7169c2f74e6182d60bca341c73d0d05397e2e585ee9cbb1cec72dc73d0ced38ce131867b8bae38cc33d4e598b1e171272bc4710bc91c5638a85768da31c84368464d8c3e193236cc6d91cab1cf438d4e53816a0912728c61d0d0e09c2727c7210cf5393623883930761392e2518e498e3e1c843784e478b4e0b541374e458022009c1a24e43831a062c1614e4180ae02cc0374e3f818e039a70ec3091c3938f616382c29c7701742dc83609c731ac4323c70d0c8d1f3603e82c30f9938de05080a5005538d62eb86fb1c671c843994e31831a063c2c64e2f823a05e2716c5571c570f140544e2988ea0ed2713c0b102aa04740bd4e258162015c098806e9c4702c402b813306fe01c2710c12908711b8639486e0830711d41dc417d8306026c0be4e1f80ae02cc0394e1d80fe0eec1cc4e1b8bae0bc439787310d3138662c785c309a61c7437cc7310df1385e23a85e49c2b13fc0e94e1388c2110a708c71b1c1f1cf439d4e0d81a60532705c58f0a3a171a704c58f0b461712703c58f0b8a15a41304e058b9e094416682a683a706440e94e03838a07a22e0c58f0b81) (q (ReplayFast.packedGroup 6 0x42e68468746a16f016c02b90b599ea338c0ef8bdc9a17342c5f081df1a01361e81d8e8e9867016c02b90b5216e361c0ef8c32a16f016c02b81d903ca311285ac05b00ae32546e181d71b3142ce0ed81d71b1942c602e805b215f12d42834f758bc23dd2856c06f0026072a855c62b0d620db41a7800500c914ae294852b0a0542a631d80f8a14f0f2c78bcf170d8d429602080ab00e13ca60238f289c6f38dc1b050a387860d827a6c6091e9942861d7909f86060e6284ec0bd027d426e2db85fea13339bc0e54143887e050a84bc3df062216321c5c47107163da275ac0c102223ad284ac0ab00e5424e0b590919f36171a847c8cb104e036c498508d8eca036c3bc508b8e3a1be426850898a8e16cc2fe50878b421702842c3d7210716f42c6507d8a6a41f2840c04300e940fe2b38569207d41fe1ee8455069a105a83ec31d0a2e134283dc1571dc141e618f8fcea0ef0e4c1db5075896a13727ebc4df09ba014c7eb507388c211ec220507186560ce40154ef780223bda33dc5950cf541be61d8da906d236aa836c7010cde07a2835c4b506b6141a834cdc5197e07fc6e55067834a1362832c5af0b91418e01081caa0c33fdc252504588ea411282fc57720bb1b541f7505b8a7a17b282cc5410ab1415e38e86791d1d415613190538d021c9c72c505180f2003c03e80210372087a827c07900fa0872826c4d320971bf433e50498492098a33dc67b1d19411e38e86791d191e7682381a303521e72823c791034a1eda822c07f00f20ed2821c3d507e140e603f807b08de40e2820c7490ece036c3bd503f87e240f6131903b8d021b5a81cc3d908b540de007802103653dd67ba821ea06b1c2c37e84d0a06712d42c65031843e003c01081b8a05f01fc03e8f4684e3168c1384e519ca21d02811c681204509c61388e590c431884393502d80fe01ec77e47038e061d02815cfd307dd40a62a1855ca04f163c2e0871d204b1be4360856b09a5408e39385c0a04306440e649a78c7603d24c9c9a7133e0c744c9501f832e06642c6501d8312073280dc2fd20330d5c7718388a02f079c6d9501582ba0ae40a550138b4a17b2808c0b502ae02a2807c0b502b202a2806c2072017062c0fc4f1381623c4a804ccbf006e3442703c2f30d321a6c33c871f1c0d1cee39d871aa00f0e7c1ce8caa9edb3db41a75005815a32c2801c36d20033dfc1aa430d880e0c342fe84f506c13ffe017839f01053ff632b863501053fee060813c9ff33b041e64ff78de61c5a7fac0bb0182326a7f9c05300553fc630585fc9fdf02c409980709fdb023410e4cd589ce0d421a6c3bb0699334666a840719a13fae0ae82b905c9025605780949fd3393c34d4fe79c1e17aa7f2c4b309a53f8e368874088e711cc2f24fe18b623f7e30685c881e303140a540eb81e200440754fdd862a0fba1a6c30906c10d0e1a1801506993f6e30685e49fb301341d78fd786060d127eac2490d0209827e9c6d50e2d3f4623d846109493f3e36786f909a215c41f74fcd87b20ffa7e0c4710b3e12dc1c984551f8214b27e5c53d0bd53f2619d83fe8d6f1adc3774fc7820a3f162de84169f8716f41464fc18a7a11e42f54fbf84920b5413843058b0e137c26e8053060a0d127dec3931ec53eee0fa8e3c9f7311e422b4fb7896e14b27dac2cb057d3ece238839308a93ec625d802a9f5f17742ab4fad8daa1c9472c4fab8b3e39627d4c71d1cb13e9e0b584a69f473e8c1314fa5897612e40154fa38ad239627d0c3d908a93e7e1ee84569f3b0b1c2f24f8d88c63e327cdce9905e53e660fa852e9f2f175c2b18e589f2b07d415e4f938a8617fa7c8ce971cb11b7636e8f8f8e3e39627c6c3d508893e2e03c80ad01513e2600881b29f0f178c1d8465d88e2116a0b6c16d0cba02027c2c04d01253e0e17e836f1f030d447bfcee700cd3df67418e3901f53dee01b80811ef33be47bbce810c5d3dd62cc81b89ee700d40f3837500cd3dc625e852c9edf00d41b483511edb3b9c0324f6b8082024a7b4c49107ba11527b3c15b0196052a7b2c26b01e93d8e1ee846d090611527b0c15302953d7e01d83a701093d760a5814f01a61152782c4c11e0913ee27a84fb0b193d6e2db85fc9eb311d41d84f5786fa01c27aac05902c202a27a9c02f06e60e9c7a8c0651e9f3aa40414f4d8aa217f27a5c1fb04893d2625b84dc9e8f150c298412b808604aa778c0591de13d1623b85e49e870bac12982c2831f063c25b81b89e830594715400b82de19840054f3f85f20d3a79ec54501513cee02983449e7305bc041865d8c46197279bc73306913cd625b85329e6718f43194f3184960a9a797c64100c53cb67468e5b054d3cae1d380829e530dfc03a4f278c72196c06f816d1e4b098433c8f238d320bc2790c0f70c8e002a394c7291d793c7e18083449e3b00a41a34f1b8bba157a74ece9d01ed04ae095806e9d6b03dc75a813e9e3338c40dd4f178c52019a78ac3c306020d82789c04500dd3c4617c83509e1f16d42fe4f0d81860432779c0c101ed3a261e180a89ce300dc04045f78bee0ba2731c5fb05d5384e71a84d68f9b3a04753473d818218cc31786450ca203d409e826905460b9239cc30106911cde319864501ed1cd62eb869f05e51cce18383050b191cc6031863b1d4d1cbe2fb82ea8e57182c2da84890bf9) (ReplayFast.packedGroup 6 0x18c46e0463d80ba373a052c49d0149026611c8f6f09e6017402d805921c2434c6df8d3b1ab218f47fd82a300b2017469d81170062439c02c805d1a76016c6df80a301323af46ca8245042a40340fd8cc11b8e020475b873d1be518f605d81170062195432886290c7a191475e80df1eca3be41248f26a1a73dbc279811721a543867b784f3022e43a4869d0e121a543a600c805d00b636fc118822b1be640546e350e781761902872c6410c61438e23883b4a1c310943a350d3814a1dfa868c0bb1d8d432e04c82449edf017402b84f318ce34e460f8f6f093a015c02e805917f602ec08880f70c8a197c0b74f6f80ae017402c8bfb09e6319c69c8c1f0176044407b86450cbe321c0b780a589420292799c037010534e609a80a3013205e2676c03701c1304e070863d0ca92fae01b8f3289e7304c279805d00ae2fac8688c6697d713cc6098ced17d5307660e8c2106ca307a68ac05d00ae345463e8c8706e2322a68acc8119060d9464a4c8186d632025f5c0571ede2faa609cd1506ea34e4279805d182601746768d1aa17f080c0424d1580ba13cc69c8ddb19da345269cc4f300ba304c279836906de34e40978d169a7313cc1b4836f2196345a611c47d0dd61922279c4f3003200348698d39184642fc02b8bea9a73308c02b836d06d62fba611c05d184634e286fc39b079d343e375847c9847308c279461f8c3e171a62ac68104cd13ce02e805709e60ff462a8be289e7015c68784f318d60dbc6f644f39a1e015c1b684f317c5343e02e84f31a1d43762c58585082d436e2e08e6904c53aa67548ebca1b3412c26c50d78e763a4a86ac3a10709410e2319042a0a7414c7474d799ade0db46b54d779aee0db46bc4c2387fa04bc61150d387fa04bc07450d198de0d9c6324fc98ad2098a6a1c71d0cf2412269cc05717d234641bb8d1a99030d9c6404d27896a137a3f8c7f1189133b609790ca99a312cc2684c9386d237f2646c67904cd3156687836f1a21304e609837506d2379a609cddb06de378a3aec3691bbd1d6e10981b289e7006400680ee814b017402b8c13014a319c1bb8de682f73a0407a40a5814a0dcc60983630eaa017402c84f3021e05ec6a18c931a7204546bb47598b3217920bdc4f3021e029460980a3013201643ad817b0eb11d6e08b811519a11d6602e80591a4e044c6764757a116171a279c0a518260f2462a84f306ee017402d8059001a006c6e08d3f1a3604d405d8d7f1d8e190c32386230c563af43188d971b9e06cc0fd82151da6330a279c37306ee304c1e483630eaa01743ae87570b8e1c74391871b0df21c1470784f30eb61d623afc3d708ee3f223adcdfb067610e2279c4f30eb6323429e85470ebe325e2cf85ea89e7168425984f309aa075c3a54c8d80ba016c284c5b9097a1422644c3930a5931560978746814b304c02b805d1912325c097813517d2307c02b805d00b22fec02d8c41014a028c119822b0462323462a8c730bf6126c174843b05723ad46064c9780ba304c02b80a30132325c0bd8c1e992f0d8c3aa805d1826015c21c805917f60f24645837118fa324c5f481110eba1d5c28b833b0eb1304e1b6836b07920d8c3aa80a50146016c02b8c9718de31248688439021e304c24d86090aae17ec1188c7aa1a30dac1b680570eaa0d8c1b28c8319262fbc64b90b1014a028c04c841f21a218240c0849b211a044460950d18eaa325c02b836b06da107c1b28c8306c642c46498bef00b6312405280a30aae350c8468111182608c424d85fb18f5304e1b5836d00ae1d541b183651906324c5f790b1192e028c04c8c1321a24232649c12f07fa10e2609c43b01763ad407b8c130c86114435c90c91925434609a8180a19f0b4473550cd8ca604fa865c019001a039a864c2fd0709431e38e90c38cf2098285bd0570b8d1f860518099021e06043f04f3381063ccc0704f819c02319a004c05d00ae319c1b58c6e800700240018f80a163017402c805718060dac5fd508d80ba015c612836b183d419e29b90669fcf134c2b586749edf01747b7836d06e634527b7c05d00ae2fa41b28be68fc3016402b87e09e4b11842f74e0186da0dcc6ed4d3d8c4a39ec1a74c9780ba015c64b8e0106ee322264bc36d06d6325a698c0db07ed348e1248f2497eb0be47b74beda09609825eec2cb05251f863cb87e117c6016402b87ff82222fd23f0c0590f2e015c60c47978f2e045408b8ccc8f2f339c0898d248eab3f9c087842717da350c20e840900ba016c02c87550f2e045c0898d271a5634c469147979fce109c5f68409083a043c6a18c230eaa01643cb90c30ee51e5e02e8ced19ea42dc3cb4755821e308c6a1805d00b6015c00e800d211a2f745f78bdf17d213ac3aa836717ce0d2485887e102d61ffa683cbff02222faa611c019001a03b25f6c41d084e3f9c8638bed1a0d1e5e1b7879697db043c00c800d01da2fb469e8113022a33ca5f6c05900ae30045f68c22a18f043c6a1c0a30132060269ec05d00b2350c69e8d3186de077c3cb4bed82222fb2683c10f00b6016402b8019001a311c698811301da341a7f3c42b0e8d1bb67f386eca18b0b543848c6185e21a7c3a247f183aa31823aac7f10eaa05ac3ed50c3822a045c66b836f19a1334e08a811719a543061b78d40a17f0dbc68f50bd83ba30aa85dc2070489))) (q (q (ReplayFast.packedGroup 6 0x16c42c651cf8b2a1b028e5d1cb1259187630e85c0a39b094c16251cb88c224ba8e4c2d51a45471e29b86c0a0bb417437f49598352069c4ac4b1f88c611ac58f51c588c611ac52751c3804e3d0a8e0c0db07e146fe18f83eea37b18442ab51bb8dea1a6a8dcc463128146de1ea902a9f5309243898fa8a36b0c8c7e751b388c6119c49c51b188c6119c59c51af81b640fa8d6c5850b12140a7a1c14d1e860b02856c0b3215946ae81e83f6a3531ba43594961834e25828d3c46711bd3a2e25985a11d1528562d08a149abf146c6af4fb189c6137c19f8fb09ccf0b2c73351a58d3e468e61982f4a32f14f48cb473782d61cda8d0c51519e940ce2de9032a057164c815519f81b62072863d0c71c1146762338904a337119c464464f8dae193c08c51998b5617f28cbc2390ab54656124826098ab31542eb50f78c1a155a38bc7170daa175c34090f6862300a400a8310a32705a488b4fd59faa175a619c2390abd0c461888303186546468c7891f08d224ba8c7c46b08ce248a8c6c04b0125462e76e855ea31316848bb51838492460a8c3c2d50e69461637f87010d021b548c28264a27f08e410c50878a16421a81fd03f227d46162ba83f4a30706741305181877e15728bfc3e50292115a8bec1a71fc945ee33f86810daa175c2b683f4a2f3172c2cf91778b2a3e427a1c14d1e8543ae8758600a2eb094c16e82bca2e738f48b8c2bd02ba05328b7ce3509a5431e12490c6a2db023c10e516b896a45a62dc858c9367147428889b2a2cf08242ae51658b961cda8b1c0a705d545862b38e5ea2bf16d42c6515d883e039a7c7c68f0b3e3e3a8adc0c501cd45662c7859114e11f6e00487daa2af0b547cd4dc79b8e0bd28aac027002a03b28a9c5970c1e17928a8ceb11cb1453e1508b9ea29b169c16a85eca2973b742ae4e5b9cb63cc272ac2d11d26395479851498daa1bfa734ce8f1cd23a4a79cc0a71e71451e188830309b945160cc818b09bd1b762cf86dd226544468888740a28739742f6514182b6032c0a6513f9cb21c7433c86cf21ed44f686385c6a2771c742e34fc98d8219d438e8e4f1f92170289cc42b01d53f4e7e983f4a26f036c4165135991a1c72899c3d520e51b661ea90730b3e1b62898c02b04b644be1f0858ca25b161c20b512b8596435a894c3e102123f12893c0db103544962c3810901a9448e08483e101a9448623d90d6a23f14f42ab511d886e01ba88dc60d0abd3f6e2cb8fdaa23300540dc51178c2212ba36cc6d90b8144567d683f68e771cec72c4d439a8638227cdcf9b1c11444e19f81b109c1444638f8e92a21f393c131510d8b1e164c530510b82a602a2884c0db1049441e2c090f8a20b172c360871d1d251ec600487b0a20716bc2c651018e3a170287fc37f027143f60048772a0770fdc81d82668fd300243f450fb82d6205287cc4b520fd43de1f8857504c543d62e5859f1f213a5e74b85c6a1e7167c2d18a18861b103418640998a160262676c0bd19d942fe01c90be99030dbc640507788e241da842c59b210943c6308855e9d5700bc75541c78326071a797c15f1e5d34560af8d14a1df0b543844e6382ca398a844c6092111425602090949e2f3c5c75d50ed8b961c2a875c585057943a6129828aa1cf143c0d285371fc9439637c866aa1c3009400881b8838f09d40e740038006071a869c5890a0d434625b84dea1970f140b285fb093543062498f9ea163182c300508d809e03ba845c46308d624827fbc36d0c613dbe2dd84b50a052646191831f13213dae0558f6a836f062c0db4f6587b2115a078c15f01e13d6e17d839d07093d3e01f8371099a0c9a79cc2e91eb60b92797c3bd08a2126a793c0cb1d093c267848f271142069c4594f27834606944654f09910a22640d488869d6f00540734e9d8b72140a6fdc16105d537e60c481ce9ba307d410c4c17809a0242400c2f91ebe18cc31ec6af069d13ce29a84d081331684259908b0b810026004809900b2015c8588bfe81330264004805906da43020b9c47707fd006e23183d507dd002600d80090542006c20e90b909e502962f58e111cb1007601b8f388037026427980090036007431e813500b6015c0b98c17014a015c02d8135182e043c3944173884a026427980090036007431e836b026a043c05d842b211a029407b88010c8a08c432f822502e62f5e30e85c68e6f3fdc253463d821e02ec02d8057191e311417e80f70c921ad41ab84eb1929007631e8363003a003439b841f06891cde31e810f09e602ec1cd83af0e6e006c04c805717ae0dac5ec4d1588a2053239bc7371e6530ce0d984e08e5305bc05d8e9c8c7b345400dc09906de0db42798009026a043c02d8df90036370c31e836d006202ec6198f2e8c7b18f41b6836f1ba20854865401b86da0dbc3948cc50062003400d90d10c86188c78480808e530dbc1b680bb00b6370c3948d989bf30db41b78d809b9f18242f24dc78de61a72004c0571b8e00246354dcd87360d126e3c09906de0db46f64d3b817603da04ccf6f00ba02646f383771bc934e67a78062813334e404c473d84060202318c63106e60dd46ff46319bf20ddc6fd40999ede026402e8d7f06ee35f204cc0991ede13cc08b805d00b601643188dbf1a76373431ec0bb21c918c67b784f3022e017402d8377014a05bc32f86290c7a) (ReplayFast.packedGroup 6 0x4bae2c482929f2b0b1c7ca52e99f3207d48f752e789fe073239ec0370e79472e0888d3aa36746cc8e54dd1858e374252cc46d14b12afe2e58abea2b316548ac4f6d86e600d40324ec7822a42ac1b686471d8e001c0008f6c9ccb011473251c78b22471a812c59120494b9623286749e9b010c038454b8a9602a2246c48d1e994936926929ca5c711ec38452e1808e01d296fc07900fe0eda96ec07b00fe116a96dc34d07614b66084828ea5af491c94952d5854a10fc3e752d389720cc426e52d189c6137c25c8344a59f13f42c652cd87aa0fd242bc2d110ad48b60b282e895e348b4233846b15e1490e2dd850695db12ec0d784de95432a8457651c58976137a8a1c5bd24852f8e16891431d1929662418f9e8fff471452c846514991e5e3cb8c190ffe2f8a965c24b256d4b2619d83b893d3006c4f4529b83464a6a55fc5cd0b9e2afa963c33107b60ffa962c5410a5d4b0e2b48e5e94f74acc53d52c183da3cc2897c5b9225d4afe03d807d05854af6168929a8f4f0b2c913474f8e9e1e3c03087a6a54701fc95152bb89363cbc15fc165057d4ae62ee855893a30b5416889d0a56f0b4415452b5812e0912148c28b05220a82758ceb11f5526ee28e851113754ace923908387ba420a958ceff08b14abe25b8d270a82403429752ad85961c32947c4b709be4a3c955c05309b94aa612081eaa54f02741224f2b80763caa924c589031a4922952c15b019604327c4c0251f114a8e181802aa20b163c88252a188f64442187c30f073144362ca910ca53f169c7df4aa195920b34550529d85a20bca94dd2271fd23a3293cc4b70a66062c94850b3871e0ec26bccd7918312a3e2a08fb69347266c4d883c9134529e62dd92470b19267693c8a8e93070b4453c497d962e144c4ce497592f6260c166898e8e6f11a439b497392fa25cc4ba41d583aa30b48598d8483d3068c0f44b2f83463a32596cb2d165d4a6614780cf0b1926b64d5801b13594a5e1b5837718cd4a5620084091c614a4e2de912ea52307e4299528f896e14cc75984de9f23163c9118f90a48f0954923526d80b649b2946c2770b19317620884050b1907560ea8c5ca48f095c015497d85aa0b644be4ae98b3e491a562c5eb0be2169456282d115d102962cf80a4954f159c1f74a8f954e0b64547528b8792129a0eac1e103aa30ea944cc6f1b96076c6d95287a0e24a162de83e104ae16324b3c51112cd4a0e23c9110a503092c89e527f9f8e10e293ec2d1054d49ee166886498bb368c8598c5ca4f30b541688a828217042c7e252778d0e1d0293ac0c70192163221bc4370b9149a69348da303be3172189c3df062549ce14a828a9cb73a341688e5aa4e3092c1248a7ea4df411c7494e5d9cba4532936c05901460ba4144526b8916042c20b4d23859a348a934c1dd03ce30ea933c1c5141544468888c968bf317e42c651e58352479212fc25f07e949962dc8504a1b34364130520d83524832931c09b05d54986150828ea4bf0b54178525d86464972339c6730409464e23c9192a4bb0c7c57a5209a412134a92dc32d07fd494e29b92529f6b1b2c331444387aa1c7438d86db1c1e3ed4221473b8b3e1cea929c591035219d437a8e4f04ce098406b857324a60ffa915ce9b079546de233859124561b048db84cd227549668ca8a8ea4af182492b45ff8c1217fa7d4c5a31f51495e2a38556a3630c8c18f8af0965f46c4597496183522582596c46708c22cb24b0c961139d495614a85c88e2f036c38b5253862a135a376c6ed0949397672e91948ce719cc3804af988ce118457c4831834a20c2928c31f0035493e730924d9fd2098a744c1c509e11ade02e8e8887571adc1d5524b809203b2924c4dd00a606ca923ce591c2217b2922c383076143d62c790f4a4870f7c2c64437886e0a5a81ec0db207a410a39bc3c90e6d490618a801aa47f41c426e523d85d60afa91dc6c10e7e17c291cc0db208548de2a58556a46b12d4270523388f2180217ac16b05e93eb62d18fad0035392e7258e588e0f0f543834291820a0a42918c01300520d12917c567205540ce2cc9032a45b2bbc2348afaa4573e5c34082610ade15a47c852298492168c137522784820bc2912d21d0579488e2cf85a30b422a7a74bc58f1d2d488615f82c100fa487290fc07b00fa0b0290ec25904b600aa719c5951c653e5e3938f96a4370af4293858ca43316646e752178b3e4152630cc610bd948560d18260a42738c40d9521183464652907c5a322ed46de2e691b6a333181c8cc510fa21e158c2b79054a41b3a4c905ce190e3a15cc86152098ad22fb289ad1350b8d3f5629b8fd4a40f359c902cd750bd235c2901c1a9034e2572900c47b21dd3f560d48fd4a3ff06a40d3895ea3fb02bc04851fb928e118449f51f98a3225b28fbc8c908c2231a887c58f221d47d62c78f9089470f2425151f39206118448251f18b760baa2e1c58f0b8547be2c482bca3db094c84251eb8a32227a8f4c051068d443e8bb86750ad2443a593c59f0b422c9a8f3c16b105526be0d189aea3cb413413351e3925211a44a34883883e220a8f0c2d51c12455c38d849f1c1e1c228efc94308d224928eec46911fd476e4a484691255476646484691185475e23783d923ab014c02783fe9f6b39ac09d8fb49fab16547ea51d38482386a8e8c59704a6)) (q (ReplayFast.packedGroup 6 0x203c23d842510052f5603f827b18d11f5e2d9842f0fae1f9604f82eb00fe01ec2dd827b050e490c2c3845d1fbe1ff23ebc09f00f60bac143822b180e10fc62347bb98621eec60047c587fa0d223ddc07f17fa0bf403d8bf1087e139480c442f8b6630c403e87bb0f8a1f445ea842f0fca1f5c1168bf28d7b1af432b814097a31abc1a847e58f8a1f445ea842f0142008c04f807f00f2003c03e807b17ee40e41168bd118ae302c77f8471084e0d2c3f28c58981701f403f8c5700f22f44011800f08660d2462983b31902306a5fbc0a1013e108c24d47d78f8a1f445ea842f09ca01f403d87d71822316c1528bf700fe3a0c64847d789ca01fc011800f00fa01ec3eb8c0f18ae0a94605835706aa0be41b18c7f182b10741a44c0b80f601fc6078bf78d5a194c7fd47d789ca08b474186b10dce191c03e807b1812030421f87151dca0b64240442f89ca01fc03d8c75181610bc5fb87d718f12f5604f801f024a0432217c07f18ea01e45ea8023001e3054219842f0692320463883b318370e843f34c1580fe31d403c8bd50142008c04f800f00f63bfc24d84712072109c1a58c770fcb32041cf87e68faf030421f8e83219a1ab23e8c5ad1fbd1f162d68fdf00f601f48e6809f012e003c010829503721f143f287950fa61e4c3a887ad0f8e146c0d387c908661f440c0816b18291e560078021037201f403d82d10fbe1ebc3eb87948fcb003c01081b900fa01ec40487d90f4a1ef43ebc1a70fc91f16007802103721d8403e8c5100f22f54617820104d2027c00f800f03b2078c61e8c5f04fa3b7c5fb8c1b1ef6039c5f247bb8f8a01ec03e91cd0fae201c00780210f464e4c3dd47c5853216cc40787bb100e003c03e802100f61f148e687d70f464e4e0dc81a7185e1f9660282a518511f163e287e505aa318a9a2c07d00f60b1c1604ee580fa01ec6048c5b1d063b940a14c4d97a230a41018c4c8b6716cc25e9344a723027c13c82ea9863003c01081b918621d9c3c181a70ec14d06011800f208a4d041c0538f87ba11729c6c5e30bba0ccc1dc84e30cd2157a9c5c5dd0a86459c919538991e6119c4774cc7804e0f8c32e8cc708a94e1e163820b058605740545385926a119c4a353838baa4bde28c92f6a703119c498537f91e2118c477537d91e2118447941f1858e4dec0f89224a6f700ac0a49220a6f312dc01381f504b63e6479a8e3d077e05241cc537780fa01fc79a537583ea0b1c6e89373843e02bc049537189263c3a978c2d125e24a725e3cb5f178e2f229afc37506ee0dbc5e0935f17894dbe23c8fb2a6db177c77f807b01512f1e1b68bc6a6d71be49b4d0c30ae613529b3c5352411480e4a781a7113d408e2d19023232929ae14c8bba93970ebc7c2496992d229ac0d289ca935f480c4d78a02a6cb069c44b53638ae609829b0c5991e113b9e7739300a68f14dc9a3535f80a64d6a9aec08d04411a8e73d86a2a6b716642cd8738a6b324d406d88ce9b4b36942ab53578b2e246a9aac4bd0a5d49be0d3926e9d1316a474453538a86181c2ab535182a63b6a74ace9503d14d3e1668e0505e244fe0f6913e9e5b092c796534da4ea00aa9a5c65d269303c422a534783524822880cfcf22014d162a685029e3b004c78e53438502072a97bc1a724114b5e96b802a9b4b0f148074d918b6a12643004d8985b2168c2898c350c423a4a15fc15f057d30d60e292f68fe336243f88c349b1336240ed81d71b2136266c481e11b494d061a5842d068d05c62508170a41b167c29b920ca67f166c23785e4a67b11ec64b533b8b2a233a99cc46d02994cde2f1821c9a2b07d416082bd0b12034468a8532a58b12f496240c5818a032422b4aeb8a823dc2552cdd309d6369a546caeb154a0b6454652ed8b5207149765335936a25bc0d4895e93af068c0d28a70937f26fc50981a313ad26fe0d381a5137d418e83180a8a667079c035533180660192997c1d1039a09fc737532d818204fa7aec15d05723d72995c3bd213d4ca621d814ca64f0c1c1a3501fa03e07e2992c2fd06a14c8e0178064a63f004498f532184a20aa2663c15f02952f6e663811517b54c7e01383468d53044465346378d5218da98ec945105205ac484531b923a245423d8912a63306440e55317808603b298ac90d129205ac416531387261972988c46d090e115a905c46f2181482690585652411482e90585c09f5316547d449df9d1a277a987c0530375409e2c890270aca158c8b747038e06397a8d2d1a50dad4c3632783f6a6170ef41cc5309897a1412983d1810a8a14b2982c39708a94c0e02992a29ca3169c72887089e9f0e747a7530185fa0d3a0ccc1f9033214b27bccf791e654bee25b852ea5e34bec34c52338a8614ba7b2c46f1ec91f8691984a48ee70b2c9194769897a3e623a9c467207d1d1e1259216801b4bc400c800d0b7e1d1c3b487530fb616f420d829b01da1f823b4c74708521f6a3a3c77f00121da40b587730e8d1dbe16692f88ed31dbc2ce8e590e4e1a7c17982cb08f23bec3c582d50b7a1da297fc4690d811dbe3b785bd0b6a167472c871b1c1e1da4877878aa5fb0e0c29652fb8d1a4be612582a8a5ef094413752f582761c3a979c33709b938d671a84f29c93392473652f18b5e1e1a3b9c4290ee549de8a692771c8d4bbe089811118494bb612882cd04dd) (ReplayFast.packedGroup 6 0x17941fd84a9038e36fc0ef80e9219608c46f940e98eb610ec238844b1c8a0d0c6ac90d11e6a014c334900d19820a8c01781410caa18a4031810f022e03a468c475b875a1124995475186ee18c420e85e30e9e18342ab85450abe08048078d7d0a82071c6df875106860e6c3ad8d950ec60d241838303076a14cc10887608ec701440268d191982045c7548f328ec30d0c1a4830323fa0ed23adc05304260d24014930e8ea318342cb90d100a61d442af875b21a11d4694a90d0838f407486881c7039e004c0148348838f165c2d885c9039a071c0098f368e9f108c9a9800d0eaa11e43bf805d00b200243fc847b082e0f743f64201a6ee08023a6c6090aad1c461eb91688dc71fec16887c88c0f1a7c750445d80fe01f403d82c1058a178c2c5845a886f1dec23584670eee41143c04201802e1e0c28c876083fb092c81e4017802e1e22050c0a1013e01fc03d92b0802f005c011801f001e00840fe84271c6d07f6215841d0b5a3f7c303800f003e03a4820874d0402025c038809f02fe005c03f807b052e07f4122879d081e100c203908908ba0ba4371843700fe01ec6748cf319b24b546774437813e0ba404b817f00f64c543888cdd0ee210dc16887508e231dac3b646e3845a2f920fec2970c0e003c00f80e920821d34100809700e2005c03f807900fa008403d81fd036606e499b8efd080640cc123827304ea1c440ff8be1044e2f920ffc1df03ce34020fec00f012e01c403c807d043607f43a781ff0dc51d3604f809702fe01f467287490ee205ac3c041fd80fa01e410d81fd0ec51c463c8874d0f3240f43cd420186b6005a0ffc20103fe33da303c4230f1116ae017852300ce1a54316443780be10dc08981171a4110de5ed8cd886af092c92641bb86de18c200bc1bb013e01e400f800f00fa00843c480170b621d840ef81e5086e1e942d5904f0c1a3f6c10f85c903720a5476f80e70c0e42bc3c9871106ae410467f8ce3054a1d24682811504f633221abc761002e16c421b85ab209e18342e48295013e3b7c00781e51fb6008403e8079043e06e430390af08620d5a388c07b1a8a336c08b87488c0f003c00f80e708be1e94010807b039a09d413e827920ea0c541fd90410c0e1c443b5822d19b91dae38882a50ed51c4603e8ce50e22332a3b5cce9199e1c4608a87488c0f1c4481d87ac8b571d8400b8097048a07940f3800f00fa00840d987a11b1a362c13c822d1b1d10de3b080170b6217742e482950e9201842138774802f1d840f381e5002e1dc43b6876b1a461d9a00bc7950c0e16ac00b809f0142025c831807d00f610dc3d08e3d0f1e0d5a3d0c097001e00843d04795802e027c050809720c6003c01082eb0f2a4d143d0c24503661ea23cac1e70f4611e43d087ab0f2a109c3c1851b0ee91eae3e1880d218a1f8a3d0c4e50f411e8e03f807b271e005c04f80a1012e418c0ef87ab05d601fc03e807b0f4635346cf8d9d087e1f3c3ee82cd0f811e8e00b809f0142025c83181df0f5601ec17587a3045a35423d1c09f05d6077c00b80a1012e418c03f87a31b7236dc21f836f084e1fba3d5c09f05d601f403d8da11b761e8c6a947a983be079c0f28d828f4b094c95f47a1884e0d5a3c9c7d50f26145421387c88f3b01f403d82531c7907f603c807d189a1e745e781fd17a51e760ff8201185506ee9bb81ba8f2b12d42d685071cee349a1abc7610f0a14543ba41bb86ae06ea3c7c58521a51b8e03c807d1946327c0fe8ca48b67327c2668caa86af1e2404b800f223a01ca0ddc07d00f61b8c0dd835705be47321abc1bb06ae30c43c784e709d601f401081cd186e312c2d9822d187916ce2f385fb0b66311a3c7c00f00fa008403d88050faa1f8c0e687a103721ee40d38e8d180a30a46138679054a077479141bb86ae027c0dd878f101a1f5417487e305a2003c01081cd0f4206e461e81d9185d1e3e0dd8357186213ac3c7850f013e008417481cd0f4a1e4c3ca8c3c8f1f027c01088090fa60ba43ef82d1039a30f20ddc6e306ae30c4007807d004201ec1298e3d03761eac275878f0f521e740e68c268f1f30c4275800f004206ec1ab850f004207343c8878f0352309a3d5c00f004201f403d82531c7a06ec04b88050f721eac0d481cd0f4209143ddd0bd184d1b8e1ab8c31205e1eec27586e310151eee01081cf013e01f403d8c37180e10bc2c482eb187a0b143d1c2a50f8e1efc16a87d88dc713ac011800f00fa109c20e87f506920d9c1158c528b6701ec603807f18860bf4011800f087e120437286e30d5e1ae41a7838506c60d9c1cd8347187d10be03f807d0a650d5e04f85b3085e47c43dd87d706ae03cc8968507085e16cc9c88fdf0b661eec3eb8807101e1ff43d1851b0fee4d04401847b18d91eee03f807b271e16cc21787bb0142027c00b809700fe01ec77f936d0bc6111c2dc809f0fca162495f82e88fcb008428393430b191eee03f807b08da116c2c185870a0e4e449a086110b92201c3d1851b0fed0d5e2728c310f76102c3eb9039087601fc5fe82fd00f22f34011800f00f60f741ab865d0d5a0d2c35c90d517f11f5e2d98c310142027c011800f09362fdc20c8421069232043fb47bb885e16cc03f807d00f61eec6048c5717e6316c21f87e48f771eec2d9842f0fca027c03f801f0fae32445ea810d0856)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec3df87c70c4e18b431186cb0f8639c45b78ed501251f1e03287c1022e2e623e1c027002216642cd8ebb079a0e6c049834b16ca0e9c5cb47c18b2e0194033810f03ca453a3dfcb7f16e62dc45be81e51e2d1eee00c801f0afe17642be8e2d02c6057c06a47ab8afe15f43d5815502a603523dcce9b07991eae0bc843502fd1ea60188b728f27090c1b187910f521e4c5e48bc1178a0dbc3ad8b5a8f2b408480e821e8f271eac3c987a90f220d8c2ef85990bc217642cd855716b62f049af83430f321e523d6c52907691eae3c88bc88f531e443d4837517911ea63c8879316b51e962cb82a116a51e8e2cb8a6a8f4300a400a8f748f373ddc07c479386c61e440a08bb68f230d8c3c8837106e62d7c0a08bba8f230d8c3c890950f261e645e1837716ad1e66026935a8f272f1c1b5837716b11e462ec855706c6177c2cc85e10b361e4c1a187910f2b0ed4294821e8f270d8c5e1837716ae05045d947918bbe16642cd834300a60ed418183488b5b16b42a093088f071e0c6c98db303ae31ba3c1c78303be076461647839b0a079461d47779c7a057415e4775905224cc06d88cc8edb49a4944476b90ae21623a8d13711a11d3e92481b48c0f181c40847438a6e0c7c4f446bd85a20b5453f463188ce224a303c89702d622322f5c49b014202a2225c597265d07fe68581ff17de076c684444781a2052a0ffc1ff03ba2f7a074c7f101d21ea43dd43f985aa260a135ca9915760b3457141c792ca25644c540e98fe2078c0f281d91871005e2118016804716c492a401781d211e4215841d002e4d4c48e8911122a18342ab85410a7a157c57c881d0472008c2f585a5088e2b42011c73f0d9e244c91c88c0802f10740118f4901d218342ab85410a7a11e49a985bf1c9a2bc40e380170fea1fec3f587f30fce169419185350bd63f3c39f41c781d210740118e4d15e21254306855f0b5e17240a0840b080210ac7a485570a82151411c84790e9e4d4c2cb80a91dba02bc997826b052e06d40e385e31dfa14941cb91d12566015406b860707f22b344f2898515962b3c2258a2c8c0f21b4423883910d621c4426844b83460c8c81d43f995e20fe42238af115f626545848a43034646c481d444782d6371c25243f993e627bc4ee89c302d60d5a0e3c60d0b2e179422480eb038e01542c484bf09820354015426b9e5e112c7ed826b052e4bac0e3426b855a39ca0e3c5970b1a474412a9290804718342ab85450abe1d3c9a98023038e057c20e80a91dba02bc2118f2f0936438c3a841c7884610ac30685570abe0c5407485410a7a08e423c935304d616bc74390cb02c610740e383f90c0e18c42f58743088e1bcc57d8af9094a05ac56646078c0e18c65878b01160e2cb400d86cf0dde12940b58ad48c0f16942d38afd160a2a4c00d829304a61b5c56886071559111e39f86cf00362c0c57c83f701b629021fcc87310da21dc43785a50bd63f8c00d426b8c1a155c35e80230c1a155c2a2855f0e9e165c1fd8471088e0d0c2d7849521a212dc2c68edd249103a6306855f0c621d8430685570a82101c074863104d60fe41b7836b0ed6059463b841d038e08c4622476b8c1a155c2a0840701d209ac1fc836b06de157c31880230a8a1d3c9a98597083a02a476e81c7015e311427584230ed6126c029843b21a2406c1a18393191d09ae205840701d209ac1b7836b17fd09ae205840701d209ac1b68c0287f31d3c30685570a8a157c20380e90c62008c807826b06da30949a9859707f231ec7a08165048602bc931841d17b209a43b5805300a243445f7834307363de21fcc40701d209ac1b68c6f0c1a155c2a0840701d218c4135836d07f208c4624426b8e9e18342ab85450abe15043188023201e32546c08ded0eda38b47a0816302be37dc6a08d5b022a09ac75386470c56194466286691b323af41fc8dc28ca3045401786511e960202135c26904d607446e14651818218cc31786350c8a19443308ea71d8a04f23b6c60d0abe155c2a08ded0e9e15143188023201e36049a985970136090c057841d07f233143b58dc3005e014c02890d11b32347c1a181d7022e0e6c69c4631880e03a43188c810ec637f41b48c948ec70db41b28c828c6318342af840701d205043188ded06ca378a318c36706d6377a0a0c0b3026e01da074c42b01d21d3c30685570a8a157c0a08c8b0c62008c2a093530ec63b746f3841d004602a40578cc3201e35fc645823908f2165c1fc8dc10ed6014c028840b21a2365c68d8d3f0686075c977839b106e210c8628f788ed71dac868929503651dae1a18349060638a4871849a8047003c011937718291d8e0748141191618c430685570a8205946f383f90ec637021fcc597038e0fe49974763846237d20a0c0e90c1a157c0598077026e379a074c60d0abe03a417b81410ec302cc3adc04700e5050609b814085ef02cc03b41419bb60dc46f240e98c1a155c100854101d2321c1b88c7d05ee108c20e81c70282310217bc60d0abe155c2a285410e9e0bdc35e845102be3b7471680af083a0ed43a8d28f06851af677e83930a4a1074254cfd706850bde1fd84a90eb6071c6428c41028210ec238844b068630348688f3500a640341a282a305ee1af41c44141a19608c463940e98e9e18342ab85450abe080480785410b2e18c41bb8d7d0ea2) (ReplayFast.packedGroup 6 0x27b22bcc9d113b20b344f143a1869649ec434434b8ed621720ecc99d154106b654482d91545066e21482a082570b1c3bb41278ea221fa08ed2471f8503fe40988ad01b6228207ec6091b2103be0778d1d074232c2077c3a7073a32ba020c0ef008203f43d28b4b026a03bc5a980fd8082177c2cc859701fa0a645ca81331c4642b47898f0b0bd21f9c3f287a317522edc1dc84cd03b20e9c4d040fd833603f402085df0b32166c5ca8b7b01fe2e7c0998e231e161f9c3f28bbb176e0ee426683a7163621e406d8a5281ff15e42bf8e41008a0d2c08e828e81fb010407e859b048604ac98b81271729010607780fd0b3603fc13487d30236165c07f826905322dec0fd804116da03bc3e98793035a2e1a3c9ce710ccb18cc105c6452395010607f826901de1f4c12180410f3103fe0b480ef03f603fc33287ab0f4a1f4c5a4879302722d1c13c8f7b16aa2d14105822d16a11e4e07e879301fe17843ca85d90f411eae07f80ef0bb2090c3cc8013039a1e862a085568f331e443df466581de06b433247938b361f1a1a5c5991ddd03fe07780ff169e066c5d440ff81fe0d2c07786658f4a04143e9434b81fe06b60b485df0bb2048c205819b1e163ca43f28bb9095e2db45db83b9074e1284491419b8b2e06b207fc0ff01de165c0fd819b05420d2c5a48b451ef604bc5a3434b8b2e03fc0cd81ad826e0a820cdc0ef01fa15e42bf859b03f60a3c3e98b6d170e3dec5bd811b825a4c5a07fc0ff0afe15ec10a820b033603bc10580fd0236017403c85df008242541bd802b06120ec47b540ff842a082c077859701fe0a8409b811b84562d4207fc5790af6141c2bf828f0f461eac5cf81d912f103be0d680ff0b2e0a641a5827b04f209a4150810f0236082c07780fd0f264cc43128e810cca08ac07c8b848ccb166c5c18ef90f8e2dda0d6c0ff0b2e0a641a58279035a046c1058b9104562e3a1a5c34b01fe165c15081250cca08b45c4466581de165c07f8299054209a4087879321524cc21a5c59701fe0a641508125025e06b4134810f0236082c0778033170a2de45c88ef90c8e18ac3c98064835b165c07f8135054103fe08d80ef01fa166c12180ff0f8e06b43e78f03170e05f40898bb7093a058c31286c321be19920b1ce811a7503fe08d80fd0b3603fc3e38b7a81ff1e6402f80d7027201641a585df0236082c2ec8bad095e058c07f83c5045e2efa3ccc59b01fa046c9258b950f9e045c3dd80ee8697046c07780fd0b2e166c5ca81ad24961f3c08b843906c62edc998834b0c5a3a0436587991d762ee23ccc40b23962e1a1a5c0330d8618942cb859b08720d8c0328ebb022a2ee42058b86835b03bc1a581ac8ccb16642cd93311eda0d8c1a18bb2835b043c077811b04162eb40c28033048607ec03186270c5a199436581ad0f820e6c3d08bb3176e0f341b1836d0f322ed23e0cf8517661e862668bba823703bc01987930f4201943128e810f822db43f385970532046c1348b61026a04945b28ef916c5046e2cb829904d21f9c08d80f916c51f063c987c10f431e4c07780330b2e07ec08782a10fce0204319862900ce0d2e0f28bba81df1e4c07787d9040e0d2c5b592c5203a1f5a1a5c7e301de1f6410387a103f60d2c3f583a70fca043c75547e58b2e1f921a5c5990b36014c1a5839b0fd71ee476947e78b2e0a845b647e38fc61f623f2c2a117651f8e10392c5203a2eac1158bae8fb303bc5b387930bd2043c3e0c1fb1d5517a62cb914e81df08543ec87c101de0d8c1b98799174103be3e0821504162e7407780130bd24b9c1158b9a81df08541218093174e1f6410a80fd01dd1f063ec821500be03f41218ba306da2e9c3e083810b324d5c48b8519111d1f061b68215009a3e14077c59b07360f3407786c716e618a401887c08fbf0f3436287dd8d720e1a3ecc21517491f5e1158b688fab014407747c7809203ba320c39d079917a62bd852e825317a457b40ff8b3217841218edd1dc201e481840fd8b2e03f407f812f054103fe07e80c3170e03fc2cc90e1173e04a45ca8115017219043ea41298252166c0754101821e03aa07ec1010b2e03f4150859921c22e7c3e787bb8b32166c84788150f53069c408410181fe165c07e82a10f9e090c0898117170e3c0c5ca40fd81fe017c2cc90e1017215fc2cb857d021e040407e80d502a604e414c82690f522dcc5c0803101ea191c31587930f8d1ea607f8033004a04042bf857d01fa03540ae85790b2e03fc02f815302720a64149826902be043c05c85df0bb2166c25787bb24fe0d8c3d48065134e2e2a3ddd2e70aad1ea6080857f0afa03f406a80ff02a6057c12183630f510406080857d0032007c76e85790bb2090c3dd8ee90aad1f563c993308f9f165c1508b7a8f93069c4d847ab8b2e0a645da84eb175103fe12180110f7e03fc0088791885201ca07fcb5b0b36166407f8011004e0d243c882430f7e04a43d540ff848600443df87d301fe2d24134859921c22d3408780b9004a17640fd8b57007e2d7c2ab84cd01ea190c31186651ebe2d141058b51030a18540d682f903b22d649738b4e8f231e4412187cf0f911f4e2cb829916a51f3e00887bf025e2d4a3e4c2430f762d2c00887bf021e2d7475d84a10d921f0e330816e8f7f01bc3d247a98b3243843df80330f511efe2cc90e10022)) (q (ReplayFast.packedGroup 6 0x1aae03f86aa8303043c0c046ab877a01a43f683808d530f2c1cd81951c3907261e180690f761fb20cac43b08f9028e03482290fda3292034c1951796028c1b18069194208943ec8ca4832b028c658813186ee32d2051ccb1026232740518bcb032a32a40b0815d02ca32647fa8cb3039203dc32486158d963aea0e4c1c9195a01a465086a906fa05041a9c2251949028e0348ca1196a077c05142a583be32d20e4c0691942072464c81610241078e1b28f3e839307246588131193a06546548165196612840348ca1044a32940f1836303cf1aac1aa41e3996204c464e8ec70fb22f2a0e4c0690f8e32820cac06904623282098c0691942055c090c2311951028e1188ca90242028c31d806a8243055c0b08c9d022a3262081c4bd0a521412051c16102ba065464c406980d20584654880d0f9e01a6051810300d232dc11a80f98f8232a2051c069196e32645e5880902620722034cc990146026c07c81cd039601a497384e504d232b40908bcb022a32740a981571fea32a40f180fa824332d4087806f00ee01140238363195616cc17c861481f3026c00980f9024204c464c41e38c921ad40f18191100d078e0e692e70fe1072664e81571952028c0908069032708d465b4121993a055c65481531936028c0c981910242328a098cbcb014604540988cb700d2062464f803300c6189474081c90fed06567fa80f682632f2c08a81310066327c114822f0fee32943fd8ca28263202405186e90e62326c11a815d1951048616282a51115040e0e5809b00261e4403740a38136040c64c8131014606540e58013024201ba0cac1030fc904c60818c990136043c0988bcb00de004c3e781ca8263040c64c8ca70262211a081c19504d2040c5e580a3101204540308cb7193a211c0a98189203a3fd497384e5195a20dc07d41958136072c0098189032a043c0378847179506560e58193032a2d843b581cb0026026c051807306c64c6465181d109ca32b41aa86b1045a191c65481c981ee05747fa41038206026c0e480f3196a1f8c65281e3194e327c02288028207026c0e6801301f31efc03740a3996a2f2c0f281e7193e329c6528e77203a09f413c8c99014632747298207258901a60e68cb525ce32b40e5826909ca026c03480f917960dbc3e78c99100a0d5207cccb500de3ca402292350b6620f2034c1cb0206326465a8269039a139407c86490c8e1ad431587bf17960dbc034800506a5211e64f81e5196920de32486b506a92026653853d046632844048c9904fa072c0e88195081e3a72407c40f1959202608a8c9d02ae08d465446e984d2072c0ca81d10a7a1ba474e47f7996a028e5e580a3196e20240f287f7193d2026654880904d2203698c880690132f2c4048c9f00661fe40314809814632dc5e587f790121fdc656480989fe4072051c0a70136028c5e5822f046a08a46518ca9194a064483d816102ba327464c8c9b022a1fec64f803303ca1cc413481ca8ff739dc16e900c8feb088c65287fb0fe9199e134805f1012189473d8667101a000c65082792042201c654400386de077c275800290130db4087933300d64cc465281df193e32840c48e7704fa202464c480d97961394766480ba632328a404c36b021e09a413c81cd195213945fa8cab1012327c99886251cf63a04767800701e9202602981b3040e201e1168ca28fc7326401f80b304d2073427287e300de01cc08783631dea43fc1be8cab195a0be41a888058d62191c07c4803826e01ba3f1c5bb196a00b402280470b66329c13c8ca9026e32ac65a8cb106e202cc03b837d195a0be43f186ad0d4a08b41938ca30a5603ba3e9c06703ca327c653813184fa39da060c2fb070d00fe01f8ca7026232b465a8e25193e030465841318162329c098837d00ed00fe65a80b1026601dc7898cb106fa327c656803f0fa51fee04e809b012e1fec5e587ed0ff91fee65a81e50ff51ff61118ca48ff732c401984e50ff6400c65647fb89fe08bc65b47f98c763ae23fac22b19421fe465687f503991fe605a8c9d01662f2c3fbcec719611fd611586e919411fce73d87c11c2a074c3f8ccad09ca0d541b78cb48fdf329c73e8c9e8fdb015c05980a88fd7329c13e8ca08fcf1ccc7f947e5994e09f464c47e386a213942758ca1039a004c03747d98282329a3ebc3651956011c1b187bf00e91f1e2758cb483c302c48028bcb0fae07840198066804306440c4821b004202cc76c8ca3043e1774163923705d208b465446e996c206540c9876a8a4300447f7403f85f21f5c1a784cd007e0be435686a51e9e148465740c183ca078c5e580c11949148635a862d0d661ba43eb806717961f6406083bf194a14842758ca100b61ad431682011ee62f2c05880a902ae089c65446158f8e0d42060ce23195604cc7208c9f007e1f6417c87d71dbe054c0aa8c9b193203041a786ad0d4a18547a78185195e14a465147d99c4632ac17c81330fae32dc11484e719aa32943598e410dd216cc28f85bf0542329a3ebc36d06ca2f2c3e9ce2319551f3e13e8ca68f8f46a429047c184f2329a3dfc137194d1eee1008cb48243048465347aba44e3fa490a47998a6e1e623d1ca73166640fc5a047998a6a27ea3cac9ab05a225fa3c9ca8d158e0b3454f4777951a0b541688a808ed71034201858c8af315e44e989db05b2) (ReplayFast.packedGroup 6 0x405464d8731005a00cc64f8207036503ce6588069194203bc01f8c9900422f2c0908c9d022a08d407a8cb700c61894079817a80d3329c01f8c9900422f2c0908c9d022a01a464f8ebd0c5a1b2c1158ca3046232a41198cb719622d8465a852706ee3aec1e88cb3093a398c8658273210501a61188ca9044a32941158ca3046632dc65880ef007e32640108bcb0242327408a8069201a0ae464d8543196a0bac1bb826900d618ec38c40ef8002027404b81dd024232740108bcb01de32a465881311019048600080b5194a089c6548223194608a465b8225194200845e581210fe61892090c001016a329408f8cad044e32a41128ca103c21fba08fc2271952088c6518229196e089465087c11c2903be3e08021179639dc42340a383121f9a01fc03f0146328205bc4a108fd00fe3e7803f000200845e580a3194209e42dc80b68147203c0518e7b196200845e5836d0f8e0d5205bc0a31cf6000401f8cb100422f2c5b0827909ca42642098ecd1959028e000803f00422f2c5b080a3194209e42dc84051cde072c3f580a38c4a00845e582a5196200845e5840f081632b4659836d00d6043c1188ca7032632a201fcca50f76000401080f9194e047c05b400180021eec658805b000208e40348cb5040202a43298cb5000208e401f8cad09fe156a01fc4e500422f2c1bb800100d208a465b83c5077e32cc6578ed10d5e1ad4363862d07a23aec999849d03023272000cca5000232d2001c36d00cd00060108bcb0402000427280a300063284280901d193e00cc3248cad09ce0dbc65b8067077e18942408cae80070004100806909d213ac65b86b7195900060108bcb0002016c65081df0f3e00845e5800100b632840ef800301de016464c8021179601a401f874a81df16ec02e805b0f1e01641478cad00422f2c3338cb080070004001805d00b614240348e6321120baa001c05b02423282000c20100422f2c07c806916c2000400181df03ca028c6508c9f194e3b6473b818904fe39f413a87e719560dd40778cad17ea043c208841481df32ac6548cb707820eec1ac8cb30c0a0ecc07781288007000465b800304663282001c003000208040348ed906be32b48d68cb100422f2c1b7820101f22d840de8c9f1cee06242dd87e719561f5c01a8f7e8007000c650901d193e06f43248cac839339bc0e641bd80422f2c1b780332001000e0008233196d00061008021179601a465880a907860efc6568caf1da21acc0de800101463e0c0198c9f203a32842a88002814700845e581df03ca328480e8c9e800301a41008cb100422f2c1df8caf078632b476886b50c5a1acc0de83770aa6000c65084fd00021f4c0328c99021e00fe76f8388800300845e580f916c2000401a80331956327c73b81890fce09a414282ec800700845e580690462000c654826905d50086658803f004213940e48cad014632dc65a820100ae01a41b580a9077e1efc65786c705fa2f4201fccb519620724656836b004213940f38021014632dc1a98ca109ee32c40598ca5007e32745b0849d094232cc1118227194632a498c90cb0502420a010c02119420d441a9c0b306a50d460e48cad196a008465084eb014632dc100803f193a015c03487bb194a1f8c65880a9195e0dac1e282fd06a232ca2d9c04700dd008665a820100ae01a481081cd194616cc054802104464a9c65245b381661ff20e4c5b30392192465041c9814632dc0e483528b67028c65b81c9194a13fc3dd40a3996a028c2738cad09d232842728648814732c41148ca50fb2028c6568cb5045232941b5803f193a0dfc65587d70f221abc65986c70d56190465740a3996a028c04e83bb196232bc8cb8ca50fca0d6470f875b19560ecc80392350b660dc457947e58a7a028c658803f193a0f0465984a1237a2512051ccb50402028a3f1c3bf0fd91f5e1b28f108f7f00fc64e83c519661f5c75d47bb844a3282329cca5039a06441118ca28c932d84201932f194d140603482791db1104608a87e484f3074405a8c9d196204c6653826904fa09e464c813119510496092810d080a104494644819cf64c0220acedf19390e2608a8c9c83bb328465a806903ba077c65287ed1795050e27c85010b1903e60a1838901f2095c5b08235045a32dc651852725250e260a1802503950bb67be8c9884f713dc9674143994208ac651823119520bb415c8027003e0064008921d046632dc0128b610a4e050c65983e12262105406a4143994208ac6518233196e14a4657823119520bb415c8c9b05460894652801f04f600648088c9d196202e4250843f0286343c32c42ed994201a41188ca90456328c1198cb716c2149c94282e484f732841188ca900d209ec1748233196e0efc65783c3195a0bf41e28cb30456328c1188ca901720a8c15c8c9b087e050c32c86bf071109ee1198551196d064e23c806916c23c9c13d8e85193602e406683e1081e1044656858d06da064c657843f26021ab435886530dce050c24082a30bce0bb20c9c27b1bf614948cc829e81e708b465186251cf603cc0038231044e328465281931796408427284ff1d9e32b20c9c1910fc64c62098c11501ea1fe4098806481eb0014000803301ea327c324901d0d6a13947678cad09fe064a3c8ccad0f22139c65a4791995a0be41b1835186a21ba635786c71d75))) (q (q (ReplayFast.packedGroup 6 0x107420d8a6b06620d041ee92dd0bc2003423c84b7125624a439d88ff05a20b543e58a7a801b178c1638a990836441c2f18f9f134e0b1c54c8a5306760cc41a0841b07ba178400684170b1a03444fd400d8bc6106452983fd058e2a6420d841d02820f7496e85b90b7a003452e8025053605f419d81cf09be084c97087970eda20ea52ec33106822bb40154a538bc6106c163841d07ba0ffc20c841f153205f41ee85e109c61374109820d1c7e160425a82a121021fcc6fc876d0c0e358c1158d60946b2074515c8fd02d624523d1c52508a917fe29e895512a216945f14141828212dc2ff474785a21cea2ffc5dd09be084c2af444b87ba124c86085b50c02457c0ae844687532a6483f41e5944628d48678a6c828314d42ea85dd145605042108423084a423c0f28a5d14a629c4522831b0b3e44520f2c53514560504212908f0baa108c16385dd129a40fc55c8a430e8e1e8a0a0c535058e17740a088f514860794483894d0a6a253c7d582d10e3a1c9c346869f03ff1f0475041e58a6a232a0a0ca2b07ba10ac0be80eb0a6a423c1cd8427068616bc2ee85c90d6e07fc6758d170c0e3c6c109814119f607945f341ff8bba17241cd85e1075217fc0008f6b042e07fc2ac844b04ea09ea54cc40b1ece3e7a549d0cf129d2a3676e92b8950317748c54a2b858e178c2ee8a2a94ff04ec7dc4a2b8a6a106c515894f14d7124c9b8920b0b6a3d9c2a6907e94a729cc521c54326e128ae20e841f0836106429a894d128628ac23c8f9f0276290c5128a3713ba214a521c5351f561c743468a43259623d2521c535120d28ae29a85d50e763eac39286f31456128c1688ace945714d42ea8aab09462b024fdc58900ba0d1c951818d09bd27be11582a693d3415451546058c0a116a4f1c0d102a1201629a880493bb05ac40749db88ce46fa3b1c36b0ec51c462cd8710871f0e3c66349d3858e34524e8c51924dd076e0ed901681830e74060485786ee215a4d9c6091f2500fe096803e936311dc92d4067805e019a4d3c46f1f4126862e59186932b015c7324993992e2b124c8c59320bd20061b2880093170ef495d498584ae4a624c1c5cd236d25962c78f969247164c8bd487f88e242ca437c5bd24d521b6304923690d7145c4d9430b86020c2c1ff485f984634ea42ec0ad1f0905ee1d78f6a80b3016403e818b0186013c01581f902c20ad40bd8f0c90b3013418183af068d215e01981e500cd211e7c08de4906f11a419191008deb163c33a85c30dea159483e480fa53a3a647d5426f8d0e09ba406c71d0d1a4c82405c2bb22da4872404c1cd203a4712403d0e723763a8a402c46b23690d2e2cd834a9007184423a84ae8ffb475c78c47fb86860d240268e2887db0fb404c47f984a603447b04333866613723fbcda50abd18ee1fe863a8f8b01443e247f587fa03aa3f9c1c9051d1fc66b08d2f022a30ea3f7c15d05d51fae2d185c28fcb06fc5ee47e3834e1c2a3ecc2cb04f11f5e2e782510e251f4e24987cf87ba3eca3e6c6fb1d11097e367859504be1c4a24fd0d7093e42423e0c2231e6118de01d83250c6e020a385c5950e16175c37e86810f811f1e29b81a90df219e43e0d36309a51efe258856520b614ba3ddc0f50b0e4c4a3cfc2d121ea3eac39d8727093e1e7a3d6c2d10f221cea3cfc69f25391cc6728873f0e8a19e4346869f0e623a3a3c8c479093e3e7c09d92f08e97169c16a82490b2a172c36085d70bde38cc34286990d2611ec7df8731a53a3ad495b4719a08e3eaa38bc46722ed1bb623385950e2d1afe78285328d6f0a6435ac42b052d1ace1bf83428d5715542f2467383ca0dd426685aa8ccf162412b8255247d196606d89008ca73a3413380db11dd192612590d88c830f641c9934b07fd18160a5815102be11522ffc5ff0c0a268231dc05122aa0d22302c9930bfe0c6c4cb45ff9322264a2b5caa71cb1154e25b84df09ba014c759452b85ca1802293c6750ad61342280c2c703ea4de48b944f7a6923bf2240c0ad0092024a23fc6110bc911ce2a185b50bfd105623d86ec882314cc10f83bf21410eae23483c907564a2a1e0c02903f10ece0d3827304cd0e861c98f468713109c20e8fd6870b130407a413f80763ff409f435f808a01d21acc67309a5040e08192c486a707d4163821e86a3184470b434b8c2211ca176c5951c350a9657592c51c3a14aa140c5410ed105ce19e817284ff15ac70c427983da0a9a0eec1dd04f2168492b8b3683bb09e40ee872a84f307742cf91bd167109ce82584d483bb07742cf85a10a822cea0f3c40f051d078610d82210bc61eb20eec5a10a8e24f20dec4990215064e0138eb68323036c464418181b6231a0bdc4bf2285028e7db93270a59016e02d80a2826307dc8388f4882530b5491341219c82157a08fc1f50a6503e601584c103ee03d61c9853281e7176c1d840ef821e03ac3cb406986960e8416a82d910bd00fe0218f56800b0e7c21f813f0cb2195c35f8635070a00140414021809a4a8a000c02104d201a4650803f1932000473b8c9f0fea202a010c03f193200845e58121193a045407c80ef194a088c113811f194632a46568cb506de4ccc80a86250f9a326a077c069194200fc64c800101e632a40778ca30fea1fba077c0f3195201a465080ef007e32640108bcb0242327408a80f90322) (ReplayFast.packedGroup 6 0x172c88693850d821a2439f868b11f2242c16892c3256d03be163813b02820fc40068103083610a4077938512aa20341f889550b9628a43478a6081df0f741638f67082e040c214837d083605f409d814107e200342259315054203ac077812719cd112e2e58fab21ea1c749c4805d0f3e16b42258a5a901b172c2ca86890d16242c96588f882070b1c1ee8f67082e178c83f8455020613fc7d747a3919e07fc46847918bc227ea3b7cd371a5a133469a47558f221d2a376c6ed0b46396438e868d0eaa23ec3b7890c8eab1c3c8f088e88ddb234c47385ad11a90e3e166932083ff22f43cf88be82830b1c21183f1058e050400681ff117a0b1c006814103fe177420e8595271223ec47488f311de172c376868910321a0c01188d304920b54723822505d907fe2ee85cf083a07fc8ec88d1118a22fc2c9844b0d121a6439f868b071e008c45d914d045e38120ffc41d084e10ac2ca85cf03fe247c480892f12221cdc41041ff849616542e7918f0d12175c719868b0d3e036c89b881b05a207fa0a0c42702811a3e2258699071f205446888c9071e22fa225c59323361b021c7c2d11cc10e2602e82d1271109d67079012833733d49778d2a8283108c20e85af07ba178c96e82c70bc23ecc989839308f21254223814b0eaa163400884b71e6e41dc108808d1e7a14c202ed19d12010036006842704ea017423c82c707e205040cd42758bba157c10b826d8726438a0cdc8ff125609b4494400d84ea066c00683dd071109d613a805d0bc61254248848302820f7496e892908f21d545404275801a01740cd82c708f20fc40a083dd0bba09d41c4c5e3058e0e3c1c9860500220d2483b82171e3509d6495911f014909b63a388ec833701742f182c704da0fc400681410bc2066c13a83dd072612dc942860484eb24a447f88ed08f209d425a8b271cb21c6c70790cf125509d61ee92851fae18120cdc5e3058e0f740cd802709720e3c1c486048337017424184790eaa178c13683dd25ba178408e84b7256504760d890d080bb112c1ee85e308aa09b41638f9f1ece3f14184805d25ba066c08e8289002609d41ad81cc84eb066c13685bd07ba0b1c2f18f9f1ece3f14225828920fe13fc13a45ad9f1e4b2a13ac5dd0d1d066e225826d07ba0b1c2f18f9f1ece3f142de819b084e41fc2d68275094d066e0cd85e3058e3e7c7b385bd0bba41fc2a0868fa2ce4b12253c5e102860a4a225c2c70bc63e7c75283f187ba178c2f085dd09264dc43d1844a84db0b1c2f185dd04da124c43190c084db00340a082c704da0fc4253864d859a3afa253c5e30bba19340b484a7090612ba253c00d094e24bc00683f10c9a129c49b82c7028209b40b5882111b610ac1fc8934894f193425382c70282003413685d508761a3c98a842b04962554473903f04e2382475a880c8d1f193425383f1058e0504006826d07ba10ec2f1886502d61a3c97c813b08ae11e427b881708561cec472468f858e0504006826d094e092c1f8868f0e3e294440b842b1f562392528c6930e8a1a3c34388799c8e08cc8a64865849610ec46f84f708f23e7c09d876f0d1e393c3438263253e044442f464d858e0504006826d094e0fc42ea83dd0876178c17986990d3a1a3437992f90276296422b8479094a252427b88de894f22ec1638141001a09b425383f911a1129e253842b119d129e2538423119d129e0be800d01d60fc4163814104da0b9c2f18a99059a205414b884e87f3169c16c85e30e76396423c871d1f3e1a3497a43f1858e0504006826d07ba178c1f888d507f2108c48543f98bc600341fc82c7028209b41738a9902fa243416c80eb052e213c40d43f98856242c1638141001a09b42f183dd07e323542d18e590e3a1c6c486868d1c1e0b643878a7f0e1109b62f18a990bba23a42ea826d117a0f741f8842b11f623b446988f905aa4dbc39d43f185ce03ac0be873110f20a6c21383f1150a2b0c5578865262a412467a84a70cfd0fc639888190baa27a46748cf507f20b5435e8a7d094e19fc1318575234a0fc2253c5d50c9a1bcc08c8377094d27a60b588f290f305f41738ce71a1a4c54034816b0d7909b61738423084a0a6c1368a0b14fa2a0c41dc731207d09b645e80eb04921cc46668d0d04da0b544f48ac88e6323bc06d881889ef0b34128873121dd003620e800d0716178c163841b07ba17842ee887909ee124c905844b1ece0c347e244f790f20b1c43e926d0bc2178c006838f10760f7496e84f702e62a640159247023a3a9406a44f78bc60b1c00683dd072613da4fdc143051d21f620f82a090f30a6416385dd10f200342f1839305ce106c1ee934b08aa116c7b1841f080e3d9c0be887d0f2e01a46b38d331ba6318c7638dd490fb429487148798926482c431c5b50c020574295484f9a1a359c0888d32907716f41ee82551cde2a64147400d8836177420e800d02820f7416385e314d6106420f817d10760ffc06b892910c6213c98a8af714ae145c6bd84cf2269213e7d5871d0cf223b47478a2f14a22774427486390f22b645598b2513ba2c8241dc00d0bc60b1c4fd8419083e05f40a085dd083a2a6453583fd06060d1c02382a10f2e213c43c887d10f6218c4e8883a93f70f7427b8605134f4c7c1ff400d883e00323e5c231045a366a006c14114a60cec2ee85e3058e)) (q (ReplayFast.packedGroup 6 0x23ea135c27104d60034163800b26fa23c445e8fad0b9a0f54863920f062a133c7d4819d11ea12c42704271858e09ac474800d00164df413485dd11e623bc20f88191c1205ac3928f9b22ae1bcc16588fb094a16d46c884790a5509ae005800d0b5a47cc2e785a304d6240c45f83d5218e483c7d48e59033a131c258871d120e1b3c7ee84e084d709a42d1800b0b5a396438e858f0bba0b1c006826b0fae12c438d8e0f2716241448181dd25c62432135c0d704d210f413882cb05b209ac20f8473262909ae165847304d510f62d18e590e4a1bcc8f9843d15c22b7c2528fd1121a17162a184791e1d10f62d18e590e4a1bcc38e868d04d216fc20f841b02fa0a6c21e93210e1e351c1658151029e4504008809b1b2201c43cb8868887b47cc4828903087a1292138c2511202107c1388111103516b61668e090e3a1c9c346869f0ad7381427bc22305e113361df8398893f144c4b343f987f21372248c751126d12262c49124889723f428b890687f33e940d884e287e32bb491f428d83ca435a005c4250015079677581dd8c9a243416c88d48033247428b894e8017003416384230842106400c800b03ba079449f81ff126a061447c41e5851a4dfc41d88ee83bb231c46788c5117a23042cf880f0e8e39640b484790e3a1b3c00d831b1006230a0a0c6cf208503be17986990d3619e438f8fa28017006420c8421084600342f185dd0016231c46888cf118a23042da84890c0203bc2e285a121122332077c14105960792005c4230842006420c800d058e178c2ee800b126e23bc49a85b50912180416581dd01de39640f2c7270d3e0bcc0b484ae81df168407741dda0a61684844893280171274005893f104623c40ee818120a5002e231800b107623e2005c185001607fa0c2cd872085002e1258463093a40fc89b80dd01b603642da84890c02207416581410e3a1c9c33c86cf0d3e098400d82f3062e1a3415381850015050673680efa1121dd200cc419084600344818901121622fc40d8463235d0036163814107e2006420c800d01de243448588e9117e206c1258659242d03be2128018801b006421282c70832296409d83f101de00340f283f90e62036c2d68936801b03bc16383f1001a0fe646888bd051b3eac168872715d21a7c1148ea0801b0b1c1f8801914b204ec077800d1ece178c20c842109061784887828d126e11ac7de892a851b3eac90b85ad0e3a15d4123824911de23ac36783f311a60c7c2de908321f223d20f2c82d102a16b440c40ef8282178c1638019083210942108a591ece120c1f883dd12aa03bc2de8fc520fe0a840f241ffa6b220aa0f2c0eb1ece1e4422387f9013601dc3cb882a81df03ac173829b133a20ac6868f671a66213c0898f610a42318a00cc2c70282003400c85b90b7a03bc0f2828d0b96112c1fc81ff0f3e234c47b82d5241e127c288841b11d50fe614682c7001a050400c85bd03ca23a41fc88d488970a34163800d028200642de81e511e60fe446f428d858e0fc44a482c707e22434163843b001a05041f880190b3a16f40f2828d0c9a23ea146c8d1121a23ec47385cf0496483c82986ed1f363ad413841e587e225544a385e3119e242c21d81e511f21d5447240ef803216f42dc859d02820b1c006828d07e203bc2f187a308964e1448588f90e962392225c5cb0896119c7c8444b91de24043d69178851b0b1c47980190b7a0b1c0a0800d07e216742dc80ef128e251446f8d89112d03be4a4895501de040e2e788fa81df234438b89368033050416383f1001a0f742f1801908ae11e4077810312aa44341f888d1129223ec48689370b9e119c38b86c10cf63a5c8c485670e7e06744a9902b1a4e0a32081c0ef0bc6006477e8141058e0fc40068103083e106c2c7894911f62434416891d0b9e1cdc1c9892a82070fc44aa40ef8032050407781031215079647c88cf09ee2392081c1030bc6050400683dd08ae11e499d8efd083e07941c991e283cb172c4a391e720c1040e2f183dd08ae0b1c006814108f244342e593850d121a2c47c890b05a248ec2f78569045e0a9a077c10301de006400685e31dfa43d41c991dc82072414077c5e307ba006422b8479058e0fc42ee80ef02060794511874505a21a7c61982f0820703bc163800d01e31e7c45e40ef8bc6006477e82c701de03c423487ad072623b2078c5e307ba006422b84790e8e0b1c47940ef801a45e200cc2c7001a0f742f192dd027603bc23c8491092a03c4228814b0032040c2c7844b0b961334360873f192e14f454644cd858e00342f184cd119223cc48290cf1d3e4b2a266c3dd08d2133447f805d07fe1d7c18a8907014a026429e8f711211133623384cd117a23144ee841f1029133623483dd0f5a4e2447683ff0ebe0c5447a80a5013214f47b888f68897040c2f083dd058e03bc24a84470b1a12c407883f1001a178c22591db1292119c49b841b07fe1d7c48e8315129e145c3ab444b858e0fc447d82c707e2243416383f111a2173c081858f058e03bc24a844708f204ec1f8800d07ba112c20f931520c22522225c5cf23123a5c33d858f0d121a2c97c86750da21b0439f871d0c9a24dc4a9856b20660a362668a9282070b1c0a083f112aa0b1c0778479027605040068102824f0b2c14641038206107c47c890b119e4bc48f389468207) (ReplayFast.packedGroup 6 0x16fc0c8803d087107060a880d3004e129a01ec0d9037a0034463803d1189037e30f86ec807b043c00580d9032209ac2de800d23ee09c42f185dd07aa22fc46088c9110e125c70588d10e3a1c9c15586cf0db602f400d8315007a0c5c18d80df118618e430981c1248a11020e0c4790c0217f4165853d047e07bc0e08236855703640c8826b0b7a09c42ee861f0b8e1c7434686db1f1a1c1c1c184790c0217f416582ab03da15442998587061a3f1a30fd257093e291c28e896c832306f40c884292171064606c800d118e0364214881501b2002c0de8429032209ac2de800d23ee09c445f816b092e234430f86ec8323296c0c888508c3f0364443826b0a56144c29dc2cf119914ae92b852b0a16144c4b5452ba3f229ba135c0d904d622ea0dec0d904d622ec2f182c7001a002c06b827101b2106c3d883d707fe06f4196852b094f16f44f1814f2282029c0af810b02ba129c1b0452b87ae05cc1ff832d0a56491c1398489210914ae03e807f0f663d1c3da87af092e1ef2139d2470056130484241bd84e2173c06c800b001a47dc2f180d708360b1c13581bd0a5628b45178273146d14ae2f182c7001a002c06b826b04e203640de841b083e173c2c788151182232446588c30a6a1cda139c5170a6a1bd20dec41b0f620f5c1ff92c7068222ec3b3852a81b309ac06b800d058e178c06c8273037a0f5c1ff841b258e0d043b887db11aa14ae1eb9247210a40cc7d28489029e029c0af8361021506f606c8901001a036448183d5001609cc8f982710496173c0de819d09c6349c26f8315121212c42d08990837b003406c890304e6130c138824b04d63a3438c86770cfe1a04486868b0daa1c9c00d8e59062a16840de890884e703641388907111a14640d3928081bb168428985c081b3036421480dc83c309cc74640dd81ba16d4006800b01b2106c8d9827103c2173c2c785dd125e20840b584a30dda19e43608e8d033a132c868893089471bbc34c816b0d1e39820f0c0dd01b209c4125826b001a0f9c06d842910461d2440b90b9102207843ba84a30e3a171c28c82cf104d128e12586790d1a1b3c746801b034e0c540de41e18b42144c72c913d0e3a06740d386cf0c9a209a0ded0750a750376138824b001603740de894881bb003413880dd01b209ac24b878b0f1a239c0f085c71cb216844a982cf23d6253a167c5e115da41d425a928683c309c400680dd092e03642ee87270d3e468c00584292629037612581bd12810366138824b001a14ac0f080d901ba06f61688fab0e3a1c9c346869f054e088c75040dd923a25041ea80dd129e06f428e889e837b1a242e340dd8a2e187c4ed40d9801a09c412580d91226128c89e80dd030f24ec0d3889481bb12dc9c540d983c243f406e80d9001a002c06b82cf083e46cc138824b0b9e09ac1ea86f10b8e44f474b871d033a1a34367801b062a133c37b83170636061c0de92350a7723842ee854d21361f649aa41878b8e1c742c781fb0b421c4c0c386170a7506f600682c70bc6238c3c2894b124e13842c384b909764b6c1dc81bd011e053c244802a8def138c48b46f18946495c2a5c9190a26223a251c5110a3a495c44d41e18a560b3c20f8271001a24b44888497126e078428892571265125e23d874683c314ac2e387270d3e1c94379871d0d1a09c4125913d033a0b3c20f826b11b624443f481e1059613dc15341e18b7a1dec006800b236617743008d91213611e424b84a31dba152c48f808d03c11bb62e387250de61774848868f8ee612922f7c6f30fc114ae167841f001624bc00582cf083e245400691b304e2092c2e78939098e171c74b871d0d9e006c89e8315033a133c2718942898f147444b443d8dd6198c0b742cf84e2173c2c7800d087a14ac4ee816b098e17bc23082cf05e6381c84887350d361a74265871f0de6245c4a784a51cda11e4844894a8bdf244c49d89410a2e424c1658472898f14ac21e8271098e168472c87270d3e0b3c73044c782d643f413580d70b7e002c00685e30bc210e41eb83ff258e0d0426384b50bde1c443be924711b9131e47187850b7a131a2f7c5e307ae0ffc1a092c721fa002c0be800d058e178425a82a125c21c443cb89e30816103c6a38d71087e35b403f8a791af2235a295d0fd04e2092c13580d7001a178c2f08823102e20742f788270a5620843478775096a2044705851d0e3a44f4367819d00360c54270468f8a2239b4344d13d0e3a0674367864da482138a295c5bd0e920f5c29583fe8bdf207428b87a9227910f600591090efe09ac06b85e30bc2237c49787810b7a0f5c1ff843d128614ae1a092c7098f491c25b858c887b002c13889150496145c9b2913c84e3002c16388f3058e0034005937d11d209c420f826b083623ac2ee881902d623c446985bd087a129472486f10dee23dc38f869f1f56398447d82cb0a8e426a21ec47908f623ec3009089059623dc288909084e30b1c45e82c7087a222c00688f107aa002c479937d0a5623ac138831507de1b543928e591f5616842634271858e09c44768f4911ea14d44c14271858e178c2ee938d11ea0ee428c821704e21572295c2c7087a222c00688f107aa002c479937d1c16147438e86cf07de276c18a88f5058e12dc13884e3041a14ba263c8fb24ae23da21ec2c711dd09c629e85432542))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc629a88368ddb14d42598e348daf32242c38fb28da307dc161469d8d3a1b4459f851b16291b4628a850f16251a764cd89b50a1a26e2347c68f192a324c6ff468f9fee1d8c64546899246098c2b785751fa51a162878e02897712ec0c484de8c430b3461a862101b9194e16f89b28c9f0e7c769464da702250a31cc9af12d1187e2ec85568c2701ec885444f889e0ef418745ff858e0af22f7c39f07963a6c04245c5a2864b5a2d4c58d0b3b0f941f1802a8aef047c1df8f988ad7012c0dc455188d2225a29dc5cb0b9e2b22295c12f0fe914161bc834c898f13040f9852e894f0b1c0fa821c856f01f471541e582ba0adc22341dd83ca077447d400d8966069c00644a58b363d12251ce091c22453224bc497113a142c44d44978a1e14644a8405780ae010c9a6448992c225c40d281a7139d0fe62358910865324d42358928862f12f43b5430d865221fa031c031022e018a167d0c91dc64c02155c61108ea157c1da80af038108de304902884370fe45769070841b07d497d41fd8a6e09040d2835883c316142c4850483830ed460b83b0837b06f45918539140906f629b853513f1037e1df909e807b0e4c7b8400d8a1e1352005c2c700131774006800b007a037c00491fb128e06f449a893f11f2107c415816b03821a743798fd1094a17144aa41c182d6398494e82cb08e625520dec009058e00f447c85cf001606f44a8800d23f608dc0e081e1129a227428787e283c3070400482c7007a23e42e7800b001a47ec11b81e1033a19ea0f0c2370b2a002401e800b058e23e42e7800d23f6070433a86d103c10706004803d046e0b1c47c80df037a07044a681fd033a083425b92fb246617fa0fec009007a07044a681fd0daa078601e8009001a193449f41c183fa1b7c004803d037a254416388f9046e12cc29a89290382227418a81a70a1e07820fec00d001200f449f83d5046e0b1c47c824b0b9e06f44a887870f1216542ee86910556253425985350aee24a42d485a511ca25540fe886d08e6084c10d42ab8cfe08dc00482c7007a23e4138c24b04c209ae0ce90d084370b2c1718f3101523b740f6808d043507f625985770b4a40a44aa41c1801a002401e893f0016251c2f185dd07723e1c10b83830aba44cc2a18954830b1694077c47b1cbd0026215826b030a003400585dd058e06f420e91b30b5e037c11b817d03fa09c41b18009126623bc410851502d6018407786791d1e194c0ce81a7211e138c9708c2481df05ac34c84a301dd002611b80df058e10740c2826b03fa09c415588190496002436b868104c206740d390d1104d0026163823701be10740c2826b03fa03ac13882ab0e920f5400483630036276c18a88270b5e003416385dd0b921adc26e83f903821222155c16b00c248e406d864e83fb222c40881fd112509c613882ab207a092c21388ea8557109c4884271884e2072135c0df030a003400581bd083a08dc49e8895085609ac213891284d724b40be80eb104605ac06d91a0830b003400582c7037a037c11b8939083a23cc2ee892f128a0614884802311be0b3444b92ed0d0a1a1c346869b0ad5037e0068903007a09ac06f890a84d700f448582c7046e23a42159127030908de00588c9046e109c46085dd083a231400688c707aa1d943b3826b117e04ec2d791f7085603ac40a816b0b9246944ed83ef11960c5426e83f909121ada135c237037a002c00682c704d622fc21588150b5e109c23c80d3119205ac0be841d01d633643ba88c11a961454443426b846e002c13588c9085620540b588be84d708dc21385af037a002c00682c70856005c0be8d4901a705440a7914101a6009c0538361082d08de01e88ce83df057c0a741bd8bba1e82077c8ef253a24da06fc41d120100f601e80df01de06f40f7888d20ae382a0a0c1410e3907be06f803d01de3a3c3408727037a002c00681ef2366382c81f889283df037c01e80ef1d1e1a0439381bd001607bc26385c683df0f5c06f803d01de3a3c34087270cf206f4004826b001a17747058fab20a6171c736859d0a2e07bc11b8953083e128c4144237840208dc92b894e846f17849698d27096a06c453c888883df11844a09257127906f606f80ef007a002c00685dd037a07bc135823708363a3c33c86991226235c23082711cc2107c40e42718b7a3a3c33f86f305960b4448e860108f2129420f8a34846f00f406f800d001646cc81f80ef04d63a3c34087270bba1dec3bc891111b608dc49882cf12660374449426b9d1e1a043938e08846f3a3c3408727210e1e8449941ef801600348f980df007a07bc20d88fc83df40fc48041bd81be00f4005800d122a106c8d9903f125d06462c78fc881df002c16388f3001a0b1c005937d01be00f407782c7207e23ba077c2c711d20034163800b01be00f42ee88f126fa03bc4f4841f103103be07782cb03224154131859d0b3e19fc2f788fa832315a41248e5911a61c942de86f3094a3f4423c860111f5037e00688c70016232416388bd117e47dc01e85bf092e23442da81bd02fa2054150816b0322037a0dec2c7117a22fc00588c9001a231c443849711a21d943b3803d03de06f438e8e0b0b8e0374460853b0a5506f601e800d037a231a0f7c8bb1c121c740dec6cf2086107c462419199ce036620d80ea807b03643b381bd0016) (ReplayFast.packedGroup 6 0x431c4b8456d8ada0fba4cbc467112d260e233894892d316740a2865c90df25a410c47f9811a0ed23bec4db10c5152e8cd88c48927124c237907e80331d3400c45498676137224fc59d08a91016235889087f3136c2e24381a3ea43d42024019870210841c0841900320e044c1847f0a92265c18a877d07f210947d5871d0d9e127a2a4c019060a184425a854b0abe006483a83011ede1524100886f0f1911fe30885990abe11d4868821308fd0fe63fc83f8932f3d2400c498380320e047a490d100a618442af85bd0b3206cc396928f068a38c41d689658802394c257486b8b3212dc942460182ca126a247c79f0f6a1372202c9650ad21684340826114e90e0630089830b7e006424782010cce16f4150886b0212103c202821b132e1cb42cc82011c6226543cf8380932f080427191c50f3d18064c18019091e41d469382010cce16fc30049838852123a4bec8a90a72243a2a5c4dd1e76137a247c48f0ff2152a4b4d18d043921fe3d69084893f25a443f83f701b6127c3ba48718b1221c24b3c20112cd25ae1af92e109c525a64b485130a3a21ca4b4c8390a2220fa4b3c02b0f6a258619784dc90ff244428e88928f43138c19787a090e3492426f486b90120a3a3fcc51d0a22226a3bec9bb12f9123e2df801920ea349c02984b50b320804247843925a60f5c3eb448f883e006424784b520ea12a45474601896a16ec2cc820120664a1402d887f24c1123e10090751a4e014c19787ad096a16ec2cc8201250a1dac02d90ae85c716dc171848f0c01159e29a92fe803300642b3861f913215ae289894a8acf16fc24b454790d61df443587f9132d14262c3845482170f7424a810a8a07026c04e849a89ff166c1ec858c89f30b7405440198a820062225c00b043d09ee2ec855e803309ec00c42898a8209ee1ad856683c311c4871845501161672093c2190ad6087200cc1e107ae166c2dd81270a7a151c00c80a508f20a2427f8417050a09ea144c1e1024e14f42a380190b7e107c1508ae9059616ec144412783c2107c4388fab0e4e1a7c0f08419024e46b420385bf0542112c0be8503240a0bca093c5bf054216ec27c84790e76102c09344f983c2106428483d70b7613e420b828702fa140c90344f98b3613e43b541e183c211e430f853d0a8e029400c4871a4ae006230fc1e1080e159e25e8e9c8a07112c30385190a3a159c58441e18a824224145844b0b7616fc21c810503c2248c28184030c3e050c123825300323eac38e86790d1a4b140f6927d271223d443890f50996098234dc0411d91078614585bf08720414844844b0b76078414982cb0ab608e4178869b0e3e3eac00c478f8ff63d62145c54123790a26144828b081e1e3a491c58709f2105a284c5bb0a1207840f348e98b3e118423d8e4a90ff161c209924290e3287428b8a248ffb0f643fe486988c624ea3fec59b0ff92196061828e90c71eb42e24851858e4ba23c3d14d1d22497a378c6f112210fe63c383f915dd20ee29e92ac906f0b64971847b0e7e431434682231c0920a640b891a901b11ec12485a30b1e4b8c40690d70e7e132c86148179016245c47588c113a2223a262c3d50989203e2dc82a490171d3448e4709872e14b2345c2d91c1e1a2c384847910164c82406c47b1e49202e09d8f64900b4c6493247bf83da1efa128c2d904a2167c72c871d0e361a3434189ef24511dfe3bf8910891b150c817848c8bfb16d42fe47f98a262c422fec6090bf9035606a817300551fde48a8469121d0ea624983a88e6b088c6cd4685834a439c12087010cde1a1215bc735056d184e39a86128b531cd42d4459d8e6a16722e2c7350b8909ce39a827284371cd410d43f18e6a0fc23fac7350fed1fa639a880a8d7f1cd435f41318e6a04c2333c7350ccd1f9e39a8f3c80431cd401047e18e6a1f9a3edc73526051f6639a938683e31cd40f847d78e6a29e23dec73526f51ed639a8fa48bd71cd42f547b38e6a48923d8c73525451ebe39a92b28f5b1cd492347a98e6a48723d1c73524411e8639a8fb08f3f1cd483847918e6a403a3c6c7351db91e2e39a8f8a8e8f1cd47a040a98e6a02a2015c735005517f62a181f50e8e17f20ccc543072606641d043a98b6a0ea23c3c46b121d1e162a184870e961d8c77d85830b6e48cc7f593108de3119c48a456782d621c2279c46b06461bc42b2856720ba13ca3c0c4cf099244f2395c5430e551dfe2318912898b1f5c262801a891b1cd4304848d22951d1e7a3874724651df628c850b13311d362a1874c8ef7201489d42b38e6a12dc1c9853303ee0acc2ce833f1e910ace39a8393096e14cc0fb931305723934159833f065e4dea07cc33d01f10ae639a931302923ecc1c982b90d7e14c47a0808b21c51de60fa91ef023d1d263a485cb12391dce3fd8e4c855f1cd49bb84b71cae0abc726477188e20e4c07a8f5d08b11d263a487698c12290a157c0f5067e07dc15785a88ecf2bfc92e8b128ecb1cd42ce930500551d8e23684870b0e160422a85250e9503e639a83472626052407c47578b1a1d5639a8f048ea315343b4474b890e3fc23a4c5cd12251d1e25f930a829f0ae40a747358e6a109c87e473785f20c9239ad0fd08361084214877f0f0e42e43bc8467207e1d92398c3691af91c3e236847e8e0f11bc7e646f788760e6237ac5cd25c9)) (q (ReplayFast.packedGroup 6 0x4bdc2df829913722ef43f549b9a20a434450c89bf141e04dc50585cf0b86495c4dc489b8c06226c9c188be913714d430192f71136168c30185350a32409c2b185c3034a0c8c2e789c1146204dc50d489b8a6a180c97b8a0c8c072244301850b0a2e21b644d8289111d180e301840508321542301c8870a6a158c0c883150646035c44988890e0e1fac2e688948acb180c91945638b1e21b42b285632069280e590853914052cb69a388aa80af015c0238706965714dc29a89c4964f22b423588aa832306442b1856f21b52c969a386bc85674ddc15943df8b2e0f7a540c3d9150125a6008896894fb12fc53e444388c6110a06ac3db01a9078604b81e0855f16641574969813e25a2249c5b509251d965818764856301ec15847bd815e1ef24e9c1f513a643aa591c53512552c762358b1c826f07d49ba8ae30066004400a8707163e162409b8fba963f047c2bb8398963b14d48e74b1b8646298a58ac2cb0a7a2142589c42d118121ce25e887296234d1c4684b0fa68e298a584c32309b12c1e9c189e2960b3ed475d4b0380f601fc22c456d8a6a14e4459431b88d60c6c2b6449f8f62127a3f9c1090fe52bfe29e92fc95f74ddc271886b06612be625b853301be4bea500c5cd140115b62c7856d0e3a17042b1922e8adb1b3c2b6418187ee006c0c0882290ff16dc4d9434181fe3442198c341066221fa257c401095d2bde2cc87ae957b07dc22e4ab7957a006c55b4af38a72230a081c5a30b8644140814af181660882577d10511a12b9687985c288230b1c0fa841086db374c6ea836d18c52b8e9ba804d06a505de3a487f71d2d05d60ba81770fcd261e2e689408adb15b436047958f2a261a56fc92b0a7222e256cc1f925f52b567948ad4846f1e3411b4ad58bc63c2c1dc4603897e150c3018f46959f0d348518530826f04ac0a640e9826e03a22fac5f50e1102560258094953f181c6b94a8d834a2a0a376c3230dd9073e25d81ce81e703cc96f8a9e8b07160c5624767951a1d9a566c5911c252b2e2c384bf068e0ffa4d3c3d70836269a564ccd31a0d00ce9ba804906a5000e0198002958f1f9c2974aa786360c7c49247998f322a9a562cea5245a115a430c02b072e1afa384c86100fa1d54384802a8c07182498583991e72180a561c16b11612b0625892909577260c49b4ab9a37224da1c7c38f157238121d4c46f08360ea235ec8ad08c622ba166c3150c8106b616686bd035927de29a853713ed2ae60f6813b0f752ace4858aab82d6251a553cb250a72281a4f3c5cb0b9a2cf23a1c74313cd26865698b1913422a52398cc1d1aee0dcc3984aa388f214f436b42bd857a0bac550c2bd02ba0b0a43bc34d1e2a14b20cdc19b10ee2fba2d3c0290b4d2a7e84b802a95374a942058f6486d330641b48d6887bf0f7c8814a9984ea1b321e0c4bf078229f2166cac315ca0b3454d45a7897e4a42137c5a70bda09bc3a04a8fa6e60862546ca8d151e2cc2521ca4312692a4e2e58102951f0c6c18f8b22951b0c7418f8b1c950b119c410436986d235aa541c59122dd28be5178c189503009c23783970c0929fe21785c494fb0e442994a7b877a14c253cc3951ed129c691185c094db10242c64005817a0012535cd8106da35fa0cdc19b022e045466b4a618a2a227252ec34d21463eda529c8251056208c474882c94a312f43884349804e0d2243bd2ef180521ce2a08805258913a64398c3a89cf139c27484eb1bd1139e6d584e71b6921ce6d5836d1b5d2186297853100fe1d5242dc83910e621d4430885b1b1221da51acec71b5d28be5178d6e908f44144d5468f806200bc00041bb83761a3a24ac49514a11d764238a350eba31aa528cc6f1bda0db46f34a4388c624fa51ace0106ca3192517c3731ad128a60e6828e943b19ac0f5487f8f6a21fa4d8c46908ca24e24b0c8c708c623123a5c5b70e9521a6434893090db1704293c71d0e3e1be429344c58d9e13122b8c57107e903f600580fd043f01f403c821e81fb002c43680fd0f1a4d740544959a12a30ea491c8c308ca231a243c4870b19219e0d391948fd33a8c08b81ea8ef3484445c4659a24e1964433469d92b2071c0d289c08c43467c46045818b02248a2a3c5470d3916862d0862084ff158c13f44878b0a121a0a7c15d029d182e163877885c7182c17144b9897225821edc3db13611046208852e8a4f164429347d98b1e4cea381c5cb0e050ac615887e886b314dc1ac441588c210523dec0790fb104c603e813084ff174413f464188e2190222ec45d0f7919ee2e7867a83e34d140f847b3a43e1eca50ac907104e05ac4a149fba1f623224fcc6111f39121e2c58487262108560e58996812b085404a49ef81ae1c1a4f4c93308ce25124f1c8c508d6230a4eec4292549276e19b84e28e5f0574397449989323c3a4e8c42902f91e4e0a3879308b2162c15f4793828e116a3bbc7770f25273e122855e93772c7c58d8465165503f617080fc9373168c50a498d8a1614644c649af926e11ac49549a5920211ac47f499da34e236a2a8c5511121266e498846b1249128e70487270d3e128c8cb925e880b101444949978b7241aa318c9970c6226924ccc0ad0439121e24381e5216106ee0dd8c8118fa0dc46434495a52e31ac1b78de4888f0f5c237845508b613fc24a844692f7167c2f6497192f6) (ReplayFast.packedGroup 6 0x15f4081428d801646cc2df9105051a14240ee90930ac6294c21484d08ac73a4c393869f21ae1284179428d9206241423d828c898b23441c5833d21e6170438e871b1c1e2afc32085510b22299452d8a11098a288a2a8c1dd11764b8c46344d18986205c749871d0d9e1344749871d0d9e46cc882800b0a1223a446e85ad0b9d142674987270d3e1c74367867924e209843c0819d0a122ada268c90324a223a4570438b867a05dc14d815f872611c41ee838b1dfa3ecc0af83b5011a17aa1a0d14d154643ba104c6110a824b142ae804104120d4219ec17705360aae0058351008243c2108c1f505790516822861108ea0e4c2bd8e4d076a01340468217042215743dd86bf028a1f9a14dc74d0c3205dc1a082ab0536170438e84c3067a1a2c23b80a107b2106c7d985b708f212fc86b857901f2393219ec5cb08ee1be429b920d238e47dc05083d909a2393498985b7067a05243aa434185560a6c0bb85510682393418a88b90a6e2c3c4c185628aa30aac14d817709861544329868b9146229c45888af1142197616a880c8ca711c41c98aeb076a070473f80af0b7e0a640da81d103aa2212301c4790dad15462e58537241a1902155c59f0b46180c879429b883205dc32982ab05360d0655c85c10e3a22e49a391c70b9a29a214dc5bf02ee0aac2e58e930aa21c748e38435053603ac1a046538ca605dc30884c30e92170438e871b0e4e383c34f865d0efe471c4ea89f30f0e279232ec3931c9a1fec25f83e30b6e2472329c177055617042a886530e3a44142e586cf238e46f4878853d0472444423c880302d245443a146539572170438e88b90a6e4d1c83c8a628c83152c57246198c32234230fc47101420ae22bec5c10e3a164447d893711ce13144a0457b88e20e4c72b857d0af6115432e8c8902be1fe43f344d188ee0f641c986410c0a0c540128ac109a118669a388b88c074d1c4ec45d3a67a2bfc83942b98726047c30585870571173e478925111dd049e263812685570e4c15545b799123ecc2b6c53d25051546592896082ef180c0bb85510a3215963a6889e8aa3154404c819d26cd15460bb84878e9a23420bbc1770a32145c29a8099033a3a2c4364405870641ca0bbc099033a14d4749871d0df2136418e85e7241240943f588c1085a476204cd0d1013205dc492431b858e121213cc745229905de0bb827906350fb62e68e968637026486891df0e9a43d44a741778832101413c83ed090e0264868801912620c6c2148176890f09e486880991336232c470920f21ea17344a7876912750fb6212840484f343441f684870ada002c00c90d10132232c2e3871d0e4e1a3434f855111ea092c284894f08e61da416582790ac9154612984648a13395489f8ea0890f0fb404c90d10ada002c24388e11c121c74393868d0d3e4d3c47a82810c3d12362898898890f002c47085c70e3a1c9c346869f269e23d46e881f508ca08e42c4925f2466253a242cdd1090a01043874405813243444cd8404890b12149ba8589002a2c7a202c8cb104e46bc49843eda1a20264483414182823a4a0c8c32307e902661f681910d16026400c8486832306442024487826e12321f6c0990d160fb449585b70ca60fb4202c0990d16006447f892b11da230c2db89b30b8e0b2c38e8bd70d1a1f021f6c3ed232210121f6c0990d16006424389e3134a4d1c59385510a1226bc2ea801911da247c845874b0a9a249c1f690b68aa3094c24245099d261c6c707859f0ba6163c476891f049639a43df83eb0c31121e04c868b00324344202848704a61214246cb2d118512161a993751f763e546e887bd002205740a693390aee12141ca8508890f006424385cf11d9121e2438b2305c716dc171848c890f1cac3cc440581321a2c00c859f220a14dc0c88253080911967ca8e671ba1101647f88ab1f2a374416582390c390646345801901323a4c393869f11fe23b44618ea10446395204cc4870d16026416f887e81331a2c24382530a6a00640c88465080a15449a387630132094c09b88af116a16ec25e84fe8ec71a2c00c934708d20c7409b88b1085a22a22a8c535003223448ec89231d261c7437c85510132134446684b10b7613fa2a8c31d16251016583840483231a2c24380190aa21d8c34580190a6a04dc2b183150322035c3839347220a280474b47638a6a2bba2a8c68b00321fac00c8535220a4bdc2b183231355121e29a868b111a4bdc3c2884708ca10142a885b7112a166c1ec8763090d211e29a888d25ee1a2c00c85630646224c42385cf8b9e3a5a423c0190ac60c540c880d70e0e4bdc74b85cd13011e16446868b003214d43c2920925ee211c235889b1116236429a92f711161a2c00c90d10b8e1c7438d86f91c1e134490187bf9caa0b443df48d9862a10648ed89b113de39a244dc9af11de167c72a82d104461872423c53525ee00642b18191062a035c4238707157e3a5a423c5350032158c1918846911b1a2c00c8785110e1d3445e88d11d261c9c34f823f1d411fae29a89e3220a2c6c2b14785911a14d497b88be8d171a2c301c6030a3223642d185c10e3a19e443388c28d17180c29a92f70fd61a2c8ec878512451a2e3f585350c06226c97b8519160e248c45d88d11d260b5438d87270d161a7c45e9227026e22823f5c5350c0614642b18323204e))) (q (q (ReplayFast.packedGroup 6 0x25483a84b500a61f5c73b854124c907c64f08539156903260d881af005502568688107089a166404a8213040e0b1204ad0d1020e02547648f89029502560f890d1203a0254083844d08a615642398f2f228e01fc2cc917f028e42343a78395096e3d243f6858d1fae014c729813101920e0421482970b620a821c0c5550f2e0d8c1c0862d0d96184c3478ebb1ac208c46b340c99e920d8c25b807f0b321a2c0878505024a27742aa83810c5a1b2c309868f1d7603246b5468f9b6208c46eb46138f9637522aac7cb18c50e06347806483e343440ce8107089a114c2ac84731e5e451c03f859923ae15543d4917f03e21ed401584dd25e616340c58761159e0e042d7887d0929178e5358c2487031fdc3a4897d070216bc48d4555a1a2155410982c88aab43448068107089a1664162c6ab25f5041e25b84df096e041c2ee85e3058a3e7a224cc631b4e077c6ec4167a07624da083c4490aaa0efc99f8fd70ab20b1403f861307e21e3408389d102cd184e2248555228e4cfc7eb84dd00a61e8c23982451ca63b240598f8900a601fc2cc861308521a2e3d7810c8c271f5403f84290f5e0a5c3cb80691022205440c88132536206a224d147096e3d2429780530f464032162c451089243442ab87590a52084c162429b88da114414d91168ab318442ab8525077e137484f85290ab210847eb45598c22155c1df855f00fe156405a87f50c263d922acc6110abe137c2cc870f042611b488b8451058b0b243a782c485b340342ac4177853a1db43cb885b1086210441a883f1066144416c81770e190e2e2c68e3101a21f6a0e3c38b038e28dc0d189ea8bf30064813452393ee280a28fd0a30aad13f625b833284230b1c2cc82b9096e08340fa911314fa1ecc3d48fbb0256084470685f88467165462a41d385ce19046b340cf8e3a1c6c36d8e0f0ba503266b9836f0032434426182331aca0324291851f03be139480e8d608193074c6b9836f00be14a46b18f4921a2014c10083030f5a2e5434a862d0456358480e84fd206619a465c932309761f8406780c90f2d08ce0e985290446358a0e9cf491f6e434497d818b00a612dc6b98201172a1a2c97d8d75096e20140e982328d170c0c43142338466358232ec39d1dad194e1b283cc8c8325cc4ba434980220d2230ccf0b15e201da2f5ccf11842044c69441938326039c3d688648b9f006438645ad8b5a1e7a2e2caed005606c43d045b78b7a1eb43f9802a8b5b0734251457d933221ba251c5bd094515ee1c9928e8af3095c8914567a0162b1a2b1cfcb1f6d15461ec859b23ae484a2a7c4b723d9146625b8c888a2f137426f80530b891426197833f0f5913b63f3855689a326f42878b42898b16442b3438f871e22c21c8c391105e069c42244a384ae4b6224cc19307b5015e2cd805688cb164423586ec886b14dc21a444384a63e5221ac1a915050ede12982df1f290e460d48830871f119c456438b89861a7219ec6a30e6d0cd69aa85330a9e0c3a196c47714fa0cb41c8820f076d0c3654288248563162c2e2429b816a184a146c3930ee50a2e1c8802a84bf00a488c42518a6e2a320bbcdf509da36f2081c74d04a2097c2a08281237a0a240bb84bd1912040c28b828b11ae230448e89130cba2452145c749145a2a1c4f291f31fa9097e12881030a32142c1008177131a0a2c1468979119a097c4a9893d0cba2512146c47107260ae41868e4d076a070419a9263015e1ea478d8abd05790a2e081850b0a2e2462128c74d04a1097e21684351a86128c248425184be040c14685170986205c128817684f30e3c13c8c8884a3142c14d82510512254c49e88f7121220dc4a242518a160a2c4a9825111ed0a6e285839315d6254c2518908851b142c28b84c3102e0a24471425f8206145c28584c304be205a13cc6930a7a09e212fc289119908de1c68530835b0b1c0fa8dd106a629f403c808f0f521ecc8b187bc820705dc14d8103205e18240d682c703ea274c7a382e1071a08da0d6c103024f18242a1847309320b92081c29b02ee130c19e838b0206166c23b8127035a0a0491185c10e36383c14682cb04be0ac430e82391ba2067481188dd11ce061447142b185360cf41c58103098605dc09381ad04be166c23b828d05960a0491185c10e3a19e41588a9110ce263a158d0d708f6240a12fc1770b3611dc14682cb0502488c2e0871d0cf2097c30e82391ba2067481188de851b07d453e82c710a23e5416086ab0561097e5448867131106b619e838b020606b44a4890d03ba424c20f882c835b06b412f81dd21ae424c23d841f1045097e749871b1c1e077448192e311a906b674987270d3e06b4386890504520bc2093d0f30b821c6c3938e0f024e43cc2e0871b1c1e23242a888d082070e2c19e829b02ee130c08182c703ea0a048288a7d2446170438d87271c1e1a7c146825f11ce408c486819d06a6119404787a884bf488c2e0871b1c1e0b1c262825f0e36383c221892d2402236a221c71b1c1e1c7436d84d108f60f5422185890ba5134646e893d0a7e453212fd1b3220a172c2e0871d2366237c49c8945125e408c25983d5099e097a262c903120a11ec99e8b1521ad0a36261812791a21a7c0fa82c7117e049c45d9201118d049e508914d24be14f411c812682070cf41c591b30536131414688e70b46) (ReplayFast.packedGroup 6 0x26c04e878b19760bf46d7839f061a1f7a001cdaf1b620c3402c8dab000632ec0ca8d61016202d461d8da3005e02dc6d6839f0bde08ec85340b7816e06de05a8da30a521cd20cac0b7061a030461d80b31b46088c6cd83590d8e1abc29493011b5903066d7830d013a030436386e507960e6c1cf83a71b5a36a40ca909e8183017c0b4830d1b5e1abc3149323021e1fc408b8d030186078c73a8da8816f36d41148da3016a35841868daf1d761b1c36180c10dc214fc05b40c1861a1abc1aa400380b236ac1578dad015630ec6d780c1000636a2060c65d0d8a1ae40604003815e368c39a804d1b5a02bc0558daf0566000c107928f036d000e61d81d500063612159c2fd061a34f20a7c5291b6901666d880591b5a053c65d82af815e0aba0a7cdb100b236b40a78c3b01660abe0ed8da2829f01646d681db1b4602d40a741db8452088c1598db4829f01646d68daf061a053c312862d0dc21b2c354414f80be0c340a74059861a0d6436386c50c521ae431180591b4602bc05a80b3197630ec0a7c389264501661868daf1752089c11482231b4e36d46cd805919760e7c85f8d850316053c6d4805300c630ec0ed82ae829f3d6c21d843f029e353a0edc09d012e0c041bd802b06c238ec27a927480c7076c03340599b3608e41868daf175202ac0568c3b1ac236cc3b6933310ae018c08787f11b0a340c10780588713103c3f84359861a0f446d7430d86c636bc04e809717520c346d9837706e230ec6d480b3008e0c046d183610806089c11482231b4e36d46cd84f509f60ad43eb82271b4e153473c430d9b5e36ac1b58db285e336a41ba8db2856714a46cd42af9e66340a13ccd6118761fc408b8f0d1a0508168dd90e683e7068c95e41eba0da439a0ebc019268d04a62d8927280bb075c102864d02064e1402e853d21ed017602e81eb1576075c4ce914d02520e3c00581d7040a193408181f3270904a63a2869f03d62aec0eb899d025218c2102c1eb1576075c4ce91912366017425b827905664e220f9c45f1fb507ae8c887d32365075e22f81d71fb64e1400c81eb071e07cc55d9219055d07ce22f81d71fb64e1400c8e930b3e1c6c70781f308f2397c1c4845f03ae3f6c9c2801903d60e3c10282af8c9a4d1c2a54205a3660acc8c841f3a366464422f81d71fb64e141c98fb30dae161c1f1853d0a661dc42e78389076a0ec40fb804d08b907ae0f9864d08be075c7ed938503d6152a0f9d1b32322117c0eb8fdb270a006421b921915763a4c38d8e0f1c9a12dc07a81f31f820cfc2ce41eba70618c20ebc54b05e201740eb89e923220e6c3188241034607ac32684b30a1e439c1ac87010d024854133824f0bc107ae0eb89e900ba18c40d1824123224e343788515040a19ac38e81eb01ba01849c28fe1052a0c32102c1d713d218c402e9191271a1bc428a81a3048207ec16485dd073646cc2ea86710cf2081490a8267049e178439380dd270a16c415745e184821a7c3378ea303d6045c5f584670039075e02e81d705e3002c1c741d78c6207ec2ea854b0592178432681b525ee178c9c2846703ae146c213891483af119c2a585d525ee4e140d182410b761f1c335869903d607a4178805f037e0b2c874829501d644240eb45e383f6178c16445e183f60b2412985e1236612d484145e38a96068c12981fb125e152c2f085dd2366175484184b50c9a06d497b89350046109c0be8a850de205ac6af4593804e4c7c38383988afb188448841d799fa2fbc0eb8d088ae30e341da4135826a05f22b0d0cb131614c2239c58908e60ad491945598b261a222aac14910c1099613291850cfe135c36a85708aa70064081450b8bc6142c1b7836b1841142e6be8377183d140e281933481e700ac39980f28a07140c4eb91ff1399140e4da89d71409114e8718e290a05104625b81f509c6104407a8ae2872b092416a924e8703071490882411d29084e33c86cf04250b160e28e952421084e1318575238107c62a992fa83bb0b442858e55045e1c320e9c2cb088505de00c920c829716442ca8a44820f292c7468aae819716142c5875d04ee105a062c97d220a247204ac2c703ea3d0a037d14700de0e647a490d1013a0efc57c90bb0ab501be04a855b0a4a137c2a0901d012a157c3068f1b0ab6149426e8107066e451c294806f018a137c02987b30a7a156423980cb0afa087414c9095083e1db430381d281973d9423c819d03ba052c2f8873f0e8a1a7c57486790196496451c40cba3c619e454982f302ee1b042b080ca82ef2aac0f88e8d083e21520a5d1db11a223ec56f867a820f11cc04a855b228e14a42af860d0a4a137426f8f1b00a61ecc06283450532041c1bf876d0c81041e6e482251b4d032e4aa88cf11f22f8c48540c580fe02542ad852509be1374029914715ed01be04a855b0a4a137c26e859908a60e2c2c290830ab20254037855b228e11cc29284df09ba3f5c294841f02fa0ff41af8f1b09be137402987b30abe18347b3855b0a822b3c0bb406f812a156c8a384730abe149426f84dd0ab23cbc2948f1b00a61ecc2ed806f018a032c26f8f1b020e15f47c4410789be13742af860d1e363e2414c821d21fe3dac083406fa5e6157c30684df09ba0a647b089dd00a61f540a590ff013601bc083c7970eda204204ad14700fe1664083845321a2)) (q (ReplayFast.packedGroup 6 0x191c07b40ab9fb232ec06083031b56000c0238071068a0e6c01a8d03005e048c6978f33015618ba060c303006a340c1b184e9008e05ec7118f29083e0d1465d8d6102460e6c79986651a5d02062038db10182387421d8daf006a340c0178003081e34bc42f83c902020202060c36300060e6c1d78cbb020234bc3ad80c0820300d4681802f1a76190c3118f3281ab34ec697408786fa04cc03b406b9eda3b0432e4063805e0d8c1bd8c3b1b66030c363862900d6018c9344035806a109404340c387360f2a060c40f09d102e61e280a8815739ec740834f000e03da01fc02f26461f0c3154035806a10a401f40638cd21e0a01fc03f01d500d601a803f227100d60318da9007e10e4710812d1ac230ec0558034816f040c48d40ab807e10e40968c3b00c60bc201ac035005e019431686cb1b5e02dc75d8db080c7018c01f87d481033e1465d4063818634bc01f834900c636ac04084391c4204b46b08a35187502060178003175210ac2d78f4d24ea30ec26d8db30f060dbc41c406380a200fc5d487390faa031c03184b5225d018e1808a5c8077078c01d83a7067900fe20d8daf007e107420f8062807f107c6d783fd1b5200fc1f3802f00063d3461d80351eda18943138e810d4a1cdc1928dab000e103c07b8d2e807f000c1b283731b5600fc61d406387fa36a406b802f07460e9c1d28cbb214a30ec1b9884d221e21d2017cdaf021e000c0178d61010205e4031810f1e1600bc6b081551a5e043c61d81131a06021e20c80ea810300bc7618d6080c7021c0408d2f00c636a461d81131a060ff4080408780c636a408780030b6502060178d6102aa043c001817880cf1ee40414063821e000c031836306e601dc61d406399760e9c1e686c50c463caa02fc64b023100be0878003005e30ec02f8d2f02221c84681405f9b66043c0178c3b1b5e103c794840b1b5636a46d883670dd2078a02ccf0b197500be0b4805f0fe2103c02f8169022e340c3f880c3021e36ac07583e707fa36a483782f901ce012465d8637074e36ba001c0970136000c2c280671ac200bc65d80ab18760164087811704f2340c024819280b300bc65d80ab187602bc6d180631b62019c6b08daf061a088c6cd8059041e075403586150c5901660178cbb015e368c001819703f20ad40db402f80c636c40338d611b5e1284186805907961b1436486230cc205c40b78083021e00e40178d85187639046d1823d010d01666d783a71b5201646d7809d07360e7c84f8dac80cf02c405a876d000602040c6809b013a1e2c65d80b1187602d46d18daf061a019c31382270452088c3118da71b6a366c15a81f90a5207ec3278dac8103026c04e878b197602c461d80b51b4636bc18681d51b0a019c10186270452088c3118db51b36193c2948dac80b310ec031830d01aa32ec05c8d61016202d461d8da3018201646d5840f1a5e02049968d4f032a06de1138da6810300bc32a86570c5218d4033823b010106560f28002819b103c69740c19b5e0c340318db108fa1b9c36483d08173035465d8daf00c636c4001830d013605a425080c11b4e033469781951b5211f437286eb0c8a198c8e5816f1a0602e43f84195874e48ac79540c180c636c46d784a102d2035465d819502de05c41778da3016630ec3f8840f018236aa0cac0631b6236bc1868b0481ab36bc0318db10006026c05780ad1b46358425080d5019a369c17781710cb61b8423e40cd819a0a0c086847d021e10f206acdaf00c636c40568d61094202ac3f8816f0cbe18a406a40b986fe04b484040639b5e02e46d4819500c630ec7b686251cf6078c08d4195832a018e08d80b91b5202ac65d803b1b5e0e9c0f186ad0c46018a0cac40b017236a46d784071b56027404d87f10f1632ec1d383888237101c6d540d598760c34991806b197602bc3b640b9800636bc05c8407081636ac697811b032a30ec855864701a90656001809b0166368c11482231b6a366c2fd82b505d1046e0878f29021e000c61d81131a06031c73a40d59de607946a740b99b4e025c04e80b91ac21e4406a40b99b4e02e408d8c3a817336bc05bc407036e36aa031c0ab010632ea001c003032a36ac1578cbb00c602dc6d480b30ab636bc1d3811b1b4e0c3405c90cb093a04fe1ac83ca823702cc06ac2271b4502e66d783a705f20c3421d80b91a9e11441678dac817336bc1d3830d027e18dc05c80bd07ce046c68140b780c602cc6d182af197636bc05b839f03b636b205bc0630166368c1578cbb1b5e0c3405b8d850f7242fa05bc06300060c3404e809b012e2ea41bf80470812102c20092950e6626542c684db0e9a3cdc1a387c50832035420e849b029220a2031c2af197606546d58003013a025c61d82b31ac21e446d180b700c50c5e18b8632871336bc32983598d8e0c5e35781e2816f0e6c00182af197636bc1cf8dad089e025c04e81951b560acc6b087911b462ea4204858d0a4a02da159cc3b036e36ba157cdaf000606546d580ab187602b46b081b788163b1c6974195880e000e6d7809d013636c400184a11ac202c43c580b5187632ec6d1819500c70c346d78ff900c5065600180591b56026c04e8daf1b6212846b0878b19762ea41cf83a71b5a36a418b850480b336bc6d884a11ac202d402c8dad036e156a05bc2291b6901666d784a11ac2) (ReplayFast.packedGroup 6 0x19440741638b86476404391f682ab12dc93c8311073202740538566829f01f4208413f8972171209ec1a704821f1c50e411b8532000a08cc2a11451044e32c88be82030cdc7a4406ba0ee0f64383806b262503de23a8f9c81e70f6418240df82222fea057c611246d02a695584de812316946304081a1e203cc72990f1096e1844040859908ea179405482170cd202bc270833f012102a6040880308ea4ddc2b880df091602a2079c47f0101037e040818321e2090c040832f067e12dc2cc84750c2217949bb80df0f520b22070c5390ce9020625b808101c243c4079846d14b229e414d40f3a6ee1844079809d014e13b2079d1470731038608f928e81bf184488b84af14d903569539306810312dc26e84b709be108425b80d5090610641ee808081ab184457c900d0abd030e16c92fa81434abc82c408b8b7a0a42043ce4d010e01341364087810e184423886090142176404580c303ee167498981490576102407940cd8f5e498a061c471010e184430480a10bba0e4c04586d70f2607dc0f087e6818316648b540ab937e258c4ab81a912ed023624489b7140e068c5394035872200d2045c471072640b43dd8385074214cc2988555028e161c3f384550116114a043c39321c6021c2388ecb0381021e23882c7010e0e4c3c980ab0bca010406082210432023415b855c81830e4c23882c7015617943ac80870182083c87140c1808215fc1639051043a17fc04687470ab902ae30886090c3d021e2388b030571020623684551f663f5a03ec4b7023e06bc0d89379072e00aa03dc3d5019d01ae024915a80cb01bc1f28ac480c711d48a9405986be1862025c2d10b9d00fe7f287010d0209842b7870a806b212442981a3107900c60188003009600fc01a8059045632f201ac0350062000c2138997003225442759377005e16f40ef8c670cce079a02cc031005e000c02c822b189d016601a801909860d8c2d540358062000c01f8034809700c48689377094616f42cc804b0f6a0fc439687ad18ba0a3a01fc031132e43449bb818b0b5a3d2201ac22b1b8900c6868836303122024272835b042a09a4018807b00fa01fc1008dc51bd6379c6ab93250d62191c38a8d37050e08b46ec40318b32202425a90d103120854942879f20e900be1bf8f48800f2a946ec40039b5e00fc066802f000630ec6d98377006a340c018806502c61892001c03f000e35840018086807f01646d580071ac200fc6d680351a0600bc0358e2700c501ae0038d6100b20554001849d1c5e36bc61d84e9000e358401f8dad006a340c017803100d601946d4862d0d960f2c1cd839f10ba32ea02cc08100b200fc6d68dab01564c0406086430d72432421d80c31b6210fc6a780071ac2054c1b185210299030e0038d6102b2000c255817e818334bc01a8d03005e34ea055c03f1b5a0bf43ee86ac810336ac01f8dad006a340c0178063987600c4274808080b336bc1cd803f1b5a001c6b0839f073a32ec42e8da8800f000c0038cbb015636a402c839b1f0901660608d2f00b2103c0318007197636ac06184e902464292061c03f1b5a0bf431e405980b236bc25086c7079d030601a8d0300b236bc25083cf04161b1a055c063000e32ec02c8daf094200fc6d6802f00d62562031c0591b5e128401f8dad005e02ac6d580631b5201ac1be8c3a80c702ac6d58007197601646d784a10006018c7c240ab86c6001c65d80591b5e128401f8dad00060bf40608da9069e1abc05540c1807e36b417e80591b5e12841ce83cb0c7a1b1a055c6c701863e1202ccdb1080e02ac02c800709d2425465d40599b62101c6d5803f1b5a00d402c8d028157101c6d5803f1b5a00d4681836300b3102c98080df1a5d00fe01f8007197500fe06a8daf00b2358401f8db109420e6c0558f00807f046c01f80c100fe000c05481651b4e08d40a787ca807f03546d7803f1b520d9402c8d61073636c4250813e818336bc02c8d61005e0ef46d880c1094205ba06fce39239503566d7803f1b5200bc7b58c3b1eda02ac31240c18156196a02ccdaf007e36a401780ab0c4a3db461d813300b102ae01f8da91cf63a040f180ab1b5501660038058807f001c01f8cba817b02f46098f0681033b9c0324067862e3caa003cdaf006a340c01b8081018236ac0338da91c463ca40038d61024636b4697839f23963ddc04140c1806a340c01b802f06fa103c69780ab0176190c311861b1e56020c0708da907360f9c0238f1e80cf0e9c1b28066810336bc01a8d03006e00bc61d8f531b5202047a8839f000e36b2040cdaf005e30ec7a98da909d202046d68fff0c661914055c0351a0600bc20780d4807f000c4e5400780fe00bc00180ab06c60de41bf8dab187636bc6d993230c4a39ec1a78355000e139c07b83bf1a5e102c6d8803f1de23582055c303006a340c01780ab0102103c6978d3b0c86191c311862b264630ec0238f29083e373479940ab9b5e030461d80ab083e3ca2060c0c11b5600d46818037005e42ac032863f0cae18943138e7b0c460d3c00381011a9e33b484e80831d5604f41f3843b073607ec15192310686037c56c403f894200fa080cdab018200bc01a8d03006e01943128e7b069e001c07b8d2f02b601fc0018101077e02a2080cdab005e00d4681803700ca189473d835509ce36ca07bc02f2156)))) (q (q (q (ReplayFast.packedGroup 6 0x106c0078b93083200ec48b87f7006e040c29a89a08077106c65c81fb1ade00ec6b588011ad2107c31d403b9ade00ec6b483711ae500ee18091e8806f245c0818af4800b003c20c841f053e05f40388ce7009a32e40028d6b007635b417e803703f635bc1cf80850c5e1a841c3403b801e106420f807102fa0a7c02680051ad632e420d83e7008e4c7c01d4047801e106c05c841900d2107c038817d053e01340028d6b19720f9c023803b9ad200ec6b740479e3a1ec484f8047014e02546bc882880d30e0c20c841f00e20a7c0be846f15361c1c4d383151e3a1ec43ed804701321e5c48d8883110221ec29a83aa800b106420f817d0172106c00783d703f6166c207840d080e00141dd8e1d069a164c52884bd0e0e3d9478e838b15c60972002cd6d1a4a339c05d8cb9006e00146b7839f010a18cc3228d3b01f601a43f7884e80d30b6c1698adc800b339c6b78d711972351c0028d6c809b3dac05c841b001e013406b848100d2107c1fe841900e228bc48b810301a501a60078068809b003c0268069883e0a7a026c4190172106c007841f1ed605f40268071145e02dc48b404d82fa3dac03c931f1e3a01347c288590056026c9318307060204343cb881d06da047c03440d3903a2b4c58c8b0d152a0e5452440cb959217aa05cc00f00ae049a03fc29f02fa35cc038c1c90206285202bc00b0b36015c23b8dce80af1d4420d800f0bfa107c54d849280ab1da42fe812680a3003c0814021a3aa06e2008c419083e05f2007c41f0022095c007802101cd011603f828a8043003c0288049004211dc1dc4021883a003c027809900a20124072841900860a840be81c91aba35a465c8c190ce635ca007c01104ae095412985890b7a002c1eb841900e2003c00a8173008a0154223841d0e0e107c02b91d708360084203809904423d949a881c90542246c6b98c1906ee35ba02ac045002216241eb807102e6387429683c3002a16f420d82a506c1011600880710b120f5c0b9801508321074071810900aa081c029804507fe106c2ed80b9260e0e6205cc19d0b12094c296853d03761d3448d80192636034a02ac0110b1201c400a83d702e6038c20e841f001e106404c805501123dac026841b1236032c29685bd0eba09dc20b80b903921cc2065d30b0195042629784cd0a650156038841f0016088408483fb08360bdc02a4109883e10640be807107ae0ffc0238419083e05cc04c841d0836246c0e4850a81c700441298071001e095c12a85890b7a002c237844702161c1c53c91d700421e3411040718022095412b800b01c6087c01581090602107420f841b07b6106404c817d1236072428590a515e201c2084c01104aa095c00580e3043e00ac20d83db15f6106420f841d01322a3c48d807502fa0a840e4810906ba0da2071c0110b1210bc008858904aa095c20c825300560cb40718a810232101c18983bd029a1d34300806e81a7034c48d414d84aa06e208cc01104aa095c08c40e38022095412b80e302330cc40dc40e38022038c141825504ae00ac1968589081e0c4c03781b8820f098446540e38022095412b802b0b1216f41eb841706120c2c29985db02e1034e2e391110e3a19e408340118b7a002c8428a51098212fc071841908360a1c06992bf1f760edc0fa844315422b3c008802b023244a2008c01123ae0532069c287083a106c20f80e30832421425b8a5101a611dc1fd817d031e011415085471a22378c6378d73022e285440e831d103d034e143841b01c6106484284bf096e130452885bd00160f5c1ff805303260a3c069857920a200aa143c41d083e29442de800b07ae166c10f828701b21d5a147c7d302bd0a1e20e841b083e038c20c908514a2002c1eb8173050e05f430c80991236072425f828f159e1cc2147c4b702110a1e20e841b083212dc0268047050d038e8428a5101c6106c20f8419083a12dc073804f00860124143c44b021305f4084413793f622fa071c0e314a2107406c411980160f5c2cd922d257e3eec0fa85610292187c383875700a604da084c2a12042151c3c18a9e804f07fc673401f804e004400f80250b321df206cc10904ae00942de81188183030414380d883932acc41540c1804e1f141f082570b7a166429584a301820722143c52b04ae009400f802707c2004421487c50b3203042db42798b3214241fc4205840a2322136c0190b8d0946259850f04a1056601a908f01fe06940e940b982b202e2132d04b19a108f69338a26847711ac0d3853506460992116c53d0a5d08ae2ea9208843b1bbc7d3421590262b0c453420f91220f2444b420b8bae2b343409362840b3a344794201896610d20f7c41d00b907ae7db82e700dd079e727826b232907962598867034e143c82641e38a1e09040d281ea83c3081491341df8b2a0bb433d85d70472067434992c10431076e29a84690fc5075637c81a726d1074e44980db110d07060e982f2829f4ddc0a7403b86ca00ea0c8c46b032106660438198818f031c84641b788c64b320cbc02512d106562c886ec832712dc56540d383de034a0c6cb03093d01f6129807d0a01062613591c882f700647494179a1c20532061c0c321a105c6103855e82df12dc9bb811f0fb608449bc416989f2110a050c54121ed01962a084c715d612f4140925720ea02847eb879f0bb6) (ReplayFast.packedGroup 6 0x5fa031c11502d62e1c31c840b222d0136026842301710136026841d017101363a6804d014202e2026c0b900c603b414a881d111e01740268b171616291c57e8ad101b605ac01683570d322ab47308ea304a60b2c7ca89f081db02e402687d11231018e05c80630d6a1f42061c5910a6e474a031c919009b202c02680c311f9013647e80b90002245c076804d0e922304447850f01e21f8c005853500c6243a078c8c10172000448b860d034e107407880230222235a078c81d02fa03ac2be8a2b19c1030e44780b901e2030c13484e51bf2071435a8002822308fc8e440f1801603b2061c8d70172000444789170a1e12cc2d280ed0e9a013405c8001122e06743a48a830a6a43840a5860d111e165c460890f0186018c2528e5711d62444489931b05a2092c1ea8702817f14fc16a82490b4a12cc2c890131cba1cfc3a087450356068426586790e261a1c37d869f09de412405f929f05e60bfc0888f2081db223c076891701e2270c026874904a103c644780b9000201343a489170a1e080445440ed800202e2062c679048e4852026c8c1018a23ac05c8001122e092c44785d5009a069c5f640c5818a117c05c85970c1a3e7445440c5818a230444780b90002245c87387010d02485412381a504ce143c46b88fd03c204f440381e30596045c0df81291039031644780b9018a000448b40c58baa07943428a2c8173031448b891b0206031448b874d1236163c3a4801904da1c7c076880b01e219d429a811f01722074454890f11fa082409091bd1076110a090c6110aae246c136871b1c1e006429e89930e1a012c23c86e3155205d4401411f922e14d43a688a912360064460890f11fa047c475808708864c6c895411f80323954117804a81e3246c48b88c12706223a076c26d0e3a006448b87c71181031648d80ed003203c40fd874d0102230408f87f70189047e3a6891b04da1c7433c888f165e020408f808711d5047e48d826d0e3a19e444792150aea12dc48e8913019e2452078c8c11152246c076826d0e3a19e425b93770b322bb426f819d04c2091c28b40ed91ae03b4135891b218e28b2076c74d11ae23040f3891d0e8206248cb914c81bf2bb4208816f1e91034e7de815e81970b2c045409f84b21b4204bc19d0409024635e8961268e21a203cc103119500ee04c918311c1005e0e988108003109c00b84b72236000430680df004616c4213896b00764ad47f08871012e1d3404f851f2252020420e805d1d923b6c11c85990152137484180ed062a317414982cb0aae14f406980cb00f202444808a990301032e40880cb111d034e98e850b01e2223a04fc599096a1dac28340978b3209f440484bb0b02145a03cd315092242d201dc0150e5a4b4c25c92d0800312dc0058000803f160c03740018c1a166420e80011cae007c7f082950271007e30680010b32395c20e803b09ba109c054834501a60f7a000c0df01023f8414a817d083a137c07584dd0c1a048401d80a915da166400f81390e9a259c0a8813f00f2025c04f904f20820ba4092800119ae33d45f78d130ca2337a01dc60d0b323e7408f847708de00ea09cc4dd0c1a02a45768599084e3c7c832829714fe005c13b90dc823f18342cc8f9d096e13749bb80e7075a047a099c2d10016077a096d17f031904ae1368a70824f16945f181ed0459048e13082490496234a08cd3770421043650b81c512dd042e121935c821309b438e867911a203ee74688fa81e31dd407590b481cf12dc9bc81f51e6a0fc47eb40df8856183414b906480eb06a403a40cb8196066c285837706d6037c5f440e5810e019a071c26d0e3a00642c786c1220a261a069ce4524620972061c74904a63e74163845f0fc614d448781f51cae04ac04a40bb8f2e04e441540b9918202e40d3888e8173106408784c30e9a006405c8a4b147e1dec51e857d028229040a28393010e169c14640b9821e006405c817b0e3a15f464640b98e9a2c0406d9134816f081c2ae40b3801e10e2058c0130ed9027610a8011142902164648f2d11e501de19181a70a6a08ec2b9857509ae45240c840758a6e1c2a039c5e70e9a2502036c6090a86030a033c1b5013100b606d8212802701b4033802d016235cc0598dcb013a425465f8bbb00ea0d7c8408013002a364c68883610e7a18cc11286450006472c0e58d37050a104c0a140679bda425465f8de700da4b840338de280db00b4036810f1bda02c46b980b31b96425465f8123025a34dc68880731bde01dc0428f7b05de09a46ec8e63045237c203bcdcb197e07ec10190691d66364a039c4a10e5100b60168def00e6010c6888077024604cc69b8d73021e1ca42508dec805b00b42038de6805b37b43ad8de305f201cc0218d111dda364c0168077212a32fc1d38f2b06ca18cc44786a7064e048c3b7819f0176185a042c10f212a04b465f900902d901c60b5892e80d30c540db404d8a1e45f2013c2a101d605f40e48026808f03f40d6403ba5a62c7a01bc8c925ee2572008c0370022040c00c8b10806f00dc29b810302ee22fc07888c8806f167c2e58537020600640bb8162802300442a9853703f6040c01b803b0bf206740cc8098807707ec22f805d23b2166c04382c91b9d00de8fb83ed118d00460eb8102800b00440078299000a003c20c841f00e10016002804d0172)) (q (ReplayFast.packedGroup 6 0x204c8d788a080d7126420d83d901f201aa0a8c31d085a01320a6c0190122038a01cc4250072107c00888ac81cb130c072403987ce163c081801904da1c7401c8099033a09fc0a68b2b029f278c360414d813206740818019268e4d9c45540398036040c136871d0d9e021c01192510842013200dc103003200440a084f31156040c136871d0d9e00643a688b9010e008c92886d9003600e4474414b8a6a2c220a4c74d004609b438f858f0dea038c4dd87ff08c64e0c4cf4143929e174c4a14141802222c209fc603004504f602688ef24a223d2042c0850f92232209cc087004504be19f84e2825b09b400941299bc2377421f8d54806b00d42db4125806a145a090c0350e1d047e01a89f8822f00d41a84115806a1aaa02dc03500b5044601a901e81ef00d44ca40f5806a4a12079c035228503b601a908281a300d47ce40cd806a1632058c8ef01b622f2029c0350b0e0ac2018c79d088607d40b4874714f500ae3bc88d0805311c4011401380c616fc0158873053200c400980288057018c25b85bf01621d3486880cd00a60d142548fb71e6a2bac29e8df90e5a06749bb80e7040e0a6401540cd9e92018a058c87300c616fc05890d10e9a12dc7a4854901523acc57c928f00de0a64931801f139d02c603185bf053212dc3a690d110e6037c2a4819d039e0b9c0f5806f0a7a3cd4103802b805600c405840b9949a1f1c4fa408d80762382039c94f0dba24c2018c04d006214445304031a1a206740268951003214744bc90c712d900ae320889d15d225c2014c4b7066601347a4887709290096868857b0e5a4a3c01a84b701521d349bb806f0abe0334122401f803e00941ee808c804b00d400f85b50bb612dc0549377004a16a406890c0803f00ac25b80290a5a01bc9bb801f1e92434425b80290a5e062c3cf832b26ee12dc054859d0bba176c7a48ac5025a05243d482bf10d648f2014c029003e17742ed84b701523d2486883dd00622b143978e631c8604b2014c0351e92007c01585db096e02a4868937700de3cd40c5859d0f3e116c22a80d1081216a200fc02b01722bb4947806f006a176c01580f3003e115c05c802900e6023425b80a926ee05743d782ea803f00d405c90d115da4a3c01580f31c6201cc04685dd0bb61144721801e817300d401580f300e617742ed84b701523d243d887650e123cd422d8605202a0aec204921a811b176c25b80a9011a17d43b2408d806a43448a28e310be64bea039c02b096e3d242ed80a9004a3914039812d075200ac07984b70bb601cc22a8f4908ae02a4012812d1d4a01ba039d0d11f12182401580f31e9239140398025039a176c01a8059096e01bc2c1898505cd01ce2ed84b708b6034420484fe8057176c25b80a921a24ddc25c83930a3203d40c5859d00564c4c7d9819702920adc3fc929080b34ddc15c814e8047008c02c893e80db0c7c0264023806a01cc05c890304da1c74046806d0e9a25042e58023127624b40bb8b1d115e248423a820913f224f40ee88f08173008c04080b8811b008c046806d12c228cc3a689410046040c13680e30e361c9c29b85351c1e1a7c4e48a4f0c2211d40788a21253a464c867409f8e4e1a7c38e868d1d42088c93e408d8102299a039c081004501b620c802280b3108c011c8c700da07bc03680011276023444a81a71272240c011882302d601cc4a085cb00b20d5c119826711e214dc33c809f115d016649c89030046208c0b5806d112a000449d80731282172c0be80ed0862013428d806100ea076c61288af12422b5402c409f8d320702046c0730046240c0368941127223744118395083a03b2011c06d000224ec036860d0046023433b86831c1e01cc4a0890311ba092443c408d91ba219c44a406d920624e449f806d118e027c05c88f10e9a094c07b805d0b7a044449688af235e0b1c0fa8281088602347dd882322ea158453e91411c1a105c2148ace8223004449d40f7817224ec008800f115d027e03688f1096e231c04f90d1033a431c8f688dc813f1d344a0859f0b9612dc46380f701320674490892d0e2e14e486388af013e237207bd37701ee22bc06f886b027d03de3a689411f561c9c34f889505ae489a036c8c701ee067449f8e8d0d021c9c151826d017201b438c894081ef03dc74686810e4e24fc13690d1017103de868818681e300d407b40ed81b624b205cc103127502ae0d292a8813f0b1c22181f5163e0b748e1408d8132094c2218fbb01070b740bc40638076040c4704041898200940fb8259013e03d48b8403b84d2040c483874d04d2040c4a7803b04d2040c439894a807709a401d91bd0a7a0b542d18c61047243c201dc103091a040c16a85a30b82435c38e871b0cf2383c4a1847b12760d0401d88ca80730e7417d87de806b09ec01a80410d36165c14c8599036a2e7c0e380ab0e9a0bac04682d5176100d634d82690b3201049538eaf036a394c95a87ed006a043c0828425085201340318b45169a2d245ad80390c720f243cd808280c7010472992b5254e1fb401a810500c616640da82690472165c05c8b8d0a06071c3a68eb1011902e6214804d0b3206d4757859b26c22e945b38b8106e63ae45d08643025e0d0c3118b7307363cca031c599036a3c245cf40358b3206d42ef859705421e942f48b95038e018c01a40b5816a) (ReplayFast.packedGroup 6 0x1a7c391866d0032012c4868241244e019e11881e8809700440d1826d0e3a19e4130857504ce1c9c34f87230cda00640678905011e090491385bd020a1f940f440258a9e007e2df8299096e00f401a8013013213747c4813115f2007c0124045810201143a680351172229c45882d7006d011601e8011008a144c45a404581320204025804500b9012e04c819d007a1cb43a6812b0e3a19e436782610aea01140258f3b1e91012e3a684b709ba0c5419c928f1d6601bc97d82cb0a7a1c341f789fe808b067401e874d02561c7433c8261048e12dc0809085002500f643980a5008a019c022803d258a150430880b6808b00f404b825504a608240fc92c4807b495c052826d0e3a19e404b82530162150401e80230096095c12a8aeb008a0e0c123858b0e36383c004807304c629cc51b8a2508f6433a039c00901ae05cc03940b7816e0262058c097048e09b438e8679014a0264004819d020d025e04b84bd01da008c2dd80cd07a609b4052874d0e36383c38e86db0012050a04bc0970412025c25e80a501da16ec06683d30162012c059c4750a8218444b2855c816312f4011874d04da029400480cf129d025e25e80ed0e2216ec06683d30162025c052874d004609b425e81490a46033c3cc4097816212f407680230e9a03cc2dd80cd07a609b438d8e0f0e3a1b6c33c80a500122c7c4a780990ba6025a058c4bd01da03cc2dd80cd01622c7c19a8099201a2bac3089181061d02c625e80ed0b76033425e8aeb0c220354187402b8056239a052c4bd1a4e4b140548eb3013b349c9628541040e156a048c41b00250166004894e809700244a140118aca012c048809d00b2012c04e80910022008c23d820d0a7a029204ec091013a04e4008847b0e7608d4052409d802202747d5871f08ce172c2c7888501c2224204ec09d00960404449409d8b96004424e858f009a3eac38f809d004602c402e899f01c2256a058c04b21a2004c2de8550813b004424e820f11d102460048899110e1d344458091003243440ce871912e102462e3871d0cf209c2041c47900d71f3c01140118022012e0048898806b13f400940118102225a004c1030172040c025803504da1c74035819d0cf200240418a4d1d1a00445584083803209fc136871d0012163c29a9367029d012e01a801904da1c7437c806b033a1d34004814b0096027452b404b84da1c74035819d00321be401a814b01221844004809d0022012c50f40118022130c16382530105027600c826d0e3a1be40ce814b002219e400484c31d1a09844768247058e020e2218fbb0242020a048c00911fd00d600c826d0e3a1be4035819d001202440a588ff001201ac0ce801904da1c7437c809102961d34495859f001201ac0ce801904da1c7437c80910296004401a84430596187411485ce806b230c136871d0cf200d2048c01904da1c74035819d04fe002449784c5123d01ae0048098806b3a344764009898600d48708103002201440048011013a008c035804d0022040c048803504da1c7400c819d191a4dac33c8e8d022e08ac18f832106321b6c1cd85bf04c215d4127824d0166185c08786bb070e02f42224051858e094c04381f522e500d60588051006902e6007801081630044081800f016101460288010816301ac048810304da1c6c707871d0d9e006400885bf0e9a02c412180310172411408b8145041246f410b853d02ea060c401831508f207544c989ac80631e7414081f502d200c453e8acf071a15141e340b980ba01ac026874d0122040c136871d0d9e19e400884c301a6008c0719251125e0394746813c81631d3400890f10172034c02e806b009a1d3404880111ba2040c136871d0d9e19e400c802301c6494449780e51d1a02c46c9897f204203a2072c10304da1c74367806b009a008c928874d0122069c26789ad0f2a00da05cc5410ab502c63a6802304da1c6c707871d0db619e41028109267a098429e8575080a14c2035c429083600d6035874d0122040c00880350cb21244047803705960b44221809f81622062047d109125d00d6048810304da1c7400885bf191a067404f81f504a60d4c7dd828114fa0a84047879d058e010415c8aa11c1a00d204fc26d0e3a19e474788f30ea623ba025c26d0e4e1a7c7508e91009502460088091013b1f4c0694091820601ac011874d11922344136871b1c1e00dc11a933c80d70aac00840398fce08da01bc26d0e36383c00c85cf1cd6448429e813e80373d940114011806e1274008801b114a00dc24e80110e9a22e401b849d00222284081826d006e1274008824b013e229a01bc141006e006c1648116806f040c136871d0cf21be400c8099033a09fc01b853509a613642b9832304c205444f191c7138d00de08180190132067413f826d0e3a19e437c801b098600dc2698fe50ae609844e28a55238e16ec49187fd13c500de29b89df1655006e26180910072004400d806b0baa00da035c05d08d21184011903900d622aa00dc4c300720244081801101ca053404e80230a6a09b438e8019010e026400d80b90b7a1ff204ec09d04da1c9c34f87250de600643a68fd113da03e4425414d8122050207cd093044e0bd2072c10304da1c7400c858f0a4e1b048138315033a17340118e4d013102463a6841901ca040c00c8039098605340488537115a))) (q (q (ReplayFast.packedGroup 6 0x1bc15e8e63055a006a011c029012a008a026c37700990186030804c816b145402640ad8a36013204cc3710099025e1ba804c8047116401140958726008a047c147004502361cb8022810f1134011407788de008a02bc3dd004501560d8812e80a711dc964404ba4a60392020c04b08320102025c0b700823ef405e40418082026404b805d06763932020c0970132021c072809700ba02642ea803700fa00ac20d804d0a36069c166864880630c7402640218a6e01ca002c8e1113207144a54003807207d404a805700060084002800f01bd008602b92c501aa0b1c043841b0096031402680670062067406f80e50966143404c8a82800700e40fa82c70006106c23b8067009600c406f8041057a162c010404b84863fb2001c039001e07d496285d101aa0a640e8800301c6037c0728535011a014c05f808e807300e403b841101ca015407480ad012a07d496280d500ee104416382190472443401c805d0596012c072805d00fa143c0ca801880ef00e403b805585be0152057c3c9009901de01c81f5012a01dc9bb80e680ef02b407280e900ed02b62e5803480ef039496280d50966067402e84971505012e70d808c8073012c0fa82c709fa414403b810b01fa06b416e803902d101de163804b09fa41440fa8a7d015a01dc2c585850b12094c12d80c708e615dc93180f71eaa029e14c80ba80ef0b1c27e8087154205e4161404b8096039425c90d126ee12dc08c80f50191012e0268087004607d496280d50a1a12cc025801900ce067426a86ff0daa4942033c2c7021603f401881ac80970c7c00c403d80ce014c01e80770095025687882c70242008c1a5861101e202040568095014e0b740b0815d02ca0a6405780b502523bdc3ea86b3017502d621080ca815f0b1c090861101e202041cc825f0909025604a8081058e0b8405790510f1902b60ab80ad01da02d4256811e812b0b1c090861101e2020404a90e1090903b60ab82e905ca0b8c0ab80b5015b055c056855f0bee156a056d0f102ae05fc05684a681d314d403d408581020392004c00901090396004894c81c7002408640278012009a05dc00901750386004882a81bb00240e440d580122542069c0090a05033e00489a2819b002426840cb80121d9a062c00913cd02f60048a428173002429d40b780120ca2058c0090379029600481fe814700240ec4099801247ea04bc00923c502460048788811f002454b408d80122b6a03ec009113901ee004892880f300244a34073801222da033c0091379018e00489fc80b30024504405380122ca2025c0091669011600489e0807b002453b403b8012242a01bc00911f100d60048954805f00244af402b8012233a012c00911c9007e00489a88033002449a40138a1a0132008c2530199002600f800926ee00ac04c801100fa037a008c0190022004a00cc02b0012009400f8099033a09b438e86791d1a1d3400c88fa8023002400f802b013206bc0ce811d26ee00940088101091e039c017803501b900be0049377020200ac00f80e7013206bc08e848f0e9a00f480e80110b7e21ac14c82e70eee00bc224402b801213f401540358e3a19e44358122805700247a490d1003e2bb408e937704f2004a004c009011a007c012800904da003c38e8679005600d404c819d04ce10a48474035806a007a015c01f005600d63a680090556250c4a780370596110c756402b803e003c0128099033a00244cd804d04da1c74367867904c215d44988aa707dd009600488cb003e00942438019a1a23d245768081023a4ddc00c85bf10d6003c029827904361f6c78f927f0ada028a012c009005600ec01e8025013237e40088045006a1d3450c8a750b4228ea022c0df003d00d601e80110b7e00d201dc03d004a02646fc801f002216fc03c803b01be00d201dc03d002223346c488ba806b08f408d402b8076284a012c01f007a0044004874d004a00d453787b7142629cc15c8d891449009601280810046009425b80910e9a00f400888c9119a2344462807b01b9009600488ca803f002400f88cb21a2007c450801f01022324015803d203a1d342df8045004a094c46880cb006d0096012801f0e9a00f4040812b0e36383c46488d124f20e4c011933d0a7a07c2022c025003e1d3404091d911a22bcc882402b896e00f4012874d02561c7433c8011006a02a49478eb300de4bec165853d0e1a00aa012c01f007a004428988cc803f00f40088009003e06d40128045034601642b5804a80b300242df80eb211e099c67c8681053a1c9c136404b802201143a6801f036a0264004842900c604b4391866d00b210944a18037044e019a022c01f001222ca012c01f001222cc00f81b5083616fc01e85470022068c43e8d92803f007c0088045034612dc3a68081004a00d4136871d0cf2098410285750af6008c06780fa804b007c9bb809902aa1cb47c480250202475c1398012804b020402e809926ee007c0aa92790e9a004402281a3096e009400984dd00de0c540f582cb0a7a048c33b8e0f12f610a42488166804b09b407680c50e39007e0088045034612dc01e85bf0b1e007c13682530e3a1c9c38f86790d3e09842b785750e9a02040258099203a009402e80e101da022c01182cb244e24ac0678ad6809702043a68045003e094c25b8087004647b4008826d0e4e) (ReplayFast.packedGroup 6 0x23bc01780d101e200a449780070829007e0078013120200642878043007600bc46d40198026006200ec00f00ba00fa00cc74d0081004e00a80190e9a00d40179137001e00e42d285cb006a00bc00a801901b6004c0d3850f0986206c01e8be308ca027c40f8011003d006600a80130022143c259806d0765004e0078015003a204406d80370baa0174018801300da334437f86d5003215d41f94037802a0074408874d113e004401c85a50966004c0368d310da61b343828e0f09e208c42f6401d803a00bc444401980da0fcc01b91aa802b0054443400d82d60fdc98686cf0019005600c8014808700e40e282d5229a09bc3a085730f990066243800f002202b400188bf006a00bc40a8061008600644e38a5f008a439a00cc043002200d4017881500c222fc03688a1015a0064022d0e50155010e00188cd006a22fc02182cb05a2110c45e4043802216942598039015a404c3a086fb038613c2020c00f126d00f6007801701fd00ee0078017115900e6015911e806f17541f583e904ca098a013c135004d00d635b8026805f00bc0134033804e008409a402d852e009a00ec02704d21ada00bc021002e03ac02e817d003600b40fd81371e120072016c1fb036a3c24670401d82fa07ec0da8b7519c2285429b8232802f044c00187750036007400b824103f6423c0ac850f21ce1c0434f866f0fd1007600b874d0036124484785cb0a1e201c12884b310422a140fe84650039009e016802b004d000e0508002806310cc001402f852a000a016c5af000500ae3068002804f1724001400989960022012c003084e0182011c42b0005000600182530002183c078844301a23eec18d82dd21c24ce2010c4230005007e02890e100cd006e0008002803302b48334015800600044654011884e000a006c04d0439002e06d802d00bd0026264903a800f240403888208007003c01d8003005601cc3a68035001a0052001c74d000602e40158041000e00dc0998034800f0024003853900e5001e003807a8013000c01b80910076001c00590d10011002e003874d033a01ec01a853501ca00ac25b80651cb6049c06a400981d20392003c74d006a0064015824b00160a8c00380e50baa006c00880d5258a2bac0f68383012a0024153847b0d221a4c36f874522c2110200dc01905a200ea008c5a50056002c00c80110036397c39f87450d1a1a7c79884f70075006e09d8479004611ec03c40118b4a0064015824b00160aa4349874500f206140418e5e80170064151874d0016001c07285370556018c02c83c10f1e02541ea80e500da0a8c2ea85d10036035425985a50022264200dc5b9258a02cc0884019800e039429b8019001a011200cc003006d0046125802a8017001c072853700e6002c08b8026800f0204013801915da12e43a6801100aa4ddc04e8f4921a2073406a8a5d04f2028c1738299000d0066006802b0e9a00d401d8073002b00dc0f9807c8007000c9a28019058e07d4221860b10a23e5416085450b16161412d801f002a006c0a9815b011e02a453e80f7014d006e4288545268a1f9c3c6801b094d00562a281f5058e086402383530486045400a8086803f000c2218f95003e011c019401f801e031a00ac093002a1bda00dc1f50bfe096c16382c10c16026c0449329011a1ea200cc00f002300e422180de801b0034012874d00560924039803b006a0b543d5807c801b00ac018800d001e0084133867f0daa006400884e300d2006a008c02b0062003425b802b206e3e24018802104ce19e434c867f0daa003412985bd0082003c00884dd07a60c5402d83f50116007c03187a7120100860158073034601f2006c5950082039406982670cfa393c37e800d1fce0084072400d81a6099c33e86fd01ca003c01e82330a6e1324017800d015a0a2406a403d8e9a172c2e6803d019a02545754031805601040078073014a01f43a680350b9600c40728075085202b2018c02b04a601cc01d807d0e9a00d401882cb01164ddc25b84bb024900c62e5859500821eac8e99227018615a429c80850d2e039403d80791c1e03bc035809508f2158a007c41d0062039420d8057083a107c20c8031001e01fa018c031083a01ba018c41b083a003c20f83fd01020a7c0be80dd1ad235cc04c829f02fa03746b7400f80620004018800f0832107c0708077008601240be80dd009e012c02982a1019e018460c404f8062003c03b804f13b5012e06e817d009501de018806f883e106420d875f02fa0374037804b854235ba007c03100961d7c20c841f0836003c02080dd0e9a01bc039807b00f200d429c87d922c901be03d80af00f1012e018800f22ba030402584b51f121382025d15d083e0362018c41d009611dc00780b101ca00ac039807b035201dc2e6845f006201ba025c41d009502de13a8676809702dc00783d7009601ca05bc41b0056003c1eb80110962094c05b80d700e6039429b91e514a2151a05bc3d7083a0ffc0729159062a1d3405b85370082012c00884b1005606a426b86fd21da00d2025c04100561d3405c804a816f107400780728063106c01840858a6e0212054c25f0ded01be2c8820a80af02b403e401b896e015c008801b096e137419b80010102009e2148026802316f4008401b81be12dc26e80a909be1d3494781b310e23acc04a923125f6)) (q (ReplayFast.packedGroup 3 0x1c272800511c20924009874d129d004e01c92768003003c000805d0032006c00a8017000e24c450a802500150006007801b005a1d3400a8013000e423c4a78039000223d416880b71d1d006600d8007104d005e00380168027001c009801780362262009c007003622cc00880070036004c12089068027003c05a8017005e006c003801500260b145454013801e00540038017005e02d400980390346006c72e88e080271d3400d8ae707022a72003c00f0026005400c81a70a1e001c48f85350042007200cc00f0026224a003c00f0026224c00780131202006401c85a5002a143c0d3804317c6007c015800f11b6) (ReplayFast.packedGroup 2 0x22006c011800f000200844a1805d0066001400a8931211e209c0758a15001633d404b800c8003003c0008003126601b401080270046003c02e8001126600543ba80eb263a15640048cf4800b000c48480018002001c00d89068003006c000802f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28744 : (runProg 6 (evenMask 217) (s28744,get4 s28744 0) p28744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h8 h14 h23 h28 h30 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5291,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6761,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3260 u125 125),(R Z7830 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),Z4887,(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1378,Z5426,Z1378,Z1378⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),(R Z6858 u104 104),(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,Z3570⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1689 65),Z5671,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z7096,Z2659,Z2659⟩,Z3783⟩,⟨⟨(R Z809 u96 96),(R Z5107 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6178,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4741 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u118 118),(R Z5332 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6788 u104 104),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3339⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5508,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2463,Z6888,Z2463,Z2463⟩,Z3620⟩,⟨⟨Z580,(R (R Z5004 u14 14) u78 78),Z580,Z580⟩,⟨Z1728,Z5732,Z1728,Z1728⟩,⟨(R Z2689 u56 56),Z7173,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3861⟩,⟨⟨Z873,(R Z5142 u84 84),Z873,Z873⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7575,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4766 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R Z5355 u90 90),Z1193,Z1193⟩,⟨Z2316,Z6811,Z2316,Z2316⟩,Z3422⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1497 u125 125),Z5566,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7017 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u15 15),(R (R Z5035 u14 14) u78 78),(R (R (R Z623 u5 5) u14 14) u15 15),(R (R (R Z623 u5 5) u14 14) u15 15)⟩,⟨Z1758,Z5862,Z1758,Z1758⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7285 u104 104) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3883⟩,⟨⟨(R u23 Z918 23),(R (R Z5195 u90 90) u96 96),(R u23 Z918 23),(R u23 Z918 23)⟩,⟨(R u71 Z2021 71),(R Z6610 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7616 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4340⟩⟩,⟨⟨⟨Z161,Z4814,Z161,Z161⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R Z6837 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3472⟩,⟨⟨(R Z462 u14 14),(R (R Z4960 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1595,(R Z5610 u96 96),Z1595,Z1595⟩,⟨(R Z2611 u118 118),Z7068,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3750⟩,⟨⟨(R u71 Z748 71),(R Z5072 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z6030,Z1814,Z1814⟩,⟨(R u57 Z2933 57),(R Z7413 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z982,Z5233,Z982,Z982⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6737,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R Z7745 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1104,Z5312,Z1104,Z1104⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6767,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z285,(R (R (R Z4906 u14 14) u78 78) u84 84),Z285,Z285⟩,⟨Z1388,(R Z5436 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2433 107),Z6866,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3579⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1698 65),Z5687,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7105 u116 116),Z2665,Z2665⟩,Z3800⟩,⟨⟨(R u65 Z840 65),(R (R Z5120 u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),Z6198,(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,⟨(R u121 Z2962 121),(R Z7499 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4746 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5338 u90 90),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6794,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3353⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4925 u14 14) u78 78),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1470 u30 30),Z5521,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2481 108),Z6892,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3641⟩,⟨⟨(R u108 Z585 108),(R (R Z5010 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1739,Z5752,Z1739,Z1739⟩,⟨(R u117 Z2761 117),(R Z7197 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3866⟩,⟨⟨Z882,(R Z5155 u84 84),Z882,Z882⟩,⟨Z1943,(R Z6410 u28 28),Z1943,Z1943⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1239 57),(R Z5361 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2323,(R Z6816 u116 116),Z2323,Z2323⟩,Z3430⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5586,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2572,Z7040,Z2572,Z2572⟩,Z3692⟩,⟨⟨Z644,(R (R Z5041 u14 14) u78 78),Z644,Z644⟩,⟨Z1762,Z5962,Z1762,Z1762⟩,⟨(R u120 Z2857 120),Z7304,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z958,(R Z5200 u90 90),Z958,Z958⟩,⟨Z2041,(R (R Z6682 u104 104) u116 116),Z2041,Z2041⟩,⟨(R Z3119 u116 116),(R Z7688 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4376⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z4837 u96 96),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1341,(R Z5396 u90 90),Z1341,Z1341⟩,⟨(R u62 Z2362 62),(R Z6842 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4966 u14 14) u78 78) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5645 u96 96),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2620,Z7073,Z2620,Z2620⟩,Z3756⟩,⟨⟨Z758,(R (R Z5081 u84 84) u90 90),Z758,Z758⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z7445 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R Z992 u28 28),(R Z5239 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2141,Z6741,Z2141,Z2141⟩,⟨Z3231,(R Z7753 u28 28),Z3231,Z3231⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R Z5320 u90 90),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6776,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1392,(R Z5442 u96 96),Z1392,Z1392⟩,⟨(R u107 Z2438 107),Z6871,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3595⟩,⟨⟨Z547,(R (R Z4992 u14 14) u78 78),Z547,Z547⟩,⟨(R u65 Z1704 65),Z5693,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R (R Z7135 u28 28) u116 116),Z2674,Z2674⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5127 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z6302,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7520 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4752 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5342 u90 90) u96 96),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 Z2282 108),Z6799,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3373⟩,⟨⟨(R u71 Z365 71),(R (R Z4930 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1479,Z5532,Z1479,Z1479⟩,⟨Z2507,(R Z6896 u104 104),Z2507,Z2507⟩,Z3647⟩,⟨⟨Z589,(R (R Z5015 u14 14) u78 78),Z589,Z589⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7224,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3875⟩,⟨⟨Z909,(R Z5176 u84 84),Z909,Z909⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6534 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4792 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z5366 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6820,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5593 u96 96),Z1557,Z1557⟩,⟨Z2581,Z7046,Z2581,Z2581⟩,Z3710⟩,⟨⟨(R Z650 u78 78),(R (R Z5049 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5982,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u117 Z2865 117),Z7323,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3996⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5208,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6719,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u62 Z3181 62),(R (R Z7725 u104 104) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4396⟩⟩,⟨⟨⟨Z189,Z4843,Z189,Z189⟩,⟨(R Z1364 u28 28),(R Z5406 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2382 126),Z6848,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3528⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4971 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5656,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7077 u104 104),Z2635,Z2635⟩,Z3760⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u15 15),(R (R Z5087 u84 84) u90 90),(R (R (R Z782 u8 8) u14 14) u15 15),(R (R (R Z782 u8 8) u14 14) u15 15)⟩,⟨Z1830,Z6110,Z1830,Z1830⟩,⟨(R u57 Z2945 57),(R Z7450 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4072 u14 14) u78 78) u96 96)⟩,⟨⟨Z1054,Z5253,Z1054,Z1054⟩,⟨(R Z2159 u44 44),Z6748,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3235 u64 64),(R (R Z7768 u28 28) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4737 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u118 118),(R Z5326 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3323⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5472,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2446 107),Z6884,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3615⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4997 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1715,Z5707,Z1715,Z1715⟩,⟨Z2681,(R Z7153 u104 104),Z2681,Z2681⟩,Z3854⟩,⟨⟨(R u65 Z856 65),(R Z5133 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z6342 u116 116),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7559 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4756 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R (R Z5350 u90 90) u96 96),Z1182,Z1182⟩,⟨(R u108 Z2294 108),Z6807,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3412⟩,⟨⟨Z387,(R (R Z4936 u14 14) u78 78),Z387,Z387⟩,⟨Z1487,Z5545,Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z6936 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨Z593,(R (R Z5029 u14 14) u78 78),Z593,Z593⟩,⟨Z1754,Z5822,Z1754,Z1754⟩,⟨(R u62 Z2792 62),Z7265,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5185 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6558 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7599,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4800 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5374 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u125 125),(R Z6824 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3449⟩,⟨⟨Z450,(R (R Z4955 u14 14) u78 78),Z450,Z450⟩,⟨Z1566,(R Z5602 u96 96),Z1566,Z1566⟩,⟨Z2586,Z7053,Z2586,Z2586⟩,Z3733⟩,⟨⟨(R u71 Z740 71),(R (R Z5060 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,Z6002,Z1797,Z1797⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7378 u104 104),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4026⟩,⟨⟨Z974,Z5221,Z974,Z974⟩,⟨(R u121 Z2115 121),(R Z6729 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4420⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4853,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,Z5419,Z1372,Z1372⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,Z3564⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R (R Z4977 u14 14) u78 78),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R u1 Z1663 1),Z5664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,(R Z7085 u28 28),Z2655,Z2655⟩,Z3776⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5097 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u108 Z1846 108),Z6122,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2949 121),(R Z7463 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R Z1070 u87 87),Z5266,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 Z2164 108),Z6756,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3255,(R Z7798 u104 104),Z3255,Z3255⟩,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6762 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z4892,(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨(R u107 Z2428 107),(R Z6861 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3572⟩,⟨⟨Z525,(R (R (R Z4983 u14 14) u78 78) u96 96),Z525,Z525⟩,⟨(R u65 Z1692 65),Z5680,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z7097 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3787⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5114 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7490,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4743 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5333 u90 90),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6790,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3341⟩,⟨⟨(R u71 Z327 71),(R (R Z4922 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R Z5514 u96 96),Z1447,Z1447⟩,⟨(R (R Z2475 u44 44) u64 64),Z6889,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3632⟩,⟨⟨(R u108 Z581 108),(R (R Z5005 u14 14) u78 78),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨(R Z2692 u56 56),Z7189,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3862⟩,⟨⟨Z875,(R Z5146 u84 84),Z875,Z875⟩,⟨Z1935,Z6374,Z1935,Z1935⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4767 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1224 120),(R Z5356 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2318,Z6812,Z2318,Z2318⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),Z5571,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2560,(R Z7020 u116 116),Z2560,Z2560⟩,Z3689⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5036 u14 14) u78 78),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1759,Z5868,Z1759,Z1759⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7290 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3885⟩,⟨⟨(R u23 Z924 23),(R Z5196 u90 90),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u71 Z2022 71),(R Z6622 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7625 u104 104) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4352⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z4815,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5381 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),(R Z6839 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3475⟩,⟨⟨Z470,(R (R Z4961 u14 14) u78 78),Z470,Z470⟩,⟨Z1598,(R Z5616 u96 96),Z1598,Z1598⟩,⟨(R (R Z2612 u116 116) u118 118),Z7069,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3752⟩,⟨⟨(R u71 Z749 71),(R (R Z5073 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u57 Z2938 57),(R Z7424 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨Z983,Z5234,Z983,Z983⟩,⟨(R u121 Z2126 121),(R Z6738 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4452 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4704,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1105,(R Z5313 u90 90),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6770,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R u126 Z3293 126)⟩,⟨⟨Z286,(R (R (R Z4907 u14 14) u78 78) u84 84),Z286,Z286⟩,⟨Z1389,(R Z5437 u96 96),Z1389,Z1389⟩,⟨(R u107 Z2434 107),(R Z6867 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3589⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1700 65),Z5688,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z7126 u116 116),Z2668,Z2668⟩,Z3813⟩,⟨⟨(R u65 Z843 65),(R (R Z5121 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R Z6214 u104 104),Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7501,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4749 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5339 u90 90),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6795,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3355⟩,⟨⟨(R u71 Z361 71),(R (R Z4926 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1471 u30 30),Z5526,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2487 108),Z6893,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3642⟩,⟨⟨Z586,(R (R Z5011 u14 14) u78 78),Z586,Z586⟩,⟨Z1741,Z5762,Z1741,Z1741⟩,⟨(R u117 Z2764 117),(R Z7200 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3868⟩,⟨⟨Z884,(R Z5156 u84 84),Z884,Z884⟩,⟨Z1945,(R Z6430 u104 104),Z1945,Z1945⟩,⟨(R u121 Z3045 121),(R Z7590 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1242 57),(R Z5362 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2325,Z6817,Z2325,Z2325⟩,Z3433⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5587 u96 96),Z1553,Z1553⟩,⟨Z2573,Z7041,Z2573,Z2573⟩,Z3696⟩,⟨⟨(R Z646 u78 78),(R (R Z5042 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1763,Z5970,Z1763,Z1763⟩,⟨(R u120 Z2859 120),(R Z7305 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z3978 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5201 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6713,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7695 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4378⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z4838,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨Z1358,(R Z5397 u90 90),Z1358,Z1358⟩,⟨(R u62 Z2365 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3509⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4967 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5646 u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2623,Z7074,Z2623,Z2623⟩,Z3757⟩,⟨⟨Z777,(R (R Z5082 u84 84) u90 90),Z777,Z777⟩,⟨Z1824,Z6054,Z1824,Z1824⟩,⟨(R u57 Z2942 57),(R Z7446 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R Z996 u28 28),(R Z5241 u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2143,(R Z6743 u104 104),Z2143,Z2143⟩,⟨(R Z3232 u64 64),(R (R Z7757 u28 28) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4734 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5321 u90 90),Z1113,Z1113⟩,⟨(R u107 Z2230 107),(R Z6777 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3317⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨(R u107 Z2439 107),(R Z6872 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3596⟩,⟨⟨Z548,(R (R Z4994 u14 14) u78 78),Z548,Z548⟩,⟨Z1706,Z5696,Z1706,Z1706⟩,⟨Z2675,(R Z7143 u116 116),Z2675,Z2675⟩,Z3835⟩,⟨⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),(R Z6309 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7529 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4753 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5344 u90 90) u96 96),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 Z2285 108),(R Z6801 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3375⟩,⟨⟨(R u71 Z366 71),(R (R Z4931 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1481,Z5536,Z1481,Z1481⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R u108 Z590 108),(R (R Z5016 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1750,Z5778,Z1750,Z1750⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7248 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3876⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6538 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3055 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4793 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),(R Z5367 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,Z6821,Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u65 Z431 65),(R (R Z4952 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u23 Z1558 23),(R Z5596 u96 96),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2582,(R Z7048 u104 104),Z2582,Z2582⟩,Z3712⟩,⟨⟨(R u71 Z733 71),(R (R Z5050 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5990 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2868,Z7329,Z2868,Z2868⟩,(R Z3998 u96 96)⟩,⟨⟨(R Z969 u87 87),(R Z5209 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z7734 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4400⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4844,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1368,(R Z5407 u90 90),Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z6849,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨Z493,(R (R Z4972 u14 14) u78 78),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5657,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z7079,Z2637,Z2637⟩,Z3762⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5088 u84 84),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1831,Z6114,Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R u117 Z1056 117),Z5257,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2160 u44 44),Z6752,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3242,(R Z7777 u104 104),Z3242,Z3242⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1125 u118 118),(R (R Z5327 u90 90) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6784,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3326⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5493,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2451,Z6885,Z2451,Z2451⟩,Z3616⟩,⟨⟨Z575,(R (R Z5000 u14 14) u78 78),Z575,Z575⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨Z2682,(R Z7156 u116 116),Z2682,Z2682⟩,Z3858⟩,⟨⟨Z859,(R Z5136 u84 84),Z859,Z859⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4757 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1183 23),(R (R Z5351 u90 90) u96 96),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,Z5550,Z1490,Z1490⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨Z599,(R (R Z5030 u14 14) u78 78),Z599,Z599⟩,⟨Z1755,Z5831,Z1755,Z1755⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7273 u104 104),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3880⟩,⟨⟨(R Z915 u90 90),(R Z5186 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z7602,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5375 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u125 125),Z6826,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3469⟩,⟨⟨Z456,(R (R Z4956 u14 14) u78 78),Z456,Z456⟩,⟨(R u23 Z1571 23),(R Z5606 u96 96),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2596,Z7055,Z2596,Z2596⟩,Z3735⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1799 107),(R Z6010 u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z7390 u104 104) u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z4030⟩,⟨⟨Z976,(R Z5222 u96 96),Z976,Z976⟩,⟨(R u121 Z2117 121),Z6732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),(R Z7741 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4857,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,Z5420,Z1373,Z1373⟩,⟨Z2404,(R Z6854 u116 116),Z2404,Z2404⟩,Z3566⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z4978 u14 14) u78 78),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z7087,Z2656,Z2656⟩,Z3778⟩,⟨⟨(R Z806 u78 78),(R Z5101 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1848,(R Z6130 u28 28),Z1848,Z1848⟩,⟨(R u121 Z2951 121),(R Z7466 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z1076,Z5267,Z1076,Z1076⟩,⟨(R u108 Z2173 108),Z6757,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3257,(R Z7801 u116 116),Z3257,Z3257⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4676,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),Z5301,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6765,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1381,Z5430,Z1381,Z1381⟩,⟨Z2429,Z6863,Z2429,Z2429⟩,Z3574⟩,⟨⟨(R u107 Z529 107),(R (R (R Z4984 u14 14) u78 78) u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1694 65),Z5682,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z7098,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R (R Z5115 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6186,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4744 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5334 u90 90),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6791 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),(R (R Z4923 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,(R Z5516 u96 96),Z1461,Z1461⟩,⟨(R (R Z2477 u44 44) u64 64),Z6890,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3633⟩,⟨⟨(R u108 Z582 108),(R (R Z5006 u14 14) u78 78),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1734,Z5742,Z1734,Z1734⟩,⟨(R u117 Z2757 117),(R Z7192 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3863⟩,⟨⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨Z1936,(R Z6382 u104 104),Z1936,Z1936⟩,⟨(R u57 Z3029 57),(R Z7586 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4768 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5357 u90 90),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2320,(R Z6813 u104 104),Z2320,Z2320⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),Z5579,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2566,(R (R Z7029 u104 104) u116 116),Z2566,Z2566⟩,Z3690⟩,⟨⟨Z638,(R (R Z5037 u14 14) u78 78),Z638,Z638⟩,⟨Z1760,Z5954,Z1760,Z1760⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7294,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3886⟩,⟨⟨Z926,(R Z5197 u90 90),Z926,Z926⟩,⟨(R u71 Z2023 71),(R Z6634 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7650 u28 28) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4825,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R Z1312 u28 28),(R Z5390 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6840 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3489⟩,⟨⟨Z481,(R (R Z4964 u14 14) u78 78),Z481,Z481⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5637 u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2613,Z7070,Z2613,Z2613⟩,Z3753⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6042,Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7434 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z986,(R Z5235 u96 96),Z986,Z986⟩,⟨(R u121 Z2128 121),Z6739,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7749 u28 28) u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R Z5314 u90 90) u96 96),Z1107,Z1107⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6772,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z289,(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),Z289,Z289⟩,⟨Z1390,(R Z5438 u96 96),Z1390,Z1390⟩,⟨Z2435,Z6868,Z2435,Z2435⟩,Z3591⟩,⟨⟨Z540,(R (R (R Z4990 u14 14) u78 78) u96 96),Z540,Z540⟩,⟨(R u65 Z1701 65),Z5691,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,(R Z7128 u28 28),Z2669,Z2669⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z5122 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),Z6294,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7512 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4120 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4750 u14 14) u78 78),Z35,Z35⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5340 u90 90) u96 96),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 Z2279 108),(R Z6796 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3359⟩,⟨⟨(R u71 Z362 71),(R (R Z4927 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1476,Z5527,Z1476,Z1476⟩,⟨(R u108 Z2493 108),Z6894,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3644⟩,⟨⟨(R u108 Z587 108),(R (R Z5013 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1743,Z5767,Z1743,Z1743⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7205 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3873⟩,⟨⟨Z887,(R Z5171 u84 84),Z887,Z887⟩,⟨Z1955,(R Z6454 u28 28),Z1955,Z1955⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4787 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1244 57),(R Z5363 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2330,Z6818,Z2330,Z2330⟩,Z3437⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5588 u96 96),Z1554,Z1554⟩,⟨Z2576,(R Z7043 u28 28),Z2576,Z2576⟩,Z3707⟩,⟨⟨(R Z647 u78 78),(R (R Z5045 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1764,Z5974,Z1764,Z1764⟩,⟨(R u117 Z2862 117),Z7320,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z3980 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5206 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6714,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7713 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4384⟩⟩,⟨⟨⟨Z178,Z4839,Z178,Z178⟩,⟨Z1360,(R Z5402 u90 90),Z1360,Z1360⟩,⟨(R u126 Z2377 126),(R Z6845 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3512⟩,⟨⟨(R Z490 u90 90),(R (R Z4968 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1605 u87 87),(R Z5652 u96 96),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2632,Z7075,Z2632,Z2632⟩,Z3758⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R (R Z5083 u84 84) u90 90),(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨Z1825,(R Z6062 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2943 57),(R Z7447 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z5246 u96 96),Z1023,Z1023⟩,⟨Z2154,Z6745,Z2154,Z2154⟩,⟨(R Z3233 u64 64),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5322 u90 90),Z1114,Z1114⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3319⟩,⟨⟨Z296,(R (R (R Z4913 u14 14) u78 78) u84 84),Z296,Z296⟩,⟨Z1430,Z5452,Z1430,Z1430⟩,⟨(R u107 Z2440 107),(R (R Z6876 u104 104) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3613⟩,⟨⟨Z551,(R (R Z4995 u14 14) u78 78),Z551,Z551⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨Z2676,Z7145,Z2676,Z2676⟩,Z3837⟩,⟨⟨(R u65 Z853 65),(R Z5131 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),(R Z6310 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7547 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4754 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5345 u90 90) u96 96),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 Z2286 108),(R Z6804 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3376⟩,⟨⟨(R u71 Z368 71),(R (R Z4932 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1484,Z5540,Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z6899 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u108 Z591 108),(R (R Z5019 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1751,Z5788,Z1751,Z1751⟩,⟨(R u62 Z2789 62),(R Z7249 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3877⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5181 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6542 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4797 u90 90),Z87,Z87⟩,⟨(R u121 Z1276 121),(R Z5368 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z6822,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3445⟩,⟨⟨Z436,(R (R (R Z4953 u14 14) u78 78) u96 96),Z436,Z436⟩,⟨Z1560,(R Z5597 u96 96),Z1560,Z1560⟩,⟨Z2584,Z7050,Z2584,Z2584⟩,Z3713⟩,⟨⟨(R u71 Z736 71),(R (R Z5056 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5994,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u120 Z2913 120),(R Z7354 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4002⟩,⟨⟨Z971,Z5210,Z971,Z971⟩,⟨(R u57 Z2089 57),Z6722,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R (R Z7736 u28 28) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4404⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4847,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1369,(R Z5411 u90 90),Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z6850,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3543⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4973 u14 14) u78 78),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5661,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7080 u116 116),Z2651,Z2651⟩,Z3763⟩,⟨⟨Z791,(R (R Z5089 u84 84) u96 96),Z791,Z791⟩,⟨Z1834,Z6115,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7452 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),Z5258,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2161,(R Z6754 u28 28),Z2161,Z2161⟩,⟨Z3245,(R Z7780 u116 116),Z3245,Z3245⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4739 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1126 u118 118),(R Z5328 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6785,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3333⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5498,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2454,Z6886,Z2454,Z2454⟩,Z3618⟩,⟨⟨Z577,(R (R Z5001 u14 14) u78 78),Z577,Z577⟩,⟨Z1724,Z5715,Z1724,Z1724⟩,⟨Z2686,(R Z7158 u104 104),Z2686,Z2686⟩,Z3859⟩,⟨⟨Z864,(R Z5137 u84 84),Z864,Z864⟩,⟨Z1925,Z6354,Z1925,Z1925⟩,⟨Z3018,Z7569,Z3018,Z3018⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4762 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1184 23),(R Z5352 u90 90),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2308,Z6809,Z2308,Z2308⟩,Z3415⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u125 125),Z5559,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6972 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3666⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R (R Z5031 u14 14) u78 78),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1756,Z5837,Z1756,Z1756⟩,⟨Z2825,Z7275,Z2825,Z2825⟩,Z3881⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5192 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z6563 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7603 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4812,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1282 u90 90),(R Z5376 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2347 u125 125),(R Z6829 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3470⟩,⟨⟨Z460,(R (R Z4958 u14 14) u78 78),Z460,Z460⟩,⟨Z1591,(R Z5607 u96 96),Z1591,Z1591⟩,⟨(R (R Z2607 u116 116) u118 118),Z7059,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3737⟩,⟨⟨(R u71 Z745 71),(R Z5066 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),Z6018,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7401 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z4042⟩,⟨⟨Z977,Z5223,Z977,Z977⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6733,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7742 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z6856,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3568⟩,⟨⟨Z520,(R (R (R Z4979 u14 14) u78 78) u96 96),Z520,Z520⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z7093 u116 116),Z2657,Z2657⟩,Z3780⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5102 u84 84) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u108 Z1853 108),Z6158,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2952 121),(R Z7469 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z1077,Z5275,Z1077,Z1077⟩,⟨(R u108 Z2177 108),Z6758,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3258 u125 125),(R (R Z7810 u104 104) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z5302,Z1103,Z1103⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6766,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z271 u5 5) u8 8) u14 14)⟩,⟨Z1384,(R Z5431 u96 96),Z1384,Z1384⟩,⟨Z2430,(R Z6864 u104 104),Z2430,Z2430⟩,Z3575⟩,⟨⟨(R u107 Z532 107),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1695 65),Z5686,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z7104,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3799⟩,⟨⟨(R u1 Z821 1),(R (R Z5117 u84 84) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),(R Z6194 u28 28),(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,⟨(R u121 Z2961 121),(R Z7496 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5335 u90 90),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6793,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3352⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4924 u14 14) u78 78) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1469 u30 30),(R Z5519 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6891 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3635⟩,⟨⟨Z583,(R (R Z5007 u14 14) u78 78),Z583,Z583⟩,⟨Z1735,Z5746,Z1735,Z1735⟩,⟨(R u117 Z2758 117),Z7195,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3864⟩,⟨⟨Z879,(R Z5151 u84 84),Z879,Z879⟩,⟨Z1937,(R Z6394 u116 116),Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z7588 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4772,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z5358 u90 90),Z1235,Z1235⟩,⟨Z2322,Z6815,Z2322,Z2322⟩,Z3427⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),Z5580,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2567,Z7037,Z2567,Z2567⟩,Z3691⟩,⟨⟨Z641,(R (R Z5040 u14 14) u78 78),Z641,Z641⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨(R u120 Z2856 120),(R Z7297 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R Z941 u3 3),(R Z5198 u90 90),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z2024 u104 104),(R Z6646 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7668 u104 104),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z4828 u96 96),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R Z6841 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4965 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5642 u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2619,(R Z7072 u28 28),Z2619,Z2619⟩,Z3754⟩,⟨⟨Z754,(R (R Z5076 u84 84) u90 90),Z754,Z754⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨(R u57 Z2940 57),(R Z7444 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨Z989,(R Z5237 u96 96),Z989,Z989⟩,⟨Z2136,Z6740,Z2136,Z2136⟩,⟨Z3211,(R (R Z7752 u28 28) u116 116),Z3211,Z3211⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5317 u90 90),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6773,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R u126 Z3302 126)⟩,⟨⟨Z292,(R (R (R Z4909 u14 14) u78 78) u84 84),Z292,Z292⟩,⟨Z1391,(R Z5441 u96 96),Z1391,Z1391⟩,⟨Z2437,(R Z6869 u104 104),Z2437,Z2437⟩,Z3593⟩,⟨⟨Z546,(R (R Z4991 u14 14) u78 78),Z546,Z546⟩,⟨(R u65 Z1703 65),Z5692,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z7130 u28 28),Z2670,Z2670⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R (R Z5126 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6298,Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7513,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4751 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5341 u90 90) u96 96),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 Z2280 108),Z6797,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R (R Z4929 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1478,Z5531,Z1478,Z1478⟩,⟨(R Z2504 u104 104),Z6895,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3645⟩,⟨⟨(R u108 Z588 108),(R (R Z5014 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,Z5773,Z1744,Z1744⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3874⟩,⟨⟨Z897,(R Z5172 u84 84),Z897,Z897⟩,⟨Z1957,(R Z6474 u104 104),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7592 u28 28) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4788 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1245 57),(R Z5365 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,(R Z6819 u28 28),Z2332,Z2332⟩,Z3439⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u23 Z1555 23),(R Z5592 u96 96),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2579,Z7044,Z2579,Z2579⟩,Z3708⟩,⟨⟨(R Z649 u78 78),(R (R Z5046 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5978,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u117 Z2863 117),(R Z7322 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3984⟩,⟨⟨(R Z967 u84 84),(R Z5207 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6717,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7716 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4392⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4841,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1363 u28 28),(R Z5403 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3515⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4969 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1614,Z5653,Z1614,Z1614⟩,⟨Z2634,Z7076,Z2634,Z2634⟩,Z3759⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),(R (R Z5086 u84 84) u90 90),(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨Z1828,Z6090,Z1828,Z1828⟩,⟨(R u57 Z2944 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4070 u14 14) u78 78) u96 96)⟩,⟨⟨(R u23 Z1034 23),Z5251,(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨(R Z2157 u44 44),(R Z6746 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3234 u64 64),(R (R Z7766 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4736 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,(R Z5325 u90 90),Z1116,Z1116⟩,⟨(R u107 Z2241 107),Z6780,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5462,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2444 107),(R Z6881 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3614⟩,⟨⟨Z557,(R (R Z4996 u14 14) u78 78),Z557,Z557⟩,⟨Z1714,Z5701,Z1714,Z1714⟩,⟨Z2680,(R Z7150 u116 116),Z2680,Z2680⟩,Z3840⟩,⟨⟨(R u65 Z854 65),(R Z5132 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z6318,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7550 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4755 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1151 23),(R (R Z5346 u90 90) u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u108 Z2288 108),Z6806,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3380⟩,⟨⟨(R Z386 u104 104),(R (R Z4935 u14 14) u78 78),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1485,Z5544,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6900,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3661⟩,⟨⟨(R u108 Z592 108),(R (R Z5020 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1752,Z5818,Z1752,Z1752⟩,⟨(R u62 Z2790 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨(R Z913 u84 84),(R Z5182 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1975 u118 118),(R (R Z6550 u28 28) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3057 121),Z7598,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4799,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5372 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),Z6823,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩,⟨⟨Z440,(R (R Z4954 u14 14) u78 78),Z440,Z440⟩,⟨(R u23 Z1562 23),(R Z5601 u96 96),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2585,(R Z7051 u116 116),Z2585,Z2585⟩,Z3715⟩,⟨⟨(R u71 Z739 71),(R Z5058 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5998,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z7360 u28 28) u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,Z4006⟩,⟨⟨Z973,Z5216,Z973,Z973⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6726 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7738 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4416⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4848,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1370,(R Z5417 u90 90),Z1370,Z1370⟩,⟨(R u126 Z2391 126),(R Z6851 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R (R Z4974 u14 14) u78 78),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1659,Z5662,Z1659,Z1659⟩,⟨Z2652,Z7084,Z2652,Z2652⟩,Z3764⟩,⟨⟨Z802,(R Z5096 u84 84),Z802,Z802⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u57 Z2948 57),Z7461,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z5261,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2162 u44 44),Z6755,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3246,(R (R Z7789 u104 104) u116 116),Z3246,Z3246⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4740 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u118 118),(R Z5329 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6786,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3337⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5502,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2458,Z6887,Z2458,Z2458⟩,Z3619⟩,⟨⟨Z578,(R (R Z5002 u14 14) u78 78),Z578,Z578⟩,⟨Z1726,Z5726,Z1726,Z1726⟩,⟨(R Z2687 u56 56),(R (R Z7165 u104 104) u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3860⟩,⟨⟨Z868,(R Z5138 u84 84),Z868,Z868⟩,⟨Z1928,(R Z6362 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z7572,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4763 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1187 23),(R Z5353 u90 90),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨Z2310,Z6810,Z2310,Z2310⟩,Z3417⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1496 u125 125),Z5565,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3670⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R (R Z5034 u14 14) u78 78),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1757,Z5855,Z1757,Z1757⟩,⟨(R u23 Z2843 23),(R Z7276 u116 116),(R u23 Z2843 23),(R u23 Z2843 23)⟩,Z3882⟩,⟨⟨Z917,(R Z5193 u90 90),Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z6566 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7613 u104 104),Z3071,Z3071⟩,Z4316⟩⟩,⟨⟨⟨Z141,(R Z4813 u96 96),Z141,Z141⟩,⟨Z1296,(R Z5377 u90 90),Z1296,Z1296⟩,⟨Z2348,Z6830,Z2348,Z2348⟩,Z3471⟩,⟨⟨(R Z461 u14 14),(R (R Z4959 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1592,(R Z5609 u96 96),Z1592,Z1592⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7066 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3739⟩,⟨⟨(R u71 Z746 71),(R Z5071 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R Z6022 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7409 u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,Z4046⟩,⟨⟨Z980,Z5224,Z980,Z980⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6735,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),(R (R Z7743 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4867,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),Z6857,(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,Z3569⟩,⟨⟨Z522,(R (R (R Z4980 u14 14) u78 78) u96 96),Z522,Z522⟩,⟨(R u1 Z1674 1),Z5670,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2658,Z7095,Z2658,Z2658⟩,Z3782⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5105 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u108 Z1859 108),(R Z6162 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2953 121),(R Z7472 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨Z1079,Z5276,Z1079,Z1079⟩,⟨Z2187,(R Z6759 u104 104),Z2187,Z2187⟩,⟨(R Z3259 u125 125),(R (R Z7825 u104 104) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩,Z4654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28744 ok28744)
