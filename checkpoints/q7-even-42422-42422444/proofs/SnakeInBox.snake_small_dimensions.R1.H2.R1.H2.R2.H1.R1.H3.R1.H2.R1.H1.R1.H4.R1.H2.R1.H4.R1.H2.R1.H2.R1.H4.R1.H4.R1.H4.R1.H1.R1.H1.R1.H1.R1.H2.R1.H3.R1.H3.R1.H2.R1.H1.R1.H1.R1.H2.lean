import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178857) (lf 1071957875511640072) (lf 155653)) (node (lf 11476967587) (lf 7822239225953552613400) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8043735279319965663286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1130488178931875862) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79791760605864921497911300) (lf 102263641554984) (lf 765699907515662356) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 94565113888808) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 13690830912) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1103473179177041956) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 837769595577647158) (lf 738678310154043418) (lf 1187981)) (node (lf 3557187619) (lf 136347495776296) (lf 3557187619) (lf 3557187619)) (node (lf 1843401) (lf 8265123246295321624660) (lf 1843401) (lf 1843401)) (node (lf 3252619) (lf 134703329247300) (lf 3252619) (lf 3252619))) (node (node (lf 10805780631) (lf 1026940571136852058) (lf 7453376408669798318116) (lf 10805780631)) (node (lf 35738356244535) (lf 900822184887795764) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304993) (lf 1130507969201946632) (lf 15101304993) (lf 15101304993)) (node (lf 3375413) (lf 720658412878348296) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3252619) (lf 6124985642184786214924) (lf 1204359)) (node (lf 125905692565667) (lf 981868287690801176) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646791) (lf 954865381221597242) (lf 1646791) (lf 1646791)) (node (lf 109412288176132714901618730) (lf 1103503964563554326) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1663115) (lf 9329000488) (lf 765693307493105684) (lf 1663115)) (node (lf 97318390292645) (lf 12214255656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843405) (lf 136347495776320) (lf 1843405) (lf 1843405)) (node (lf 2007253) (lf 1130525563267301412) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 1035930178205564986) (lf 101166076919844) (lf 12013723795)) (node (lf 30239992635415) (lf 7379535393577343860780) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 125358956118106) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 138001460822078) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 125353654567012) (lf 855775195645329446) (lf 6107389979)) (node (lf 175926223028272) (lf 1026930672914726964) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8191047997842755108872) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 7305586270103599759372) (lf 2483134469)) (node (lf 127005875364007) (lf 9150503878454858579992) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 8265096210403906191418) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 1130511268944838682) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139275) (lf 1026915282369413164) (lf 792721505414152214) (lf 139275)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 9150566955237920948296) (lf 14698569923) (lf 14698569923)) (node (lf 16712130745) (lf 1130525563401519142) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558434312338) (lf 954873081225707592) (lf 891809493980594224) (lf 116558434312338)) (node (lf 105015642742935) (lf 9150503889449974857772) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 15435907174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490073) (lf 1103512763877933126) (lf 3490073) (lf 3490073))) (node (node (lf 156132396138508) (lf 83566373699608) (lf 891813893100847152) (lf 156132396138508)) (node (lf 15235375299) (lf 14227767348) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103489670241091596) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 828752500516749320) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 954846693215076376) (lf 828753600296828940) (lf 1105927)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 125356808634426) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 12349341819) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 116557561364532) (lf 7305676347593705472022) (lf 1433739)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 1728663) (lf 8486457149184428113996) (lf 1728663) (lf 1728663)) (node (lf 2105581) (lf 138000118644778) (lf 2105581) (lf 2105581))) (node (node (lf 100615985504407) (lf 1035940073810214988) (lf 108862389420102) (lf 100615985504407)) (node (lf 11585104751532957909034) (lf 125355869110316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321435) (lf 87970057986056) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 828739306377019400) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 8412490000317058220056) (lf 111063023288394) (lf 12819095703)) (node (lf 112713432342661) (lf 868404) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805189808295) (lf 87970863341588) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244383) (lf 828755799051681800) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 7305793433487435923464) (lf 286731)) (node (lf 12013854883) (lf 819738702179123224) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 116560447045686) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030211084363) (lf 1130493676490096662) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7379382255801213173892) (lf 109960223064104) (lf 882793497827508244) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 102258474123304) (lf 59926672416811) (lf 59926672416811)) (node (lf 1827023) (lf 116555346772032) (lf 1827023) (lf 1827023)) (node (lf 2056371) (lf 1103478676735262756) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 981884783653765174) (lf 101165808435226) (lf 11879587985)) (node (lf 12282388643) (lf 94562295382060) (lf 12282388643) (lf 12282388643)) (node (lf 1646745) (lf 1008922871877861460) (lf 1646745) (lf 1646745)) (node (lf 3350935) (lf 134705074077790) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 119856096428122) (lf 765703203097755686) (lf 101715631349909)) (node (lf 11732412989545260630046) (lf 1035930175722176564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17248821409) (lf 1103490769484300296) (lf 17248821409) (lf 17248821409)) (node (lf 3506485) (lf 7231799291609604079624) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3449251) (lf 7010429357724455305228) (lf 1335435)) (node (lf 1026915284114751620) (lf 10201071640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 12482773050) (lf 13490495625) (lf 13490495625)) (node (lf 7315742765) (lf 1103512760656707606) (lf 7315742765) (lf 7315742765))) (node (node (lf 5167521805) (lf 94561490010123) (lf 101165002719252) (lf 5167521805)) (node (lf 95119232770189) (lf 981886979388424232) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 918844282260521032) (lf 1843345) (lf 1843345)) (node (lf 7986798647) (lf 1130496976098770982) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 792724804620124198) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 837764095804915756) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002698) (lf 14630600794) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 1130514570298343492) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 15301959780) (lf 891803992664358950) (lf 120407194820755)) (node (lf 5033730115) (lf 13422362676) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 134700912967692) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 792721504474628104) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 83572212170776) (lf 747685508469276684) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8412670144302153367576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 116560715481146) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 137999044902938) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 1116987274916986924) (lf 87970997403670) (lf 385035)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685304852) (lf 123158724870216) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007723) (lf 1130534359494672422) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 1035937874518523976) (lf 108864000491590) (lf 1237015)) (node (lf 9076626847213796245654) (lf 954857686116761644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 16443179131) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 134703731245130) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 900803493189976088) (lf 8781541988576371720240) (lf 4228112411)) (node (lf 55530505183301) (lf 1117012562409111604) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427989127207) (lf 1130514566540247052) (lf 65427989127207) (lf 65427989127207)) (node (lf 3457357) (lf 8191093033839028895752) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 1026904287253135384) (lf 7453376395475658784780) (lf 581639)) (node (lf 58827831861283) (lf 126454038577176) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980237) (lf 12483117114) (lf 13758980237) (lf 13758980237)) (node (lf 1007667) (lf 134703329050692) (lf 1007667) (lf 1007667))) (node (node (lf 1695879) (lf 125353386082356) (lf 7453277321781414592534) (lf 1695879)) (node (lf 16040583343) (lf 1117012562409111592) (lf 16040583343) (lf 16040583343)) (node (lf 2023623) (lf 981896876067078220) (lf 2023623) (lf 2023623)) (node (lf 2007261) (lf 1130507971886301232) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 13691347020) (lf 747687705076613156) (lf 12282159251)) (node (lf 103916399648923) (lf 136350985551916) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070879) (lf 1103472077786349576) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 8190984947447971807240) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954585) (lf 900803493190074392) (lf 1071964470836527172) (lf 123705863954585)) (node (lf 117111747289221) (lf 8486340043499488362550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 1130494775867523092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408225) (lf 8191120055436793167880) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 891787499989942280) (lf 548899)) (node (lf 8338730055520019054755) (lf 7822257240352062128152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 134702523662358) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1138699) (lf 116557561364520) (lf 87970863185940) (lf 1138699)) (node (lf 26941055082509) (lf 119852807651368) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1026940568519524416) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 1103486373316771876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 12214255627) (lf 87971265839130) (lf 1543675923)) (node (lf 837769598262853778) (lf 94565113954348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711852233) (lf 125358553464916) (lf 16711852233) (lf 16711852233)) (node (lf 3178761) (lf 138004682702958) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 14630469643) (lf 855785095410728998) (lf 12416393365)) (node (lf 105015844192430) (lf 112155286831156) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 1130525561388253192) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 6051225685288554807304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3187075) (lf 8191020978444014092300) (lf 1597603)) (node (lf 1368103) (lf 8412616101106624823320) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 900822187169611834) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429720636300764741676) (lf 1103472078994309146) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743109) (lf 837764092583575559) (lf 891794097059708948) (lf 95117487743109)) (node (lf 103915460010125) (lf 1116994970222805032) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933395) (lf 8412670170690432434248) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 138001058676774) (lf 2023655) (lf 2023655))) (node (node (lf 5704458261) (lf 109960223064128) (lf 91270203375654) (lf 5704458261)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350227) (lf 126458870415456) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162391) (lf 138001863475268) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 1117019160754192486) (lf 8781650069469870669862) (lf 981871590588432522)) (node (lf 6644392003) (lf 1117004865827602484) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076771388835266596) (lf 1130494775330652172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 891800696276959240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 83572212269080) (lf 855771899526365196) (lf 13221568645)) (node (lf 57727112241189) (lf 116558433779736) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 981886980462428218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958065) (lf 134701315784742) (lf 1958065) (lf 1958065))) (node (node (lf 647215) (lf 4295393291) (lf 7305649325995941199894) (lf 647215)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 14295916741) (lf 125357748158536) (lf 14295916741) (lf 14295916741)) (node (lf 2056379) (lf 1130507971483648042) (lf 2056379) (lf 2056379))) (node (node (lf 10256524826167014998022) (lf 1117002667811340360) (lf 130854233047150) (lf 10256524826167014998022)) (node (lf 12416630936) (lf 981879283881033772) (lf 12416630936) (lf 12416630936)) (node (lf 14832804045) (lf 16442679400) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 138003608305758) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 1026904284635398168) (lf 104465953521726) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1117015860944044084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 137998105378828) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 828753600028393480) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 1116976279532273688) (lf 6272568606372032331796) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 94561490010152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 1008916274136809536) (lf 14832738445) (lf 14832738445)) (node (lf 111830139851395718072385586) (lf 134703731703882) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842271574581133446) (lf 9060565044) (lf 7453367393773962166294) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 1117015860944044072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161600663) (lf 123158993305676) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 1130514568956166192) (lf 1810621) (lf 1810621))) (node (node (lf 13745439023113) (lf 1026937272601968724) (lf 7305703376888051138596) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 954863182198259764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 23623114846) (lf 1130494775062216712) (lf 23623114846) (lf 23623114846)) (node (lf 3326251) (lf 6493920521460625080328) (lf 3326251) (lf 3326251))) (node (node (lf 123156108132496) (lf 1035911484024455192) (lf 8781650087062056714310) (lf 123156108132496)) (node (lf 7822338331541218279556) (lf 954863182198341686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539297) (lf 7305703361494888349704) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 5534689831825006821388) (lf 1204357)) (node (lf 55528357437477) (lf 9150422813661565763608) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 126456051843126) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609034) (lf 1103489670912180246) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 614411) (lf 125351036780555) (lf 6494001592850987663380) (lf 614411)) (node (lf 11068262641749675245580) (lf 426024) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695949) (lf 1117015860944044096) (lf 1695949) (lf 1695949)) (node (lf 958549) (lf 1130512369127571492) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 954865384912748602) (lf 882806692369694746) (lf 10403094675)) (node (lf 1387172460461588500) (lf 7822239236948668891180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101141145) (lf 14227947604) (lf 15101141145) (lf 15101141145)) (node (lf 3293449) (lf 1130512370872401982) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 123154362876000) (lf 999900283486847014) (lf 12416393353)) (node (lf 860289795624386718) (lf 136347495432244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 1130534357481406472) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 828747002958528520) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 6051207673089068548108) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 109961363914776) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 8043699252721969889338) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 1130500273828397082) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 918828887084204043) (lf 7010456384819777716246) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 125351036977192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 116561655005256) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 1103490771497566246) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235091) (lf 126453166161984) (lf 909820593955225642) (lf 117108257235091)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 126459138850916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 1130514570432561222) (lf 3293463) (lf 3293463))) (node (node (lf 1812111373) (lf 868363) (lf 7453376411968333201450) (lf 1812111373)) (node (lf 15235326147) (lf 1026937269984591924) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 1130500272888872972) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 1071944681372106760) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 900803497418096664) (lf 6272631652368769122316) (lf 11074183301)) (node (lf 26940786647049) (lf 9150566928849641881624) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 8486511182484352008250) (lf 59928551710733) (lf 59928551710733)) (node (lf 958563) (lf 134701986873392) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 112155286732811) (lf 828753600967917590) (lf 1302673)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1117002666804592712) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 1130512369530224682) (lf 2056429) (lf 2056429))) (node (node (lf 10256632915856606773254) (lf 13422911560) (lf 1071961175657136190) (lf 10256632915856606773254)) (node (lf 136351858475160) (lf 9150593961442522431532) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034719) (lf 1130484879457419272) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227941) (lf 5460866824533992112136) (lf 3227941) (lf 3227941))) (node (node (lf 14966595743) (lf 6715389545532692463640) (lf 999906881764573252) (lf 14966595743)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 1130485979774369812) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 8191102041038283653128) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 9060122664) (lf 720660612706942996) (lf 40134926016521)) (node (lf 6862972516324592599178) (lf 918828887084204072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 981896874993221696) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 16442982504) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 425991) (lf 8191264178321450680342) (lf 3288473609)) (node (lf 97318457409680) (lf 1117018059967332392) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843413) (lf 126457528238156) (lf 1843413) (lf 1843413)) (node (lf 3162371) (lf 1130534360165761072) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 116555346771979) (lf 891813892295540772) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 100062672109620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1130500272620437512) (lf 1843423) (lf 1843423)) (node (lf 3178801) (lf 7453151213295266594824) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 6863008534118911098904) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 12214337590) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273269289) (lf 1103492969312894996) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457381) (lf 891813890416492552) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 7305766411889671651336) (lf 286725)) (node (lf 12013838499) (lf 8043600154838469885976) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 8265096208204882935862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196222757368004680) (lf 134700913049622) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 79791760605869319544422404) (lf 102263909990440) (lf 792721505279934484) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 1116987273641295912) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 981901273039798336) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1130494776941264932) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 100059853537291) (lf 747685509408800794) (lf 10805715081)) (node (lf 3557187603) (lf 868392) (lf 3557187603) (lf 3557187603)) (node (lf 2040033) (lf 8486484175180238897236) (lf 2040033) (lf 2040033)) (node (lf 3260675) (lf 134703463465030) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 1035947770123173978) (lf 891802893152731172) (lf 101715094462601)) (node (lf 35738356244527) (lf 954865381221548084) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304993) (lf 1103489669972656136) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 6272568599774962565128) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3375481) (lf 6272559594774731063308) (lf 1335431)) (node (lf 125905692565637) (lf 1026904284635594776) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 981886979388473402) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 1130525562327777302) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 136348502523944) (lf 792714905257377812) (lf 1155085)) (node (lf 103915728511147) (lf 102258876825640) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679505) (lf 868416) (lf 1679505) (lf 1679505)) (node (lf 2023543) (lf 134701181108260) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 102263641948218) (lf 891802896910827556) (lf 14161207443)) (node (lf 34638307581975) (lf 7527109346167288709164) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1035947768177016922) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 1130534361105285182) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 882796793409601574) (lf 50031738740763)) (node (lf 21475369008) (lf 1035937872303685684) (lf 21475369008) (lf 21475369008)) (node (lf 59930430971973) (lf 1130485979237498892) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 738678308946083848) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 7453160222693544607756) (lf 4630618117)) (node (lf 819750800901554310) (lf 112160387203096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 8486457139288823463994) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648378493627121710) (lf 1130512368456482842) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 253969) (lf 1035922481624170540) (lf 101165808402454) (lf 253969)) (node (lf 3288719403) (lf 1026930672914726952) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 119860189937736) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 134701315325990) (lf 17249018041) (lf 17249018041))) (node (node (lf 954846693886673028) (lf 954873077803057163) (lf 96767761514544) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 112161729380396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 136354877866086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 1130534361642156102) (lf 3162395) (lf 3162395))) (node (node (lf 19059081228) (lf 819738698689347608) (lf 101166881767472) (lf 19059081228)) (node (lf 8338874188302428700867) (lf 1008926169741606964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273482279) (lf 1103490769752735756) (lf 57731273482279) (lf 57731273482279)) (node (lf 3293515) (lf 7010501413119470108680) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 981868290979348504) (lf 828755799320117260) (lf 73735)) (node (lf 58826892337187) (lf 9150611964845915668504) (lf 58826892337187) (lf 58826892337187)) (node (lf 1495254455082844172) (lf 1035930175990972474) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 974899) (lf 16845832352) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 119852807651339) (lf 7453250300183650320406) (lf 1695883)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 1827015) (lf 954875278302806092) (lf 1827015) (lf 1827015)) (node (lf 2105565) (lf 1130534359763107882) (lf 2105565) (lf 2105565))) (node (node (lf 10671562903) (lf 112157300195339) (lf 130852622024808) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 126455380754476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321423) (lf 134700912934920) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 7010393326728413020168) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 819738698689445912) (lf 130854232637544) (lf 14966579351)) (node (lf 125908377215173) (lf 16643981364) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 137999447916564) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277151) (lf 7010528434717234380808) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 7453367386077380771848) (lf 548875)) (node (lf 15235080355) (lf 100065759117336) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 8265123229802647207990) (lf 15503794375) (lf 15503794375)) (node (lf 61030211084331) (lf 1130494776001740822) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 900799099506311300) (lf 109960491499560) (lf 891800697082265620) (lf 900799099506311300)) (node (lf 24741897609229) (lf 4295393320) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 1117009263874179136) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 1130500274499485732) (lf 1859795) (lf 1859795))) (node (node (lf 1319057) (lf 1035927979182309430) (lf 855771900465889306) (lf 1319057)) (node (lf 12282388627) (lf 918828887084269612) (lf 12282388627) (lf 12282388627)) (node (lf 2039961) (lf 123159530176596) (lf 2039961) (lf 2039961)) (node (lf 3449251) (lf 138003608961118) (lf 3449251) (lf 3449251))) (node (node (lf 10805780629) (lf 1117012563684425818) (lf 828759099599880230) (lf 10805780629)) (node (lf 105015911309487) (lf 102261695397940) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821409) (lf 1130512367248523272) (lf 17248821409) (lf 17248821409)) (node (lf 3522869) (lf 7453160220494521352200) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3473785) (lf 7231790286609372577804) (lf 1597579)) (node (lf 125355399856260) (lf 7527172385566955733016) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 7822320309438543102010) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 1130534358420930582) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167489029) (lf 94567328546860) (lf 7305793440084505690132) (lf 5167489029)) (node (lf 103915728511141) (lf 1008908577555300392) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008919579920498832) (lf 9150503904843137646664) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16712130791) (lf 1103478676869480486) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 12483354682) (lf 101166211137574) (lf 1220629)) (node (lf 11437512784544503578662) (lf 102266124582956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002650) (lf 136354072559706) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 1103503967650562116) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 126452897759334) (lf 8781541983078813581350) (lf 120409073901723)) (node (lf 5033746499) (lf 954875276826345524) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 137999447851020) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 101165808287752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 774702701744422923) (lf 765699906978791436) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8486457120597125791768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 8265123232001670463546) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 100064886702132) (lf 6272631657866327261206) (lf 385031)) (node (lf 3154468903) (lf 13422362664) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 8486529204579442917448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 1103478677137915946) (lf 1007707) (lf 1007707))) (node (node (lf 30238247673875) (lf 1035937874786959432) (lf 111063023747146) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 9150539918246993887276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 138001460928574) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 138002266128458) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 918817891967893528) (lf 891817192172601406) (lf 6375596059)) (node (lf 55531042054213) (lf 14630469684) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1103503963892465676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 738665112659066888) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 1035911486507892760) (lf 8781541968785162420236) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1116976278525526040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 136351925076026) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 138001863934020) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 125351036878859) (lf 855785094336987158) (lf 1433759)) (node (lf 8781505959783715651750) (lf 14630469672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1630359) (lf 9150566957436944203852) (lf 1630359) (lf 1630359)) (node (lf 2007229) (lf 1130511270421233712) (lf 2007229) (lf 2007229))) (node (node (lf 12282224791) (lf 981901276328181844) (lf 6494019616045590200356) (lf 12282224791)) (node (lf 103916399583387) (lf 837769590141796404) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 1130493675550572552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 5682263782215928414216) (lf 3244331) (lf 3244331))) (node (node (lf 88521290481808) (lf 981868287690702872) (lf 8191264204709729747014) (lf 88521290481808)) (node (lf 125907840311429) (lf 837769593363054646) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 134702523645972) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440993) (lf 765686710423339016) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 8781541966586139164680) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8043618169236979400728) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 61030076801067) (lf 138001058545686) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 106507) (lf 119856096297000) (lf 1071944682177413140) (lf 106507)) (node (lf 59926672416805) (lf 123151745187880) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 119853881704512) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 1130507971080994852) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 12214951990) (lf 6493992588950267789338) (lf 1812111379)) (node (lf 1387172460461703204) (lf 1116987273641361452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295834777) (lf 1035944469642133588) (lf 14295834777) (lf 14295834777)) (node (lf 3211529) (lf 1103489673596534846) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349897) (lf 14630871130) (lf 882806693175001126) (lf 101715631349897)) (node (lf 105015844192414) (lf 116553870213172) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181492323) (lf 134699302060040) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 6125012661583527231496) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 666609717644263436) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8486403077401597247512) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829174317131) (lf 9150485882748046737466) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941733) (lf 1130493676758532122) (lf 1941733) (lf 1941733))) (node (node (lf 112711552868493) (lf 837764098019508268) (lf 909808495569223700) (lf 112711552868493)) (node (lf 130303739076749) (lf 12482723880) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 8486457146985404858440) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 1130507971215212582) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 109955995140107) (lf 1071947981517602854) (lf 46732801155093)) (node (lf 101717107957911) (lf 8486403088396713525292) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 15033253984) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 1103512763743715396) (lf 3211543) (lf 3211543))) (node (node (lf 981886983952621706) (lf 15435874315) (lf 7453277332776530870314) (lf 981886983952621706)) (node (lf 13356277955) (lf 13690830900) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304034852) (lf 1103475376589717516) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 909815094786473992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 837753102903230488) (lf 891800696545394700) (lf 10000375941)) (node (lf 26940786663433) (lf 8412697165899917639704) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 9150566947541339553850) (lf 1679437) (lf 1679437)) (node (lf 1941681) (lf 137999850668070) (lf 1941681) (lf 1941681))) (node (node (lf 81605370723245044590002182) (lf 9328656436) (lf 7453223278585886048278) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 112157300195368) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 1035937872572366920) (lf 14832804037) (lf 14832804037)) (node (lf 1007725) (lf 1103489672254357546) (lf 1007725) (lf 1007725))) (node (node (lf 10256632915856673923090) (lf 1117002668079775816) (lf 882809991307231294) (lf 10256632915856673923090)) (node (lf 16644513974) (lf 9150566939844758159404) (lf 16644513974) (lf 16644513974)) (node (lf 1008927827197329612) (lf 1103458883646619656) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3490077) (lf 1130534363252768862) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 1116976278524985368) (lf 1071961177267748926) (lf 10805829787)) (node (lf 112713432342723) (lf 15033172020) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214755541699262988326) (lf 1103512759985618956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 7010510420318724866056) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 10201653272) (lf 6493929535256949604372) (lf 1122313)) (node (lf 102816082665643) (lf 819749693805658152) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480269) (lf 1117002666804314176) (lf 15906480269) (lf 15906480269)) (node (lf 2023669) (lf 138002266587210) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 7113965579) (lf 7453376400973216923670) (lf 1187857)) (node (lf 11215908654132681310224) (lf 15033172008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716423) (lf 1026932872340865100) (lf 16577716423) (lf 16577716423)) (node (lf 9445858999802391134396) (lf 1130525564072607792) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 153933305790484) (lf 1035944471588290644) (lf 7453277329477995986980) (lf 153933305790484)) (node (lf 9224227824150620029082) (lf 981884780365135924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 23623114846) (lf 1103475376321282056) (lf 23623114846) (lf 23623114846)) (node (lf 3375405) (lf 828743704423596040) (lf 3375405) (lf 3375405))) (node (node (lf 1008894837821472912) (lf 83569997676568) (lf 1071965570348154950) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 1026920777310011446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 1103489670777962516) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375461) (lf 792708308187611144) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 5682263784414951669772) (lf 1335429)) (node (lf 55528894308389) (lf 102264782405656) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259970569) (lf 1116992771199942710) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609002) (lf 1130511268676403222) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155211) (lf 125353654517800) (lf 828753600833699860) (lf 1155211)) (node (lf 11068532859376786292772) (lf 100059853537320) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695945) (lf 15033172032) (lf 1695945) (lf 1695945)) (node (lf 958517) (lf 1103492970386636836) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 981886982408585274) (lf 101165405372442) (lf 12013707411)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 136353669906516) (lf 16711753881) (lf 16711753881)) (node (lf 3326217) (lf 1130514569895690302) (lf 3326217) (lf 3326217))) (node (node (lf 6789122479188201341064) (lf 1117015861950873696) (lf 101166210678822) (lf 6789122479188201341064)) (node (lf 175926223028272) (lf 524340) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 666609718516678668) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 7010456377123196321800) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 6272568601973985820684) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 7822338305145354944536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 918836585679126586) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 134702523695130) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 954857688062918700) (lf 8191048005539336503318) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 136347495432232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794259) (lf 8265123239698251857992) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 1130512369261789222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108257235077) (lf 136348770959424) (lf 93469226631210) (lf 117108257235077)) (node (lf 135802102669479) (lf 8412634126500250615852) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1117018059967381604) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 1130525565549002822) (lf 3326231) (lf 3326231))) (node (node (lf 156132396138508) (lf 1138794) (lf 8781541985277836836906) (lf 156132396138508)) (node (lf 13624729795) (lf 1035944469373550644) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 134702523580428) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 6125057697579801018376) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 900803497686532120) (lf 6493992581253686394892) (lf 13221666949)) (node (lf 57727649128485) (lf 119856968712216) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 1008908578226700346) (lf 59928551661581) (lf 59928551661581)) (node (lf 958547) (lf 138000521756720) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 112159514787892) (lf 8781397859094644441110) (lf 1433745)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 13422641224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 1103492970789290026) (lf 2056413) (lf 2056413))) (node (node (lf 87421443301523) (lf 954875276826345483) (lf 891820489096872004) (lf 87421443301523)) (node (lf 16644513944) (lf 123156845821996) (lf 16644513944) (lf 16644513944)) (node (lf 12913153249393756454942) (lf 1103464381204840456) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 5534653800828964536328) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 774702703086764056) (lf 107764488405060) (lf 10671579287)) (node (lf 125908377182403) (lf 15301640244) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1103466581033435156) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 747672311913824264) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134926082057) (lf 3489988619) (lf 7453178241490100633620) (lf 40134926082057)) (node (lf 783720904639398026) (lf 981879282806915112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1008918473160097856) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 16845635688) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 425995) (lf 909809595080851478) (lf 9731940489)) (node (lf 1466419) (lf 15301640232) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 1117004865827848268) (lf 1745097) (lf 1745097)) (node (lf 3187075) (lf 134702926594110) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 116557561544788) (lf 909828290805055524) (lf 10268893333)) (node (lf 12685107373) (lf 1116992771199516724) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 134702523547656) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 8191020976244990836744) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 819738699360550936) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1103503964429336596) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 909828288926007304) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 7453340364479616499720) (lf 548869)) (node (lf 15235063971) (lf 8412535036313332006936) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 8412670160794827784246) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282196222757367775272) (lf 137999447932950) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 79791760605869320014209030) (lf 4295294987) (lf 101165808386068) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 11543085096) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 1008922871206674496) (lf 1695947) (lf 1695947)) (node (lf 2056419) (lf 1103475378200330276) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 100064886784054) (lf 765699907918315546) (lf 11879456905)) (node (lf 3959873587) (lf 16643981352) (lf 3959873587) (lf 3959873587)) (node (lf 1843353) (lf 119860995244116) (lf 1843353) (lf 1843353)) (node (lf 3293443) (lf 134703731900490) (lf 3293443) (lf 3293443))) (node (node (lf 10268893321) (lf 1035947770391609434) (lf 8781541981979301953572) (lf 10268893321)) (node (lf 96111964126363120197550110) (lf 1008908577555300404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2105569) (lf 1130511267736879112) (lf 2105569) (lf 2105569)) (node (lf 3424565) (lf 828744803935240200) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3408249) (lf 6493920523659648335884) (lf 1597575)) (node (lf 94569074278532) (lf 83569997774872) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 1008908577555349562) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 134700241584150) (lf 7315742821) (lf 7315742821))) (node (node (lf 24740152582149) (lf 136348770959400) (lf 855785094202769428) (lf 24740152582149)) (node (lf 97318390292621) (lf 900822184887795752) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843401) (lf 16643981376) (lf 1843401) (lf 1843401)) (node (lf 8121147495) (lf 1103512761596231716) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 102261695397899) (lf 90170691747876) (lf 12013756563)) (node (lf 65425170161703) (lf 7822257251347178405932) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 126458467762266) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 15301927012) (lf 7453376409769309945894) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 109958276907060) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 1103466580496564236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 747685508200841224) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 136348770959367) (lf 8781325796003048243212) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8043735262827291246616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 954865382698156090) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648378493358686254) (lf 1130514567479771162) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385041) (lf 94565113888779) (lf 882793497961725974) (lf 385041)) (node (lf 3288719399) (lf 1035937872303685672) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 8412724213885960978504) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 137999850209318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558232961156) (lf 981894679258415176) (lf 104465953980478) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 8265096202707324796972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 16643981418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 1103503968053215306) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 837753097467265048) (lf 7453376415266868084784) (lf 1302559)) (node (lf 1613893) (lf 1026940568519524404) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1130512367516958732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 7305649318299359805448) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 1008889888475185176) (lf 891813890684928012) (lf 188423)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980293) (lf 126456320278586) (lf 13758980293) (lf 13758980293)) (node (lf 1007715) (lf 134702926397502) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 119856096297012) (lf 8781415873493153955862) (lf 1302663)) (node (lf 12819226791) (lf 1035947767908483112) (lf 12819226791) (lf 12819226791)) (node (lf 2023647) (lf 9150539935839179931724) (lf 2023647) (lf 2023647)) (node (lf 2105533) (lf 134702523875376) (lf 2105533) (lf 2105533))) (node (node (lf 12282175639) (lf 1117004867103031372) (lf 6494001601647080685604) (lf 12282175639)) (node (lf 11585104749883086422042) (lf 1116987273641803820) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321375) (lf 87970058035208) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 7305541231908302716936) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 837753097467363352) (lf 891817186803892286) (lf 14966841503)) (node (lf 125907571875973) (lf 7822257256844736544822) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 1103472078591655956) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293535) (lf 7305676339897124077576) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 286739) (lf 3342701) (lf 7453376393276635529224) (lf 286739)) (node (lf 12013887651) (lf 837753097870065688) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 8486484158687564480566) (lf 15503777987) (lf 15503777987)) (node (lf 59930565173323) (lf 1130496975025029142) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 900803497552822404) (lf 116557292929064) (lf 909815095591780372) (lf 900803497552822404)) (node (lf 59926403964965) (lf 109955995041832) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 14227767360) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 134702523777060) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 100064887128118) (lf 891800697484918810) (lf 1450129)) (node (lf 12550824099) (lf 954857684640104492) (lf 12550824099) (lf 12550824099)) (node (lf 15101239497) (lf 1026937270387376212) (lf 15101239497) (lf 15101239497)) (node (lf 3514795) (lf 16443179112) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 14630469639) (lf 7305703377987562766374) (lf 101715094446217)) (node (lf 105015911309471) (lf 12482723892) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8191029983444245594120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3506553) (lf 7305577262904345001996) (lf 1335443)) (node (lf 1026915284114751620) (lf 7822320290746845429784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646729) (lf 8043681238323460374586) (lf 1646729) (lf 1646729)) (node (lf 7315693613) (lf 134700913082394) (lf 7315693613) (lf 7315693613))) (node (node (lf 5167751181) (lf 819749693805658123) (lf 882786897804951572) (lf 5167751181)) (node (lf 97318390243469) (lf 1026922976333217832) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 112163608428616) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 1130500274633703462) (lf 2040055) (lf 2040055))) (node (node (lf 3556941843) (lf 12482723851) (lf 882796797167697958) (lf 3556941843)) (node (lf 11437512784544503578646) (lf 1116987273641459756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844702937114) (lf 9150612004428334268512) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293455) (lf 1130525565414785092) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 126453166194790) (lf 8781559997477323096102) (lf 120409073868947)) (node (lf 5570617411) (lf 1026932871938015284) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280612) (lf 1103472078054785036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 855771899257929736) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 774702708119928856) (lf 792721504743063564) (lf 10000343173)) (node (lf 26940786663461) (lf 954846691000483864) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300426) (lf 8412697184591615311930) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1958125) (lf 134701181567012) (lf 1958125) (lf 1958125))) (node (node (lf 385055) (lf 102258474123275) (lf 6493992586751244533782) (lf 385055)) (node (lf 4228243499) (lf 954875276826345512) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685190164) (lf 1026930673317609544) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1007675) (lf 1130500274902138922) (lf 1007675) (lf 1007675))) (node (node (lf 30238650343447) (lf 109960223342664) (lf 122058140024926) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 138002266234954) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 1103512764146368586) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 954846689523728408) (lf 909831590682116158) (lf 4228112407)) (node (lf 55531042086981) (lf 1026943867054456884) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 1130525561656688652) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 6272640657369000624136) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 83569997447179) (lf 909804097522712588) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 10201415704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 954873077803057216) (lf 14832738501) (lf 14832738501)) (node (lf 811059) (lf 134703463268422) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 125353654517812) (lf 101165136936982) (lf 1695903)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 119860458373196) (lf 2023575) (lf 2023575)) (node (lf 1941725) (lf 1103490772168654896) (lf 1941725) (lf 1941725))) (node (node (lf 6715326495144419672198) (lf 1008922873824018516) (lf 828759099465662500) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 100059853537332) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 747672312786239496) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 720657313366704136) (lf 3260715) (lf 3260715))) (node (node (lf 1008894837821472912) (lf 1008889885857579032) (lf 8781560015069509140550) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 9150422830154240180278) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 138001058529300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 828759097586614280) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8191264170624869285896) (lf 1106053)) (node (lf 29139809902627) (lf 8264979098121896673304) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729259987013) (lf 1026920777712959542) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1103486372377247766) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 123154362794024) (lf 6493992585651732906004) (lf 221195)) (node (lf 59926672416781) (lf 125351036878888) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 1117012562409111616) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 1103489671851704356) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 900822189384204346) (lf 828753601236353050) (lf 1812127763)) (node (lf 1387172460461703188) (lf 11543150636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711852185) (lf 126458065109076) (lf 16711852185) (lf 16711852185)) (node (lf 3227913) (lf 1130511271360757822) (lf 3227913) (lf 3227913))) (node (node (lf 10805780617) (lf 1026943869403299936) (lf 891813892429758502) (lf 10805780617)) (node (lf 105015844126878) (lf 119852807749684) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504023779) (lf 137997836943368) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 6272586614173472079880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3375485) (lf 8781316788803793485836) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 900803495471939608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50032947060803) (lf 109963645616186) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941709) (lf 1130494776270176282) (lf 1941709) (lf 1941709))) (node (node (lf 112711552835717) (lf 94562295316491) (lf 999880488116797460) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 116553870213160) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 954873079279550536) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 1103489671985922086) (lf 2023607) (lf 2023607))) (node (node (lf 3556941829) (lf 116553870213131) (lf 101166479573034) (lf 3556941829)) (node (lf 105015777091751) (lf 900814490588217388) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 136354475212896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 1130534361507938372) (lf 3227927) (lf 3227927))) (node (node (lf 981886983751221386) (lf 15436177510) (lf 891813892698193962) (lf 981886983751221386)) (node (lf 13624713411) (lf 981901273039798324) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130496974353940492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 999887087334047752) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 83567178874891) (lf 909815095054909452) (lf 11074117765)) (node (lf 57727649128487) (lf 8486484142194890063896) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710789) (lf 119859250413626) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105521) (lf 134701584220202) (lf 2105521) (lf 2105521))) (node (node (lf 1187979) (lf 109960223064116) (lf 8781388851895389683734) (lf 1187979)) (node (lf 7449600047) (lf 1117004865827602472) (lf 7449600047) (lf 7449600047)) (node (lf 14832803989) (lf 9150620998433449492552) (lf 14832803989) (lf 14832803989)) (node (lf 208915397509228) (lf 1130511270018580522) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10256632912558071889926) (lf 13422878792) (lf 891817190561988670) (lf 10256632912558071889926)) (node (lf 136351858475160) (lf 119858310889516) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 134706147213416) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 10200875032) (lf 891820490707484740) (lf 10805829783)) (node (lf 125907571876035) (lf 1035953265466703924) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1130534357749841932) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 7305658325498614562824) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541666230281) (lf 94560953106443) (lf 828744804740546580) (lf 22541666230281)) (node (lf 102815948431523) (lf 837764092583575592) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 13422362688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 134705073881182) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 9329000500) (lf 8191246163922941165590) (lf 1140957193)) (node (lf 11879702701) (lf 1035953265466703912) (lf 11879702701) (lf 11879702701)) (node (lf 14966907031) (lf 9150611993433217990732) (lf 14966907031) (lf 14966907031)) (node (lf 2105593) (lf 134701986414640) (lf 2105593) (lf 2105593))) (node (node (lf 153933305774088) (lf 1035944471856726100) (lf 792723701350400036) (lf 153933305774088)) (node (lf 9224227824150619963546) (lf 1008906378532012084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 23623114846) (lf 1130496974085505032) (lf 23623114846) (lf 23623114846)) (node (lf 3506477) (lf 7231790284410349322248) (lf 3506477) (lf 3506477))) (node (node (lf 123156108083344) (lf 1116976278525083672) (lf 1071978764487688286) (lf 123156108083344)) (node (lf 8412670170696942895236) (lf 100062672191542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 882786899080019988) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 855785093397463048) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 720657313635139596) (lf 1597573)) (node (lf 55528894341157) (lf 900803493190172696) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 12214681654) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261412394) (lf 1130512368188047382) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 126452897726504) (lf 7305658332095684329492) (lf 1269899)) (node (lf 90673421184014633310388236) (lf 954863182198259752) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1843407) (lf 1117018059967332416) (lf 1843407) (lf 1843407)) (node (lf 2040053) (lf 1130514568150859812) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 981886982677020730) (lf 8191210137324945391642) (lf 14161191059)) (node (lf 34638307680295) (lf 8412535047308448284716) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117015867118911640) (lf 8486511200076538052698) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3178765) (lf 1130525565012131902) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 1071957877524906022) (lf 1269787)) (node (lf 175926223028272) (lf 954873077803057204) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1103463281961631756) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 7305604282303086018568) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 6493929530858903093260) (lf 4630585349)) (node (lf 100617059360931) (lf 8412634115505134338072) (lf 100617059360931) (lf 100617059360931)) (node (lf 99739700883462732043010058) (lf 112162668904506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 138001058578458) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401546) (lf 954857684640038923) (lf 747685509140365334) (lf 918828891648401546)) (node (lf 8707709974640019669132) (lf 524328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 8412697192288196706376) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 1103492970520854566) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 83572884127876) (lf 1105984) (lf 101166882226224) (lf 83572884127876)) (node (lf 105015642841255) (lf 8486421102795223040044) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 15301689444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 134703462809670) (lf 3408153) (lf 3408153))) (node (node (lf 19059130388) (lf 16643981323) (lf 909820590197129258) (lf 19059130388)) (node (lf 15235342531) (lf 116555346772020) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 138001058463756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 6272631650169745866760) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 918817896196046872) (lf 828752500785184780) (lf 13221798021)) (node (lf 57727112224777) (lf 8412724187497681911832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455082893380) (lf 123157785346106) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1007735) (lf 12349341813) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 116557292929076) (lf 6494019608349008805910) (lf 1695889)) (node (lf 16040468655) (lf 116555346772008) (lf 16040468655) (lf 16040468655)) (node (lf 1827027) (lf 136352864600136) (lf 1827027) (lf 1827027)) (node (lf 2056381) (lf 1130514568553513002) (lf 2056381) (lf 2056381))) (node (node (lf 100615582834835) (lf 981896878281670732) (lf 107762877792324) (lf 100615582834835)) (node (lf 1531963) (lf 1026915280154820652) (lf 1531963) (lf 1531963)) (node (lf 1576312652513787934) (lf 1130485978969063432) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211559) (lf 5682227753418909384712) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 7527046284777389129752) (lf 108864000032838) (lf 12819095707)) (node (lf 117111747322053) (lf 15435874356) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 1130488178797658132) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 8781397851398063046664) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79790579942186610048679940) (lf 9328558120) (lf 738678309751390228) (lf 79790579942186610048679940)) (node (lf 837765199746654346) (lf 1026915279751708712) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 1026932871938015296) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 134706147623022) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 1138740) (lf 8781559988681230073878) (lf 10805715085)) (node (lf 3691421747) (lf 1117019159478976552) (lf 3691421747) (lf 3691421747)) (node (lf 2040021) (lf 13691076684) (lf 2040021) (lf 2040021)) (node (lf 3195139) (lf 104465953677374) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 1117009265149542484) (lf 101166076461092) (lf 88520954929289)) (node (lf 12685099180) (lf 12214255668) (lf 12685099180) (lf 12685099180)) (node (lf 15101321377) (lf 138001058430984) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 666607518621007880) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 7379517368183718068248) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 9150503894947532996662) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738601) (lf 134700107366420) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539301) (lf 999900281473581064) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155659) (lf 3441003) (lf 8191210127429340741640) (lf 155659)) (node (lf 11476983971) (lf 8486322012608304431128) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 954863183674900534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757233557544) (lf 1103472078725873686) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 684626317392527492) (lf 9328656424) (lf 855771900063236116) (lf 684626317392527492)) (node (lf 26941055131661) (lf 100059182432296) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 1026937269984591936) (lf 1695943) (lf 1695943)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 1187977) (lf 900819990092513334) (lf 792721505682587674) (lf 1187977)) (node (lf 12550856883) (lf 819749693805723692) (lf 12550856883) (lf 12550856883)) (node (lf 2040009) (lf 8486511196778003169364) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 138002266783818) (lf 3318163) (lf 3318163))) (node (node (lf 12416393367) (lf 119853881704459) (lf 828755801064947750) (lf 12416393367)) (node (lf 11732417495893667069982) (lf 1026922976333217844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843361) (lf 891787500862357512) (lf 1843361) (lf 1843361)) (node (lf 3473717) (lf 7010438362724686807048) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3424633) (lf 828743704692031500) (lf 1204363)) (node (lf 125355869642914) (lf 1116976278525181976) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646789) (lf 1116994970222854202) (lf 1646789) (lf 1646789)) (node (lf 7315742797) (lf 137998776467478) (lf 7315742797) (lf 7315742797))) (node (node (lf 3020038157) (lf 1138728) (lf 891813891221798932) (lf 3020038157)) (node (lf 103915460059301) (lf 954865381221548072) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646737) (lf 8412634141893413404744) (lf 1646737) (lf 1646737)) (node (lf 8121147447) (lf 1130534359360454692) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 102263910383674) (lf 765703206855852070) (lf 14161240211)) (node (lf 65425170161687) (lf 8043618180232095678508) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 1117012562409242714) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 1130512371275055172) (lf 3211535) (lf 3211535))) (node (node (lf 102815008776339) (lf 15301640203) (lf 8191246172719034187814) (lf 102815008776339)) (node (lf 4765294659) (lf 1117002666804314164) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1130488178260787212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 765699906710355976) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 83565568262155) (lf 738678309214519308) (lf 4630683653)) (node (lf 1035927981061849222) (lf 8265096191712208519192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 9150539925943575281722) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 1130525562596212762) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 94567328989228) (lf 891800697216483350) (lf 647185)) (node (lf 4228259887) (lf 109958276907048) (lf 4228259887) (lf 4228259887)) (node (lf 1531287650685304900) (lf 9150593976835685220424) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056315) (lf 1103512761730449446) (lf 2056315) (lf 2056315))) (node (node (lf 116558434312324) (lf 1008916276754251848) (lf 107764488863812) (lf 116558434312324)) (node (lf 9076653869361651925142) (lf 8412670155297269645356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 137999045009434) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 1130525565817438282) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 83567179005976) (lf 891809490222497840) (lf 2080595991)) (node (lf 46734412161093) (lf 1035947767908483124) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 1103492968776024076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 7453223270889304653832) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 1026904284635267083) (lf 101164465848332) (lf 319495)) (node (lf 58827831894059) (lf 1035911484293300248) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832738507) (lf 1116994970223198266) (lf 14832738507) (lf 14832738507)) (node (lf 1007699) (lf 138001461280830) (lf 1007699) (lf 1007699))) (node (node (lf 1433735) (lf 123154362794036) (lf 7305703369191469744150) (lf 1433735)) (node (lf 16040452263) (lf 119853881704488) (lf 16040452263) (lf 16040452263)) (node (lf 1826967) (lf 116561923440716) (lf 1826967) (lf 1826967)) (node (lf 2007277) (lf 138001058758704) (lf 2007277) (lf 2007277))) (node (node (lf 10671546515) (lf 13690830859) (lf 828753601907441700) (lf 10671546515)) (node (lf 105016045559963) (lf 11543593004) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 137999447818248) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 7453115184498247565320) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843104918) (lf 83567179104280) (lf 8781541999571487998020) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 8043618185729653817398) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 1103473178103300116) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3162479) (lf 8191246156226359771144) (lf 548883)) (node (lf 15235113123) (lf 7379535382582227583000) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 119858981978166) (lf 15503843527) (lf 15503843527)) (node (lf 59930565173291) (lf 1130500273559961622) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 900803498022609030) (lf 116553870016523) (lf 999887088139354132) (lf 900803498022609030)) (node (lf 59926403964941) (lf 116553870114856) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 1008926169741606976) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 101166076616740) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 909815095994433562) (lf 1204243)) (node (lf 12550824083) (lf 1026915279751774252) (lf 12550824083) (lf 12550824083)) (node (lf 15101239449) (lf 9150611997831264501844) (lf 15101239449) (lf 15101239449)) (node (lf 3383707) (lf 16845832296) (lf 3383707) (lf 3383707))) (node (node (lf 10268876937) (lf 14630838362) (lf 792724800862027814) (lf 10268876937)) (node (lf 860289795624386718) (lf 109955995140148) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 720660611901636616) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3539321) (lf 7453151215494289850380) (lf 1597587)) (node (lf 125355869642884) (lf 8043681219631762702360) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 8265042167208377647162) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 137999447965722) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 819749699509993516) (lf 8191246162823429537812) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 102261695397928) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 8043735289215570313288) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 134702523793446) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556974613) (lf 12483387450) (lf 891803996422455334) (lf 3556974613)) (node (lf 11437512780695877238806) (lf 11543248940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 125359358771296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 134703328591940) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 1117019160485757030) (lf 999890383721447462) (lf 837756402512576650)) (node (lf 5570650179) (lf 112157300195380) (lf 5570650179) (lf 5570650179)) (node (lf 107598678058756990325784612) (lf 1130493675819008012) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 882793497022201864) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 83571943833624) (lf 101165808320524) (lf 11074084997)) (node (lf 22542605918217) (lf 9150539907251877609496) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 8486484160886587736122) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105583) (lf 137999716450340) (lf 2105583) (lf 2105583))) (node (node (lf 647199) (lf 102263909990452) (lf 828752501456273430) (lf 647199)) (node (lf 7449468971) (lf 1008918473160097832) (lf 7449468971) (lf 7449468971)) (node (lf 14832804051) (lf 9150611991234194735176) (lf 14832804051) (lf 14832804051)) (node (lf 2056411) (lf 138001058709546) (lf 2056411) (lf 2056411))) (node (node (lf 84022336846697872777953286) (lf 109958276907019) (lf 12349341800) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 8486484153190006341676) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305037) (lf 138003608412254) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 1130534361910591562) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 981868287690604568) (lf 999903583229689918) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 123152416636980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 134699570495500) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424597) (lf 6494001586253917896712) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 83572212711448) (lf 6051207677487115059220) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 136349643374616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758931085) (lf 981894675969933376) (lf 13758931085) (lf 13758931085)) (node (lf 679987) (lf 138001998151750) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 126453166161972) (lf 8191210135125922136086) (lf 1695919)) (node (lf 35737416605737) (lf 123152416636968) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 9150593979034708475980) (lf 14967005383) (lf 14967005383)) (node (lf 1941693) (lf 1130512369932877872) (lf 1941693) (lf 1941693))) (node (node (lf 1253401) (lf 1026937272333533268) (lf 7010555471708161441828) (lf 1253401)) (node (lf 102816351084699) (lf 900819985864507444) (lf 102816351084699) (lf 102816351084699)) (node (lf 23623114846) (lf 1103473177297993736) (lf 23623114846) (lf 23623114846)) (node (lf 3309867) (lf 6124985639985762959368) (lf 3309867) (lf 3309867))) (node (node (lf 123156108132504) (lf 1026904284635496472) (lf 999907975907491910) (lf 123156108132504)) (node (lf 8412670172896167502018) (lf 102266795671606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 1103486372243030036) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 7010555456314998652936) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1071931485487693832) (lf 1138821)) (node (lf 29140078370853) (lf 8486340027006813945880) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 125356540198966) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 1130507970141470742) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 123151745089547) (lf 7305649324896429572116) (lf 352267)) (node (lf 59926403915789) (lf 136347495333928) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 14630469696) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 1103490771363348516) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 918836587893719098) (lf 855785094605422618) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 819749694476828716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950537) (lf 1117009263874359380) (lf 16711950537) (lf 16711950537)) (node (lf 3260681) (lf 1103490773108179006) (lf 3260681) (lf 3260681))) (node (node (lf 12416458905) (lf 1035951068658057312) (lf 909828290939273254) (lf 12416458905)) (node (lf 105015575691422) (lf 7114063924) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 1103512759717183496) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 6493947543058389352456) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3391869) (lf 720658413146783756) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9150485864056349065240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 7822338323837052616762) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941677) (lf 1130496975293464602) (lf 1941677) (lf 1941677))) (node (node (lf 774698310208405636) (lf 900814492802809900) (lf 1071938082557460500) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 119852807749672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1130511269750145062) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 119856096297024) (lf 891806195445710890) (lf 5704687637)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 9150621013826612281444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 1103492972668338246) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 136348770959466) (lf 101166479114282) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 1008922871206674484) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 1103478675124649996) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 87970057879560) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 83572212367384) (lf 87970326315020) (lf 13221601413)) (node (lf 57727112241161) (lf 981868288764755992) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 8412724206189379584058) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753462198448) (lf 138000119103530) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1187975) (lf 109955995041803) (lf 6494001593950499291158) (lf 1187975)) (node (lf 11879702699) (lf 981901273039798312) (lf 11879702699) (lf 11879702699)) (node (lf 14295802005) (lf 126457259802696) (lf 14295802005) (lf 14295802005)) (node (lf 2105595) (lf 1103490771766001706) (lf 2105595) (lf 2105595))) (node (node (lf 10256632915856673923078) (lf 13422362635) (lf 104464342908990) (lf 10256632915856673923078)) (node (lf 136351858475160) (lf 1008900881645305900) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034767) (lf 1103463281693196296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 138004682096744) (lf 3195173) (lf 3195173))) (node (node (lf 12819112095) (lf 774702702281457688) (lf 909834889216999492) (lf 12819112095)) (node (lf 117111747289283) (lf 125351439925300) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1103464382010146836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 7453232278088559411208) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 94567328481320) (lf 675621314945531924) (lf 40133852274697)) (node (lf 102816082649251) (lf 900814488306286632) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 954875276826345536) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 138003608764510) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 136348770959412) (lf 8781541974282720559126) (lf 3288473613)) (node (lf 11879686289) (lf 125351439925288) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568218308758) (lf 125358016593996) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105569) (lf 138000521297968) (lf 2105569) (lf 2105569))) (node (node (lf 84122774184073) (lf 116557293109332) (lf 882806693040783396) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 1026920777309929524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2883681) (lf 1103478674856214536) (lf 2883681) (lf 2883681)) (node (lf 3522861) (lf 7305577260705321746440) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 10200973336) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 1116992771199598646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500754985) (lf 1130512368053829652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 882806691161735176) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 6051198665889813790732) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 954846689523925016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 136351656640566) (lf 13490512069) (lf 13490512069)) (node (lf 109412288167125515646877738) (lf 1130514567211335702) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 126453166161960) (lf 747678908983590932) (lf 1400971)) (node (lf 11068532857727317475340) (lf 100062672109608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679561) (lf 15301640256) (lf 1679561) (lf 1679561)) (node (lf 2007269) (lf 1103503965503078436) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1008908577555300363) (lf 747687708834709540) (lf 10403111059)) (node (lf 34638307680279) (lf 9150404810258172526636) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 123159932829786) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 134702925938750) (lf 3195149) (lf 3195149))) (node (node (lf 6107127827) (lf 125351439925259) (lf 7305766428382346068006) (lf 6107127827)) (node (lf 21475369022) (lf 981894675969933364) (lf 21475369022) (lf 21475369022)) (node (lf 1035953273856082082) (lf 666609718919331852) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 7453178234893030866952) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 828744804203675660) (lf 1409392645)) (node (lf 127005875298467) (lf 8486421091800106762264) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 8043735281518988918842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130507970409906202) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 1026915279751708683) (lf 765699907649880086) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 918844280247222312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 981894677043822664) (lf 1728659) (lf 1728659)) (node (lf 206716307144808) (lf 1130514568285077542) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 954846693886673028) (lf 1138752) (lf 882802294725836848) (lf 954846693886673028)) (node (lf 100617327796375) (lf 918828889097732140) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 136354743648356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424537) (lf 138001997692998) (lf 3424537) (lf 3424537))) (node (node (lf 19059130380) (lf 16644137080) (lf 855785096081817648) (lf 19059130380)) (node (lf 14161633475) (lf 1117009263874179124) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 1130507969470382092) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244363) (lf 6493992579054663139336) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 954846692946640920) (lf 7453223273088327909388) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 9150593950447406153752) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495254455082893324) (lf 9150611983537613340730) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974947) (lf 16443179168) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 116553870114827) (lf 828755799991205910) (lf 1302667)) (node (lf 11745452199) (lf 1117009263874179112) (lf 11745452199) (lf 11745452199)) (node (lf 1728711) (lf 8412670172889455689804) (lf 1728711) (lf 1728711)) (node (lf 2105589) (lf 1130525563669954602) (lf 2105589) (lf 2105589))) (node (node (lf 10268893331) (lf 1026932871938015243) (lf 909835987118014534) (lf 10268893331)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102422429726) (lf 1130488177992351752) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227943) (lf 720652915320127496) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 7822194189957278826520) (lf 1071965575314260038) (lf 14966579355)) (node (lf 125907840344261) (lf 136347495776308) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 134700913033236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 6494019600652427411464) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760533807327459983364) (lf 100059182333963) (lf 747685509006147604) (lf 79791760533807327459983364)) (node (lf 837764100167843978) (lf 1035922479140667432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 1117004865827602496) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 138004682506350) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 837769590141796359) (lf 1071939182069088278) (lf 11879456909)) (node (lf 3959857203) (lf 15435874344) (lf 3959857203) (lf 3959857203)) (node (lf 1745049) (lf 136353133035596) (lf 1745049) (lf 1745049)) (node (lf 3227907) (lf 138001461477438) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349911) (lf 14227767307) (lf 1071957877390688292) (lf 101715631349911)) (node (lf 1564735) (lf 102258876825652) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 855758703843328008) (lf 1843421) (lf 1843421)) (node (lf 3309873) (lf 5682272789415183171592) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 7527091320773662916632) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 112162400469046) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139051561) (lf 1103512760522489876) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457383) (lf 101164197412872) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p38233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c0348ebaa66f07dc1405335a5763c2a999c1fd046d4cc62e8932ca58b026c36792c4a65f1b44344867d06920e42996c3ab080d4cae94782e1265300b414053278d9e11f424093259de2492477752b3813a4aca5a8d2491e75231e5a892f3045e4b244638ece9dcf1b3c24192151dbd231e96488c71cc536f672192491c89231e773842916a24b2497982e50da2075c1cc831b0682231c6de532380fa00040a748c79c2601bc99181c7022a019407b8287059e025c463810b01e211dc98c48c78142231c30a8f06a6474ae471e53218e3e1dee419877a9dcf4b24773531b81424c3624280f096a30b940378b5103fe4c3498d81d71cc54c7698e80d2a63f208439a531d8e5648ec0a7531b85ca4bda98cc0d30e521c0439a81588eff1c1c3bf5317a62a391c0e78e00a62b071c0e58e22a62700142005311812a025c71b530b80aa08925a8c2e50da22d441ca473190621cc25a8c1d716a2393a983c04b016d2d460eb8b511cb54b6e03292daa55f01f406992af0e212d4621482e501364bec983930b03ae07740f280ed0dba1b6415b828501361b3c5a892c51ce54c3e172806f261b0cd4121530b85ca01bc12183351d9d4c1e00d93068e9320543a44b518d9e18545a88e2f2613149473b53078dba1b64172809b25f60adc05b86d101b20e52982c6d104ca2aca97dc6d1040e0a0297cc41d07e54b862e08406a5931b4419a83909e230b841ca442988524be477c44299e2210a436e86d905da0adc17092e0a5270b1403386d101a61ca438083910ebe0c6c11a4f11a5923c42945d2b506360e42788d28b2572392c97d842905523b8c78892bb1c56071c94952cba5961d6a945d2fb08520ab477c805525163b241298d991e22488c73f528b80de0b940ff928b04854c0e0e3814ea6030b941a452ff90621d6a97ec06b010d4bee21492f325f34b9c73f52f78da20e5297ac8330e894bce36e86d90da20aec15f809f05c24bba978c2bf25df080414052ed90621ec2975c0d30e8a4ba64198726a5cf075c972c6d125c70b6c1ca52a78d1219f4036806f06924a9a214c42925c339fc96fc6d125bb075c1ca52db822a4b6606987290e024b5e39a8150a5ab07749474429885208bc77180db01c20b6c77c8285050e3a9c6ea92d380aa02da968c18d010d4b3e39b88150ec14b360a7807d0e624b2e418871088534b243688395150a10a417282db1d923be412682271d4d4b260eb8e7ea58f210c40e422f8da2027c11752c588d21132949d2c5021e04549495233814248ca962c0650da20e441ca831b05820b940ac8ec90e7207f411a92c38e0e1d8a960d24909ed4afe0c9804b010d4af63b180d30e0e1cb2959c6d10d9e4aca117c2e104f9089e113801b045d4aee368833707214ae636886cf256f02740d952b583fa08d2959c11f036d4ac60698779255f20c439252ad80a602da955c6cf08fe11ec954cf4324923d3a953c6d101ca039c1cc442988520e4a952c1ff04854a76035929ca54701ac04652a189ae050a94fc06f05ca07fc122529d8da2022c94dc0d901b60e52214c6d90d0a19d42dc85b70852109c59b442980ba10a47ab86850cfa10647a1921925161792214c4291b314a6600e92978062089294ac05108514a4e9478e4a906b20d436a52918206021a947c6d10d9e4a3604e81b6a5170cd478843938da20e461c980eb07214a2636882e90c964a1e0768394a4df49bc3c852858412082c348528382ca0d22940c6a50bea1ae293fc1a1037949f6412878390721e0a385c8270e161e941ce527b85da0e72939c10b03e115ce36a857324e620da93cc20500651c3e38787a1073d0cb61cf832d24ef1e843c6c8430f1949d63e6927390721fa2938c785073e1c2c3d2526f90861e02936c315246b1b5491a8784a4d71a5435e52698ea21f3e41487ce8e8305d4386c70d0e811e5e3ee87ef0f2d1f5e42187d6a4cf042417c52658e161e3c19652638da20dcc1ba830d04f549863a8925f90521e1292ec20f05c609ea13cc2e104f1496e16f827aa4b3209c41487eaa4af006401783f0a4ab080c1009242a4a70dcc9219251813e0804170827aa49f13d42778128a49b01ac0828086a497046c09e5249814212341dd8450822f045c09e5247827a00b4115524585e21d6c418877886ef1b441bd8376a4871b441bb524181ba03b40f6523f80e21ac4208523d8f6e48ee40a8736a473038c0748032a46f1b543fb9235905220ea102c203040a1a42919c48f08a148c60c4813ca45f065c28e522d80d6042c915c195085a0222914c10303aa05f40f55227892e03c2912c10303aa05f40f65223820601ac0c98086a41b040c03581952419309e0c5851c83eb035c07281f083df07d406c81ee965b2cb41bd8c26a44303ac0f8521f8da231a290ec06b020a022a2c5c58b0b061bca90dcd8f0a4a3642224c0a1076a112290cc487242f01c420e83b3082110a603581070852022a90ac1d90afa484e244856aa42301ac24384230821483e0358107241b10a4044444988ca1214224520b8daa0e7441b88390f4548264218834a40f0b8c13e52058d2a1aec2d688250feb20e43fa52038a9e1bca900c127036147fe34586810bd2178c1738242a3fb1a5430086bea3f71a5435386bca3f312dc25c8032a3ef1a5435e866306250d86366830507020d8235cc6950d71) (ReplayFast.packedGroup 6 0x392a9e4c20127914f7e1af8ee2a7bb1144778523180b248c29edc20105754f6616b8ea88f771e7c3dd53d781361b44152827ca6874d0c06953d580aa0aa49e9c20104494f4639380d2a79f3b341af8ee8a79b027c3c253cba76e0e8a9e4c6d1013e0a8413f530f83fe4c3a9e3c1b91b7d4f1638a8720a78704540a753c186be09aa9dfc6d127790e4e0378392a77b077497153b5812e09aa9d9c6470d0a19f49c1539b85de0e8a3c8c09d0d9e1b443c85383890e178a0d9c08d271e06ca97dc6dd0db21b4415f82bd25230b5c14047858da24eca0d9c1b32522023403992fb069e2c0c3688c6919462f846a2869b05fe1e14189825904ba0e8c3d486bf0f5620ba3c2cb0303660234039929125f6328c5f0834f1a8a1a6c3c587850f5620a441787a50746097c35f52fba5661a2433e819b25aa0d1a3c9c8390f254a460468a6d256637767028171271a378a046ce2f273602346ee92fb1abe01ac0269290a5f74bec71c938316054e6e581808d1bba4bec71c939b2706357a9cdc18d1c794bee0468ddd25f601ac0268105031e021a97dcd5f16064bec9da81b3067238f297dcb03277e4ef403a816f1c7e018c9cd82d91c5e042417c828303d638040e6867d0d0e037c0ec92fb1c8e38dc98882cd09ee06cc18d86cf2492391423d80d30e4e1ca441988210ed21cd4136800d02b14efe9738e2ea77b02346ee81b30d1219f4536819102f60d1a9ddce33277303fc15682f8811b023471e81971c5d4b4e04d80ff055a4b4a9dbc8270f4902365f08e3d06b64edc0468d5ea76f06cc5818a6d02e2380419c93b59c6a095c724408d82561b6c33a868700d6293426d851100a202329d9c20705be0a024f9ca4d13e604c45de4a4d825e04dc52653b1882e39029d7c12f17c14eb63b780130fce1c129d5c2d904851aee35d93a98daa209441c8836a74f19f434393a5830213da3c8c019036906ce9cc81b28d7b1a5435e439385b24a920d9c791072638fc36786d1124e06cc3d0c1d31ccd1e463d0879117e94aee95d8eac8fb320e43ec4791860a2f8434d8b030d8e0d8c3c888430f0219d434286d927491e8658186750d0a1b1c36c86d10722352c3d0830506c61e444218781274b2f841898213043616e469e47a18da20e445818d4b0d8e2de417f83630f22210c3c087a106260e7412d8f208e1f1c3c3c848279052209a9d1c72d01a51af635e84af104a13243e6c8390f994e8634d82ff06294e7e1408ed0a7334e6490f539d80ce1b4495a8235266e38da9cdce351c7e1a2433e86d11c020d341918beb273330741c08ca2a72f0bfc18953959e3611f4791539383ba0e629c8c41b007a02029c7c1d325714ace0ed92b2a71b027436786d1023206d2949d29315094e2e34a82ff06c61e4442188230d754cbe71b86151c894a4e176932f118e4a4c75882551e1d4cbe36882e9265e0e5290dd21b1abd4e1e3679214a65f0ba4949867d0d0e03b40f081e50c964e1c9975389891603c29b4c47f08f64da29c3c5df09ed4dc607d9306a5ef4b7c71752d582324b52949c2ed25264aec17492df25ee03b40f081e526e2192a9c2c1ff04494e0e12f8e48a55b036406f92aca6e319f434384f70bbe394a949d29303324dc2937c69b24dd4dc69498e8705d24b7c9b8934580d6041c0435293a70a3a1c17492df045e4d6c9a2801925aa4c44949537d80da07849c15345845e4d1496a93111d0e0ba496f935b270a4a4e72b937d05d20b1403381fd252611dc32585c1248a4cca9a2ce8705d24b7c9ad9385058a08c4033822f0d9e00b4013802f270e03b432584510b820774988822526e6395c3678a7b15024ac421c9344a70f3a1c17492f6a70b3a1c17492df0d9e1b440e28399066e4adc9ab5383866e05b2937c2ff24dd4df6129937ca6af4d5c702538181a64ba43b4535590621d9a743c2ed26a936be7438daf1b694dfe07d8086a6fb09546ca528b8d9e3b749248ed88e03019c16480d30e521c043af86d125154dee0fe85d104754de6410875ea6ef045498c537581f203dc6aa5373849a094c6b54e8785220a1c74353718032012c02692d526bf36ac6f181b91c5d4d4e0c180868e2b208438a532b8d9e363c9248d8aa57f019c1299352a5774aec463932b257e1b3c705935f039e394c90a8ec0a6571b440488095012e38d475481dd26554afe07980f91ca635c403592bea6bf231c705935f08524dac16486d107224dbe18d9318a6db01940a8536b8d9e11f424093699d7e492475d531980ca4c6295fc0f901ee35c495f8db0a6bf043c08a935ea4df0c4c9378362a6cf210c3c853658b8e174479f536382164d862c381f2a6bf4b5471a535d8d9e0284924844d08d237129adc0f91acd4d6634d831324fa1aea9abc1c71c5d1dee3b4877b05e14d5636c86d70cad36be1428daea6a700e403e53519d7e174479c471f90661c7a958d2b105e14d3e9628db0a58f1b3c71a8e450ba2492472152098ce21b54904881c8fe716b433892c70fe54d3608092d2a6971d749a4c8330ed14d1e0339332a68b3afc6c7933301f249129a1c72510621c72989c0f705220bc2983c09b260d4b1624292c48e1311f42408f388e0f1eec06987090e5d1bee3ad87630df61c1c38887b926254d06380933f8e52034a99ec0d30e4a1ca437d87010e221ed4989d31301014cee41087b4a673)) (q (ReplayFast.packedGroup 6 0x4ff2704c325063a4822649c6cf0da2324c7334da3864207540f083b1046203ac36786d101f203d47178e671cee39fc72d8dab27ae4b1472b8c939ce60e1e1af86150a4a3142190c3b1064208c40e280eb01be018c3688e011c16388c04a838727d2324c7068281040238241278e131c560b4c95e8dd901f203d46d18e0ea57b171c7134e13864208c470083b11c46037c07686d101d6324c70682811c160804704824f27d20e1c04a81c500c6192c2e0939d1bb20b447094dd9a57a08da649c3210762388c9f48e0b070e08c47008095038a03b4075806305963764715864b0b82324c11b87630fce1cb4069939d81f219447074dd98642382c1d88e2327d208c470086cf1bb2387c97bc5251c3718546944e139c2e4b7c7024dd9870e08c4700809501da037c03186cf249211342288e1d08a600bc00e83a5076a174470d803d082e10043d887b3106220cc3d686fd079e004c26281131bb238147098189027d324e12b8e2687630c840f181d91c090e1e07580df0da207dc0fe82811c190c86344867d0292507419083b106fe0d341c34705838a50a21c3c32319261c141c34d4b8d9e11f424093f4870f0b4411881c501d6037c9ce875f10421e641c34c938462095c72483230e0b507c0d094208763507438293f104621c1471f941d01d60e6ca12832128560ec479180ed01d6192c36786850cfa352c2f443b1846238fc04a939f0292071407580630d9e0b4c24187a127ca4bdc11b87630fce1cb43dc80d3076203d478d8dbf0a4a4f5c64993378c2a3b4297bc6cf0ba23c646a5d2491e36149455b47a185a6018c07c93ee8e0b03aca0e823125be38bc9fb9336875f0a0472b4321846203ac3d0839b06424bdc71f439b83b2079473343218f425074075832104ae3c8496f8e7a864303ac0a487a1284a507499b942b06420b14169940727c90ca6208841301010c86a15832906424e7c08a8063075e08dc3b187e70f720ec478d847b07350ec607680df0d9e49242288f19074a11fc20343af81da03ac2e0864b1e46171c790439b9a9602540e280630d8e1cb438280d301f250241cd80130f460ebc1d8881f9072207c338542ba73e04540e28063285650a411a542b858a0b4c77494078ca23c8a99bd41d01d61b4496f839106364cdc16282d3280e396a99bc063022a071499b94298ec61f9c39c8158a84b3c7496f8e768f4350740a482310d1219f41bf8323069a1e8448894251542095c7a8542586460b44a125427850609aaa12c1d9022a071403181590e6e20543b0933727ef095c73d49119c8e076471747a1a7320c8c9fb82d1284a24442aa81490462071403186db0d9e19f436c868709ee4924722847b086e2ffca1380d326321ca400688210ebe08d411d87a10b82486423a54278d9e492411880eb01f203d471c8da727ae4cbc3288e4aa84b4fdc0d0941f8da22fbaa0ec149046203ac36786890cfa1a1c71a8e5325be07641a68eb31d82507ca0e94238d9e1b449fb838118a9507e72981d91d8203ac1188e3501da037c36786d1283e3aa4140803108a23afc29294218d9e325aa0fce5303b23b04075814925be3acc1188e350d9e19f4368868706be308ca0ec52525823afaa0dc2532833095c77b541780b250560c8813ca827018c127803b00f9504638a877ca813036406f8035006e00f46df94091e294e7e07580df0da207dc0fe939ea81b138c78c540988de02e29f5cee327923a9a9ddc64b1df11e8611880eb04a6093c9dd8e38846308c40e981df256603b407593cd281a4fac3d0848308fe4aaca00d4010c954fae367867d0d0e025c04c8ddda5823b723d0d3cd03a6395c0e992b31bba50243d093eb03ba071407680eb01ca037c03186cf0da206d4016802f021e11440a78737102a1cac3db80d3059a0b3c1228f1b1e4617042ef932d1e3150260e9807326b603d4a048e5aa81f0b341618ee8a81306740d981d31b564b14a048e72a81b074c0ef8e768f43074c0ef87a11ced502e07680eb08f211f479d8f532807177c32547a18f4208c611881d31ca54fe6031803d083601fa9b4c6cf26d11e8607680eb01be1b3c36887a108f6120c23f92ab0c96177c9fc8f388f431e849e681d32806395aa02c2d51dc5500ea0187b510421ca40ce81b303a607140318073012e0b34069935b1cb65014a04c615280f194473f5403a8065012970c0ed01d6039406f86cf1e3649242288f1900620e94970824aa80b0c6c0e980ed01d6039406f86cf048600c42288e72a8074f340ce81b303a6500c30a8e56a54b03ac07292a4a807074c07680eb1cfe192c03185c1265a50062ef8e6ea7ff03b407580e501be018c367924908a2387401883a5076a092c70d85c127fb105c20053fb8b8209129fcc451005e06d299bc0eb01be1b4495a823526474cdc72b52cd80c64c8c3f38763046a003400192cca647018c38c873926454f9e24192aa84634fe49f392b303ba1a2433e8231069a2a829fcc25703a639ea9fbc6cf181d4fd673992491cdd4fce40a879aa7cf4f9c9f553f184ae3c829f7c0d30e4a20c43bc82f2a7db0a0c17c53eba566074c7024da3a7ae368a9f4c6cf08f611fc70f92491c394f9e0e981dd0646399a3d0c1dd0f414f9677483231c1d4ba600980d325d21bf29f1c72d04d61dbe3f3876ea7c31b447458ecd25df027c97753dfa7be) (q (ReplayFast.packedGroup 6 0x393c95681fb284d50c672b8e4f03f60a2c135542583420c849e6936f27f60dfc9d8891104624c440e280ed01b203ac07280df0d9e39fc72b8e77284a324c73583b508a150be19083fb01d60394342867d03fe50baa16c26b050650b2a17c5e3048950b6488942b81b203ac17c542580c6034c39488210f6a1c9c4198769082e0e9c20085c1048a07dc9f6826aa83f0c849e68231280f06cca02d32f1c954ff630a8442a7f70b34a0253ef8aaa0fec9eec67d0d0e13da9ddc72910421ed41d2803100c6105c9fd8400a7634dbc240847f1ea6076473f536f8ca2244277bd2c91e1524464888ef71dd2075c72d4ef78642244407680eb1dee4c9c77c94031dde11fc77981d91cb53bde19093cd12223b341188e3906be03b407586cf0da23bdc77792491de2500c77c933d8c2a31a279ac2cd06be003c00881a5087609c277bc23106424f3498889111d9a0b340e2806301a61ca441087b501da037c3678ef708323cd420083a507564f7279ac0ed01d617042e293ba9cf700c41214ddd87f619f43438b2183aa076427b491184620c849e69311038a03b407580df00c61b3c6ee864b0b82177c79a82c71cf607540ec891101a61ca441087b516424aac9968f4b080e0e9422852ab84be10649524b2184620c849e69311058e071403180d30e4e20cc3a280ed1c863cec76c8e1d1e7e0d7c08a825f034a4ac4292828726ba3ce2488c6d906424f3411880ed01be1b7436786d11222390c79d8ed91e7e11ec1af8f39089a4d749628449093e0a1c15d8f2708362c82488c6d906424f3411880ed01be1b7436786d108fe11e44888edf1ea23d1c1af8419089a4b1424f8dcd05764aaa73dcf35058e03b40758ddd0db20c8432585df0b8208c49e69311038a037c36e86cf0da238bc72b8e7b1cde0d7c12f8419254a11e4739844d258a127c15d8dab25570a1c59052a580c64cf279acddd064203b4075864b0bbe170411893cd26220714031839b254a395c73d8e6f1cee0b0c79a52a58736377419080ed01d6192c2ef85c104624f3498881c500c6075c1d78f211e323c7479ac41908fe1c1c2024e1388fa4a926eec321279a231c1d782312622071407680df00c61b3c7098ddd1c9639fc9ef81d503b238ac7a981152556034c3938729106620843a287b5034a14947a7924908a23d0c1d283b51dcf0ffc20b8f349bbb018c1188321118e4f341d78e132622071407680df0d9e4fbc6ee860b0c2a184c95280d30e5220843da8ee71c8a49242288e4325830e941da93b107fd4a963678d4b09064dba773c35f0da21b3c62a823106424f3498881c500c619f4363868701a61ca43958821102a1ed43cd838906363b9c95281d503b24ff418f852325823d1a952d3cd0dba1b6436892a51c9e0adc9ffc28516554ff619093ff1c3d0c7e193831f24113b9e07680df0cea1b3c34286d90da21a5c6a68c61254a113422883d90b79377698881c50d9e19f43438e571c6e3b9c0ea81d901a63b7c39588150fc64fa46ee53efa6220714046939906364fbc72b8ee703aa4dde9bb8e0ca7df0d7c90f536f890207645a852f7a4923d1a709d3cd26221b3c1cd8e671c7e3c8c7688f1d03aa385c08a92f71c254b862928d2885130a249044e13838a4c8c069872910421ed49b792e08e131c247a184791e9d36f639280d287634b1478d43afa81e0b1c768432186420754729832103aa0ec473b832103aa08c41d78e2e8f431b3c23d847f1b790ebe9f78e1301da03ac3d0864b0b820c840ea81c500c61b3c04a83af27ee376423d847f27e94fde07c86511cb50ebe07580df0da207dc0fe83aea7df0c840ea93f6a6471b3c23d847f1e364af69248f189c270c840ea81e11c260b447334e138642075472947a1864207843d08da39b460b4c16a8eb29b473b241688f228f430c840ea8e7f1b460c840f083b104621b3c3d08ec11e3a391c7098edf06be4af423e848116a32d447a352bd9c263b7c0fe82311c8e02540e280ed01be018c36780d30e4e1ca441988210ed21ed413886151e8e49242288f3b074a0ed42e893fd1e59384e1188e47012a071407680eb01ca037c03186cf0da20a0401881f7040211447508f47049e00ec23e8dd901a617042e887251e7620c419447a19b460c840ea81c500c6120c9f78e13280e0254069872910421ed495e8e5301d64c8c3d08253049e4f82991c1d501d6037c3689322a83b149464b47a189060714031809501a61ca4410875f0e4a20c43bc81e103aa08d418d941d0f4239cc2929422a83b03ac06f86d11da23ba413e828305e11e8604a84830d9e325c3d094098a4a3bc2a03c32103aa08c47174e13864207541188e131c5d4fbe2418da30462071407680df00c61b3c9f781b31c6a501c9888e37265e034c30a924908a21ca49638e43074a0ed44108e410f6a4ff2a03c231038a03b407580e501be018c368828127ae4f2401881f71b4e38cc0498037049e034c6ec87250b8217444188e4306531c4419453ef8906368c19081d5038a018c04a80d30e521cac41088150f6a1f8c70992bd1ce64fa6292855ea73b1b3c76e85251a494af607680eb01be018c36786d1085e114401883a5076a0a0476a8ea91c164a2a709c4831b460714031809501a61ca441087b5064207540f080ed01be1b3c649924908a20e941da80631ca639bc7358e0b8ba2) (ReplayFast.packedGroup 6 0x3ca69738e729e4f054436893ad1d7e07f41678d4d03960254363835f04d609c41c486290c263822194c0630da2027c3c282811d7e008c01881f704020b4c74e80d3049e00ec3928dd91062170419493509dd703a407182890a4a3d3c9f381cb012a054403186d10f0a0a0475f802d03ee08041698e9d01a6093c01d87250e5220c441087110ebe01f411a816f063605b41cc92a906463c6a144c09502a2018c36781a105123bac050924909220c842288f3b1dbe0ed4796803d082e4b146e680f519260b0416e82e71de63b0414381fd04a609ac04087150ed5324e05084910d9e324a775c289034202540318f471dd60b0416e82e705d20b8c7798ec11e3a3b7c07c81fd04a607247938f3b1e5210e490f4f2980c6034c6ec87250b8220c490c87111e5a4e447a84f2788f237642e58f509dd7122c1448f47034202540a886d10ca23bcc3f08f5104be3b7c775931500da39dc085888301e13bae161825f01f2192c2e0806312223ceca018ec103fa4ccc6ec875f087220843b58270922303e423c92aa8ecf1b440a88394833f067c0094289812a072c48882c105ba0b9c1748289284e3ba475994011e410a2648880ef01c2148c29281cb03420254367828924921134232849f27621d9c793841b1e7d1d9e20c84171e61170e031847f2682170a2e4c0f901ea36e22e1c0630f6a1d7c20084171d6e3bac0fe8253046d0a2617182e705ba0b0403186c71a9a3b747788ebf01f207f412986491e96500479c92191e5200f420d80810e2220c43ad8767266608d413585c90b860c74144540181f211fc2e592aaa7ef105c95249118a4a0544368891109164eb496bc6cf25ad4ec63688c34a75b0e5478d536fa5ce3bc2488c52503420544367848b0c9619442e087e11222220496bc0a1192711440128c929103054424586510fc21b447788ddd1e96097c96b888101e14b5e77886dd0db21b4496b49118a4a072c04a928b1bc62444770847f01ea0b1c95547e18da2027c14080230fc14b5e04d8dc905760a1c4594ddd821639ca649c6cf0142324c22647e18dba1b64368809f04fa0a0407882010fc132fe01280f09927128c07847e182020afa190c6d1013e0b8c14080310d9e1244228426f89161a1433e809f0f0a0b8c118c5e90c950546118815101f203d41378e391b4e4b14328941e84df324c36786d118aa09bc0eb80eb01da0c840a880f91bba4c2c3f0835f1e4603d49ae8f1b0c2a36fc78c8c9301b21b3c2108587197e12ac2378f1508363c823f0c32102a237749e6826f03b23b7c0ea8e0d022a3b6464980c7038a018c367855f08421f84661882100ee4b5a985d4030ca23bba649cddd04de0764076832102a203d40eb942726ba324c6e48f39279a50941af80d90da210842c38c35095611bc794841b1e95324e6ee826f03b20c840a880f901ea324c73d93cd284a075ca13835f0a4a185479d815103b203d46e680ed01b21b442108587186212ac2378f2d08363d426eecddd04dd3cd69628dcc9cd74b146ea43b19e3a36fc29283b09bc73b7c6da8525258a3b72649c6511b723bcc962940892231944766426f86424ec40a880f51b564b147398321279a395c1378e7f0c2a1b3c3688e6712220d7c1d48c511cd610d42378c3a9223054407a8dab258a39cc19093cd1cae09bc73f861501f2396c06282312622399c649835f1cee078c70281151222393c0ff82ad26152446031803b03f64eb4138426fa7ee0546190823101da03ac367815104de390c9249403283d09be0a8891104620c849e69311038a03b4075806304de4dbc0ea81d703b2378ca0580d30e4e1cac41988150e8a1da43de87e3285a500c367942d249250bca008f35022a06941af8e1b1e35500671594011e4550be94593e91dbd50b670e8ed91e32500608a835f03493cd670b8e1f1e6a4ff29b7c32104de4f349d88e571cce384e36786d10e6b0d7c62a472f8e5e034a137c151122208c419093cd2622071407680eb01ca037c03186cf04de07540eb81d9284e378ca12940b01a61cac40a879b26de384c9248e7b25520d7c36393f51e8e3534291921f0e6a0e229fac35f0da24cf2954ce230a4a387a73dcf530a4a4aa2709d3cd284a0d7c3678f3b0a4a3ce41c48451063639ea6f1cde3059a0b3c78c94031e45378e9e68ed11db2500c9fd426f84de50047098e7e84df4fd40f28321279a50041378b21a7f62c82137d3f5280206840a8823106424f3498881c501b2037c03186cf01a61c9c41987450ed21ef46f18e6f249239fc1cd8e731e6a185421f826f08a602b414180bd1b554fd673b81510d9e14949fa540b8d9e19449f38f3b28164bda954c6cf255150060a8832101da03aca0054278d9e3c6478e92490a4a3c6aa12d28b0a4a3b7a590ced1059e3c8a0a8c3fb0cfa1a1c590815106424ec69648e6282a3399c190936f04624f3498893b1038a018c9fd80d3284a37740a85425a7624dbc190823101da03ac07280df0d9e507c22893bb076a3902956c453089905460a8823106424f3498893b1038a018c9b793fb01a61c9c41987690e8a378c1af81a5001a50b26f1c321279a395a39ac60b0c260c7a0a8c321279a08c4988936f27f64ec40e2806301a61c9c419876903421ca4410942f2862067c39a942503c64ab47028de302e20542956c23106424f349888dab1cae)))) (q (q (ReplayFast.packedGroup 6 0x544396c497052715e42b54289822a067e191931882f71b3c144817b033e492479d82930e5a173c78e8527266a4c52293cf530a4e0b3c240809500c607f41d885d1124637622e7c72d012a07242e7472d81ea3cd22e7cf53059e1b3c9248f3b0902028403180d30e4a20c438e85cf1de64b1424287011b99173e36792490e5a3d4c79d8481059e018c069872910421ed43cd8f531e7612040318ec10ba21012149c28902f63d4c367819f24923cec24080a1012a3b7c3c28ec105a6174465f82931e3a07242e74cbf82f63b7c0cf80f91c120b5c77945cf81421e14760872d0d9e492479d85cf254a248e1298ef28e5b1b3c9248f3b082e112479645cf82a20b5c291419f851205ec7a981510d0a19f43688f47033e03cc07c80f51cee3bcc6e692e701363c7421a8edf0c2a0d7c49185cf05b203c42438f3b0bc63d442e28c628b9f3d4c76085cf0b8e3d422e7c6850cfa1b442f28c628b9b3b047a986850cfa1b4479d85ed0b871744631443585ae4f5a0cfc28902f63d4c7a3819f1e3a0a4c76f8615086a149e77b8ec0886b05ec1d88ef304a62c0a1d8c15125c90a4e0a886d11e21067e144817b1ea6067c9e693f51dbd067e144817b1ea611f404a81c900c60b54069872710661da4760819f1dbe18541af81fd04e1067e0bd8ec105123d4c23e80950392018c16a80d30a4e067c779825305250c7e2e884068527027c16a80d30e5220843af8d4f0d8e1b44958828304fe07dc1008dd9046a3a842e785cd063a0a4c904419f813e1c9c41986fd0e4a20c438e817b012a018c36882d727ae09f41408dcd050607dc01b855d086a067a0bdc28902a20c7c0bd85c30e5a32fc07a83b105ca148c4634cbf82f60a2418f85c30e5a0ca416780a127ce072c04a80630d9e034c39288310e3a32fc4638ee91a9a0ec2380c2870e0132fe18f85c30f37054416c85228e5b072c04a835f197e0b6479480a10d9e32fc077845100620b6416693e700c6034c705872b0e5a20543f3879b102e0e24322831b00de17041234e0ba7ce0b3403180d30e4a20c438e8ef901421b3c7358d4d850e1214380d2ad0ab9170e0bd831f0512353475885c301ea0ec416d8f288b870a2418f817b1a9a3ac419480a10d9e03bc22883b5074a0b0492493e70396025403180d30e5220843da8e0b05b61c042e185d11bc5382e144832900c6509c7598e0b1e293ac605086cf01de11441da83a5058219f492486850bda4f9c0e5809500c61b441af8eb101a603d49ae8e6b18ca17449a74eb1858219f434285ed03961b4439588150f363ac41c48c65156608cc762cebb0b8a3b12758c72910421ed49f380631dce3d0a6f1d2bb1d611c061948f191d761c04777452381421b3c2914d4d863e32fe0a8848525ad148e242810d197e11420bdc6cf063e49240a8867d0da21a1c0bd8523279a3b441728399068213da291c28902f60ca418f80a127ce072c04a86cf0a46353407782c105c20b5c22894271d663ba41da85d101f2094c9fb8f149a9b148c18f86cf01421b446a6432988523c8a0bdc31f01420a249f381cb012a018c36e86cf0db20ca407782c1089a11442298031003a0e941da817b279a0b64a128ed51d9a00f420b80f91bc6034c0518725057620c438e87ad015e0f446d785a1045105ee18f832901de0b04073852305ae05ec794d2c50b9105ee144867d0d9e0c7c92480a108a200bc9f381cb012a06740a880630d0e034c39588150f364b140d08389063613dc0b6818102f64d7a291c2890a463b8a194c31f01420a249f381cb012a018c3678e09065201bc9e6942527f6034c22484851daa4eec2284e098142054436880f301ea378c140802326190ca6144837f1b461b3c18f80a127ce072c04a80630da2034c39288310e3a0ca42918d4d850200c4309c48508a1157601b80ae8a470a2433e86cf063e492434285ed0da2509475485d103423192194c0a1012a1b3c3688ee304fa0a0414180310402113c753845308d200ec0578dd4863f149414493e7039602547a783291e523b7418f8f1b05ca0b6c6ee8f3e863f14947948edd06520b0406d82891e9e353429193e7039602540a880630d8e1b441af8c690c16184c70482d91de203e4069872b102a1e6c3f183891ce63c1c18f92a902fe07cc2b6855c9c130a242928f4f1e523b741af832905824f9c0e5809500c63afc77581fd1c12034c7398f31064613ac9544f3186fe018c344867d0da22fbc1c4834d068a1e640bf882114361d7c03a82349c13149475f86d106be31a4309860b1a9a148c0e586c70e5620543cd8e0907113ca614493e7012a072c19482c100c6149416b8ef101f203843c28ebf1e9e3c9c2e38f4a9e4f034c396892b8fce205c3224329851214947a7852327ce072c04a815100c60ca476e82cf1e6224ac78d8ddd01a61c9c3958833102a1da43cd8f291e4d377607c936f1ce524ae76e86d106be24bc4958ddd01e13cc614485251e9e0ca476e82cf27ce072c04a80631e62034c07c8e731de24b9c78d835f090e3ce436893b31e9617146324f31851214941948f311db93ca679488c69e631cb43f388171e9e0b3c9f384871e723d3c32285c51e953bae7a786850cfa1b447984329851214947a793e70396025490f8eeb0651487e07c80f51de24f5c6e44f3f9d7e3bc4380c2530e013cc62f6935118c9) (ReplayFast.packedGroup 6 0x18c1188da301a61cac40a87e302f636c46f493409b632d3c0bd87798d9e094c575411384de025403182311b46034c39488210ebe2d3c089877906be3acc19482530ba24cca3bcc17b0d9e1b4462a41138462368c1378b4f012a018c36881131d663b441948253013e17446ec82f383ee09fc14192b0822705ec118826f012a018c6d180d30e5620543f18b4f05e63aa40898ea12681044e077848502260eac75f42f382f608c433e868507f617b4137809500c6368c069872910421d7c39288310ef22d3c36882531b62027c95882f30506508c13f831b03ee08d26d8c6cf27f63b8a118c26f169e149c04a8063046236c4a0780d30e4a20c43888e831e323acc12981fd1dee486478a93911e413a0e0bd8e129b63122c29381511b62248c7684db184de122c5a7852702f602540a880630d1219f416380d30e4a20c43bc93ef1d52094c17994231cae0d341a2810b02fe4d82137c1c925ca4af2118c2310a4e503c5a7817b012a018c36786d101a61c9c41987450ed209bc759835f123a0694006826b05060a1c1428db1269a3a0a137c72910421d7c39288310ef2018c12992b526660c6c2e582f328463c82118c3fb169e122c13782311da2072496b84191dc12d3e293817b02a21b3c985940b1df2231c7568ae51dde4c943f0c4870fc23b3430a941915cd1f8617087e095cb231c7568ef90dba1b3c342867d0db21b441fd85d10bda348c6278ae5049e4f84130861504ca3bc45a792c505754f8676682e127c1502e3b3930b8a4e02540318ee903924f3c77c82d501a61cac40a87e326163bbc77481c902f6138c2af8ef2a617149c9e7817b26164f346a78ecca79f149c245817b02a21b3c3688923279e31529fbc35f06462f9a992c6cf2649378e1298de2a7df0544491530b87f619f434285ed0d9e3ab49fd8ef8a5af025403180d30e5220843af872710661d1439288310ef21c440bd8ea91da2094c04080010006069411a838105e5353e7098ee88a4f05ec0a886cf1a9e01bc16c852708ee4fda293cd4f05b2054429381c925ae4b9c9c392bc8a4f353c16c93cd00de0bb40bd81510d9e149c9f792e728164c2c2148e57021a148c07889890c2a39caa05c4871cdd4fbe2938d4f05b24f34037817b02a24fbca014e09865204342918e0901e1500e36793f7821a502a9f7c5cf1c2639ae2438f189643122c2438f428b9f121c76c45279a9e0b649e681510da2173c1cc8341164219449f78e6b0a4d2c862e78d4f02a20b64368839906824f3459093ef0912149a590c3fb0cfa1a1ca0145cf9a9e0b649e6817b012a054403186511642034c39388330f7a506c2e7809500c6353c9e6865116424fdaa0dced10652148ca048f1aa7ef4fdc069540da81a3c72704d3371e35173e39388330f7a353c9e68e0902f602547a98edf0b9e50247a3540b932603c2a04c3ab27f9149e2938edea807125c27b53f78e5620543f19402a57b07240e58f1c9a9f054436892e31a9d386e16592b49a9f05ec0a886cf1a9e043470d84770ca24e544c192bc9c37353c70d92f7a5ca3c7270dcd4f021a05ec0a886cf03964bdc328832913063c6403892491e364cdc07882d71c354cde367809f266e26224c1c3291d661b3c342867d0da20fec2e885ed130626146918c4f01e20b5c76882f504ca2d3a97bcd4f1d6602540318485090e122c78d8f191b460ca41d585d101a61ca441087b5080210647904d4f82f605446a78f2308ee1b3c32893e71ea6120423e92f72759353e7048d4ea7b317b49fd4d4f82f6054436786d127ee353c0868c55131e264c078835f27b1353e0e4809500c64fdc3288da301a61cac40a87e302f61b3c3688d4f0e6a01c40a894091dbe04349eb54098392500e0bd855e9a9f05ec0a886cf0d0a19f42f693ad27f6353a9fbc48b1b464fdc2438e98a7ef072404a806301a61cac40a87e302f61a1433e83fb0bda4d040bd86cf27ee4fee2e88d24a7ef072404a806301a6353e0bd86cf0da21cd46a753f58f664fae41987bca7af027c16b80f0a777028422653b1821207aa9d6c6cf0da231544c7835f1db24d7616b935ca6df018c069872510621c4404080031bb14d76368809f04fa4d5e17b80f0a69f04240f64e1b9c363b429a0c55f1d813a660bd86cf0da23aec62a835f1db24f2474c824f15d54cd675484351b614c566df84351da11d9e1748766a5cb1b3c97242318d0a19f41608230a5cb485473352d7833a1b449ab8e6706820e6295dc10d1ea14ab636792a18142114290fc3230c2a2faa7a8c06f05b203c279fc6cf242a395c21a8daa9e773b8c21a8dd49dab1a1433e8ed49e6b0b9c6494f31a42a39fa796c2e728053ca636792151cdd3c8e367815108ee0a4a77bc0630b82506c6ec4289839202541444ee781ba03bc17c4ed585ba08c275bc6cf1d63485472b4ea182a239ae36782929bd3138c75d4113813e1c9c41986fd0e4a20c4388809500c61b44140801b005a07dc1008e8300760964009807d0102044c0b784171bd24a8475b431f8756018c069872910421ed418f4e0b80c617441278dd882f705ec704c1510d9e12241494d4f8e5220843af872510621c44771809f0f0a3b241bf8da302a2018c36893eb05ae093c0fc9413050208d40b78023005a0c6c191816d1c55353619192cc997f0b1c1688eac92470b8c3f0479b8d9e)) (q (ReplayFast.packedGroup 6 0x4b1c24080f904a6121495683b51c82105c9b786fb001208da18ec6cf249201e40a8806309220c84956802f076a4a3c7208e391c8638d471b803d082e03e412980810e2220c43ad85c926650bce18e83cf063a368c137831f0fc201e472587851c7239147218e35013211f417981cd02f613d470042f384a603e404f807900c61b44069872910421d7c2758e0106460bcc11a431f863a0c7c1e7d3cd0fc21e121d7c7791c550c7e137831d1b461f841fd870900f21b3c7258e451c6a0f3c04c80791c7203e418f431d80f2054424583af0a4e0ebc245826f02a24ae418e44b19c3a12c46fb431d997e01e47228e431c6a138c03c8151124638dc0fe81b30c22185c04c8e3904a603e46a380630d9e1b1c368817b1c8e1e846ec80d30e5220843af92b1256a0994354831d18aa148490443af82a24ae41d744b1864605c4966444d80f2054436781cd02f638142bd856a875f122c13780790d9e38e472282c701320ebc173864b0b82392448883cf82f6485471743af84de01e471c81510d9e0ebc2b5857b1c5d0ebe03c8e3501320b1c0bd8e4728023922192d40f075e3b32137c0790366054436786d10ca20c9471f8329013a06dc017826f0c2a184c78d426f864a09bc16b8ed0864b19440a88325279a0b6495c8522864b173c03c81510d9e1b4419283cf014249242288e43005e06da1e7c3250ca2173c0a892b900f20544721878500e24d72192c6511b46173c03c815100c61b3c36887bd085e0284226845108a600c401783a5076a4a3c7208e4b1c6a4b1c01e84170902101c3d887b30f7220c441987e70f5a1bf43b183d1079e4a4403c81b30c4a16446a380630d8e4c4471b81fd26664dec0098257049e0c9418e84b10fe51ef60a886511b464ae43de47e182a24ae23dec3fb0e1201e40318e4b1c6a39143c285d107564f242038e330f7207e412787e70ec608da3c2c079280d173e03c81b302a203bc3c293cd0f7a173c59047bd81de03a432893cd0a461b3c36880e302a206dc01682450d0a19f41fd85e28f37025c98c452380f206cc0a88e4b0a464cba3c2c079091203bc07181b302a21b3c368878516421e6c0db802d0502173e2e786150a46121c79c479b890e390a3c2c0ef02a2148c03c817b0ca2368c0a892b908ee03bc071807903661b447258e351c8a4cbc04c93c9086a0a047198da703ee03d470547798c2a38323b4cee30ba23aa23a2c2d11d5117262e58e488a4f3cb495c8e4288834bb4388426f80f2054436786d11c7e3b4404e9329036d05ee0e681d11c464acc72341139dba4f2474e407982a21b3c0bd811301f201e413785c91cb64b146ee84410852231c5728ead0fc23bba220c2e925bd09be1d88079822603e40bd84411a9e11040a8817b04de1b3c3a282d90a46149c1948f1b0c2a2b9c04a817b0226031c220826f0a4e0ca40a8874505b201bc7048e6b0a463c6ca0487bf10421ed41d5806300f20ffa3a2c44102f6044c07a826f0d9e149c6df83291d664b1478d861527e22b9a393ceb306521b3c342867d0bda3c642e88d228e031eac3d483a28a4f3a0c220c17b022603e436785270b923b3404d87851d5a1104575452782a205ec08980f50d9e3cfc98a852700de4f3416c8e572806121c9d38a5b00ea2baa293c11301ea4cd41378f3b02a205ec07986cf0a4e1c049d68071132603c416b8aeb04ae3b82380c6cf0d0a19f41fd93d88a4f05ec13786cf0d0a19f424385ed27f63a62137c11301f203cc0bd81510d9e1b44245865104de1724774809b06be246c07882e71d5a2aa4220c11301f25062219d2f50f65044e0bd8527022610cc2208429118e1c043bc936a88831d9c219c17b0d9e1b442208735022610cc9f386cf272a0ca478e924909023ca2219c441022611dc0a8872700de3cb41738c9308663c6423c8f1a886711dc0a88c9302f61b3c368835f1102314448e843301e2128c61c472782261c9c3a2932328191d16393817b0d9e1a2433e8745242a36c41a684f51cdd1d163a286d10d9e05ec220835f279e3b041298aa88e8b044c9e7936904a611041af86d102f61b3c5544727a79e1104089847f25ee044c23f84790a4e05ec1af8f2304c21b7436786d90da23d1c96282bb1b9a1c961438b268883044c367844127ce1c94240847d0e4e48546a547278d9e2d42392c6cf1e623d4a380d3271df11106089852702a21104380928b08f61e6c76f470188fe3adc76f444188ee248a137c9231d99044e293817b169e044c13788c71bc61b3c575426f8ece044a118c2e90729044e5a7852702f6025403186cf04de044c9e683af01a61c9c41987690f7a08c43a287011c260ca478c92491e364cdc30a93fd08820044229826d05060a1c6df810101791c063a2823104de02540318b4f0a4e044c9e683af01a61c9c41987bd0e4a20c438e817b0d9e371419494091e36028496284850e0236fa6e2ce830e8b044c9e68ecf02264f34768826f169e149c1d7817b0e8a36c6a1194208e8b4f3404a831b06724dda118c26f012a018c5a7852702264f341d780d30e4e20cc3b4874505ce08c46d8848b0c963cb42e08f1925563c826d8c2e700de05ec04a81510d9e1b441af891d034a003413582870916324c32580f1110217040808dd11e5a24446e2423185ce4f34245864b1e5a170476c92ab1dc1044e089826f012a) (q (ReplayFast.packedGroup 6 0x1e46ba8ecd1d523b7c033847b0a4a05f42b1857b8096488a2b1c0791aea064c36792151dbe042c04a8db501ee148e069872b102a1f8c0f6856d0ab514861cc86cf0e590c9603381c9012a1b7436c86d10576395c1af81fd1cb60c946d5828701ee2ca413584392701114639580d28733029418f839907374c24025806b0d1219f40be8db1069a060c9bf43998dba1b6415d8e5706be396c98483258d9e1b44593831d850e36aa0f3c6dd0db20aec36786d11b7237342928b271b5e05f40d9c04f244505f6344867d068a36c2089c5050a020222052c0790da2029406f80eb0226357c328808d0502006c9168e2e8227044c05286890cfa0c741a6839b00f236040f38eff03260d42089c6890cfa05f475f81b3069a387c191832502263d2a192c6d106be2fba0d9c17d014a0754739417d8ca205f405280eb01be1a1433e86d103660764192828100620e6418f4325814a06cc0ec83250ca210ee344867d069a395c2918e7e83671a2433e8325069a19440be83fb014a03ac06f86850da206cc140803106520e662f29210865301e43678d711aba486c1918c0e83670ca41af843b03650ca67548e0d06461142192c17d014a03ac06f86d103aa078c18f84230652006c140832486530364072808a864b0e6472b41b38d9e1b445f58be70c2a39ea089c11304a22a820d1c323022a0b4403381fd036505f604a80a501da4ce476a870902fa3c6c75983291e324e7c1d585d1063a385c08a83250c2a3b4498a93c91d2601040d143258cfa3acc0768ed506523c642e886850bda1b44290431d83aa399a0bec0a502fa03b476a8f4f26a219f434285ed0d9e3bac0d08d2482fb02940768ed50cfa1a142f6868902fa0d3418e81d90ac60c9472983231c090c961928ec526ca0c9636786d10649158e33e86850bda1b3c3688ec91c563d0c1918f570b960c965f481a118190c769ee817d814a03b476a80eb01be1a2433e86d103aa078c18e832505e60a040be8345261236c2179c2f31dbd068e00986fd10661ecc99640a58da2029404f82d70502008c0d18527821a121c078417d820a05f20d1c6d1014a027c16b82810046113433e868709ee1b44052809f05ae0a0401181a3089b04341d7c48901e1068e32886d1014a027c16b8281063a04140d1431d8cfa1a142f680790d9e35c46cc8d8b24364fea0d1c02d00461a2433e817d068a06140b6417d8046006c9a9417ba68602ba052c6850cfa1b44052817b011a07240e392bd1e363acc76883291c2e13d430a85ed1e321c9c2e881a318c505ee18e8e3f039a05ec0be8e00863b07240e392bd1c2e05f627a831c814b4c4403c817d0ca2023422680a51b023bfc1d78e6689630134025935e875f04140c981ea814b1a2433e834d0da20d7c0528ebf1c3e0c8c5f741b3a85208ea052c6890cfa0d340d9835f09620414052852706460ebc9cc443b9b62149495483231d8102961af86cf0da223fc4808be717d610e41d786150876045476481fd0512056439b88150e061db4009826b006a029414180b71ba9149e76485238c2a4e62258c0790da235c46ae921f1b311136328808d0d1219f40be834d0d9e3b447548e0d064611341fd8eb108a31b3ca128c0e889b1a1433e8ed90bda1da460c43b18d1219f41a680790d9e1b446b88d5d1b02486c9fb417d82fa19440468429245205f4328808d07621134733808d1cfe39cc1af84f50d9e1b4430a930918a1113633e86850bda10a408286d1089a3c6c7598f190652260c2e88615096111361af8eeb09ce0c961af86d1267a0c947a9408da80a02321d8c65102fa0ec42758429089a158c91243b19ce619f4328868502fa0ec427a85ed0da211447598f190652174430a85218e4e12c60d08c6288a30d7c33e86850bda1b4473f861518c6394c2e88e6e889b113478d835f1dd511362268f1d1ea60d7c30a85cc889b149470987270c2a0ca2214c0790d9e1a1433e86d11ae236046c78d9906be1854628921b09ea17b42e18d8a879f149403c86cf0da21cd46c043b19cce39cc1ccce77064b1494709431f80f2359a0bec6cf0ca2395c90a80791aea05f40828e3700da3b7c1798425011d06de76e8ee308fa3aa403387290e56208440a87b50fc60c7c0db8ede863f3b74771847d27d238da179c6850cfa3b642f68769273909be0bb8086836f13d476c83ab0ed2101a0d9c1b3059a0b2c75941b38e8a3b420a8cf070a4a3c2a03cc7e1036e0bcc3f081b700f2054436881b31e2238da0d9c26f00f238e471a82530d9e0c7c924842f036e06cc342867d064a10a42f692c7260a29fc96292f2864b1d9c0db431f8fc206dc0a886d11e2206dc0a886d104621e1218ec4971da90bce0a886d105ca0e6419a80791c7909be1d881b780f206dc3f08e3e836f09bc03c815105e606dc9e683251e6a0c743679249014201e40a8867d0da21a1c18f83cf1c850c7e36792490142054433e86d10d0e114418f807900c61132228c07900c64acc226ce392622392c07c848101a61ca441087b5090a4b0495641b785e601e40db831d82f6123c273844c836f09bc65f86cf05e64924050842f00f20544368831d264a390c75d80f9256606dc129811909610c7613782f30d9e492405081510cfa1b44343831d079f4acc18fc1b7005e114424784f6863b32fc18e842f00f2018c7258e391c6a) (ReplayFast.packedGroup 6 0x63616881c906be4ad41c4875f10421e62043c08d277e02343688391011a1a2433e818d254e0d240c98105036e027c069801b02ca021a0dbc193011a19f4344818d069208449738105036d0846082808d0cfa1a241a492a7260e02340f082db020a026c078804b0d121a1434382ad26fe022c108815d006602e420483d3078506de95381b684df1e7c3e241b7836e4d7a0f3c04f249906de026826e832702940c6c08d25ce0b6c368839501be039406c818d0da2023416d839501b2039406f81b70326012c045849f0171064e368808d05b60e5406c82f925ce064a0dbc08d25ce0c7a0c6c43501a6006c18f818d010d068e418874283271b7436c82bd009e49340c6c18d26bd02360c980a5011a1e4403581b701b2068a0c9c08d271e064a0dbd2b90119064e046831f03321e44035808701b24ae20a8c02f07ed034e3689290814b01e46be408d814a4f340a88e45011a034c721806908f206dc7178e391c7e38f403c8d5f02064f3471b82cd262201bc0c981b3010e38cc00c80350096014414283291b4e390470080f708ae07340bd41b782a2029403c8d5f00de0414717831d0096021c0c98e3c82a3054477f8151014a079c03c8d81020601bc0c98087009a012c9e38df082a3079c052806f036e0e6491486890cfa0d1c6d8938702a10e660818193011e07bc28b835a865301bc0ea833902d906de0f380a5279a1b3c90a81b6863b042416c93cd0dba1b6418e81b3057a0be218ec10905b201bc344867d063a006c00b93ab048a0d1c9d9832583aa03c218ec10900de48aa175c03107ed0a260ae812883cf029418f806f0962041c0d1c42d0115034e24a8f2c814b068c06980a51c6a38f471c80791abe1b7436c81b303ce38cc71b82b7049a0a1454241a381a638ba0bec09f240d034e05286cf01a63c6c0be92151d663c7429281a31dfd09f6028920e83473ba403c8d8103663a4c12681e71dd23a4c36e86cf0db23b4415b828514f505f60698e6682a70b8c325411380d6013c04540d38d9e044c90a8113014a01e40698d8f02a6079c783415380f2363c14481b31e0d034e0898153014a01e417581a301a605f46c88f0b03cf040c035809f0da2064c0d9827d010d05f623e8cbf03921a2433e852502fa36c41a681d502fe48a404a81e705e703f40f541e78d9e2634135937501b6148a069c0a50226068c0db80d31dbe170c0f340d382261a2433e85251c2605f46d88ea901a607541a641b780f235d490d8e1283473bcc0d18525036e05f2175ccbf039201e4344867d1b323be47648f530206019c9f3852502fa36c40c981b306360d3475381d503f209340f982350ada1d8c3f387e50ab50a2674e8ef10dba1b643688edd056e0d7c9ff41b7813e01e43688d790206064c0d981b704fb006c02592fb04fd06de03c92fd1af1034e05281530226068c13e847d0d1219f406981b7069a15ec19441b7822611f406980fd0136054c05282eb00da03c40db85c3085106de24382f281a7019c05281130346054c65f81c9012a10e40f38db501ee06dc069427d80f21b7436786d90da2366477193df1ea606cc29282b71d4e0a1459341a38b923b32089ce73022603ac06f80a502a61a2433e86d10346078c1a6843b04fa09ac1548e531cb638147278323049a2a820d1c31d0731044e73980a502a601e436781a31cb60c741448d67009603ec2448112851332fc0e480951ca639fc6a58dab00ce03dc06982890e52381441084f50f6a4cc4737431d814a0c741cd831e863b09ac07380db063e39dc292817d26be0134968426b813e1b7436c86d125e209f20d1c0a502a60bac1cc831f00d6068c04d80fb075d068e72980a5197e0c920a9c31d0db21b7405281a3013e0b8c368827d0502080415f826b01fa07dc00d8cbf01da075432585c102a648b40ea80791ae24dcc6ae8067046e04541918704863b1b6436e80a50346027c17186d104fa0a0410082bf04d603f4011938884d702940d1809f05c61b44140802300361a1433e826b01b203b4325831d063d054e2e081f70046006c65f81c900f21a1433e8d791d5a383c9f28067022a08ec2f4876308461f9c044873902de054a135c6d90dba027c17186d104fa0a0410082bf00460c7c07d9388834707241e780eb01da192c2e0826b1d7e3b7473981d50346387a135c3cf01da03ac32580a504d607540ec84390a42170c1d8452183aa170465f8ecd1d523834033811506463b843828255047110e6052843903ce172221cc6dd0db20aec344867d069a01e43678d751d9a3aa476f8e0d0a4a0c8c0be8b1b036636ba135c3cf01da03ac32580d901ca1a1433e826b063e012c18ec5e90846022a135c0a5079e03b4075864b0732078c2e08cbf012a395c1af8e5b1ca6019c0fe826b266608ec12a83231c4d09ae0fe875f10421dac18e826a879f029403c83cf1b1e3b741af8e730872012c9118f0688733b7477886dd0db21b4415d8dc9050e2caa089c56b00d6044a1e7c0a50d9e148490a85630b92079c2e186cf242a01e41e78d9083cf0d7c0528cbf0392025436e86cf0db21b4415d85cd03ce0a1c07b8b2711622ca429284391d82034c0fe93e28b9b01e436786d124361c946aa45c986be1b3c90a80790dba1b643688d791de614940be81b3056e3a2c593828b1b72170e025922c8ac71b3c90a8cbf0392))))) (q (q (q (ReplayFast.packedGroup 6 0x209c264866124d537762cc85970065376625a853c9bab12ec29f4dd185ea4d5a6e6c37b0de537269db839e9b8b04dc0e04dbf8f421d6a6dec37f073d36e636a865d24d536d641a82ff26ce0d926d8c2ff06c936be100827a9b2b026404b8d949b574ea49354d999b321d426d3c095012606fa6d1c3650f2a3666413926a9b2b164430f4d91895e14ba6c7c2e106da4e4a6c5c0670f724cec961933f001208da6c2c09b01fa03c26c0c019044935f62a585429af3015c05c4d7586be0e226b8c0590455359e6b881c71acd35c66b890b9039e44726b8c1cd0392074485d4d6b821626326b3c1cb039243ba6afc4011abb110404043af83b2042c1d74d5980ca1f7491e81588e3b1cc438e4d558d3e08aa6a7c03d01f2097c20d80809a9703dc22b804302f5351e01e84170802110403f4d23809602e265fc567192712ec29e472583b6047c0d745378a6e1c92631c4e10a7930e60e68323029d303625d85470ac214f25f4c11917cf074c0d7477b850a1dea5a8c42d011d2d3e2ea85db0d212cae2cf8690906f042441b439b86460e6c9678234964f20541f84b21890e104258dc06d03c203c2573c57d03e5079e0c181e695cb0b7417c432580da0c92554c6550ca61bca53fc0ef095529ee28f81a4931b15f40f84983872e0c1c92148ff85b60794226480983ca23fa136c1fb04da202410f4923874e0ffa48dc05d07e111ce0f0806d08e5244640a83f492030b142e3864091ff0ba491348c7806208aa009d23b00250bce24384aa8567075c17942b185660ac437948b187660fc2440c03107e5210e3de872f0e221eec040800507fd210616285c7248a08da41fc023044920f6102822c90774b2c3a248398d3a0d5241bc16f03d520ce14180b6881302e420481f09063071c08a936c90530ba415cc49501e10ad615c86ef0569108e2118112904300b4116481d86ba0e3a05dc10108de02ea40dc3b307e9206608581ec8ef70b0c0fd877b04d9205e36a87a9073d20561dc83b70d21203e174839685e70624179480d8f1a1e02404c7590ed5201608584aa90071d8491d81588fff040405b47f98d6a0d321a5c6b506890d0e1a1868306951fde08a8158863b074418e47f3890619120bdc09302f51fbe0338dd88fdb1a9c9c547e7813224423f2c2c528011bee03486fa831b019c0c647e3812e4f023f0c0992811157e241855e8fbb11ec99647d380b2491a3e5c6d124a5149e03885268abb024c2ae47c98d9a49ba040c063010101f6031807c8107018c041407f80c601fa042c0630109188636486208c3b1b2430e461f8d92187a30dc6c90c35186636486188a5b1b2c29645298d9614a22d7c6970b5d16c634b85b0846b019c11a40af812602ba136c09704d9069604a81a4880701a4201440180d2100221fc099087d0ffe03483fe880f01a4203440580d2101211dc067047508de03382368473019c11c415980ca05620aac06502a9055e0328156829f01940a7443d813210f218bc69b062d0c5634d831486331a6c18c44cd8d321332265c6990995132634c84c886271a6c1894271812e09c2221c099088514be365852e8a571b2c29543658d9a0d921b1c6cd06c51afe34a86be898f1a6426345b38d2e16ca2d5c6970b5516b634b85ac865305fc194478f90521e3a39fc8290e7d1f1e41487f68ebf20e43af47c590721f1a3a7c8390e9d1bfe41086fe8eb320843ac47bd906236f237cc8310df11eae418880e8f531eac3d4478b8f561e2a3bbc7ab0eed1d563d587548f6b1fbc3f647b18fde1f723d7c7ef0fa51eb63f787ca8ea71fbc3a947a1903620223cfc81b0ffd1e7640d87c88f33206c3fc4671908619c23c8c843100918c63cf86308f0b1e7c40c47798f3e200a3b6c7e7102d1da640a87e28dfb20cc37e476790661eba3abc8330ead1b5642086d48ec720fc36a475f906e1b523adc83d0da91c0e41d86d48ce320743384631901a18c2009c70300251bfe37f80128dfb1bf400946f98df2004a1c2c35f03920b341c2474580ce386a3a1c11500ca4c0a39bc0fb00964bf239ac06f27551cb634d93968e57027c92e4729813e496a13cc09f04f11c9e02c924a817f026c05f40bb813602ea2dcc69f0b71090e037824288970284225444f8142113a125c06f0495091e0378246848b01bc122424980de0922140c09f050109ee04f827a84ff027c13f43738da20dca29fc6cf0a7d150636785408a871b3c2a1453d8d9e14f2208c071082105b6036816c811301ac044408f80d6023a05cc09b017102de04d80b6817b026c05e45b78d3e16da2dfc69f0b7d16ee34f85ba8b7b1a7c2de44db8d42136a045c06b01151b1634e86c486f31b441bc43758da20dd21b8c6d106e11c9604e9200836302740d841af813a06ba0dac09d036915163678544810f10bc04340d3813e034a384c07926551c16027921c8d8f0144906461780f23642309c0791b1d173e03c8d8a8b9b01e46c245c980f235e22e1c0791ae915ee03c8d708ac701e46b5455b80f23572291c0791ab1148603c8d548a2f01e46af44b180f23652239c2e9271110ee31c86f2887301b40ea817f02d910d67bc81b91ecd10a607c92be881311cc2c543cf8c7a0ada1d8d055037242321cdc1c900ce0c8c9e143998b0e07ba18ec1590e72064c1c44211a63e1e620dbc56b0976150a0c9c7e70f39) (ReplayFast.packedGroup 6 0x4cc68ea841923b54cbe27f932d804200540a2483390660bc2995d1b5050e4702994d10d0372414a1fcc69f07f14c9e038806d218e05c484547c5896615443e253258d624b1a991c19109ae147298ac19703e54c469fa843ca617008400a813ca6130eac21e52db838e4b6a983c825260b1e0c18950b9a1721afa981cf6d25f73d7c0dc8f8e829b039406b816f0299357e00880031abd4bde37a910aa5e318cc2db524b87a21d9c389414d83da21ca0a5c14d02964ba28fac71125da0ffa8d7c1330999351e1d38d46a1873d4c1894941a8220bc2439c06d0c0a01ac7d54605a10a05c4861457590e605bc28391b109fa01c4037806d23ea15d40b890c7219246bc85e457590e6141c27e816f236247bc8fa86b700e201bc845907f1e6a424420c8941128e15d43f487f11262172c30287cd0f521de426683a30e36353a8fac16f23de46c4035924b1ed9200e401823aa3df008400a8142a363039406b81f2a35f106412b8888a34f47bc8d791a70b8a46c28f7d1f523de171c8f851f58b9617448fa48738a1621ca7f9c24d1fe54b9e3c18314a5cb497c3f552df8b963dba7dfc2551f7d4b667d282551f5144a612b825f22514936925924c9e6b01bc0358f349ee3428c7b8825721314b5e79493a0a5a3094c127916ca597004420352c780e201bc962c5950bd124fe375893ea5830b143f746fb8df608da93bd277073d4afe18392bd86f60dca95cc2d3046d4ad602580fb01114ace91c8410a563125420852aba286094c89852a9a50a090a320c43f0c821db43e152a78a4a06921c4c1d105aa0e223fbc1c70fed4a4625e83c10d214a3e165823aa51707340ac526f8a96111465f526581f6022a92ecdc90d7d496e24883c10895494e3ad87a10c311f6e3d087da93df27bc0978137149127be4f781311771493642f8137109d492e098812f11b9491e35286b8a48b12cc91ec6b50d21488e3159222a46b0134951522d879648ae2c885aaa453059435a85092449489e33086631e61489625d853d1c6613da911c3c90bf616aa90fc1d71d1548761e58e1aa43716542db52158f5a1fea713c5b90b6e017471344638eb61e74231521187aa0f94019415180320542907c057017d483634d8f46a4133f448c984172329481e8c391970c2a4672900c595081617a288ec6951b55442e35686c4a20b0384877c029048542ee3d784c6a17320943c193a0a0ab0c54828c78b105e49aa825c09b002e027c014822b05793d5e04d809f05760ad431d88ae9ea71e643c34f4f85fa04bc18a4f4b85fa0c52793c47d1e4d3d1e91a872c9e8716442d64913813e244c7a181b921013d0e04d809f20953cfe34a8de38ec61c0c3d78de29e7718ec1154f39895e1322791c0a1013a152479148619e72214409b88609e7304c409788e09e6b41fc7b6825721213cc62648f2d862a3ca63c587d49e4712d42a14f21802e00a41124f1d806e01f20bcc179004e037c0b6850b137d3bce04e9102927f355415e49378eb61e642d54913813e0274882490d8f42186a0bcc179125e244c1c0893e920b165434848cb857a22be00b802904550cb66df861a82f324dc4978179120a1a5436688170de21bb404d809f121a22bc15d82bd05da084c1ce87a30f061cb4465417981be03841c7892f004e05b406a80a11de60cb460681f11e3a05e48a24f1d81360274484c90922153bce353830502923c7249bc92f004e037c0b68187126e060477949379e320cb2484d08703724142196c92f1212052419689369de706847794f1d83420d8c9328794921b18a44864f1b85fe49b278cc0a1013a3c5625d85429e1700dc03f93c50ab90cb6353830507020cb2783c137119d3bfe6f487029df3387c2634ef7804e037c0c3816c9de702748844ef185be081c1224eef883609742d38ac29dd70b6476c4ee995b62b341e48ac0852f1a6c3c1875f052e0c62771c6df0dae3b86106820f0d213b7e348820f24853b763f485709db307fc1224ed188f20eac20393f508851be603381f90df13b3e23e83ab0ba2101a766c5d108093b2622592a10a963752762c2d103a24cfa760c0f71ebd3afe0ee836d035d3aee08481d701e13ade08481d901e13ace02780889d6316442d84ead9d1603c404e92429d4f3a9c1ac4ea98d2a4ea48fd4ea783ae140c0f94d5d9aba1012750c31b032e0d423b8c7850ee13a7602c81429d331ed43b14e938c2a190a745c09f05c203c2741c2e5048539fe0888115203539ee03292d89cef0a1c0fe93b49ce701740194e6f83f60a2c9da4e6b820606540444e678b361acc3484e5b890217142004e33891a38ca13cc36d04f1395e2b787e90fd61f3441384cd0992105433086b89ca713e428083f09c9f497c3d24e4981720aea2c7c58f0b59391e2a686f29c831abc71fc6f50d89051e08c81ae8283051c00c81409c7b1d3c3f44e3985c20e5a719c3bb082138be3e3880687f318cc37943ef87de00741fc4e2b8dea1bca713c3b507e1388e17e878b0625387e3d787629c3b18946ca4e1b8f9a1fd42d5866b098d385e25a84da8f8b0f9c26d47918f8a1fa230ec8350f221872709c1651c1f1ad427b4e0d8d6a0d1a705c75b0f42187a1dbc68b0b7216dc02e83b707e11dce3c887729c130f9c2de4e058f2a497c9d04e018d6a05941a34df78aaa14fa6f8c599006537a63e784c89bc7)) (q (ReplayFast.packedGroup 6 0x1ac05790ad1fed02be2f5806b00da42b47c2811100de3f446bd80a50ed635347b0803f10ca114c232846d1ff60eac85880af0e6630e48598ff5039e071c7fe8f9912da2aa47ff909d1fda172c12a889c815f024c037806b1fa2039c03080230e3e1bf47ba81f91fc23f0413d8283054202bc07b8feca16742b403585eb00da3ddc7c250b180d642b42c38faaa15b1dac20c81f5229d3dde088936c9cef073c9b6476b8ed607d62c381f49a9b035c00a846f017120fe155883e9067106c792476b9eee17ac038883322821dac9918071215a45823b5c07120a603d403690c700de44bc09593270072039c07280d700424ca40d7835d1cee45540e682d11a9a093c89182f905060a843b591369cef008407281af06ba039c06b80711d7e44dc9f6876b80de01c489781fd059603d49da876b0e2a01f412b9160906717ac038806d218e0444037912f02563ddc99380e5004210a4162871126aa1cc461c91551066414c9948ebf035e44dc1ae8e76906717ac7bb807102564c9c037912f08521c643bf82c504a603e406b8015106542b620d846f22b542ae03880150046355474b483f802a20fa2c2c5850de53dde03580711ff23dac7d84f75812e07f437e4f6b832e25ce07280d703d525b6072802106ce06ba44ac68b09b517ae038806b0bd625b444a89731eee01ac8558f751ed63eba855c06b0042005420a94151ef9428e28e8f738aa212cc26d497392da17ac038806b1fee3fe244ac96d00d622544b98f72912b25b4038806b112a3dde9a08f76a14301c403786b10bd13f7e1628fde912b17ac4b688949fbf0b2c7ef4895912a01ac20a89731ee9225603588951ef93dae0c891b092db3dac20d896d0bd601c49988071268242c283bc6b109ed3de614880ae9ed701c42f5896d23aa4d04855499b90561afa4b6c5eb00e24cc42f58417083225b40c890ac92db17ac20b8419261642b22f5c5eb10cb104c012801501d2035c72984aa8bd7266c010801510ca12842f5896d1ed610647b5845308fe01bc0368061213e41dc232846f039e42cc81980991ef23b3c85b865121464d5c0b791b121213de607a809900de427c073806100461ecc99d871f267e1574165828304f642827b5c06b08a611fc072806f00c200847b784651ef20eac7be85cb0fba1ecc9f5843d0a3e14940d88f6aa14f01c4036868b133b19fc27b496d933626744b680710b0e422a4cec99b12da429c8d8899ca14f01c40cb908a933701c4996899b214d26be3c583189337104c99685eb133601ac012801507e211947fd84531ffe0eac035806f1fa211fc07280610042172c3ee87b327d610f428f852503623e624cdc5eb08fe104c0128015265a0fc4237846500de01b40308419266a4784876919b20ce02640e780f5135e470c9ab816f133526be037919b00da43b4012801507e211948f080610ca2478c8f782d31d9e05bc4d7532d80d601c426b93371ee5429e99690a6a6bb1a0c27b527d8d7249f418a535781f2094c16287bd1cf61c44000807ca68f07f43f7533d859639ba997c2cb268d4c9622b843ca647035c00a80b8a58f0e3c80150b5849a4b02857c025002a1a8434f83f4a1534ab4309c0870c2522560c890a88bd717ac4b98894a15313e48f75051a0a24e824cdc4d723dd25b626b896c92e713e4996496d832247ba432c4d7032204fa2f5c8950bd6104c2ba899b215225cc4cb85f50d4a1ae441287830f9a42bc20b886512da14748d8933292db13fc4b684cb0cde0c5447350af8bd625cc4cb8575133617d444a806b26823ffa4b9d0a90bd62254857857500d625cc9a08ff79ffe10547fb49739336104c035932312e63ffa857c41300e2009400a932f2662135c99283f490cb064443250a9912a4cb485485eb09fe2192854c89500e201ac9ab4e578cc60c524cec071211522562f5889500e242bc85885790aea266c4b9c5f5133922564b98419215242d42bc933c90cb219403d889492e725cc281857492e701ac0378f6f1ef617ac4b9850513363df42e5899d8bf6265c992899492e715e44ce45eb80d615b42f585751cae3dec4ce806b00de3dbc7bd80711eee15b42ba8413004a005427f84e51efa10542e58f7507ea4b1c4b949af8f6e4cec91d933f000e4db24cec41301d2035c255845300d614742a887c50966136c2328f7900d601bc7b780711eee3df484e85cb133a26ba72bc56d0bd601c40358e5726af4d047fc5353a676101a72bd30b0bd601ac0c88e571ffd4d462c886250b59395e209806b0bd601bc7e88575004a005420a85cb1fee135c1fa932512e726bc72b8972a69b16542dc499d8bea17ec4ce4ff39fe63f6a9a1c19106b54d060c8930aa65f4cbc2098575264606449a0841726854d06038934ca65f104c20d841926a517ae2f5932f08264d049a8841b26a715d40389323032246c48ad535180e206449a6d1b122c14d062f5932f082e10649a08191268746c48ae53418bd64cbc2098575264517ae99785eb08324cf699c9090a6231e0c18c509d875611e407480e50b8215ac28f9311080d17ae209857500e201bc0128015213a42c420d8257215617ac44e932507ea13fc8d8908a8bd717d445145e78bd619fc2f35339832e46c2997c071265e4cde8539335883242a2999c4d7228d4cbe209857500e24cbc28e84d726634cc420d841723b9) (q (ReplayFast.packedGroup 6 0x25bc478c69b23611fb647491b111e10d86234853b033a152c3678261085e2f3c2328361093e44ec339867f0de60a9c2de86ad265a48b434d86b50fda301e8d88d108fdb31146868d17196a301c2fd87eca2771c943679323254e1c9489d522d8d36321c644922d18414cb684e8bb9177a1a5c98ec62511190d865e7846508d206742a586cf04c2127c98e86730cfe1bcc15385bd06c24c9e09b930a86c31a6435a8b9b213a15dc44687e90f260d8298ec7250d9e4c74991c69f0de60a9c92285bca63b4a9c392853b22771b3c89d86eb263944ee36786f30cee4ae4912913b0ca2179298ecee105460a0498ac2e30cad4c2e2bb8e3d9c7a06f295cc20705be0a02955c13721094a9e00d8019050203ac0d7528f81b60364140802d035d499608c8144a48b165491247ed87021fb289dc2bf040208aa5e7c53b0a96111436780a106f61bcc5e79139894647ba5e7c67322712f365e6909d22762f3a916c6251b6947be13981ab01e147565dc8bbd213a44ee34b913aa3631b2489dc6252275455e26491558cde0c526dac6cd1b69450e4138750a27716447054da385fe368a89cc06d00e213da894d3a90d7d2e1e35386a3069a2df21b0d1290c4a2e1c1b08b76a2532e2c1b08b78a16b2f643128bdea13b1b343648b8aa0bf47ec5be505983a607c230ec6c90c39415e0ed84f69f031b245f0464188fa19023f6c6cd0fd924fe373893e9ef344a49554ec580ce3b126acc1cf1ab135d61668d7487370b441cd484184aa2102766c68d21393b0608481f09d7718947c04eb180823de2725c1cb254d3916312922c9c871a849224e3789023b3271ac2db1d751f8e16687e28fc311e43f0455f83a2157a3eec0690fb936fe1049056932f077c4cb4d958c4a3ac26b5c0f91d81203e0f2880e92bf040405c467d83b235aa2aec0f50ab90c8604a86cf013239149248e43012e38dc9e68e350642392c342867d1b2922fe36786d1036a00bc95b80ed25420774046404b8096499229bc1df0a6d202e05c805721690a7e4af829f0126026431b8633101622fc113905e917f18cc31b88be91b34eec22584b511730ed426d429f853e257c0498097101618dc3198227117e416214fc80b0c6e1ca414f88b908a636fc07782e308960eec46c4dbf8e5222e4229827b0062112c248848d11b31b243118099012e179c4d988d90b26187a4cfc5d10df5257e405899f12be03f406d86371172114c6df51238cd614ba6dfc099012e02fc00d827b2271267e40588b908a6257c06e844b003a18dc05f495f9172114c31b80bc929f14fc3479242917f36fc10d8217117d0a7e45c86230132024c04b895f0c66267c10e829f0eea1eb423083cd079225e427d894ea18f42d405f50b7812a025c6d850b5803a014c70b844ea167125c17180f09b7f226410e88749b2b17442f689b292bf18dc46248f3843a0a7a46fc1ff0485236634d8dbe917318cc45c863512bd22e631a86370c46024c04b88b9043a258c14f87731b29235e18383449017188c479863311d6365440587ad0132024c31a88d908c20f2446b83cd09f6237a858c5f3043218b42c750ad805a0064115509d86e60de41bd872aa0af0cc41234ffd83fe091a7fbc68d0bd1357e08080bc8df7357c37d4fb9892e3ea60f2856a9f4f07f49474f998702421a7c7c05902893e168f091e30c2a46da7c0c3cd1d613dd635985950bc53dae92182a10f9532c65d0813719612afe1e683cb157d348e967815681f703ec6914f5f94de01ec5824e99896a14fa6b2c1df028d358634888151a9b16740194729840e1ca261ccee10501265e24785390ad525ce31b82f892db007409e48798d62178a41fc1e1072d1dae0ff824a8eb30b6412240d78c5616aa057c5d12571008e036806b004602bc3b580e501ae1d6441f93151f0120fe20c806d1ed643223acc0230ed61d6420c858700da43223acc58700da01ac0118f808e171c843ac821e8c13154426d45eb895e131a1fec7cd04f31fa42bb4023804602bc1ad802309fa49342f5406183f242d2011c76b0bd602bc0118279107e0182066c70b0d7d018643c8413032e05bc038806f00d60ff422980610ca212842f380cd1aca35847d98fb71f7211e41d585cb05a6265c3208609111b3a642bb40cd80de01ac7d2406180de01ac7d2803f014604440358fa91f663b041628479075603340e381cd1f1e3eb403087b3080e172c7db406180d601840108f751d7e3e9a066c061007e028c049811100d6008498e80cd06463dd47d68fa71d7e4bea43cc19700d635347af483f882609e423283fc8df319e42c2c67309ed15fe2bf8584885308942de42798ed602bc011819704f201ac7db427980d610547d740cd8e664db2011c0af032e1dac20b8419004635348ae40238ed61064057819700de44c43b58419082e17ac01c80af032e0444011915d083201e40cb816f082642bc1fe846d20ae0334892883f1551008e05781970ed617ac01180f501f24132011c19702de008c13c43fd81d2035c01280150956143c1f842798832450a011c4190852094c16287190efe0bc482b8283022210a43888731187210640118287037244448ab8279227503360fc824f012603d4a0987110e624bfc37c936d07fa033411b4873911a04dc43c4865874615dc3da87a6815f02bc2f5816f025625cc43940af8ed6) (ReplayFast.packedGroup 6 0xfbc285814103de27bc6538de9199a0f1c8444de98d9237a2653c1ef194e4224845841521214d769e5935d278e34ea9aec69b0d92189c70587630cd61ebc9ae53cb99ea4f1e09b8976a71f1a6c6d553698c4e4da26f4c6271bd1387e70f84cc92ef489c9c7461d885e0d8413089770d324f245f0861d278e46c431f858d0b2621e45ea4bdf8da20c1c733461d97be18729e4c3bb091a112a9e3cbdf1c154d7609b84c897bf189c4b78bac8a772f644b78bde86c3119c29d869f06c24f024c1c1b113054d5e312875ea0af0c1c1c683708a7714ec9ab80ed25420efc1bd83612492415c0ee81e126ba490a82bc37b01da4a841df924906e20dd43419056a6af0dec1b0853b26ae0dd4921830d060e0e5c07782f52542429c15b535786f60d8429d9249036200bc18792a106e203bc9ab53c383ba06c29e0c37b0da24f0a953cdd1254e088415b453b86c2152c1bd894f035614ec9e0806d00e2039c9e383711c1e0e5a9e3c37b0a96253c038806d0a764d729e1c46915520aea9e0c0a106c211142a5837b129e06ac6e8846905754ece36485910c4a4eb691b85aca60f0bf498352a79ba200cc05a82baa4a71b242c8862524a5448e2ca8ee38d621a426e6c6d11b991f6e25087da95eb18042fa8af48fb70a8c5cb93ad277e03a42a88261085e12cc27f88b9027a08047b9846b22461b9477182bf0d460bb49d992a712de327c9ce87daa7670a8c5cb855101d24eb427f93bf096622e4107820d09f6336c0f791230dae390c1aa8d45160618048a74beb85fa2faa702d31124d52e5e13a80a1054603a49df91f9172d22e60508033027a22e25cbc2a3172e15441398275277e03a492484ff276638129dfc01d276f12649504e05827a38129d9d249005e0c3c9aa92a1257a4c8e07683969c0b028426d83b500660c3c0949355107e4af25cbc275054603a40508b9723f20a8c70252a796f24c8a702c551172e119426d81191b4713fc09e4bcf825e42125cbc019003a2e2e0d880ed25412de634a869717b10a8e25a85510a7e0a8c08c846509b50a8e2a886cf0d4212d429f8e0501424a9c0ce844704c210bc5e7820f04023b8470486a305461bd45cb842f16f10a8e25a85510a7e38149538447088a1a8436780a1179e3b843518201041e38240ce8261085e1bcc1518b8b16f22e5e5cb896f0fb6368c6304b979a8a368c6344b7996f225bc5ed4b7997be1ad45bc4b8b8d56054c32b4b79972e2e2c5bc91ef87022662702c445088e02847028ba580462e924a8c02312a124c60118930929b008c4a64e05835a09d41bd84b50aa247bc01980b307d2136c0868e04a75b00b4017828101de4a829d5c1dd07294ea6083808aa74f04ac18a40e9804a03a29cfc2ed07454e769e5926a8fb71a6c8d88d3e8f2f17f4581458586b63a32074c0e925410d861b085850f2e1f6a9cac6c90b261a9440f9334a3ab1b3478dc69b1e351e5e34d8261085e4e748ea91b11a224e748ea842f04c21a6c8d88d21085e098434d91b10f2e31828eacd191a5209842178c690f2f06846c887971b61448e891865705ae12149ca512389220b8c9ca47db8b0a0d849ce91d48cb3448c32c865b0c3e1f6c2975123906a382c3eb9122a73b4cb414080ef27334a849cbc3c1076a16da996c20f040216e28eac261085e4cb48ea531585ae4c529cac28100624a829c9c3df24354e460ed811f03614e3e935938b904a1e0c3e69156a70f4c1c35f53819b3206f26f4ce0b0e0619ac6f4537f8ebe1c0c412925f1cae1ae29bdc49125224a829bbc59526dd4dd62858140a6e7387c265536f8d56178a9b5c50b077e00bc34e86d10d5a13dc948830702d94da62c98e0a8b0b12642c25311a62220929b2c033061e4d8625f8690a6bf1a2c27b5357872e4d5625f81691c1d4cde345816902514c9e0b4928f897e04a289cc05d045516161b0928f2272119c95080a105ee0efc1bd82730da24924554867b257a2c6c2c2528f86c24a8401783bf06f61b4492481b103b644e42338585155149661d193b70d71491616a817aa2730d8495083b5078209d41bd8469057e16dc85392a09c571a7471546bd82621af2853c01d0455381602c82be980f49642bb43618a960d846ea4bcf85022f360738032974b127c4aa49999b9247ea4cac3eb128f088c2de436189420d82473d25f0629237634a8699177d1fb60e980f086c30674130846906c21fb446e8bd31a1604dc7028c5c91bb1b9422284470142239c46e8023093e251a473c44504c2028421788e7227123c602e82be91cf266447388f113291fb61b0854b0d9e2f3c39287ed0d3e1bcc1538465093e301c2de47ed885e09845e68d3311e234ba1b0c46906c21fb439290a71749382e3648e0aa14f11942a5849f0b6e301e33f9244974b1fb49478465033a0984217849f0dea41645d291d50d36301c68c4ba5885e4c9c34c932317ae2e9499b85fb17bd381617f8e0506c91fb623286e5088a111c05087ed11ba429c2db48d58046235246ec275035a47bc019810d04460afa3f6c44504c2028421787ed11ba44e23f6c7ed2683067499347ed888a0984050842f0fda44e299bcbd7174a0f2c8ae47ed8d321fb299ac8250d714cc69308318a65b1a645f09323a3622f6a916c137177944ee93481bc977b1334794831892ef2ee45de896f8d2e46c246ec8dd12ee)))) (q (q (ReplayFast.packedGroup 6 0x189438187c72766391410e849f166d4f9610e93b29dff1b2434c8d2116c212bc3148efea0af0c1c921905703614da622f91b0a16325bc67b93691a712f463138cfe977304c44fb494f88be253c8d883610d921a64924842f13061c0c3e38b1917b6494c31f848509424a841e08bb926de2f424a7c6c90d32117c4a7862523621c0c3e390b127c94fd6341868d0bc54f9624f8ba8a36312149dd46238362188a4a7c45f129e0d845ed8b198852121495049838c522c524a7c44f076a0f042db8bda8f5b189c5d9462393060dd222fc7ad1a32253c3d6845f0d921a6c31a8623085e2c649fa8ce6963318dc5a6494f97821eb622f842f163218d431986370c4634f44a78b6719fa04dc3d6494f9f02253a609cf2d09992c6658c845f0c4604dc3648b458d32455a3fec1370ffa3652542c21b15092c6658c845f0c6e2c5258cc42f08be18d431986c9176646c45ed467185fa1aa433848bb8c4a18a458745338ebe2094640445f88be1284609845f0a964f94299935d28062f0434d88bb1a32342c36493f69177028422388bb1be2084c5a286f508ca15dc2db87e90cfe1e0c362940b06322c64097834f13bd500e6098c8d182614cc217940928051c0638086d49be316fc2dc83eb1be1502634d8d19169a346c36486290daa1d6c381911d0f521e2c3d088270cbe0e8c30f828523ed500e6098bc0a7cb117c2508c13178234646888d0b263b1a6c364931c9827117c250853308be152ca0181371826328ca048b2e9827500c299845f0a9610bc60953418bf24242609c1370d324d046998b5b0d9218a436a878b1e96304c18393e4a8131a6436486290daa1d8c3aa87af281206f29a0d3411ba9500e2998f810d322c545e98be127ef18a444649058d6a241277cc6991df14c1e98391fa94ef127c18c8315043619bc53b83cb09954f9636486990c521b543aa870324be04dc18c83150cda382c130828b050a3714905819d06fe0de290ac68f06f1417e413905f17c542c62fd8e4497a31a644468bd097732c545ee90b115312eae35486970bde1aea230c461242a16c23d6c0ad281d117e9fb8d190a66500c9fb8533085e1eb434d845e8f5b4c543648b0d17562ee4056869727c9117e36493150ec61eb46738b4d015a117aa05c2fd062546c61e686270d321d8c38191b10f5a1f1c230828b1d754fde29994030a664fdca06940aa81f1a6410e83cd194e118418b879d0cd21d6aa06cb3f16ce33f409b86991a7a08741e68ca7063126be4d786d4a81710bc7c09403129d4fde299940327ed501e109934ca7ef4fdc2999406a813067429f84ad0991501e09b86990d924c548ab5405843a0c6298ac62526294fde29993f728074554214c031003a10a2a00c6290c4e2c2a9fbc53324f61b2421793f724f61b2434c87630f5a2ecc1e6845ca7ff195c16c93fd821a0be29fbc699085e2eb458793f5815a4f963b187ad08bd388e71186d496bb12440784b3f96ba18b43158b3e96bb2d743178cf2a62b18a43138b3a97af4c5413d494f8d322c445eb8baf0c5e0f3405687630f5a1182214c3c1076a10a230ec055017114ce1bd86d106c218744a78e2b0a660dd4921868d061a0c1c9f293ed072d4f9606c80ed089600741da80b9057a16dc115494f929e34641b0894f0c3a2f04646869b0d92339c31392478daa37a63c587a906f60e841d182fb05da4f9418947fd8ff61ff43c587af27ce0c5a666c21b157932062f79246929f253c6668be098fb189c3128c7c929f1b241bd83610c3a1a6464085472796253c34f819d1bd204dc4bb93fb27df1b543aa81bca4f7189c3128bac990332041b08bd3026e1b2434c8cf10c4e455e36a87630f161ebc8ab4c818c3a32046518d4506f649ea9f6c0db01de0bd422582bb27bf007405c4c9d856e0aec02a895e99031b2430e8c9d0d320d849ef8c8118fe2e6431381370daa1d8c3c587af099a13241e2866f062e084c2df4c818d922e6c09b93ed19014f7e364869906f64f7c5f1813719fe189c36a87550f160e840e182fb01464fd418b53df86f64f7c36486991766189c44643a18eaa1ea41bd837706e206741bf81bf0742028c17682baa7cf19bc2654c9d8c3a0dec64e8d45194649ee9ef8be0993b18741b0842f27de4fec364869906f649ec64e93e718fd49ee9fd86c90d320dec9fb86d5026e1ea43aa81bd03860674051837505760dfc93d53fb8c4e189467a53f78d921a645ec90b517624f9e3b1875b079a1eb43cc846127ce36529fac21305794fbe30e83610d924fd45cd813727dd4fd61bd8de927bf4f7c17693e51c0937a621786c90d322ecc5ed83cd1bd14fbe9f693eea7e30f3426653ef8d9231f43128f3ea7db189c79f53e78426028c15e53e584260ada9f1cc0725014f861fe84cca7bf04dc913939c9c0b04dc9138e048c3b18741b093cea7bb16542dc85b704460ed491c844aa7b306746ea53cf890a4e5c22553cb8dee151c6e6535d898606b429f458f8436163a8aac4850895387e05182be9bd318ac3b187ad08b9329e3c4878b0f5e1b5433384ca8c3b0984217861d1a2225bc68c461d8c3a09841b0842f1bd2329a6fad155099537a64b7869b1bd2141c28183ef0a1605040f78a4d26ba0f343158df51c3d4d7665483cb211137a64b78ccd826e25dc6a24ca78c3a09841b093c9085e1a6c9ae85070a06) (q (ReplayFast.packedGroup 6 0xa8c364940911762f6c34a8703104e1afc2fd84fb1751253e34a8b6289731a3c25c8b8b27860dda311c6b3072d14ee34a82a3085e14ec3128591129e4eec22780ef01da00bc4d2837b0c46098470549a58546253c227802f277603b41da83bf00620c5c077853b04f6269235dc6950d75269631286c90c461bc45d2494f8546253c18b853b0aa218d42c886250d2a1a842178e0b04c24f0498e89a497171a3c25b84b917160de25d2c6950e06497c26d812b1cae4e3a4d2c6950c4a1b24381882724be269229dc2a323620c5c31a853b16332e5c58c4ba186f618d41da846b25420af407780ed215a188a58cc6350aa21a849e0453b862e10bca04853a8fe30c1c721453b993e2d8434a86290d921b543d48703104e497c36883a316320c1c721858d23ee0a147054429876a016c1f942a3862e12d42a4853f033a4d7421482a30fe22f8c5d0869b0d9214ec3aa8bd10da92e8634d86c919fe189c3b1875316d22cbe05681be8fe30c5c15184290a920f9c25a84db094204ac29f819d261634d23b8c7550fe215da151c4290d921dc41518b2e96c74e3c38188e78cc6239a597c31707ce12d42a484db025614fc34a819d27dd0a8e18b84b50a9214fc3b8849f08520f9c47484db025606741518629166e2d8c0de914325010a8e18b84b50a9214fc22284470c6606ac9ae80a106f60a8c5d292a691d318cc90d4771862e12d42a4853f08520674364877111d12c3e1108b0e91d31a542a488e8961f09d415e47718c52189c5a18627062e15249ae877111b212d42a4853f033a366429d48d98d4a33e23b8c633269a08849ee453b8c6606f409584db11b20fb41da923908c3166411085b888530c5c21484b50a9214fc3b8853b165e1184250931d16b20874312869b0a9212d4364870324be1f1c5874461862e12d42a4935d0a7e333459785910c4a10a43b8853b085e2eac5ac8cef043a02b423083c50792431c26d8cc70a2607bc09e8533208d2cbe18b8429096a152429f87710a762d7c314869b096a152429f819d0d921d8c3a981bd025e298a29dc19d085e2c4c5ec90b516f21b2438187630a761f1c3a981bd037e04ac14584db078a3652587cd9518fa0c623b8c429062e1dc4587849f1742327c34a8b2f27ca17ec63a4a23825e288a5d0c6950d9210bc5d0870324be209c5ea91f70d7e08742fd8b3697ab12d42a4853f033a1b2434a875f0f461d8c3a9938f16c2197c0df8e0b050e0e8a5d0c6250c522d82587c429262a1a5418b84b50a9214fc0ce86c911d31d8c3a988e8934b47dc10e8b5a91d306f4095848511b11dc621488bb062e12d42a4853f06ba1dc434a86c90ec61d4c38187c7104e12d42a4853f033a4d7435080a1037a04ac26d83c507d20f748fd88e9245617ec5d448e98da223a45d08b7725020c1c4d28bd48ee322ec34a819d0d9210bc3818763104e1f1c3a981bf037a2c3c095925312de136c46c82cf078a11dc6408d950c8a1dc47374ccd890a112c0188025003a143c45c4c7d878a04ac26d4b0f975a02b45874429885218dc18b85490d421f6c9e04bdd860e0e2c1b848f185fa4e1a214c637062e1a849e5842911e234d45d5d3fb0d921a6c4464a6389fe298a478c429062e23c45d58c7d0d361b2464f8bf90e060bf492f8ccd06252eae34d86370d9210bc77f8703104e2c644b782610d36491a58cd1fb182d23c6478869b193e33349d985fd157923c631b8549096a14fc0ce935d11e126963598d6091e33bfc183869b06f61b2421787030ebe497c3d188f112de09841b8837f073a0bb415b82bb0426202c18c80dd02562362478ceff0d421b2434d875f0f461d8c3a986d5060e0dec36880a1085e26946f481bd037e098409580a3074642c426d82ed0d6623c46b045338a9212d422fc05d00b2136a214d27b16f24f241bd86370d9210bc5f18b9b17b6494c4b786d50c7e09849f683a10d061a34186830728062df45d58bdc86c318cc2144317862e346422f936b0c6a0d8458c940d06c24dac299831708be492424292a100620efc1e0941528361aac9b785e90c92090aa0dc49f0d3634445a68d15197208742f893b286c30d849b5c45f277614cc076844f24924daaa0cc6270c4a337aa0ac69d0da20c1c3578690a8271a0c2f4453388be14cca07c633090a4e62299c53308be253a299c317281a117ca078c8d0a66346aa08c30706f114ce682842f0a661644312869b0d92382c92982cf1a160d7434d87630f621d7c3d185c11b561984a0885290aae1912a08c81327e61984353852907120e7aa07c3171a2114ce34d8d150c4a1b24299540d862e2f0285dc62d0ebd39161e58e450ff742ec3fd54098c662c621b0c63506c14fde91b922a862f117c18b86ef0c6e18d49fb5403848617b29fbd3bb01de03b4227802f006209ec31153698266132253bc78b14ed253e242894ea12f01741fa4eff8c4e189467b4de58d4a4e3a53bc66306251ff60998976862f117c3fe8b19062d253e25093ba862f0c5c22f87fd17c204dc34c8d291a7a2d9c365821d0c5a26ba3fec45f06c246c218bd36906c2117c58c936906c2253c09b845f1dfe04dc364869924921b44217862524a61c0c92f87cf09324a84018802f003a0efc0a2822d27ee127c53b821d0ffa379418b909707960bec17e85c517f6399c66b4a77826e29da9fbc6990d92) (ReplayFast.packedGroup 6 0x3752a43d17d20ce0a2c8db46058c0a3eaa290c601225108be2e4822f0a41521636686c918d1520e1ed84b709b530ee317862918754d863589360916f027404f9242909b213443b807b116d51960509464a90307941b9547f8dca195aa3ac6cf28e951f606a80e105f119061d586150ba21902a3dc34524da0d6aa3cc38116f951de30085f515fd51d6a13923d897648f2a39c1b70a8151c61b0844aa8df18cc474929726994ede06c93b6a8db5124a35d43b0cad51a6a1d9448a52701742db4ae5a8762b92117c22f25260a1c2e153bf8d1a080c9df546783b6047c0b64a7f81b629fa6c0c02d1b0151961da8032a8c7113c2cb83b50b791e7668d8d4519ba33fc3ce8d2aa8c30b84140545fa55a0232938d2710625237634d88dca8bb05949418e0d28b70b94122545985d2192aa2bc493082151566358381183d3fb60118fed11115126a248656a8a71ad471c54518d66509c3484bfb97524c1c5fd52d199ae17dc5654fed9fda3f049689166a89f085c396544d89ca0812a23c6b526c136ae34a8c191b55509e184944681cf01bc07394268177015c05d433386661a42a25c4ed09c21a42a1dc0db01ba192a9cac69527293fb6a1d8feca893122c2555447861600caa22c4890955510e1738244a5134a24046544186b60292a1fc5f7160550f667884371a3d1e76313879ca87709641268fd0a8733ffca1bd1c304a6466aa1ac6b5097e0c2c34847f99f7215ac0f187f8a5071ad4941543398921cb45e054319c2614726dac69b1b6950be1c08a1a9fdb462c9688feca85b0c4440a542982d6383a08ec11b023a1a42a12d4252316095c7f643c3897a0f0aa13c06d01ca0e541a145658aca05ac27b542584aa097c7e854238d621792a10c5fb17f5507e06d80d9072d506e1ad83489d5b12742548eac8c33164430c54158d661792a07c6c91a3150261e69408a81b0d443625409879632aaa03cb2f182d12e625c85ac9a9b1ac4348859b1a99266e1eb84da8f8f266c2d645b18f8e497c18c8313025619b42d884daa8070e5c17482e50bcd500625d8d7c96cb18b43128b6493371e644cd4bab860e2eac46b4a85843a2a129fbc30f1715208602c8820950b2a1458a53ed8dea1aac9f2c34f0d894f760999156a79704cc4d745b1878a16c29e1c6351c553b7e3688edf17154c5636493f6a1870f2c2f54f43a1863d0a486c75b0b22243291bc7830e791e4600d802d02850ae603882b888bb1e4422e4b3fa62a2cfa75dc6c90d3248dc75d53c185ce4aa29dfc5b700ba08929dbc0ed09554ece25e869099d31b2c3648ce89e5b04cc7968f38a74f48442db529780ba4a5c1f84e39a48638e41b953938d9235129c7c4bb0d214e06247844aa6231654988536f82663ce29b5c87926470b9c121531d85fa42d282bc20120ad16ee2ca85baa623102c43c53058c664d323e8c6330b711e762578437078e131c22e879d0fa14a9e3199406975f2ebc317862716912ebe671862916712c46a008baf162149ee257852aa4db05943fc5253803600c41f849058d3e24125d0c6c91741491e6dc878b062619a43318daa873b0bbc1ce48598046216291cd0c706e1306635386a5183148ae34a9128975f18bc5d751f786e60dd404f90c6a287027404f8374a18f0c341878032a16b1a6c9364d278d961b246934db9905e36e2858d3b708e9415e16b827a9dff0ed42254e578d3e1b4418685990d212d0e72b86270c522d0a72bcb670c5e33f2640c4ad0cde32026f4c6331c55333610b8312998f18e49c94c81a74e136a63ec20504492e9609b81bc97431b2c6944b97842e502a597c6a7271d2c3e3d183a2929f13f46a2494d85220c6245cc6a71839202e4a7865d0cd241523edd205104a19b498244b98cc6430a151d3110d7d03a6074880b236103a61518be105460c5c40588b91a8a0c5c405894d0c6a4efc07482a306f612e445c85510fb62e8426d8ba5194630746f4882f23f5253634d84b905460c5c40588b91a8a34a469e894d16ce1b2c3af8703043a209492f91f68973202ca0740e981d2028425c827523f1202e18b8549101612d49ae84a11999202e5cb880a929b2d9c3168d3c9017202c1518be091cf18dc6e6480b85460c5c63e8549096a14fc0ce935d101635142a484b50a7e0674473812f14da144c64048e7837a4e044738750901715240508633198e0ed41f183ed0896253401980dd10162cbc1bd8b0e965f331c1f1894d076a02841f680330b3212d436886a1061a1a443518d4524d620943a78cfd165e2d9a6ccc6330b7d331e25a854909b6368c31985330b7d32066a28d3d19b617ec35f88250e9e06f409784ff14d931f618b8549096a14fc151846509b604ac0ce930b1a651fc636887f0972f13f418b48b981d2154424292a1006200bc00e83bf0a2a22e2151c31709fa0a8a4d2c6f50c92179c29dc2d90cad0a8e15191b10a7626945f14b198d66167434849a5862e154431a853b05461a8458c89a5172e4f024d2c9a5096e4eda4d2c69b0d92189438187c718fa154426d8485134a4a8263ec3c51b2a2f5610e821b15052c6618b863516322f525d0c3e717412f5629d82a3281234fa5e8c07b02e914ee151853b23612eae39483708a770c5c31a8b190a752e9618390570232490a5c5d24306e60b8413d4b6381de4c8a4d2c02f003a368a29dc3170a76))) (q (ReplayFast.packedGroup 6 0x38fc04e809f28220d3c29a8017005208ac04f809d135224bc45388fd04363d9229ac017005208ac04e809f2822026c7b18fe31afe3f0c14588870a6a220a443cfc301be096c7f793b11f5914d644d888729ce169417685349ecb3e441af8fbc9117027c04e837b06e910ce3ee84331c95173e4458f650b9d3f161af90028b9f173c4db496581c2037c19a83968b9f028480689a30b9e1284252896512fa254c1e490089ecb1aac71f809b01be005c04f8029201e0d3c1158fc51eca0ad49d88fb09ecb026c7b2809f1fca0a2ca3e887704b63fc2807c5c101c200a41218fd5002e54b404f8fe504a2403c9a5932ea01f027c7f281fd013a3e7404d8f6501c2037c145933d0fc60d74963488baa62403ca9785f30be2141c445552f81c2005c014952f1135403e4d185f3114925f6015801712ca0fdc21b8f231315173e4d185cf01c6037c050802b002e027480781b70ad6152c791896507ee25f41e69008a01f02747ce80a1201e262ca9ac4bb0a8954ce80985c71fa954c644f80e1002e00a4a97c2451faa0944a96c22b1f894dde04f8fe5014240348098615136e4ddc4d64df18c7237c2a95c6390b6d54a631b8e2a912b15441f388951c1152a636486270ebd51be01784c11afa51bc29e53c58bfa52a24a3c033035a47da181c63b07da251a07fc2bd01fe02e2096c303025a0c529d2d3c50ab942860eb86770ce64284a9580f1081e54a49d2552b8cee19cc17282e90bc919d63748675036e027407853a58ce619e49d255299012178a0aac11102a9549e1a98f0c918f017446383f4949f1a7c027822b0402089c37586e700961c1415d49f5949e04dc4fa552588820ffa25cc62d0971548e2378d78aa2b1a7c34e9514aa4307347bb55178d3a1a84a8b8cb6a62b03a429e4e6d8c4a4c526e4c6a71b9119067368e7d1caa39443208e70aa3f1a7c350881aaa3b1a741aa8f00aa3719ec37588b702f1546632485e4951b04dc5465517826e2e9aa8ac13717b1544e359834ca56313dc27d92b08a6b1b3490543bf877e14d495050b9825642e26b2cd650a794cd6770827a8973087425c4e1b9c364cd2440c01b110152ce19e8242a953086c25c54818c764a628c7c63b0b7145d6a548032a2d3125ca594ff383be52027e5d1691fe63f2a8b4d16904a6093c8ba5169a2d209648c7430186020c52361c6c306b554460ff8d70aa1f1a8436785490de5543637686f10575542ea2f83b5011953fea7f904eaa1318e42df550788d2014c05f54bd813e0b8ca5e51cba396172c8c8550585a208e24cfc481133d492e01e83a908ae492ca81c0f5010154061718280a99b1aa411994cc849b462c8be91c3049a466a8c5d50104b609448c55501a2da09548b351ad8d321d7a8d2d501234a17148d655018b96171c8f64e2d9c5a06e46d44f079e0e2462a7fc1b9221153f657c8a97043a2a0aa7dc21704322f62385c70b16ee085c58e470b84360864583404180820a443858eb0a1df43bc07854c384a6530aa7cc249048a0cec942500fa01e149480654f78a3e06c2a7ac3ab08f21002a79c03700fd3bfe2428efea85b0064a164363860a0d8aa37c1df035d50b601783f2a1cb00c4017942c96a3041c5a84b3d8c7616da3f7c20705be090a08bc04d022d1f6e6c58401065f002c00887ee80270cbc8728065002512e63ed865f09711f6e3ed86b8967703e44a0808096631cb45914a79966229e2116c05d04592cc6a378b410bee17f43008b3d16762cc49c2c40b0d6216544749385260951be53c84fd0a0e51ba9c2c3e5270a17a2a37cb310bf217fc59e946f16752036406940aa9e304c426654ef8b3610342f454ed8d1614fc2a183c127014396195832f039a4db2822d0e505164112a75c05d28c9243634b890ca86f01cca129436a9d301b48fb811f00654f462e885c723b933ee69d862b19f54c360e9809d02164c329dac3ab08f201a404c81c70e5e4f441379349087a06849da54e7813e026c15a8876a9cb073c7bb54e3813e0b7c07843ff88f20eac1ff54e183aa05fc0f654df839e0562a6cd4d90f453a662a48e98a9bb03e40405261a4c206f2a6dc38129a553663c994d2a9af04dc7a554d585fa52daa69c2ff06c55346037806d299f1a3433f8348a99b0c141c0832aa9971c5403f54c98c660f8c90d54c78bbe510a6bac1c91ae918663128618932b18f44ca4e098c723822758c0f71d6152262a3948888c318ec2304b798d362de2a62d2490119052e032814a88130404204431d80ca0c723f9c2d50fe53c9e04c8f26a9871d8438b807d000608da96dc09525b52536250844a852f25343698295052e2c3a4a6c75f0e061e8c92f894d074542ee34b90baa98304dc9d054bf80b60fc2a5ec10b271152ee93f94b9a4c24e826e4cdc90d7152de0979054a96b12bc0989269899249a493f54b385ba3adaa58c051254552be04d80a108e952b604e80a10a8552ae0b48348a953509ca2354a786be149448e54a5881e191c43c54a38d021a0c09454a18b2e0f6c2db549f8b7e16e42cb83f0979b03845e6549d8d1a19fc1a345dd8bba1a42a4dc4af0995526624284aaa92f1acc2f45495870249c2a49d2b929221792996d32d050152463248280a8ab5154652548f94fe0a02a46c5990fa14a0e1839282a7671ad49d9548b857a0afc17a82808537099414d54898ac2) (q (ReplayFast.packedGroup 6 0x416c8b5824506720cd423c83ab083203d42e090cd22de10040e382cd0e0d098e453825d04be007c35780e101aa005c04f8029013a1b94362834f04c6203417c8225087a444c8b5833506be45ba406c6af0dca1b141a7825f01be035404d8027002e027409e81eb101a0aac841904d0372441a406c0df01aa07ac00b8027027a097404d809d0657411c88081b920f9098e12e825f01be0354013801704c619d44678853027a07ac0979083055641f2131c25d04be018c07080d50142026c0488017013e00a404e82f9044a10f4889917120b645ac8b98339066a11e41d580f5006e4334a08916f124e071c08a88b3059a098c974401f914e095c97b801f01be038c06a80e121de026c1a88191032e0caa21ec0e101aa005c01482f9044a10d612b825f04ba4592134c09b002e027c01482b504d208aa133c0a7114a097412f825701c2035400b809f0052027421a892904ce504433a82f9044a459419a916c84cf029c45284351252038c07080df003e03548778353286e0be4133888a886b2294053825d04be24ec1d187a30f061cb447b40a98d9a1c02053c0a9014e26fc06f8027002e10d4720834f26c610f23e1c307116d1f06071809f013a5044183945928fe490a354c5cb202510f609e843d11de21ac0978f6c887b005c013813d00520384122843c8d03248444185f90a0e245233ac09f013a0c1c1bb443d8136027497d92df0a690cae779907f015706e482440a7814e02a42ca9497015606de3288f74815710f435980df01aa026c013809f0c6623a49828f2105761b9436e89bf0d8a505c1a7833103d6241426888611ed902a605380a901c6038406f801f01aa43bc96286ab137d02a6055947d014e18ec055867501c6038419586f50d0202a432581b726ed1a0604d809d0d8a0d440c88197260519d6a3e863b01aa005c04592fd0a360cae04d809f121e26c4452835311ee1aa4119867505fa222c1bd837f057a0cac109880c8ceb038406f838f0052092c487893b125226c41c091ca8c474cac8324535a652422a134c09b013e18ec31140ab8156099e070817981be0e5a055c0a70142026c048809f013a10f43408845121e26dc49d87c30a6a05e449487c107023e6c7f18f63200a3fbc7c3826704ca09a407b84790756071c08a93b501564ba229ac0e1013e02741ba85350dde19d23e1c0a7136e1b2449d890f01c2027c014809d1362092c3e1888712520de41ba888b11ee1a3437788c90b7218a41098e22910f1f041c085cb1fa51f0e6c385cb1ad91a0605380e301c21a0432586f50c66195a0dbc0e101c6192c014824b036e54ca340c0e10c661a023e0c09f013a3f947e28f9c836f172c0db46818b2a1aac2f4867591be4d32311c37b0575173e3418ff68a6b179c04f809d06f23b34a0945318136027c811901f050a4092221d01f0b4e40aa053c0a7087b26fc21ac0d5002e022c28d92fc814f029c4da89a90be6229a149cfbf1f7509be07080e30c9506de07080e30c960384014824b01423f5c04f81b71fba17144d640a98d06038406f809f013a0e5c1bc89bb02f20384014824b01c6027c32580a9036e172c4da41b79f9a18547ee40a981c200a412580a1200a3e2c7eb91a50646242a053c0e101be029c31181b704de02a40a4935f0bd2029c4b28e3f137d06de050809d2a6a029c14986cf01c6038406f801f01aa028404e81b70cea1bc429886b101c2037c21a868d116e0e5221ac0e1005217a4a5986908527028404e85470a861a0434585e912ca129437b86c5134622942ff8952815317042e780a909ce09bc791851f01423e2c1d5847901363d6c0158017013a12ec2038d7d0f660fdc9f593251f1109be07180df052502a605380a1013e02740548f951fce3e0c7f48525086902a605480a701be09bca0180a1066e3fea137c0a70b9e09bc21ac0df2806028404e86b3066e0d04a4b868b0a8a38fc4c5426f875611e42e080e101be027420387b925860e5c18d83411f4e3e4c2928fd88153173c0548f8c8297135c1fa40a981423e2c1d5809d1efe11fc292809b1eb617040a58443087a114c22b80a912fa3e220a5c47f26a61efa054c0a11f16026c7ad802b002e114c22b8f8907e614441fb40a78b9e01a4050809b012200ac00b809f013a26fc29a88871dee226c0a58d6701523dfc7ad8f831f1a3e2c292847f0756029c21e845308ae3e2421383f2814f0b341af87c30f8209bc3b787490e5e392c053800d0fc502a629a88871dee226c2e0809b004e027c04e80a91ed23e847f4835f059a10d43d993491cde3f240dc8fb524623dea21ac0a1202a0eac23c840681531704050802b002e027c04e847f01523e7c7f3835f059a10d42038405074e104c80584fd07e910d604e80a11f3e045404f8fe701363d9c3d987b7269248ec7378e771f8e10d40b787d28153170404d809d0fba1ecc97a8d7f01523d741af81151c9535fe3ee87b70ed211fc0e6809f013a4fa47ca40a98b821f7499d847f039a01a4048809d059a02a499f80f71f2e4414497c6510bcd226e2e080a10136024404f809d1ec640147cd8fe302963e1c0549006829715e405080e30056517c06f80d5013a06dc2b5854b0a0e12aa054c1c7022a0eac23c85251ab21f7476887b30f6e4bd49f5923b1c9610f49b6826704d202a4055814a910f1aac71f45358d56) (ReplayFast.packedGroup 6 0xf140b184130d3e1a74350869305ee0a0c399871f111607a422d83c70792343c77486011aa244a20f4c55d1ac607a4179488b8e661c7c07680df00e21ba417a86370506114c23a855d0776358c1d781d31d911c763f7831b1de207140b7809f007e141417984531116547c02d8d571b3a1c746eb488b9b82360c70c871d8aba1c740ab403f838a19cc33d850509c60bcc229803f2142065c1a3403f8256066c19a8da9007e39f46b18e751cca018c07a84832489058e17a841305ee18dc375804b149e0af4045801d002e023c33b86730ca2149c59081630bca1fbc045808f0032013402586730cf60be40ca83471d7e38b46f5488780ae547a441c2cf1d2521f643e917d2336093c7ff487d90fa095c1288fc090fb459c12e8fd090ef32cc09b8ba286ef0ddc0ee83708b07160c402486fa84a50e2435cf7925b23eda434c1371771214e9df822690a3214488f82571f45214612e82511f4921262b5813f01e1203634e94f88f8306645a847778a160d421d8cf7107623df4129909e8a6b04940d7443584be4bea1d8c53504aa3dba149cfcb076210d41494723848a0d32383cc0918920e0464643b19f96096c12e82511f9d0e5635793e485f304140cc808e85370414147c051011508b61fa80310459099e09b93e72169007e014801701aa038400f86b7051e18cc391839505060be4133829b113e091449087c1044a0d4c8c5429b872a0a3c141801700521c1a133c39505060a3c39180170052099c383893884cf0354070839505060be400f828f0e46099c34a88a70c020bbc4dd86cb0142027c31482650daa46cc3bb843705364a9c4294395914e007c147872304ce1804424880d072a2144493439590a21b2c34a891512420ec44748917078a0f8c31387630f5e0e52428c0e101be19d41cb888a901b005c01482251019212600f8601109226ec313885090a7252c24f896090a3256424f89689093099c00f8723051e1b2c34a89b5260a084c7a388fc8e47007c2fb88a68c6312cc77143b1922a331c490439592323c1ca4d428f803e229c2fe89a884cf009c00b8267028a007c79186311e46099c09588e50e46257400f869513121b24313828f042626ba147c6331e46007c98285bf130a0f8c1d8426781be0354147839504ce07c2391c01f08b2127c4c085fb12890e561ca828f01be035427c81f0872b239400f93c712d50a3e1ca801f051e18c64c085fd11250a3e1ca88e5051e13fc00f8695131218c44b543b18bea25121cac395076223f2318c13710a50ec61d8801f1e464f1c00f88910bee25d21d8c01f1e461adc34a801700524c141098631044a1b2404d809d12260ec44298611026e53fc7a383530cea2462318c01f1e4638144bd43959e46007c1ca8631026e2122318c01f0c6223b21cac3950762244c791801f0c221c8c424c9710bfa2242391c6c90d2a1d8c3d78f190a9625a49f889a88d03028404f809d06ea0de4378868f0a85132609b90b488b318e4424443d895e04c42644395803e26842fe88a0851f1a0422c801f0e463c8c43088d3087a244c79188e110a21adc34a809b013e02746f09085203a0d541ca88cf282219d41bf88ab051e205a1cac43d12260d7421e80e101be026c04e813120f20d7c1ca890890c710dc4b747238e4611643408027002e04f442ec8e511b623d421b83b08e47116400f86b7094218d439188ed1092127c28e472388b2007c318c5fd10f91166340801f004e005c43b8f23027a0ec422c885d0c6a212424f88690bf6216a22cc12f003e005c013813d0d020ec448980d50136218c405901d051e116443586310e46157497e8f6c90d7005c01485a10b4a08ac83e4863825e21ac00f485d90c6217421b886e8763028404d809d0762443a429c8531226038c07086c90c2a1844849870324be0c6410993050c9521de00f868110c221dc4bb897a90ef005c013814310c221ae42989130c22202a429c0a1013602741d8907a909b04bc40548498aa20f9ca574845923a245c21b8926901b007c43b85fd0bee230498288c28e031a543804707844a4c12340c0df01aa07aa298c35b068d10f67918027002e050a00fc01f137d04fe36780e301be028404e9472803f007c0158027002e00a409f8507256504fe28584fd0d5638fc21e8017004e04fc430880d01aa037c0f8801f01c2028404e83510a620be433a84df09c615141ca80a1013a421c8479079294e4232298c351087a005c013813f10c2203434080d50112148c06f81f1003e028404d809f0052027429882250456543478a84df120a0bec19887071eda14d612b825f213114c600b80d50112026c04f82b51eda213429a8530901b037c06a81f112251c1e43e884911223cb444946818816007a29ac28b050e425221ec503137d099e04e948884c7090c2f241b7806e181ca8187790e35029e0b890a4803f029c07080df01aa026c0138017013e00a4133801f0d5e229c12b8263087a3d5c4b986f5057a1b14115834f276204f40db853510c241fa29ac8a704ae007c35780d501c2098c21e8f570dea1b141a780df2762005c013813d12e600a404f809b057a08ac0db8ef30f864b14340809d1e46144429a81a1083225120dbc0e1005206dc122443d914e007c06a80e105f2097412f80630142026c0488017013e00a404e8225087a45b48b9911322e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c2c281d303b214fa2c2c6770ce6149c7a885e303d10ea63288dd3054219dc6e78db30d3e22bc33982f50c2a0ea42938dc30bc6171477589ab03d2126c45543a98dd219e40e981d91b4a14fc9708dca859f056c1758263070e0a0c07a82cf1e150e1e34e86a102de0d6c74e871d02e2222c70842cf855a098c150871f0d3e22bc03182f508a60e1c6d98dc10ca2025c01e8dcf1ba645541678dc7075216140b7807f0e224bb43de8e5b038a149c6e145858d3a0d6c6dd438788a60ab413182a10e3e0bac0ad869d05ee0c941c384571da61944799858502de0d6c7804585806e01fc38887ab11050e1e01b809300c61a8476d86511e923d34167838702de01fc38887bd1f1e07146fc81f1094a01f21c3c69d06b63c12192c6e90d4219e418bc44b2702113c0768317035e14fa131c2ad05d6018c37582f705ea18dc14182bd1b5a027c04980f5006e00fc1c3816f00fe3c2c388865104c619f47528e951d3e115c2418e9b090a0c9470381cf0f7a0b541698e911d02075c0378e8a870f1a742c2407d8d3e1a84a8b8cb10bfa01f2156c891055a0a9474282eb05ea1944131803f1d4a0b3c1c38e9709021c821c3c2ad054a3a1404d86e90cf61bac33c838691230ab41528e8501360bac374867b0dd619e417b82f5018a031c328803f1d4a548c390838780e2121c2938891075e38d40e983771d3614f474f8e91070e38c2390ce950ca23a947518e97074e396c2e2892b0f710bae17a82eb01ea39349dc8da88c83016c0a2455d80a60512175c6770ce60bd41418651007e098c7268e691cfa4ee41508da90e3e395416782eb093e10848aa85e31ce23bac22b864085d700f434e86a105d6114c250855d0a3a1c840b794ca85d7455473884570c2a32a20f4c69f0d3a07a466a8ac50bfa332a131c03f0ca21a7c33b86730d420bd413183ef083a178c175824522723a8c7528e971d020b4c12b899e85d71a7c350801b05d522ae34f86eb05ee18dc6e893d70136232a131c03f0c6e0a0c229849f08de087c1508ea31b5a00dc2ae87210e2a098a0adc69d02b64d0c0ad8e5f03161a840a0415d9c2219cc33d83471df6090c757824f03f20e6a0adc15d0d3a056c1ad871d0d3e42b474687578d3a0d6c01f8f0d04ba1d5c0b88e111cbe222e0ea93628eaf1a7c4e889c90b4e109c780415b8d3e42b433d86790eae056c09481d31c9a0bd401687570cf619e40ad812903ba19cc34e815d00e6074c0cd8353069a09142e0831b03be05bc087803b0ca200fc4458711114f020c12e8e789117071439887ab029e38a470a87f31c411d5e17a8021004e19cc33c8527089a057c27b471d8d3a0d6c6f54519938204dc4e6415d85ee006428c815d0032142404541e983d2171c2e58f4083d33b1c2e28eb882bb0bdc01f8d631b261c7434f90ad1ad2006428c802f0d4205741fa8d830313169c668415d82ba008401386730cf6126c71a8347031207a238ec69d06a635ea28cd2fd1135098e34e807f010205bc12e858483d319ec33c818503aa074c094418583d614640f841638ce619ec34e834506b605841a6407d951a2b0201fc1e9007e01f420986770ce619ec37586370ca2178c0b18f2f1e4a10646c182f916a2012c0c2817b0691058e33b803f0ce619442f181e900fa104c34f86eb0d3a1a8417b8637215e0fbc94a849908de12840b1835b02f6087c04f93d702c2104c339867b0d3a1a8433c834d11fe50c210fc69f0dd61a8415e871f212d05ee7788eeb0579058e7818f0d083235ea03ec69d06a6222c7818f0108324a546bd403f83d2104c33b86730d3a0bd4328803f06a63c04a8f92190036098a01fc17b003e07a420982f50a4e1d5c17a817b003e149c328816303d2104c33b86730dd60bdc31b8283007e360c44d951f2432059402e871d0bc900fe17a817b003e149c0bd81c50636058c0f4841305ee0bd4141816b043e00fc03e815691430d6c706417b82c607a4209869f0dd61a8417a863705063cbc6c9888b07de547c443865100c6114c232801b002e00d402e8dcf1eaa3d2429382bd01ea11f414081c502f60e3416a8f1e83d31a740f4841b11420d6c0cb8e78914307a4449c41b1e1907a620986770ce619ec37582f70c6e07a46c9888b0ca2293c025808f02c6178c15e8ef105f206141a441e98d3a10540f483531e06058c6bd41e9882a104c33b86730cf61bac31b81e91b122d4432887c1149e012c0c285e306923bc415e41e98636007c17a81630ca2149c449889b02c207a244dc69d06b635ea449cd970d3e1a7415282ad1ae635a42d388911b1a185457b86011a75224623493c891171a74a934757838a221c02582f705ea0a0c6c18f2f09d6087c01f807d02ae3ddc18d8df32a3a062c734471f8062007449f403f81be1a7c33b86730d3a1a8470c865124320fbca8f88870bca128400d805b0a3a090c01f8dd6843f1a74350816f06b6397c2c3851c80fb1ce43b687330eae058c209828300fa1c7c15282ad110e3b4c74a803b03f6097432884e3043e3ccc79585f10fe639a40eb8f1280fb48ec38b869f0d3a1a8407a803700fa17fc300825d17b2343ca8a8bbc8e3f1a7c33b86730dd61a7435082f70c6e0a0c6e0921907de547c32885e50942017428e871d8e3a0af20f4c16f038a058c38f815703d2373c20d8d528e3f356c20d8e2483d3) (ReplayFast.packedGroup 6 0xa149339024851b0914a6385c1205a40cc23f84190809058680e81d72052076481881d32036110c075828d048a090c0b085c1063640d43a187390eda1fca146d01d03ae40a40e9901b0886366c6cf820903fe081c80f902306f20d7c55181c30eaa1d4c36a87a7051a29d49cf82b48887036407586452032204422188e10486006c0c1c18325f9238632288e09023191480c80d901d605bc4088f5925fa006c46582429023191480c80eb204e204419c88de8c8b03ac48b831b10523d64221807700f640d480e881103a607640ff8ed91cfe40c4a6385c1205a537c23f8644922f03640758243003607fc48b816f25fa20447ac49179052110e8198f59038a03ac6d08d9d1156097412f9031203e409c81288df06720cd4198831b06764064814901d03a6499c80d8e7f05421d0c81187330e720d7c97a81931c9606941c4902f0a3e4dec81a416181d6091481994c7205a090c18d85c1038a03640b084431eb21064455903108fe232c80c8917080922ae0ec901c888740cc97e827d009e16ec22189d082c303ac1218161203240cc18d82450b8207140ab873b24761eec38b88ab1eb2106404180050805204680f825d2065191639d87bb080909263b487b680ef40cc813863f01d61914810807720320ce41218249041613ac43c46458b8e095c32290190f0b075480e464585a640740ec81d7206240a419182390eca1e143f94077a03a07648188483204e019432280772066247449088112676101403a8acb084240b2322c1d720520b540ec90310906074c80d8095038a03ac228872f27e61e1432285c104923bc418d8d75204524860eb902905aa076481884830c8a24760758da11b3a17042e282451b7e40b410583769233002c81184070b823bc2211c31b048508ee038801f01e23a2c17282db20464084812809703fa08ec07c84232581245e3db923b02ad20a63e090268e3f1c7c32248038826106c20883b3205508ee00f85cb0b8e40b44149034801307340328323000e4cfc98c9379001a08ea003c0070012200a48ac2c105b20b6c810902903fa0c8c489c23b259e1fda485c8732069222e485888b1eb1242e2ef902d206603cc01d841904ba020438c89010efe4094484c2c3050a0bc2480c109203923f620288f7883240ca47ad027261e407a007c00f00224db496782368f731edc3dc923b25864db4006823691df01ac08280f091db025c166933e82ff05fc81348e5902a39ca470d0270672406246dc5cb2065234e0eb93b0919f006473548cb8672409a464c08304ae097481088df203d0efe24783be91870cd481348c1812e4d1a459c255206522ae0cc9026914f119477f489ba03a07648184891803e40ca43bc4652055108e06185c704aa4cbc3b2878510ee1854211902e9117040c80e4877920221ce2408483205a2106271903088470714211881382164072211c48d00e2171c12a8e8b204607f4997884125fe0a14388901f279211948158d4f08463d623abd01909ea40c2390c439204d06ce813901f0366407221cd01d087205fc08f901b039240a4a0f8ea683cf40cc128901f03ce409a38fc7691025060e0c19026874f17441d38481080d0e761ce8e4f1999061636481848e3b27842c2c62f1479157631589dc89d312cc95843a9982e327c1c08c6086ef13a41bb4387941650bc514437789be1a42192c50705d714241ad42cf86f60dda156c2ad05160a1481e42ada0720a1c86642a5991604dc5cc421f90d229420f4d4271c19062e0c5812f02622c320c5c9df026e275a0c2c6cb0d9a31420b1d4ff210900fe01f81631136358c0cb803f1af6058e03e815d9cbe053e0ca8b5080fb1a740cc835a807f01f434e8353007e0cd40ae831b06b605bc0b182a5043e00ec72a8e51049e1d1497f8711030900fe0ae869d00fa0d4c18d835b02de087c01d8187032239946ef8e03039a04440a7923b0e2e00fc453415d8d3a01f40adc19706b501f610f8e5f00fa07bc252818a80fb397c0c086a102b6058c72f855d1bd605bc10f82f705ea161c01f8f0d03e2416403e81d71c76127c0ae801b0171062e34f86a109423c341f78eef1e01061601f808282f70ed418b4163843e1a840b1816f02821d5c38e4163807e1a7435082f702c60d6c0c281410e39058e10f815b0d42058c095818b028a016c7348e790d3e1a74350825d0b4e2be456d89771529058e01f86eb043e018c33d82f705ea058c6ce8651012603d4a798dfd1bfe1c4412e8ddf0cfa37ec241817b1bb6072c3de82d505a637bc6f381d725ba01bc75681f082f741642528aca82c700fc34e82f7030a0d4c0cb816300fa39e20b1c6eb03d2194433b86730c6e10842f1817b02c6077471641e98ca200fc31b86eb043e084c15e809f0cee19cc35082f705ea149c2f1817b03d2126c9eb887304ba093c76141e98cee19cc2f186a103d221dc7aa8f3d0ba23b0a0c2cdbb1e1a06e403e8e5f1c76074c0c242638922112a10fc2ad04c60a8438f869f0d4218dc167821f00ba127c1fb42cf8d3e098c45782ad05d60bd401f82cf064a19446e984830902372c85583ae864b00fc16780c702b60bac1318387055a0a8438f82831e16114c19286510cfa0ea47a684831e890ea623e84571e650b3e156826305421c7c34f88af05d61ba433c82f705ea0b3c3288dcf0752371c24291552542)) (q (ReplayFast.packedGroup 6 0x43c0108027000603cc0788489090a40c46ac902e830700b40e581830eda1d648124183833a072c0c1802d032611420c1c15f205a019c0168481206a0b9c0c1824a8e8f1204228c067203202540e3810f01924c620e5c19d02be019c010802700061d1c173881100ce057c0ce874705ce092480c81c7012a019406484512476072c3fb4747a9464fd42f1868b02510e1616d82e1204a408c3b68253118108de03390190042009c00188ff021a40a47a883232041057e0af90271d4240720afc4870032057c11b93a91eb108de11b9025005e057c25f841100ce4064087800309c640c40e7815924760e142eec16f26c640721c2c76d0b82019c80c80c91b423674a6190210bc2177c09290352036120c96d415f870a48ec38b84251eb208dc812841f02be40aa1c2c06720320e140e78840870b019c80c810f02b108de0339019021e00bc11b82d905b60b5c81090292046108420885c1251609c69678fa6846f008401380030365079e4808f50839700b421141b3920203c20d2c0c9021e00b498c81938636091a0c1c30b251d057e6a79032815f1d2c0c9876f0e8e4de40fe83230fc608d4177838480cf0324087802f023e406c04a815f039602bc81a82dd05d20b8c17390252052408c810876d06be019c0c1902d09ea40c4322902f1c9611ec975418382be02bc81a82e720420694171902303fa032400c80db05ba40940c188db046d060e12981831eb106960af80af206a0b9c8108067023e406c174902905c6408c1af82dd204a1db40e580ef012a0324087802f0eba4de497a88e1267d02be0af80af204a0b5c16c9023204206943ae81b30b824cbc0f3800d1eb106ce0af80af204a0b64810811f20360b6c81482d720460d7c09083792066171c63241a5823e406c0af80af204a0b6c81482d720460d7c16c902103fa072c07780c9021e00bc9a492f504e2069430a88ca815f048c090802d1b4236740579021036640b42f08169048d06ce05790210eda06cc7ac8209204e047c80d81210246032401683390bba091a104c25f206506ce0af80db0032060a057c8b30eda139c8188483015d01863b685d100c206ca057c1cb00ce047c80d809501924cfc99d93a3258613ac81685d1259602ba0e5c11f2036072c104415f8006057c8148169072d0826273903082bf047c80d8121021e00b41bf815f11161d2410484970922226c818420991161d240af8249023e406c1bf82092042048c0908027005a36846ce88ab0b822d3c816903311861fcc0e480c9021e00bc1af88c111c3069423c88cb8a3e4a8481748c38006095412b902511de3d62455c64b02bd226e8178e4b06be1fca445c15f023e406c0e480950192082481080670492114401380210006204623b881301e109260108027000603cc9c4415f823e406c10490210042009c001903502be03cc0788487091212148169031205e149412447f38e42408a124cecf0492157a0afd035023e406c0e482092042019c04a80c90fe64cfc99d815f09d640b41d38e372056104ca5888f71eb11fce090811f09061204818924f20591c8614092bd04f5082646582088bc317642f086908bbb36746d085d7206a12042e080952066106439092a4841300b412140c981920b0401682430192177481a82d50411177624585dc8fb7356480c45dd81920b040108027005a000c07885dd0502408c1669029048a222c47a45dd804e0b0401080c9005e00640168da11b3a431c25f82450baf175c2ee40cba57a1ca41bc40c985820084013802d0006408416282cb204a408c0648dd104f5032681082d3206a12448178495205a0eac24b90310596408c162902505a240a406580c90582043c016827b05020a841ae836d203e406c0fc8e4b0e8e1bfc01d87428c8b1244764443983a210e419b90288887094ca6e439b85ba4e22146c18126c5068e194902682c30c8c691950481a34b0c7d3407789c640b2006c2572065000e3a1903302c2408412b901d03aa074c0eb9019203640a4191800d08860e6c39c923b00064b0c38b86450b825412006c00d01f2409403b86512069003606881612042095c0e2800d205a172c20c87db05a2226a006c1612042095c455903101a207140d1902f01320a348148ec526f2003411cc4eb203100361688323046a003498c41a388420eec0b0902104ae22ac07680eb1b423674719923f0b82068c815803d0836020438892ff265e408c9248ec9097606ac61c41a388ca4f22068c1612042095c07688ab206211fc23d902d205e0eec0688413083640ac232894d276d034606388ab206211fc81680d10e2211ec81783bb010200d401e84212056119472993b681a34bfc0d180d102c240843f985c1265e08dc11c902303ee003440890190646226e14690289023071407680eb03b6078c80d903108f640bc1dd828125420d7453d47f3913611ec8178785884238ca3b6c0f90e8740740a78f588c8b020c20d841920564864816444383aa074c80c874320350a360eb901c82c31e1441481608413230c8144161841240d480c8f5900ee0582104d01901d60824121831b10523d6480e81d303b2075c80d8e7f206240a414694de841307fc10390230412110c80e81d303ae406c1bc902906be1944811901f204a0ad41428a74851b1ccc39d93490f760a340fb81ff040e407c81187e30506) (q (ReplayFast.packedGroup 6 0x2c12b825d2042407c8138f51072607fc19d833908ee0cc400788e52056121c816832f1a8d002e0059035003e20a4001815900c240842f380c527ae03c4811806705b6025c997902926f2138c4398ec5206101860ac800b206a007c4148f59000e000c7a8840f205a10642428489205e40c41d580610f761c6c0848393203e00ec0af8083001e05bc0b6410990523d641d580610f761c6c20c801f00061acc084832f0105056600f81592042034416c8eeb203e05fc0af80f3205905fe4148f59000e003c0d1901c82c34a14122415f90523d6420c803b08ee35720acc00b206a007c4148f5900060b4c06293d701e2408c033932f25fe1c440ac902d0902055a0acc8291eb2200c4148f59010200f490b902a818b0b4c00f88291eb2000c0778477018a055c293902c82af106437d40c590523d64062800e8017007c001800a821f20a47ac825704ba4084775901e821320a47ac80071b423674000803d007640ac80f839303fe239418d833f0fb503ce6d08d9d09be53e481340d18006079a064c18702da13842768332818b4074001828c801f034480c801f0eda4094001807300ce149c8168419018e030c06280c920621134244806f2042230c2e5800f0f721002064c0d12032007c3b69025000601cc0338527205a106406380c301e60324202806f0b964082079c4190f6e1eec91d871b02ae39dc18d80011191034680e800301e5019e7ac876d204a0b7416c82d7206a408481185c704ae4cbc3b287bb00ce40b420c8e3680cf3d643b6902505b2408412b82dd206a171c16b9023265e1d843b493f305b640a480e80d102fe001c001816d09ea0c6c81883890abe06341ae851f00cd034680e800320320344079c16f26c503463b6902505b2408416d902904ae0b7481a85c701860582064c00301e6007c3b69025073640d429380f1205a121403083ab205d030697683fe80cf4a3480d40618832396a006c00300de538c81187110f56007c07882e7206a11f4441400b821a0e6a003c02f02be40b4030901b000e11dc23f8479206240bc29c92a0800f001c818800b001a40840af902d00ce406406480c101a2042481a85d1001240a416d82e1204a408c459932f0eca1eec76783a7205e112481540d181de003481080072062057c81680672032043c061876d204a08dc16e82d702b240d481187390ba20342084c00d2042019c80c80c9021e0ba4171902920460734191879a8183003481080072062018480d8067203203240878539205e02640608109206a0ba481481cd033d042606080612036001c8188539205e147c006902102be40b40339019019217440048ed1205218541709022818303bc003903100ce406408780c30eda409411b82dd05ae056481a90230e664fac084400da03a053c7ac80c10b82019c80c8065001a0b64812876d01920b7c811809705ca40a40e6933f2676057c47e902c8213018480d815f205a147c29c87e1205d030600682d9204a1db4033901905ca40a40e682df2046025c0d2400d800e40c4005c021004e0ebc80e4007805a001c810800b05ca108c003902100160b940339019039e018480d80c9021e003498c809720460db495c400d805a0302005c007204200b4006800b0eda409416c80c183261704122400ba05203040af902d021e019c80c800d29be1cec3dd931f000e40840e780612036049403280c9005a4c64476800b2046101c16f85c11c1a092a060c15f205a043c0339019001a537c39d87bb263e001c81081cf00ca0324060931911da2462060c0612036049c6d08d9d0eda409416c94f90b82064a006c00720420c6c033815f0aaa018480d8127005a41dc1234007a03a072c812815f205a060c81a85d10212019c80c81cf00c2406c0648003001a025c06080072046002418d902906da0e3a006c1cb204a057c8168183206a174408480672032000c006824903260c6c191838f205104260339019021e0b5c16d902320520c8c13894de801b060c81a81cb204a019c80c810f06ba003416d902906460e2410894de801b053c7ac81cb204a04240af902d030640d42e880672032073c030901b01920084001930d205e00343ee81eb02de1ee2124c1cb204a019c80c81cf0192043c00188371cf5060e0e5902500ce40640e780c9021e000c16e8249030639ec197c16f276240720c1c061203600bc01680970132408c0c1902e8397072c3a140af8ba222cc05741cb8eda019c80c81cf02be40b406482530367236c057418389220a040d692a0815f362c197840680c302bc03090350042009c00182dd036601842459034815f019c80c81832042072c1919029063640940578748839740940578021004e000c40890250eda1142057c76d00c240d40c1902100ce40640e3815f205a0324087802f01de0ba4171902920460c8c1af80af11c21142030c1832042019c80c81c7012a057c81680c90ba212040e58433204a1db403087471eb20c8c1c290288867072c0af902d030640842e8806720320b5c48a90228397057c8168183204217440339019021e0084013800303961d2c079819301e20c8c2448485205240c4817881d08651d2e0339019030640843a383232052072c3a4c003072d1d1e0af87472059072e0af902d0902060c81085d100ce40640e380950192043c18d93190327057c81680672032) (ReplayFast.packedGroup 6 0x9242a4854d09fa13fc27d82c92482160a164d1b119ba3d7c5a88fb284e313f467f4265a46e4e82125c94f0493152426785510a9a1b6c1248d3319fa34a427f8a6d0aee1fa43f584fb0fea1d3c4138cdb23f64a0460e8d41049631a49d7927e84970c1c3f889050b1a488c69e42498a92134c2a8854d0dda0924a1e824b19da13fc52184fb195a099435f8825105a1d3c3da85710a4a15440de812f176509962fd826519ed092e2a48437049610dc3138549109a2f2a124c24904e213ec27f8a3884e3154413884fb0c4e21345d442b9959617f4668427189f632b2124c5491742134c2a8854d0dda092467882710c4a33dc474826511b2301c35c42718aa2134c1388cf70bf648aa138c5510a9233b434a86ed04ca1d8c35d87b10cc21a9c46c852f17fe16540d087f1187909962fa85b70b2a33e2124c6950a922e84313888d0491092e27f8a5a8493189c2a686950a422bca11dc45d0aed067e10d819f063108e628384fd1c4d08de0c792348423013c95142098d9a44720f5c3c1089d079e31a86f72405072e37b8e468367189448641a590a244947db824f2261068e1c08dc882bf0fa430441598cca48120abc1570cc6197c68f815f1a422f2c57585fd04360c4c3c387990b5e16b40ac862b1986127c676419f9ea616ba0b9c6bf02e61c3441641938bfa086431687c6831b166c20685e282bf057c3538c0f0d4a34942ca8aeb0d3e264c4c786a30a0a296c2f1840f0816330c300807b260a23a494a81831ffd057e3528d250b2a508a0abcd1f179618fc3528d250c8e34a40af930511d2017410985950d3e264c3538c0f131e198c351865f15d6055c2808cc30c020c4c3c387a103064b14a779427031a00cc1108b550c52186c1328c550da20dda0c6c169288e544c94e84b083070cc411f930f2a1606320abcaeb02ae18042808cc282af1a946928d2902be4c14474805d0b2a1a7c4c986a7181e263c3518f0f02ae08fc2ef8183031b511c47241838d1e0c1c185833d0aca3154a8081af02ff47448db835f2235055e4c986a51a4a1a9c607898f0d464b14a77942702ad057e5e58d2115d6189433185fd04363d0a0acc3cb09f234120abc6a7181e1a8c087c4eb069104261da92a081e7197491540d1805e25b2062c131025e2ed2060c0a100de0b9c5ae400580de0012057c13725ae1332042c63b0b7901de15f83c504263652030c6e30dc21ffc23a40258d1a19fc1a2400b82de05043024009823206c2003c469017e00748aa400583fe2392001c50706b500064098005000240b4038800b000e408416288291eb2094c3b680630006121c0049033003e03c41719023012e009499f88c10e2a17046a79219205500960048001205a01c424380032066007c07882e9004900268198009205e40d4000902d090e0014005800720420b144148f5904a61db403180030b8e08ec7938025a05207340e887568013000481687850b82001c000902d001640d40129029000a4084162876d001208e2012c001205a121c00288291eb2002c003902104a6000c11d9032800b00048168071000621cc81a8005206211ec817842126361924719400580ee000600280cf000100164148f5900161db40039021058a094c46d815720650006000806d004a11e423f902f000a40c2012c00b000e408416288291eb2094c3b681b2800b12244148f5900064c6c0028413082e15e443b84aa800b002c0039021058a20a47ac82530eda267c81a903305c6172c811932f0eca4bfc3dd87110806001422140018016001c81082c510523d64129876d2032409c01285c100c240d4819801f0832055c23f9031203a15f4000902926722022000c253064654143b092ff24761c44945800108850186005800720420b143b68060804b002c0039021058a1db4012903500c3120405740258016001c81082c510523d6412980032066122c2e5841913661f9c3f2902f206240742be802520464cbc97f87111a9e40ac213846509550096a5e80251292127c9c0400d80c6210a003c061001620a47ac800d04120b04173903505be408c1729029000e104c3b688291eb2000c06080c50e22177404240c58f56190a060c2e71215001e4148f590eda104c04b8063000e185481788a7205600f40408711204e40741949019039a1ef4240902d093e4f22006c06105be408c173903500161db44148f592066097c006901f0ef6242430a877d205e1c544538d4f205500360058061206620a47ac825f05be408c160806f0eda001c0ff800d29d640ac20d8d4f0e3203043bf82f1203a0994552867d01d103064148f5904be229c815841b158d00360ff800b10523d6412f806105be408c173903501de03840378007205e18540068d4f2056017401983b3205a106456340678af2428ca22406180de000c98d902f00ce0184816406780de000c243806680c301bc001806120621224033c89101e101860379033001620a47ac8003003e03c424590350b8a0b243f38061204d002e812800b2065018621c81cf2031003ea928080801720a47ac801f00161704087800f20420344775817f203e00ec030902d0b8a106481a808109221c44060902e80c30b64079400f8016007c00185c70b9640d481682dd0571002e4148f59001601bc8108257113a002c038806f125d002e00f88291eb2001c0018da11b3a)))) (q (q (ReplayFast.packedGroup 6 0x1bbc9de93ab05d2195a193c2a706f60c9c2af877d0fc20e04383813712ee307c2858503028207bc1a890848fc30dec15383270efa0bfc2af84bb0de20e7c3d187a70f061e4c3da831529a60674a44853f0aaa15c409b8d0a8efb2df42af837b054e0c9c1c089990abe0dec153832707222f045f1850b0a06050443481ef1f31157e5cd86f10abe37540ce82a706f60c9c646813729722e922afc2a70abe05042b083510ef91ee609b8a1e8efb07bc9558c8c8edb327c3128ca28abf142c652837b054e0c9c2af8727a78e2fc22afc6a7080e4142193c6f10f620c9c5c6855f0a161c7e62493c718d5157e1da8bef18ba1dec7a543278722140c2828355064e2dac5f28bed076a25da193cb8d02820bf41da9075214a0c9c3b68c6a876b04dc0978a1085e32f8409b8c4485ab15549ec42a789fa1c9c1bd87e301ce1b7437586f105e21d741da86b5097652b43f282a702be1ec4019942703d20d24094824127550a9e3f287e30de20dec39384ff054e12ec16487d30fce1df42e0851f0f62138c3f08dd5229a051c0ee83430f72177c8a8855f09060b5438f47e785e21c9c1bd87e301ce1bc493784bb295a1ec470785691ba21f9c23482b48fcf3c4495c83428fcb1c9c1bd87e301ce1b7437586f105e213ec3ae926f076a1b9435a84bb295a1bbc3d8922502c215a4a1380b50a6637443ee47e389fe0d6a3f0ca650c4a29b23cdc6bf0bf6336a393c35306f60e4415387270f361ee60b784f903de45123cdc3a90c4a2f846a288b9025e1e6a393c4ff0e4d1e6e82a905117d51c9e1bd87268efb07bc5f494888e4f13e4266c1ef07220e1c8a243b58d6a12ec18492850f620d22178c4fb09fa0a9c0bd84bb0de213e427f81ef05e2136c0958cff19ee32b45d985fb22ba16a415142f1854e1bc41bd84cd09f213fc0f7817b09fa1ec426b83b507e601441ad82f0899b12ec164832908b750b426d4323825e2ec2153c4ff02f60a9c378837b09fa13ec27c87b109ae0f9c1f692a3148607bc1ad860485e3181452142a78de213ec1bd84fd0976136c27c84ff0f6203440f784bb06f61bc437586dd0dca1bbc2df85b705620aac15387270cfe16541ad9235244a0584a2b83911ffa21bc8a3904f227a44d48a48fab228a44ac021841701ee0bc20bdc4bb06f61bc43778453064605eca5084ff08b6136c2db87b105924f249c0899c88b70c8c0bd83ed0dde5284378837b09fa1bac36e84d709f21ec40f7845b06b61ad425d94ad01ce51d4a13859502c1116e1c88355228a0e1c13e860482f70c8c313837b02f6142c281814117c2293422d84cd0f124e8462293e118b5133631387af0f6a13342bb8d0888b71bc437586dd0dca1bbc1e2845b0efa16fa0bdc79b0646189c0bd87b9278e1f8a0bdc7e108a612ec1bd86f124ae05ec19447e18f360c8c31387b90fc2109c3f1c37b11d236646228d1304260bfc56e85f7270d1f8619184271b32084c70247dd8806195a3dcc79b0646189c229837b0de2319c68b82ff026e02bc18a83c508b61e24978875329da06746e2479b8c4e2f8220fc4f7083e16da3bec2b100010c8e3138be10c561df4191850513de140c280862706f61e6c4bb8d0c8f37343c62f87b9199d0c8e3be862b0c4e0c8c3cd47dba4ea10ca191c77d0976142c0f781410c5627bc229850707de1ab437286c5071e422437286c508a61bac36e86ef08b60c8c00080fb055e0ec432b82e7101a0cc42eb47b9878e02ba3d8c4e70e4a37523d5d3c71a211e6e5f08d3b278e34323bec37b0ef91dfe0ce8df68efb18ac31384f909fe2f84532812f18c24e84697877ba5ca15da3bbc6830cf61a243478c388edf1a3434186890d1e3b84a49476da0aa2e32194c3290a851da609281b48ec3450c931464587821912318c6a10c611d76223946e8eb30764573475788f24c220c6c6b103190a360ea828c845f15444cd4177a5e608ba08bc177022d1d2e07a94f28e9300dca8147478d6253ba3a1c5491bb108de21682368e770404a9147398402523a32cc6cb0cb11c6631b948a8df718947a14665892e1fe2321c69b248d186e3158eba8c2b1a546dc46098d32329a2fac6471299178e31688f28bbb1b3c91e45658d6a15922d7c309163116ae2fd8af48b0703b40f8441d883a0bca2bec05924f1148616c8eb688d7015c1da846b07e513d629c9232899f0b8c6d7448187664be222ec3cd1c3511461228eeb0b3216e2224cef106e1110e13a9242887318f46e641cb8d42072a219c137099908b602e822c88470c1c0928be686970d2c0b64407826e3232202c59d0501100e15f82b506f65402199c5871009052e02d814a855b0ccc156903a85cb135c0a04161868e0d24172816088031a9c35d43a78d9a0c1440f439b8d364f2a1c9c69b27b90e3e3bb8352871310ac1f743858d1a0c2c184921125e10d7634f899528e90cf61ef95088677123c0844329835e06d40ef853c86470c8c1948ad08667028c15690cb05224372197c02d0062494c6f883f486533ba419183c715850c8e55f8ee885a30b44098813713e10b46525812f17750b3616682d1224d0bc6040871125fe1d1461a838118e9003e20b800e85bb1c0c33285aa85af054ca2c837085a718ac3138d3c8593359478a427180a6257a125c053017109262a485510492092c13882c9086e13f469542c98aa2) (q (ReplayFast.packedGroup 6 0x21343668a1a88471b341c08816883f155420f40af88460dec16a8003015e2e3438f84ff109a286a057c4230d2a02bc2aa80030d9a13242b98c9a8993000c21186950d9a1d7c3f480af0aaa13242b88bd28993108c0ce80030d9a48341098db504c21a543b18753037e1c04051848d85da0ad2211c37b015e155416a8003083f34d45f18c6b0d36100e366857286bb2f8c6358d1b03531b3407340af89760dec39284f7015e142421284fb03de0b541ad81410016087c84240af8de20dec3929225035212ec27b86eb0dba1b9437780af06f61c940d485350846077416a84bb09ee01c4378853d07764f24a56868d06ba2de4a1386eb244a0dec3b794850dca1bbc23284030c7e179432b83310556453c8a391210b4e334469f860115f5100e05a82fb05aa100c20f851d091a06640c8833100be0aac435448d8686177c8a8441f816a0b5425d84ff02be14cc91a835b056a19448bf900104ba478a201c2d50006100c27f853306b60ad432891508807223456c84c9152506a625d86f10a7a0dec39284f703524f22157c7c9186506a61bd84bb0e4a13dc21086f106f61c9491284bb290a0abc0d4853d09ee0eec038819d05aa000ca5686ef08062de420f848d280e34fa246d485106a1c0c9b38827091a1afc5979420891b307c63594db1949107e37784bb0de252b429e837b0e4a13dc03883bb055e06a49128403290a2f84378837b0e4a489415780eb097614f421782d517b6107c31f861920be201a20fc37b07221c9416a800309761bac36e92a928461a3420f436387020d8a20fcbe3170e4472201cdf10b2a1184a7585b6855f12ec378853d06f61c9427b848d00e252b437586dd0a6a10849128b4f0dca1bbc157432798f60f1c63842f98e0e0e7a16ac00306f613f42858503290a0be419380e70d3246b43f486d50eaa2f4c4fb86f1026215c416a81bc864f2f0478d8317825e087a17ccc490d320be44468b8485f31a641da9156854f42447b6825f210508e6285940c82f71a340b040e7826e3c6a001c0030a0e039c153817b19fe157c5d940e7893e000a057c2cd169e4ef432b40038472039c15380030a160dec69f86251a2e33646338be1079602ba001c6f105f2039c00185690ace15842aa82a7097652b437286ef0a3a07bc2ba8b511ba2195c251884905ce21ac57d862516050be611c80e70006138c37885690ace15842aa8327054e05ec25d94ad0dd61b7417c841f0b5e15542ba86f1295a0dec37286ef134a374432b80f10202100c11590ad003a0c5c194441f8aaa15d46e8841e85f333d46778ce5176232ac1e587db0ae108e6073837b054e08e2157cdd10cad08e611c862517c20abc17f8c6884731eac5ed41c58c4a33f2073c00309c615842aa83270d6a0a9c25d86dd038a039c11c82f9120a165419885e88ebb32349e38b9a85f30be42b887eb104e49ac3528cd723fa2bfa17ccbd3278e342a11cc37b054e000c2b0855517c608e463593a1026e346a11cc7890f6a15c469a40e780061bc41bd87b10ad20c9c35a84bb0dd61b7437780e704721a3429a830906163c5417c94eb0b71157e9e38ce685f31a3437785b6847324140b041c58de20dec25d86ef038a00bc2cb875d04720ca20e2c2a70a16050400185610aaa15d4378837b0f6215a42b38327097652b437586dd0dca1bbc0e2942728ea37744828599025214e417c82b1055616d423a841f8dca1bbca3642f98dca1bbc2df949f1ba211bc3ee41c58de20dec00184bb0032088c194938107d65422001c3270d6a12ec37894ad06f61b743778dd50a7a1c9470780710776000c0e2850705f248920e2c0030abe071419343b198ee4f1c5c841c589761bc429e837b1baa1c9470783bb00e252b436e86ef038a0be6482934d0446509a0e2c4bb0de214f41bd8dd50e4a383c24683bb0d6a1bbc2089229083e0d6ca4e40038abe12ec378853d064e0dec6ea87251c1e0eec03886b5295a000c0f483470686006c29a80eb038a102c12241c580060c9c35a86e509760dec3788dd50e4a14f4707855f06861b141a382fb0dde48942ef93c90cae128417681c50c4a3514157cbe10f3620943c1831304362c0a0e2c76d10ca34ba001c55f09761bc429e832706f637543928e0f077601c435a94ad2792000c285850924520abc16682fb284e14d405a80eb0eee071415a862504262f84189878b105e1e6c6a241c5864e12ec1bd86f11baa1c94707853d279201c41dd94ad0d6a157c0019229059a509c05a82fb0322066428285090a1607141e2805f04262f6c18987890f161ed441785771a5a2bb48fe8cc4859b1bac36e85e10699071619384bb06f61bc46ea872500060abc0cb8199245205bc707853d0dba157c37586e50dde0be425d85af27921c9418d8657169e177ca80846508d214d46b581c522a63ebc43590c5225a0b3496642f9a792119489f42af89760c9c37586dd0de2000c91485af06f6375439281910332383c29e93c9091a0eec03894ad055e0aac3f18dd080070c9c25d837b0de237543928e0f0a7a4f2436e82a7091a0eec038819d0d6a52b437586e50dde050400192250fc216bc4f783b1055e0aac6e882f90fc706a4019846500bd0ec632b85df0f820ec457d47e18c4a2f841bd86250fc22abc6188c4504360f2c91647e1949a1df693093a08abf0dec3788dd50dca) (ReplayFast.packedGroup 6 0x1e243868bd1185a13f43b740a984ca02a457542658a0e1bbc65e934d243613f410983c5177a32ba054c07b015205d41328c4c82af100c00181350a1607bc28386ef139e28bc0ab8a53269a13f41558141042215d4153415786f6284c17f85ff04361bec52b4135826a142c4f541359522141c5cf816f00f607bc0548bc509fa17fc0a08575212102a60b785070dde4d3427e8141042203147b64041800602a409a8041059a4e843c093670fae0bfc366840320a219840ab81a1216a36c429786111a650b363bd93a084db13ec6614041826a02a4405826d08060dec1668c2f0082180455542cd89f60d52020c13506f6100c1368c250152010462b862b0d7e0a8c412821b24ba1d3c166817383860b1c07bceb126424c4a020c355026a0dec201826d184a000c62580a90b42247c27f86bf05462854412882d24ba05cc3a787830fb21c3416681bd03860b1c0e38f4b062a0c04096817501ee19bc03d831d26320104218852886bb1a549bf435588060dec054813504da25dc620431786b64212136c135015209b2166c3a3273a1e8c33192e684db301c93586630ef60c5209ac49108062f4c00180a917961dc493f4109836a049c01782cc815302a4084800317962f041c381a1015204d436686f10dde09b45d48601153109b691586bf104a1d3c3e687d90bd636441e28455085e2ecc0df80a308e904d609a80a902122f0209ac0a90a12000c1ae838682131b74378837b0006100c35b812b02120e1c054813509f609b45d442cd8d6a1da495b939101da077ca1481dd059a1042136c4b30de2136c1e28be117b61a542fd8e6c826b13fc0f784fb11aa12cc26d94830f8a0fb409a885d062d04d627f81ef09f62dcc1aa81a122124edc95b40a9821204ac001837b0de21b74054813504da12cc26d84ff09f6520c1f683a712620c5c09789fa874f04bc42b43178966509c72189051bba1db495b80ed03be1044a14426d8152101a09ac137015204d427f8a2301521bc409584ff0d2a12cc26d83c509f60c5c2fd8e6d04d90c5e0978a1c84db04bc51241358152321c09a8625191104d69e28ab4815302a427d8509062d02a609b8003074e13fc68283870c1a04d400183a709fe1a5414181a1015212343b785fb0c0209b43bd872c84db0684256838305fe301c935866104f21e4c3ec836504da14ba246c2ff0d7e4e1c412882f04261d3c3c987a9037e0d941d180a30919183609b8403074e13fc685426d8c2209b2256d4d9073d02a636680a9241a1b546da82ed04261d5413082b5014606fa1d3c4ad025e1834532812b02120e1c36684ad026e04bc001860d074e216420181ef0d6e1a541bd86f10dd61b749f1860f0b2a0d6c28e84b3290618c418187692212058c0d0809b28a2280a307c12b05a21f1451f888d0c4e299a1d3c8590de21b7442d8a31145a27f4a4187c50966136c51583ed284e241451983a71469183651c85fb0c17301c35f44ad880604bc530438786f60e1c27f8491025e286a248c37b17190e9e3138de4870f0dec351410986f60424182831b070e108c4cc438786f60424182831b025e0e9c1c38998874f0dec08484ff0d450c165bf8137025e308427f8a0c8213000c8f78109026e2e540d084af060a1b343538695223a49ac4128793074e0d943078be08213100c00191ef0d9a1a9c34a837b0de2447493588250fb212441d3810919060684297860d1911042637886a7080647bc0018305096613fc0848a25296e2f82248c12b095a042464486a7060a0c6c35b84ff09f607bc1aa8491221206d495b9391003203640448605145112460d08b95296e2882084c6b702561a9c93588250f261b3488e86250c4e04240d08c8318f21f14648410986360c141b2860b0c22187c26d84ff03de0d548a8914b092204223c3c2410c92508a3b7ccb9175202bc66147078e0e16da246c26109191db634693368e3f1a8c18c47079bba088c2df470188c24e9a201c505080507a6070942703d11a8e5c681371891187e64b8b9b191a101c16a4619a4ae19020f4c6b5260207a22f2c0f51e3915d60628a45026e27aa2b0c47d2631157e09787b889932e544f394b517250ed626483b513c9132609781311705107e3e68f38880713e4281800306f6100c20f813712ee29bc63594b51a55107e18b8c4929763412201cbc1171a0d765e594b513ed0b5696b8f38815f12bc09b9268800702bc28284f90006082610f8131025e2f02001c209015e0b541bd84f911ba000c27c880b171a2f043668de284130b541bd80af09f2000c1ae41a993ea04c40978bbe815f02bc1048b9a815f0dec00182d5015e1ad40d48403083e108c104c0af0d6a0dec00182d50d4606a4201841f04122fbc17e94b709fe0e1a211d4791719107e34a83910846107c5cd4423884630a45fc86cd165d108e34a8391083f205c1af8efc88072f8c6528c6b183e1a6c211435f89fe0d520d4c0af0d6a1ac416a837b00060d746d586cd0e3e2e32057c2d506f6000c25d86f1015e14fc2aa835f11ba13242018c5d0352342a201c4030e3d0d7e37884bb015e14fc2aa8f1505aa0dec001841f0d2a13fc27184fb06be13265e9840317190d7e0f7842f0992317464d8a6119920bfc09794b72742197c3c387890f161e0c3d0870d105e1e8c699861f02ea1afc1cf835f08324432264c6950ae6))) (q (ReplayFast.packedGroup 6 0xf3451542d1843a0b4206bcef90cc24472036c3cd00da197c33087fb01ad130e3168625166911762fe85ef158907d600186f2829b1b2466d4143817e483c02984da81cb32dca048cce80d708fca0a40238a8e0fe2010c5491c2d00560118143002a03940a693b100d6008479a835b09fa4932010c143002a008474e806f89fa0d6a035c06f00d606920a6c02300de01ac0fa886a8047008c444814d0a0e228a0a6c0150d6e0d6c0a1c5090985030e31e82be80e3030c03f406d8c56117200ac015028601b4038885e8287050c00a884f00db1424036414380da050c28484c52499050e264806d002a14244bb8870802b05bc0368021002a01c40a18501029901c627d806d8992254449e802300da14a4483406d80de01b41a194d106fe008c038806f073e1e94413949724d61a944a4452991aa47ec41787a9260e0e8c10982ed00de01ac7f644c98a0e130e0118954898313042618d370bfe3352261c5f90be6333a260cac915f217c457e44ad8d1a1a0c344868f0bd24f049fa44918c120c54334866f26e5123634f86d11cae4d9222ac59903fe16e221ac09d0fd910b6027842d27510b36166928c88630dec1b844038d2e1a6468743b5a76645d21d3c3a721e611ec87a43a788fe11e487c439d8d9e1a441c3c4c3098200ca1aad16322c2174489843279f1e19042de431d80aa08aa182c6cd18d50c060c882e4814f029c7fa42d18d3604dc4d742cd83620de2158c6e527fd0a9e0d684c302510a2604f90b2830b03e412f89411a9d055e0748742826b2f4c5ad8af3073a326a093ca851532086410d8b14822f0e448638e38821318ec3838461242103160628cf50c5e2d7a062c62d0c562d02057cb6516be18a469d40a986160a22001c041000602bc695837b0152068402080af18d502a606280a9026e010400180af06f62e943a8925f0f9e3ce4a608c528153100c02080af018a02a41bd86eb0dba04240938ab109fe07bc50c835b025e421408b83150f121c345e88134822f286455884b305f60bf45f686b502c2045c7d5807b026b13ec6194127815e010400180c5024e2ba409a84ff14b104d609a84fb1981049e0628279008202bc18e41098082346c057c109018a02a4201800306f613f40ab8185054e02bc2858507149628444e68127145a068450085f9060102be05782a70a1607bc0a08137138a285c2839341141d0a9e0b7812f04f207bc0a082a707fa4dba153cc43154e141c9a08c2a84f304bca5d412785fa09e40938a1084f312bc09b8f30830b0dec05484fd021203140018185187e340c2838caf15ae1b9409a8a45072a0a9c60041858006100c1bd80a9018a142c09b84fd03de05042838cc32122061457581352682313a0c2ca550bf2273a0abc00308061b941bd80a909fa042406281571a3a312c5718d01026e53043c0878d299a302c1ca81ef02824d042838cba82af13f40ab8c590a16310409b81ef02822aac2839341185d055e37281a1015e341c3be812f148e0e5460194db0f2a2b643c794cc82130314020840300060dec37886ef021230946478c99034213f46428507298204dc25787810f121f5c3a987af1b223714265842f01460f1423a832682130424001837b008232546118157018904260848041030a322c1418b2d018a13ec63984ff144e04d455d410986f6061427e8c21018a141c6368ab5026a04220c2c37b0006061413c42ab826e3ce2132cf291e71061626287cd1e72187c182412783420992062c0a906aa13f41bd8507080603145c08b890a1607bc0a083b526822a22062c6e501520d5427e837b0006031409381a1178e2ed40c2839516e62a44153c38124ee53320c2c00306aa141c06281a1173e100c4f581ef01522f1c262813102824d045484127972a06845bf40c586aa02a4201800306f6061427e80c5054e2dfa062c50b0aaa1ab42838127018a27c40f7850713d227ac15889e4818b1ab42838555024e07bc27e814120f20b440f7814120f2031428383b505560ac688885f9059906161aa840300060dec0c24127836a4adc9c88127005e03b420884f6830b06145c28bc309fa142c5db94b513d906165f08185056213f428585751c7a15c2158c2b11db90d8e34b8e6c85631e4c3ec927b0a5614b432d866f0ebe18441b282b086ab01045f140a9808202a45f1837b015201046358041000602a469594bb008202a409b8d1b025e0104054831d89fe29ba084c50b143d02a6054831d021252ec084812f026e13f42858a50863b0424054840306f630a418e8137025e13f42858a10863b0c7427e850b028231040f78f390faa42443d4878b15560e8c12d8318863b13f462483fd1e7104261bd810917190ac627e8b8285572e74a5a89e8821302a40d086e50a0e04245c7826516de0e544f494b509fa2e72084c003021213f4153c50b099104261bd800308061b9428380a903420d5416686f10dd61b7437784fd0a160c740f782a70282042483c89ef269a0ac41558211086a441a1aacb9b09fa0b342ff831d8a0e0684180850b054d0c063728395021207bc88842cd83421b941328a87072a2704a5a84fd151d0a9e0d0826513c652d45b8426587021c3c1b14157956e141c637850b144204d609782648153100c001837b026a142c0f780a902ad09969d0807b0e821e22054c12f0a0e02a4575821b0632) (q (ReplayFast.packedGroup 6 0x16743f7831c8a77142415c40aba0fe02ac88145138a260ae424f853a8bfb06b45c545fb835a4fda29dcb43000a30646d5853b287e1c02153c30f054d0ea600283a90bfa17ec385838115411e5e3148d3c8e172acc2fe8c608c871b2460e451385724e1428945838d624802289c2b90c861fcc2c1870b0d4e1e5c2fe93c729aa2d1c28989e08f2f1fec53e45838c5218b42c18af7042e4c1a385c005163a17f453946438f2e001488e86a7154200142fe870b0c862dda3cbc6c90f2e1f722c1c005182a17f454f42b98572160a29dc69524d614ec4124803826e304a07ec0fd057514d660391fa8a6312cc2a4853d0a8614c42b48534898f1b2440b40d7898e035a30ac14100010ae615c93050426001430a860117f518560028aa1260e2a62263c667098d16ee40982b689a31a7c2da84d08b5f3bc430a413589661a7c00f85950b5e50d409a423f85ce0d3209ac23f07b604d211fc5950b7616dca40823e8fcb0e1c29e47018d9235020bbc03102ed1af631d87008c9b16d41da4177805e007494c863b02ed185612282d9056d08fe34f801f0b6e1b6437687e4826b16541f6823e800b001428081348bef18542fb8d251a2a1af4534461595c2275435e8aea826b001427c81348acb334c3148b328a771b243af94a90c5229e2158c4a9093a2c6a09ac135000a0ac42c1433f8a560232158c5950f0e1ad44018633003e128425483b7103e03c4206856482ef007c30f877b0b6d00160bb84fb02ee126c002418d848a510c29d4005800a20a435b813502ee127c00f83850c661ad41ad818d02d2042430a8213094e109c2db859905620cfa30ac633003e16fca46861e867f0cfc5d786150f1650ca19fd48516861932158c33f068a0ac45d54005905204d40bb863324364c14216801f070a1adc1ad80a5000920a62848176903f18cc978891b0b711346268869084630774118481da70203a2409c61d0575202e37d8e428fcf1a343f343478d1a0d1a3c0c01f0f010ac6a2182b08ff30844a5885be8fcf19fc0c6478180661dec3a0c3d925e10d1e9df85b8831b0d240c683468c330b64a7c45f189461264078417782ee160ea3b92d0831b1154a2d418381ba160a0bbc6b7026a23a4982805d0b2a1acc319869f003e200c0bb81830a3a528425987f10f02542c94d84aa830713fc0b286b7026a05dc3598595100623a4982805d0c661a7c00f925307e20edc3a3818d081a2f7c39c8241085a060ca188619044a066c02081d90be21d0415d417791d20f9c0bb851c800b1654359869f003e2414a1a80050fce506a0bbc01f0d3e23a498285950d66200c02e83d90df6202c232929508de204c0bb87f90c25204e2ca86b30d3e007ca1a8377000a4b12405c1650d6638040c1834c88930c1c22448098a8e1bca224c44924d904d609a85aa8bdf00c400e82288b5716ac2f747b9896613da247ce99091e0b222f7cafb0bee34e22d5c5ef0bfa2bfa22ec5ab08ba16ac3dc8ac2900b18d432b42c9896a152416448038c8e4e0a3fdc6251501198e25d8569285119364348f3e8b9f036406e856a8a631a8436784b50d2114ae3098176847f1a8429587808327126c40241358572142415c849b0b9e08fc09a87fb0572102c298830727ea52442aa849f0c9a194433194850d2a2cfc40185730cbe2bcc5ad81931a5d14c615c85cf048204d435986b7003e129c078816b03ca14c22e7c1350d660ae435b840b0b9e139ca0d4803a90a200a377c6ef28fd200e59f911c868b0e2c1c680f0867f0c1c1a2834907162c6a09ac2b909360ae420586b3100604d4347833f09ed04d6401823f05721fec40588092922090409a481180060af209ac6b706b6007c24f84a70c9a1944078816b1c1a0dfc09a866380060c7209ad4850d2a2cfc88e87630cc61ed42bb81349013200c12088090571200e15c840b0b9e200a405c49b060e102c35b801f06b6200c120880b071a2012406c1b102c5202e1208307003e38340b588049013102c00f88790d1650a4402c4a701e1200e35b835b0d66007c2f38345069219242538b1a8ff7140415c45fb957a17f464f431d856e0c7415d42b18dde0ac215cc2b90c0217ea3fcd2c9014917ee2fd8afa8fe722ec5f047ed8d16176427b47eb82d204f23f4c6ed0dc6195a3f3c68b09e2525a3f2c57d09b51f8e0f280f0898b13144f789768fc308fca4b47dd8d9234f23cac4bd0f291f6e09b927c8faf0aec102831c8fab3b8413f40cb860e078c0ef80cb06991f269c8834c8f7317dc66547ab81b648823d0d03f219e0a2c86f479b8a960a2625d9314802b00541444435802a10d21cec01507390e1e00a8386876b00541da448d802a12322bec0150af9148600a85208213005408441e9802a07a208bc015022d1c0600a8700870b00541c2432f802a0cba0c1c01503051e5600a8d4c8f1f0054a754781802a51423bec015128d1dee00a8ddc8ee30054424476f802a4d923b6c01529791da600a92388e8700549864741802a45a2387c01528c91c1e00a8eac8df70054a1346a3802a431a330c01523ed196e00a8df08c6300546b0461f802a4842308c015243d183e00a93d68c1b00547454609802a37422f8c0151b090ebe00a83ae8aeb0054404452d802a23fa226c015089903c600a80f080670054019452b802a47e2294c01523fd0b4631682d08993) (ReplayFast.packedGroup 6 0x202a096c2590ed1004e09680128273116444a8e09027204ec3bd40138efe004c0118b75278e300a011c00b0c15004e011801303462f84353800b0d7220943c181f5172e1dfca6b8adc83eb4f1c27f8b4883971ae441288270fea0b720d1c6a70026002c15186b9105e1ea4412874f17c223c410982fd24fa072c0fa81a30c7a04dc1cf925906fe0e041768c4506f60afc05180b5037e067495e86610d1a0f6404241a385fa1a9c005927d03464c1a0fac01317c20bf4353802300161ae493e88250f0613fc09b81f483970a8c005801317c223c410986a70d7220943c186b703961dfca6b9259291a4c14176835315ba091c12641cb80262f84353800b0d7220943c1802306ae072c31584ff05f1072e009800b17c21a9c35c88250f0633cc0e58ad286af1a9c00586b9104a1e0c27f835708010be6a6b8d0c8547004c0118be1278e13fc644421f8cd6132a009c023075a002c009821f0d4e1ae441787a9104a1e0ca6b8423073d087e27f86a70d7220bc3d482f88027008c009853500160a8c314821f162914d627f86a700161b2435d86291699004e01180130b121b4434f800b0006079c2c9853517a6087e353821e857b027c04d82bc8b271a7c368800303ce13fc29a8d0a8b13002c01186a70d7220943c184ff0b120a8c31294d717b5162600586c90802189468843ad804613fc3ae42158c6e412a096c5050045004e35385890d92008c0b7800b0efe1aec3138bb323f6208c415879f104a1e0c35388f11e96084c0229305278e0bf43c686c912b62b346708759025a08542c986710ba60eb4009477f89fe008a2c4d1fb104a1a9c011800b09fe1b2434a86bb0c4a16243f7477d8c4e2c8a3accce104662b32393c5710efe06f22c4d3c72831157e364877c8a531b2434a935685471a9c36486ba843f0bf43ed40238016008c10f8a09153e2fd435f882f0f5220b438688250f060e8c2628be0843f008c536800b0d4e1ae4412878300461d620facd0d15ba072e10d940a8047002c01181cb13f6270c35f882f0f5207d49cd89d883eb002c01181cb0d7e20943c186b706b21a54a5489ff03ea281434f89e3278e28042a883e711d23204503939505fe27e4321881e83eb270c10f89e28397002c0fa802303960a8c35f882f0f5220b438688250f064e6c58383a3098b04bc39383188547002c3648a730c5248aa0fac1cb0046002c54d8b1716da04bc10b82a28397008c35b8359001618dc0e58141098a1a7c2948b71026242146f681ef0b0216240fa45298016157c35f882f0f5220b438680230ffa2a741d1812f0f8d131635f88250d9213145bb87ed16e113162948625098a3012294c6bf104a1b24294821f235a2a720e5c6b706b220dc31b81ca8f8f0a8c393c25902e9157e011800b16da1c9c54d821f17e618ec35b8359039620d210fc5910c4a086c3e341a3842604ac44a40238ff6002c01181a3043e002c35386b90abe20bc3d4939b16291fce91980e88abf1b2453886290801087e01188350d4e1ae441287831e96087c5cb84f90315087e3c1940b04263d2c0958f4f29ae13044e688951395068e01188350d4e1ae441287830d9221043f98b090c5213e48d68b92804720d435b83590046087c34f86a70d72209434a94a903462e345d9854f0c85087e35386b9104a1e0c7a584f91e9e087a011c6f70d4e1ae441287cd0f06157c4f3884302822e4c098843d000637b40118b94908718cc0e5455f8c66157c0e5c0030395157e2af8f4a8fe72e5c3f94841938e3d3c5454837801620d635b868786b2207a15cc2530571072e2a681cb106a1a1a414c253237d1dde31b80db05ee1ddc15b47fb8d4e1adc1ac800b0d7220943c187fb105227bc7a58bda906b09f405247fb8c4a1fea414c4f9103f07bc8a748138d9248aa343c1cb0d0e029426d850d24691fee3648ea88fe73d2c09789da8fdf52a45d647ed8c4a46b23bec6290ebd1dbe61d8b288eb33d3c5f044c18d3652a2065c38d0195117633f87ec865f117426041598cba0562014c029065d196e25b865a80d71674035474182161d6225bc5970e81100e34a8402845f12dc11740d38dba1b6415f80d305790a5e34d8296865b1b2419642dd8d2e0b723b4c063255d1cd6368876e88a30b64228400f807a003a0d9c6c9036505663698158865f006c19746818d021df2338c69b0ce11c2e8a194e88e031b3490646e1a2861da2321c6f711cd17de31b81ca8b57007405a805b2161123e8f491f3082e405a164c2c9089603b40a3848e8a770f2c1e48a3a86770234924833b09ed14a68d68c048a27160c9919310899b1b8437282b68937102c230859526d6160a1d4c3e31b310ae61628b3a8017002c27d82b880170ae425382b90936002a1abc643281e535c7c042cf8356069c2a0868f1fe5069e0d585428253182415082ce808303a42a0400b8a26010431b82b9000a007c1d48109003214a460c84a50a760504005830f025238e40d685f682530c3c25f8167034e04a2005c0050d6e0d5c0f7801f0212006497e8141099a002c392849f0172058a266c005099914a62308583198e1fbc39a8e488753144c15c853b0b560014020840b0e0214041d48529095b19ec25645298d623fcc16782750a5213dc0f0946706e50ea60f780050d6e0d5c1d4839122891c0631b801f0c1203c432488790bce))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c09789cc82e305c42f2426b8d0a265431d918f0b6e0f7c23786dd0d32022c14d80db04d60aea34cc4650a570234295930f0149182e3d487550746182c0e14197832e07ba333c6670cd23cc2248c699092122ae13982ba843f1ebc10f48a38d3e16f436c86908fc712243f1489da9fa2274a7d8bd51625227657c94fb16bd1e5e3cb8b608a6b00ac29a85268d771b5453b86ba85471e0c3e682a28b531f343c185a923590a8e18a866f26d108861118221006501fe151807e8c3319fc34686192939226e1be885306f1224631993ce84a72244129901104aa3f52129c25f04a646a2448d1c71fe2095c8c6488ba5e2165c8aa45d785ce53e42eb8331095921e602e80572915191e32385ec891b21e420a841b1f61099e1e6826687b712cc1ed83ed0919222634d89ae89df13cc27782049107002c8a74879a2b610647d747378c6e1cda233c01908cd1cde39b8105011d21de3ae81b1171521ce51b8bcf174d21c603180691ff115762ae9176804b22540124869a32a11fc8cc48579e224b8c15d43d587ca0f5442b861e90cb152c2328f1490bf3bc4a2d837080bf017c2de485d8df600cc1da88bf10a1216e34f868b0d0a165c0bd485988c200cc111865a82f71ad437d817b0065215e0b4881303d2091207ec0fd0b75204e35a8812816f02dc00c80550cb5214618593268ff71fec5a9439b8d361d8c3d7839b235e084c079413982720ac2299c4b50d9e1a842998c7c909f1b2c690484d8b6e16e402e83b480bf017c3bd483787b20fac37d4823960a17cc6a14813861652aa068c0d1045d113e948844e8fcf01543ff40ff9dc203fa3f2c7ff08b11c9e08381128b13005c01583f5295d0d7607580ed0c950b4e1028032839700c485341c5a3ca17448d040858016021415882d281af035ca4540858fca162400981c50e4e00140e5835d078a04ac01080848e4f071400980050e4d07162c481c48fcb1624009800510261f9c3f2481397c21f9e364862524551f969e38ce28b5304dc18c85a91be91c9e4098be08b13004c00285890e4e004c002862b06ba072c09583c500422e8491547278c56072c1e283c9175248ac365865d17961ae42a484b500422094416850d02561d3c3da872717a5162600980050b12001431593c503960f3457045898c5616240e547c9800a18ac91541cb8d2a072c32f865d126d1e96104835c8a7728f452483c71461132629d84c88f3f18b43158b0a86bb0d7432e866924f91c762ca87e6826b1ac409a46198c320d32169ccf70fba0b4c9154589879a2f022c2c1590b121aea2aecfc1082e45e2224c09d014215021d8c71d0b0a1572158d3050049092e38787e482f705a40b040d780a6092a042c6950d7e20dc4124025810a18cc009800b0d3e1adc35a84f90fa2166427f86bf03de20b43da844900060ec40bd835b0b5e0ac40128e6128c64e44273837f0f3e452c884914d01ae5072224cb430f3e1b242bb8d328763000c34286b50c661a7c1f680ff013e068c27f816902f50ac616484e702ad05ee1ad817a81e70f146cc40d7873e1e9441386b90d4a23643138d40810b03cc158948d01ae000c31d85af0d6e0d6c00986b5010a0c1c33a834902d2042428e42b181ae000c31d948d01e616bc35b835b00260ac4042c0030c761a7c38c809b01f602941d88085104621321d8c0030b5e1ad40bd802503c2518497182b685631a7c001863b0ba6004c35a83070cea1f241a4838b056103ce00580f30016035c1d88013291a11241bf925c8893000c31d85af24da112434687770e3235e4042484d8d3e021402b83b490471ddc6bc43b18762189c5f088411911101e2038b9a81e703cc35d8f811082503a06bcd99078a002c35f8825105e1f343d480d7175e10cc58840d79046035c3be484981de4a1a0bdc68b0d0a05ea0d1c3ed07b6068a193c11d064d0b26164802090871f9c2dc41538916054a420c137244e4e2c35c4105820a0afa164c0d1059120de674875e8bcb4e942f2483583be03c2415c6b10e69208e06b8ae085030a44832424b81fe092c06d82808f931f2495e45d38dee174a3becc8d27362d323b7c76f18761df2105c20b0ef60384122443794b210dc520481f830e13da405cc7f194210dc64a4809840a2caa3fed3fb19f511c631b80db05ea0b842dd847105751fee0568cea8fdf0434255460b85da387a072c60b01c9196621b865888b712cc27d845a8fdb2d2c0568ce48fb7220440a859e8f8f42c402987fe8f3f1a5435d86a5111a34c23cac02b295e1e3624f83f48b13197c2c4475d81d609ec3ae477fa8ce38e40f083728ed30dc41cb875d86e20774921475989523aca264ca2d099228c2354c05101111a9ea3384e71d31164e7d58593228d19c62e385c5233d1986338862b0c5a2ce207fc0ff056d182e30586611a1d19c65a3862f19bd19861e383cb19e9182e1e483cb19c91616316858485f314fc17c85448ba71b3c4044593882e45222c4c697275913c62788348814f029c8754535881a12b220ec10d083902ae05593028a4f4d843ca803288cf00bc1fa432ba76e149a055c32b049e02aa22cc55108e90e061c08fd50b8a3f72211c05b07e910062c58818875b119ca4c43818b8e1aa21abc41723510be6233915485bb0a8482b42a3807200dc000424da3be46742e591e283eb516c1a441a38ef6) (ReplayFast.packedGroup 6 0x5431a80e917ae09dc04f820a802b18d42a586cf002a1bcc1b58f14802b19e42a5853d034e1264251860f002a2012059c1cf0c6a152c1bd86cf03921bcc1fc8215059e4f0c05982730be102ce01f867b06f6085431a82bb086202cc25084990be20d143d583531cbd07262a5837b039e0b3c36f86f7027e072405a81d3035a08d41268609079e09d425b822084eb0dec11a86df039e152c37b813f03920b3c3cd824d0c120f3c05a81d30a6e18d436782750d621f5a14ac4ff01a109d6367854b06f64f0c37b82350dbe073c09f81c901660b3c3cd824d0ee22f740098d430c120f3c05a835304563ff4022820309de0b5c067424d8a96073c65f4235839e152c37b813f0dbe07241bd82cf016609cc65f80f083a70dec6be868f08860e1a0e7c79b06f618d42a586cf0a7211140e781d30de5073e1bd867b1fe6073c95e41d3888a1e6c05081d30ad218220ecc045019e350a0e9c1d3088e1e6c29c80a106f618d40ec925504420c74139820b8ad217c20ecc37b057e133405a82750065074e3cd8447088a14e41bd802d00320c3c3408ff3039f490c251860c8393152c1bd82cf0c6a1b3c55488ab0be1071e0d48614834306842b881bf1b22155c2ac839f07460e0c14a8d4a837306741bf92be836f08cc02241af8d1616d426d41778dea043e3558238810708447b640378d3615cc5784035898e2c02008c1af0b0606040aa85070d3e104c18d8813014a01140dc8037002200140bb8d430b9607240878a97036e418c7b090650e8a071c97f80330e2200d402c808309f600040998ade821f00440d780450a0e160c0028d430b9606e40aa86b504ae3fe41c2810e839306bc4098181037200440bb82210d6a080413f925111ad06de0d7815500220014022831b0b42104c0db8fe10e8a1d943bc8606836f004400285a1082606da0e3c6b5040613c41024011806e06bc022831b02aa104c7ff81c70022419c0e791b6806f055405281af030206e440986b50d3e01543bd86bd25321beca2583488023071c0aa8fff035e160c0c081b9008a0c6c2d0841304024f541ea906723b600dc3a482dd24961c4438991c323c24bfc3b382c5046a00441e884531115071e0e3816b02ca06bc0aa886f0372204c1c2834b11a6453a0e3c1af03721ad41c28348837306bc022831b02aa027404f80910136028400f90671ffe46dc8f0911b01ea0b2c0dc81c921da478c0e381150ac1073e41d8748837305540d78583037201140e484eb019d072607180e1035e160c32541b98142007c04f889f135a21bc3288f84835f06040aa841303fe06bc2e0840b0a260c6c43881b9013a027c04d80a1003e419c7ff91b723c2477488d80f529ea11e43db933b24761fdc876834123a2072447641b98d3e06bc2ca818103fe144c0aa80a5286a187c47441af83023ff476c80e103fe0f5497881811ffa3b6407081ff253e3bac346949d10b638040b4805500b203ac06d9443094a1bbc42f81f3035e058a0c0c1551b321f44982863307ca06040dc832510fa210c0b4820a837305540c087d10b324c14123887d0a0e0d4a0cac13709210606283833d05620ea456f8b0115aa189c3648a97073614244e94155808e10ac6cc414f8026023e6a19455011d033e9e8824c811f472c8e840478a12011a038d4552289011e0279344808b011c7e88071232622ec06791991192426c0238fd1007201140ca923b0e2e1d2a038c0471fa2011403f91971192426c36e848700e24364a91906101ea138c8cc847b039e06e2038c4eb0089011e022808f225501168958587225601140ea86dd030207b2022c071008e436403f9197232a053c1ff80450e664fac3ab851f019e466429291152256074c20988cf0361044624b9458819f44ac0ec86dd131901a61b69460808b01fc8cb919521b2011c0a783ff08260eac23c80711192426c08880690132232c36e81551cee20c4a90831b233244548c8811322ce0114067843f0f7e1bfc0fd8d8f230d033e36e809d0aea01fc067414f9192426c088807f232e0eac23c88cb0dba1ecc3db93eb247610fc0aa8e771062548418d9199222a464404e8575019f363c9034071a1b2465403f91971192426c4658fd1007222e403883fe808f232484d90d900fe465c8ca84791196114c067919308ae418407d8fd12412011c49180718f6e1eec91d871b00e23dda067d19522561cec83080cf0d8e3f42067c07f232e232c45988d480ff44ac36e807f20c211a424293df089501fe0a7807e811f1b74047407f81460ccc8c988cb1fa203d403f84e32332065491d871727f2466a03fcfd10666464c464909b11964654904807f0e224bb43988923019e21a47bb8638832b232484d88cb09d60652199c427090a1194199912a839f024c464909b11961b7408881cf1cf60b0421a912a832b539486c408f884a065404748c991b21414464474b9fa2232c041874b11c1236646d850911b12386830886f25a621f246cc8d90281236e46d88d926e9236e46c8c27225506ee99881ba91b313fc0f7912a91ab0eac23c91f50e95232e895816f0731232627c814091870b8c13d41758e7a05d20dcc1b9222923061548dae9177106c8cd48b99fa24654459c41923351b76085912a8c73139c86c446d8c721abc34e86cf2436165441b938e84d7000c31d95090d3e09ac23686f28d33)) (q (ReplayFast.packedGroup 6 0x64284814b031e1a7c05281cf02f50eae34f88370c990d9e1b38bd287370d6c0b143878b2e0f0a1c1c14d174632cc2b2839286f32184848417f803e028404f809d02fe21148f0436f9bd637b4379436b84ae180c89785c52265030e1f783f500ae030a12ed3a118b9094612e8251049e3faa12ed18904ba3f321b4c13309210d9e3968c5c869712dc0e54349800a1ae210fc0050d7d034600a855101a21f141f387c6833f04dc10d8319033e087c3c443458d9e4b24a62434182621a6219ec1ef04171234105426584ca3d2a0e4c1c910390cce08d8f8e864b16743f0412d903e147201dc03b0259092e224824a861b1b442ca869f0c761184045882b0a4e0c1c29a42eb8d2a1aea16fc04f19a10b76109860a859f1b8ca3487e8859733749e38cb882a70a840a98656817b0e445b1837b05ae22dc05e42af9082342a14bc2110e6d0a3e28382eb00210a26364935684ef209c35f427586f60bd4455424d80b63662120c4b710b108f602b871884733cf420b8f2e83eb0d6c0fa4229855e2e9a10ac00b1a85082e8b0915d082e3eda0ecd31d1821074e14b81c2839300543f941c78a9e10e20d3c4b5076d013e250869f0c66013c2e98c0d00061274a384129a8c216ea087c10f08f6120c8f6410fa3d611f48f840bd8252195a027c50309f2161c2bc8505021e072425081a7028206a40278523095218cc34f81a90282423c2bf8003017a071c3f687fb0a4a44ec21e41c98c6612849e7810f0a0a161c27c8141035242320d3c43714d5043e282858706b6220a045d2930b71013e28084a10c661a7c087804f0b723664342868d0cfe01442878b26809f140402784a90115043e280875904fa3662060c6270e0102de0599299164102ce5909219077a16f203fc8291fe900a61098084802b00dc00d80150dca02cc01483070eba152c37b813f01821bd424c85f1068a2f7439480618d6a51ea014c0150dea02cc37b80290a9604fc3728635006e030403082cf08ea07c405b8055049901862a580150dee04fc01480370182007400d86f5002602cc372844501d2155427a8b8b0d1a0184113807f0f5608f2060c0db01b217c203fc77103ca1d82030c63511d201fc2de4037805202cc00a810f00c100a62a580150dee04fc01483e907ae02cc37283e707ba069c01986a30dea055c1138ff324de128c14787710caa082c13b8bdc8053030401481c90036007402e8051114e005437a80b30dee152c09f86e50dbe1b3c1678aa90946193c2f881f1006e2f7412640378a9650041fd82df06de0a4c2f3859f192615542ee8036839300a40e480310f19072605980150dca069c01480c107f6152c37b813f0dea00cc125822907a60ee40e48307095a074a0e4c01501661bdc37a86df0aaa100c2ee8013015e07220d3c02d0bf500a606083fb0166005437b854b027e1b941ef83d907d61a8c0d380290bfa196a0d3c54b002a1bdc09f83eb07b21a8c05986f50dca18d43e581ad00664f4c22a86e10932128c32783450bce004c1a981d8821f005437b86e50dbe02cc08740c1a52a0302087c0e90a9604fc08740c18166005437a879b018200741f5805d07c2069c10a9457065e049c8c14215a4de15a405980150dee152c09f86f50dca1b7c36786b11552128c2f8820b04820d14a3d420b8aaa0d4c01b812722da45f412f8fc0834f0c1c1a981a709c612b20d3d457065e4772060c6350166005437a86f70f3615542a5813f0dbe1b3c060868d060e0c34351885306a614d4123887d006d030600a879b0dbe1b3c06084e5102903062a580150dee04fc05986e50dea1e6c25d86df021e35f40d680330aaa1b3c10581a709e603045548253006d069e2a580150dee04fc6be81ad00661b7c3678e57034d082e2a580150dee04fc25d8d7d035a00cc36f86cf0bba1ad42cc81a7893e2442087c4bb0ad2111c27a86a328a63b7a060c635006211543c640158a960a2400a80b30a9618d408780c100ba0894113869f09761b3ca26410f8a961b3c00a80b30c6a089c1fc9299014213d41df810e80ff004c7fe803706a6350c0d3823300fd043e1138853021e226c0e781110415073e34f9122821f08045eb40c18fce11d200ac0150182043a0d3c01317ee306c5bd8b1f0d360bbc2af8b0e806f004c5808a83152e1b243148036819f033c022410f802a21946cc40c1835a027432d4015839e043c22281a7002a4aec31a86570946030200ac215002908d63568238842b02cc093c12715f62d8410b8bda802b069c00a810f01d2111c27a81cf042a50441c585f0842b069c31a8015021e03a422384f5039e127c2f8821506f21a0c346838f22fa1b14a8c832e842b203c105c52d0cad069e087856901d1043e00a81cf0a96043c25180eb0356069c3f18540839f18d42a581ce821f02cc2a584a1094617c4105821503e23c541b48367021e09043598234821f043c126c013047b0d4c44e9120842b0054367854b0c6a02cc9e186f317ba0d4c009889d1d19082e367854b0c6a3c54105867b06d21bca105c6350166128c24c854b093e17c41058215068a08f411ac235069908f611e818c846b139c63142158166127c1058013042a08e41974215842a0e3c8be421584722272105c6ad0d6a074e1a9832f002622748be41cf802e3c8c3ca41a7835648540d341c9a72615cc69a40158166) (q (ReplayFast.packedGroup 6 0x1467318aa9227a453c163841904be2cea010c00909f213fc0f783591cc2397402886a7004209f430280130ffa22345304051801213ec27c84ff06b207bc8428071209e01448a580b1276e2032058c35903de50b48a3845700260c8c5204051801213ec8d8842f09f213fc1ac81ef0a921a9c010845b078a2204387878f00a202143028a6314be2904315823a80e309c4038408980263372038c00906be13e427d800909fe03ec0f7873b00e2004c43940718b260404179406fa7b60afa02dc39100e101260048012804b22940db890e801313ec27f86a109661ad405a80250012012427e805b065e019610884b080b7072c40440498492012435086b5001212cc102802508be08aa024c4ff0012009435a84b30d0a1b6c024805b0c8e01bca8884da80b7002427f84b30db6009410880a500b6544419a950b09b5016e00484ff09661b6c02480b5004a016c017821100621b3c34286d90da21ad400185ed1daa54046b882bb09f2136c235866500be1ee202dc4b300ca01bc27c805a80df1b3c34286b501ba3acc0528647066a0ce419d40658db61a1435a84b309f2136c02d95110c8d016e36786b528be4ab47d493550f72084402f404980f21b6c36784ff00120c6c25983fb081a103c924945f009213e426d8fa925aa13ac1908211262e156c38480a50c2e145c19a847b022a0cfc2bd861305520acc7ef85c926b64c62024c4b300121b6c22f802507e6517c367924909fe0844052833508de0cfa004c4ff09f618dc01284fd00122de427c80491ee600840f780850ffa349c11e835b228e453c2d391208093134c00182bd009202d401284fd0d6a12cc350805b057e4ad402b80650dae06243184065a8821bca02dc003004a1a8402d92b508d6019437980a50c260cd404640658092009402b80b509661a8436b8e6708de0fca02dc0490d42016c0018aa880b7204434293cd0ca2508a029c6b502d22144034834c8093002401280b50d6a12cc35080530c7a3dcc11780491c86167c770846f10210126004802509fa0122029c003016a002427c802509fa1ad425986a10c6e016c26d86db00a6390c05c801d077a4edc20080890415016e004802509fa02d402d8049865e012202dc6b50d421f6c7214053810a3372024c00309661b6436d84b109b6014404440098c6e009427e80b5000612cc35080090092006c00e80532916034c3f8859f00b61784032405b8092006c001805329160afc408827300120af435a87b901961132024c003057a012402d806f09aa1ad425986a1004a4a14019800315520622037c0b50092390c00484fd00cb0d6ca67405b816a0124721800900061a8426a86f300b61b0ca67405b8006012405a8e430b3600c42d740498012000c04484d709f20c6c2b185cd0ab60124032805b074a4e3419085170fee045439986fd03f207ec2bd93cd0b85016e36784b300b601bc919808d09123ea2037c0a50d9e1ad425984f709d249240468e87066a184c2e4405b8ab6029436786b50636170402d84f72492023419a92d50af6184c28b81f90b920b14489405b8d9e1a1435a84e32466023419a8fb90bd90026004805b01ad017e052937d0119002627c816b00060af401284fd00be00243f5801b00a601345bc948b057e4afc9a7837f066e2e8403780850ffa205c0bf8c7280df15442d5405f8a92139c0ab87b0804b13fc0378011016a03fc72185970b3212cc0e7863b09fa1ad400186a102c251740b4815f0a9a15442a481eb01aa05ec0d182210b5e0a5c012805303d1009600180b501fe390c2cc84b3039e517427e85970d421ad40b0816902be15342a880d502f60a5c11081a302d618ec01284eb00be02c40f6859310e5035606a80e30955057e35086b5016a12cc07f81cf02c205a4721863b0006057c26d81af057a068a0afc0ff0d421ad405a84b3039e05840b48e430b32517409ec13d00b2093207fc4ff09f61a1418184fd2546510206bc14b027902e62cf8809003603fa05ac68d01722cf427e84fb01ae02e41858309060e02d206bc4ff017204141858307059206d406b8309045601543e9839a81af0c1c05c8309000612cc0af84db0c6e035a0afc4ff060e02e416484f9010a063c082830900061bb4a4582bd256a057c1ad817f8b2629fc195415f8dda13e418483070d121ad400184b30d420c7453f8c38816b02d427f813d1ee502e60af8309061605fc04d80330d12068c0e583d7060e000c3bb80b8847b2234696417f8612057c183800309ae1c640bf87c5045e22bc37d417f8006057c27f84fd06120c2c38783070d1a1ad42988719047a08ac18583070d12000c0d180df06b6215c0bf423d86123cea0afc309060e000c02e823c816b000c259863d016a057c02c948a820b13e427f81ee81134ad4082808883d302140f7835b008a451c8908fab2296413c127845715a9063e6608a39174e09e4619418989f613f400c81e909fe4a8c27c81ef215a1a840fa835b031e451c2c9914f031244820f4c169061600bc00c8027005a000c350814b0772214442e84ff09fa0d6c0fa81e91c1a0db420243b9805a50b431e831c85970b2c5d441a983524212172c14b005e0064013802d0d3e16d442e41f582d20c2c01686b503ea228201ac0351575052e0a582e4831f12fc1858813014a17820a5c301061600b4013802f097e) (ReplayFast.packedGroup 6 0x13ac0488187016a206408340b588fe11ec2758587020d00de6e18ed7050e3bb2018c2e302fa09ec00d8031254200dc13140918506470404884cf000e0a048bc4091a3820a0c8da8623050a02fc8bc405589d6471402a80190242048c2768f3700f20a0c348872b23720a1c3ff906880ab13ac8e280b500f213ac8e28f3709c213b404891b9050e0a14834918101360154169409189d602448af40b5806201e4275828309c213b405a88c3237102d600e8f3705060a1c1429069230202ec1c3883c812307543b64081800213ac000808105061554241847f021e001c83591bb050e0a2c8e4848308fe461445391e70ca647cc20d8091272e17ba048c4770896127c0698aca81031554241847f00f2043c0408477050613ac8ef80912542112c00a80b504fd0246018802f078209ec07580c8810313ac7a0400180f211ec23f848308ee0a0c00090fd21ee10841dd8091247e137c00388a724924f24714828311d200543ea9045044e4352000c001050615541d3847b0ca243a487d825f0229000623f800101021944873408185060432000c7850aaa108426f80010b0e042c1d6864924921d0c29f400180f200042ef85db0b82432401c80790506040470190bd0102055c85f4081818e0a0c99792ff0e22020420d90c5017640dc32882872181040612b825f0ca2435a000c5d50bb60eec05082830002384483a811d2a0e137c2be81570f4100061dd8421027217d4328907302be0004080846905e5057e1418287052241c4267906e8273137c2ea85db07760284141950702721a8408e857d0ca20ab40abc2e3266904e61419507032210841dd8139279254ac0af815705c61e4413d415f90423a720abc651055904e623294be821f13ac0874115822a410c05d90f1084243ec20d8aca822b0a0c148828721a6133c871410d821a4384267800721a20a44820410d85060a1c142904121a202fe02a80be820f0a0c395913722be4504143925b08d2414a06bd44b02420d7406440d388fe120c23b947d2856034c12b92bb21b613ac8d540d3a1fe13ac8f940b983b6047c06440b5841e0834a2540998d624b1204bcfdb2022174480b40958a9610ea049c4891069024623d847f21fa38cc87b406d8be6163a035c35b028207bc0d4402980d602440148963016a004c0058071118a01b40494029812201ac05a800b005202e2048c06b016a002c04a80911c39025603580b5002601c44628093016a002c35f88250fb21e4c04a80991b22261c00a80d6812700244bc406b937202d4005806b012309dc403406b816a004c08389b300d6269c05a80130d66002c04c8093012e1a7c2ca93050f0e034c36883070122113c8de88c120d9034e05a800b0132025c97788912379024636786330b2a022c47493050d3e02d400986b30016024404c8097060e20541ce881d040246f2035c0b50026041c4d980950132025c035865f0cd619b41a488250f061e4c3ec89a7260a084c29783650626238c00a88cc80d702d400981071366026404b86210c7e269c31a80b5002602442ca930511d2034c045806b0755041e05a86a5069220943a78da6820b084c09c40ff86c2072206bcbe1216e249205cd3511c5e387205ac0b50172215406b812f11a1035e05a80d7126a221405c8855137a025404981c10ea21cfc2888bd11265035e05a89bd01ae141c49940d7816a025404980b910aa04c40e087510e7e2f4444240b9816a02e427f8106817302d446880b91206041445a80d70ea102e64de834f1c8226f205ac105016a22a405a81051b4e1d443a9925f0e7e1e9c05c884b0746131443a40b9820a02d44de86f501720e5445640b9820a02d46d3875124be26f4a6b8515117902d604a8093037e1d4492f80b9016a21fc4de887b29ae3d3c4478515108d02e604a8093037e1d4c3d3939a816b02e410989bd020a025c37a80b51c82013c31993050fa236641a781ef0b320c0413e8bd7031a094443d89d5025e420205ac0b9016a087410b8898817302e4049809710f60bbc07f40b597c221ec47582ef016902e60828095012604341138115017204bc0dd4115937a041404c80930a2a0d3c9f6851b1d1e45ec82e8e3308d64dc42ae894305a23342086c10d137a02541778e41009e0d3c44b89d5025e4c2a086c093012e03fe14c80ff0ee9041e04a809311a2371449a4105820a025404c8093132204344bf8d910fbe1d54083410d89fa26f2082c8fb137a1bd4082892d06f626f434e8da7021a0a7c3a8897f1b9a497c3e781370a9637d44b383c70a0e255a086c29f2a1d041e6e288fa820b369c3a69367216e23ea07fc7531b4d035e92f8b97110902fe23480be81ab07943b840d3917e0c8205cc86d10ce024c04b8e1d0ee6178a05ac6290126025c10c8e1d0ee60a72058c5a1044d01c600980050c5a12e40388219000a084c042922b0d961b345488015151101c600980050c5a1612028c25d17a5010e0ec8bd2804304140048353004213ec0048043011213ec214914709f2121425581071f56106c8a7404380e2008427d800900060a0c021914909f20bcc086941f020e18dc89e82bf228a3eac16380590902451c0c2914e8087452c038904f004213ec0048003050602c40288043266502c673180030bed01469db8a7f072e451411b83fb0d423eac02884d9228e164c22b80131955)))) (q (q (ReplayFast.packedGroup 6 0x11a424f8b211e2a1c9c0ce804700a7087c412882d0f061ed42b78366808f350c1148b0504a6058409185d1091d00be00b846100260e441238353005e5154022808f096e124c2088047160a182403f401180060042017c0130151004631d868d01162cf4347801708c2013c008809d004e00ac05080df01c60c442b580091afa0a3c1f840118c761a342dc821301162cf400b804f0022142c0178353070a002441b88b10e72063c2dd80570c12198c02940578ace014e0bf879c805f0044285863b0d1a022c59e85b90d12005c230804f0a1200bc1888241034605140b2873900a60d0c0f292e30251014e216819b0306148407e402f8616004c1c884e3095a091c0474011802e00bc1ad804b021200440aa811b0242004c1c89455014e29ba025c35b002e013c0f780910026016a017c63b0d1a022c59e86830d12013c37a8de90a0e1b141a886fb106e0cc43a382cf05ee511200bc461009e1a7c1bd8017009600bc341868d060e0c3c59e835102120f6c71f851c805f00bc1bd8ff300961a7c0278461002e1b4431d830d10be12243a0856b0c120b5c00a84bb0fd24f3c2a18e2b035a0d6c084813d0ff221bc4ea84e70c09012e017867d00961a7c230837b002e014c346859510bd014e1bd84610c7616e41868ef1048a2f747fe4017813e005c01580e10f8605e2025c02f00a6142c31d84e30a12066404c92830026350c067826f06ba50ec24b80f1009609d2029c50b005e118431d805709ca138c27384dd0a1213fc04c80bd03220d4c33a8307019649b406085bf05260bdc3048567019a014c12081b11af202aa029c30724da014c92b8811014601a2066c00b02c23372060c69f08c218ec18386d10cea21342cb838b005e013c11082a70b9e1f8a05ec37b10fa21bc0cd8223066649947b540578a1600bc368863b09ca139c27f80570202064438e80131609015e01784e70336015c04f850b0da2118431d869f06a60c1c42680530b2e090411082b11609015e285863b06a60c1c582821f105e0e8455e402f8da2118431d869f005e19d4183884d0b2e165402b822126aa02f42848b20817b07d42838b2080af11841bd869f0c7600bc18386d10cea21342ca885f0b2e1a2c0278009030216fc1e2805705ee04e405e83eb02d20304709942903e6069402789d529e20ff45e98aef159e189c1b440c183022c8205ec63b005e060433a869f08c20c1c368884d0b2a165c3bd80b996424d5202bc63b0b7e16542cb82bf1642015c9aa877a805f0dec230802f1d06091c8a1830c805f004c1bd84610c7600bc9828181231e16fc345868d0cfe165c05c8139164213dc3bf850b030e21f458240b986f60adc15f8b2104e6015c27b883f0e1500be009863b017209a4186802f01b603ac1398275017a165c1a58d79167902f6134822300260dec368863b0d3e1a8c11086e1022e02f408f81190dea102430e8353093e1c9c05a402f802602e4134830d01d218ec060815305521b8c37a83531a8600bc32780cf08422c82017c3530026350c111804f0c7600bc2cb94a1069612f40848b3d116214f40678f8f019a0d74a1d81f102c50306134830d04460dec230804f0c761a7c3b481790d1e1a0c346830f29420d2c59e810911620b3c27b80c1107e4e441ba40b984460dec36884610d3e0bd415087690d1e1a0c3468b3d032605e41d984f7107e0dd405c94670a16350c32880ce82f31da4346868302f21cd20c9c37b0e8e0c340bcc1790dc1063e17b873b05750336017834b276e06c2060d35d049502a66a182131ffa0d4c02280a9019a2fb45fe80c11835062667f86271a8904a694d8128819b08cc17e8abb292a2ac2054cb7b04662a5a034c37f06f602a40ce8069079e0bb40c486bf104a1d3c0668407038106260df87510ea61f3c3d3839f191a0a9479c8c9482ff087c41787a9105a1ed441287d90f9a1e0c3a78115006e50cc0bf8bd317362e3447c81a10bd505fe396871e82fb1f044354107800a041a0bdc6f5046905ae33881c482d305f40b58825043e1e8c1838675191a0e7c1bf843104e60e8c1768d1b009e0dec3688169035605ea0bec16b0f4632346de92be82f718eca948193059d05aea078d1919ce189c3af869b178105a61bd86d12a52013c2a94161801617e46a1415fa7fa195a0abc0d92856512209cc705053616fa091d1a306ae3f6a08ec841186d045610f8825021f1a545d0875e821b01c45ad410785d61974334935882031a7c193403b8bb22c82014c02900750036014800c81af00a439740c780521ef205fc029267d02d6302819b14dd0246004851c810f2f3412240818b820fec18d86d10e120d14a2f80870af60cdc2e4855b058a020428b89131d0e07dc0fe94910b85020636882311d0d01e625d81ce80ab1184319932d2a020bd432b403780aa34ac01b8507198501565e58055278e341202ac26d006f2bac01b8d2b0c021afc41287f500aa34845e5821b26a234a202acaeb006e34ac30086bf105a1ed402785771a3d00de28584fd1a0a296c5758bcb026600c439e8bd0806304cc1514007800e0a2c1488eca800f3a141438e8880030004040865109da11fc23b847b00aa13ac14180910062001c01b8079016a13842eb40b588ee01e423f847b00aa13ac04882830062001c01b80b50bd2035a05ac55508fe11ec02a864503b6) (q (ReplayFast.packedGroup 6 0xfbc250812d0766425c23784651036006c01f86eb004e119c374853d0cf601fc43b827f000e021c28e816f08a636a473c825f0bc900360008057010e0224006841b00fe39e2006c07f1cd1000604480870842000437c828d1ce9000601f86e70dbe195c2138421094a129c20986f902920234045806301f2000423f800d1e5e3c7c49181d1058e01a2006c47f04be003478989230882353a006c47f01f20744163800c800303e40318f251e7a3c5c6a781d1058e1c540c28001017d023619b951b08e5022ea708e588113397c14686f90842015c04388930df21084043803f0dd21a7c37586df0d421b9c7088ee51e02221c1d983ef212e36ec21184531d1a0dbc12c829102e1021e04386f91af6108403f8d62810f0a346b1407580ea364a037c03f0d3e1bac37381ff00dd001e01f80071b6e36b41428db28103042c30840438d3a1a4c6a480b50ae604ac021407f8d3a1a842c3922e80f300fc07c80f51b6d01be18e822680bb017401f869f0dd61a843738227039635541fb846f00dd01ce039823900eb01d44198d8880eb105420c8d8280db19ec375869d1df63c247f9805a80d31eec06b405b8026515201fc05b007e1a741a9869f044e049c746405b8ce619ec34e805b05b60b64a3d405b807e499c34f8227024e393202bc05b09fa015a02dc05b00d233440368057029a2ea465c93ed19b628e4312839280db015c0bb805b99ae015c02d8ba90d36336c0a686250eb61e640368aca80d3007402b405b803a334202bccdd00b6015c16f405b99ba016c34a814d0112087c412875f19b618a459b405b80b6334401282cb00bf13fc048405b99ba015e34a814d0026087c41288270e06130c3128be10b52002465a40558026014e10f85291049012e68594c118b9011e10f88250d2a1d7c36986c9020e2f82022c6cd0cd21b2484e82f10629009e84b80c2803b009c37a863302f60e5428387f9008a0074075815f00960d7200ec045003a05ec0138633068e013c34f8055002a152c09f846d0bba1664023404582f61bd428380270c660d1c0278157008a015477386cf034e24140294055803a013c90940538dea013c31984ab0fde51aa00ec02700a61bd402786331dce51f40bd83950d5e39041a385070ff2007402a805716424d5402d877b0fde0fac02f833d1595017e0bd86f50c66009c3578507003a014c77383951c820d1c3fc947d00aa015c590805b009e13f4572815f05821a2c7078337029250ac9a786b70b42017c51c8383234e01e403f80d300d2018c03a80c680ff0e0404b407983a205ac8ac406990020dac1aa405f82f61bd431980270d5e141c00e80531dce0e5472083470ff251f402a805716424d5402d877b009e1fbc1f5942b269e082a02dc053004e3b9c31986f502f60e5435785070ff20074a3e8e41068e0154854869f28960d3416d93fc80af1a7c2ca85e901020dda02ac69f0672114422a833508ba517c42640538a0e18cc013850b068e1bd45a88657009e1a7c97b86c102f60114251804b016e014c2db868b0d0a0d742eb81f302fa082c565405384de122c34f846507d64a249aa945906ba192c3bd80c9047d012e0138633068e1a7c90d93050b2a02ec23283eb044a14ac1bb8324808b009c319804524364c1427e9296808b18cc37a86570916013c53f864a803b007494c94a1096e527a013c4fd009619fc37a86c508c2013c0cb80270022142c0a0835104d60114111878106f21dea013c04f00961a1427e80270aa618ec0018e2a804f18ec37a800300961a1434f8095002e015464e867f0d8a0bd42ca868b0022009c39293ab0c320e3a025c17b009e39041a781ef09fa18ec2dc8141167a022c23082e500961e041bc8240809718ec59e86f5252a022c34f85070d5a0edc71392571162442c1a8801109ee50a402f80c8808b16542cb8507017100ee35b802b8056005c0128695001200ba015c02500122f8c00b802a805f521410f82b1104a084c3c1875f005e1eb45f0402f80161cb418c82f10c4e0472015d48518d606240738d1a804f0be49cb8544804b005c230802707220d4c12380450026350c0129455011e474401d85c723a6125430491bf04aa2c12013c3530026004400b84610c761a7c2ca88e9260a1ac4a52849b0116084c1c894550096542c8e791d121ca007c1108527097e049408d82fb1d92151488b90a509fe473429282a524e22f22008c01708c218ec34f8011004e037c07580ed03c607942b49399011a00ac017801328aa0d4c121804523a200ec2ca808b0a4d00ee1ae8d430b8e474a017c69f109a01842ca824480571bd4356910b09ba0e3c0e78722804f004402780270b2a52942b586cf00f1009e008801708c218ec0238027231e165c001801708c218ec0158013072206042d7835328ae023a015c0090c76005c0018461004e16fc43c948b030211bca4f40278006004400b84610c76088c023802f004e00ac04d89bf010e215c0308012805f005c008863b08c2011c01d802f2572518403040478dea1ab4362818d09ce0e3c1a692e30222195a01dc2230426000c0088555002e1184027863b0d3e00bc023842d031a091422886d701b61eac15d83b50b761cec24f85970076014c1058cdc808f013c0178213000600442aa80170c7601841bf884925364b8c08888571f5216ec3f4873b096e) (ReplayFast.packedGroup 6 0x1aa047c005016902360028a6e806b001401a408b800a350a044c0051139021e0028822810b00143fe407f800a202a03ec00501c901e600280ae80eb00141824073800a0312038c005272501be0028ce480db00145d8405f800a31fa02ac0051731014e0028bbe80a30014582404b800a2d2a024c00516b1011e0028b6880870014652403b800a33fa017c00518d5008e0028c1e8037001468d4013800a311a007c00517c500360028d4480172b7c002c043000a004c0068bd2800b008c0218047003600bc00980050d6e003c02280430026087c41687b5001615dc157400f8026087c4128783093e003c01d944f104a1e0ca608b4c8077002c4208b250c523112007c0570026087c416870d104a1e0c3e2800f02562f4427f8a1a805f004c10f88250f061a5401d876f1622003c017401b808e008c00b801b00924f1c5884049802e004c10f88250f9a005401b8f39026e260c5f0401b8046005c009821f105e1ea4002804900361df2024c013060e008c00b86d1008e087c412878305622c445d78213063204ac7218d810cfe16640d785330de221da023c013004601241588213008d0126009821f104a1a5408a875f002a5212022c4fb00bd010e02780238086004c10f882700461f7434a87970e05010e005802300923444011884117b50016009821f180e0012007c72d0426003a002c0050086004c10f88250f0601140258bd300a23174097872d020a2752025c04f0085011600280430026087c4128783009e012c5e940058086004c002804f17a60abc021804f00262f4c10f88250f0601140428213063204bc27f89d4808b006c021c02315da2a54009821f104a1e0c0218aad29824e8456d812f0a1e2742021c02315da2ae4021854f152a004c10f88250e9e001402e801514fa213c03789d10a1e210456d404380462a54009821f104a2b442608af6801f003c1584023802601c40098045000a087c41287f50086084c9a8802319c600140ac87c8808b087c4128043042600143fa935117c2001410f8825042605642d44043810a008e34a8013000a087c41287cd00a6015c011806d002a00dc86180430c4a3462021d21d281e1d7a011c0550086004c10f88250f06008c00480450b523462038c009004501b6024802280a7142425084fb0d6e010c009800506b61e940f781410c4a27cc84240438026014c5f040238046043402186250c5a2d9a021c06d00860df4009821f104a043c367805a80db004c10f88250f061fd4002808504260564036862b0b5a16cc33683cd062601d485d8b0c80db004c00280850426056410f88250f061fd4021806d0b5a19b418990bb161501b63168b310f3d010e0218013043e20b43da882500e21a54144857716ad010e27c8043006e1b2c009821f104a1f3403685a10d2a01cc3af8661087a0ec2039c043006e114c3658013043e209403690bb0026087c41787a9104a1e0c3a7818b083e32345868319043601cc1cf404380260c1c0368043291216340ce84f9002a004c10f88250e9e1fd400285a1010a084c2d68661076204c40de40758792143402b407382e60e8a036c4ff01620214009806d043e20943e68071162a0aac5a6406f825e074a036c015006d01a68ec91d70a4a4462031c3410a3100060008aa880c300042e9405d8002190a02dc00103cd010e00085dc807f0004473403d8002162a01cc0010d2100a62a58036804f0f2c02b401f902e06e49f7401b802e03fc31980d107ce1f1409d87e4801f002c85c8894801b301c10f4007838e0006003807d0001001e0ae8001801a001c000803f0dd21b7c3738657091212942538026801b003400f867b0d3a018400d400d8cf6003437583730ce6007c00084e7069a016a006c001001a001c2808996801b003404e8007000200fc36f86e70cae129c1718092801b00040ef800d0cee19cc00f85e90dd21a7c33d86eb0cf201740888371001e00e401f86eb0dce35a415b8028801f003c2138006807342b419482cc801f00040ef86eb0cf6003433b8673003e17a402e811106e200e401f869d09ce0d340078eed1dea3aac2e58214801f003400f80f900863ae475a8ec31d7a097c0074039807200f40a38df28087001c25280010a12139c24f84130aaa1a7c15c8283167e20e400993630085017601f86df0dce195a00fc01f000e129425380010912155401f86e90dbe1b9c284865705ce009c3b8883900d9016e34e805a803f00fc37386df0cae001c25284a700021224374867b05ce009c00f809f040e024c390401f80020b9c01f869f0dd61a74373806f056e017400f8005075e2274726405d9d4600a634f8126804f0ba406a401b86a63bea003c007001a015c03a869f0d42001c013801b118e00fc6bb8d6904b6364a013c69f0d4211bc1f7401b8d421a7c1f78453000e231c6a9803f1aee1bac3738d69057e03dc16282c31ade1ca46b9400d89c60002003c00109c6001c02b869f0d420fbc039400780ae01cc2298001007e1a7c34e86a1000e3bb42bc846f0a3a370c0b7800d0bca0a0c148822d1d2d003601f8eed04b2017474b400789421a74350869f0dce1ba42c48057083214740b7800109ce00fc36f84a308ca11bc03c86571dea38947a4857508f23c7c16381cd0052017475140018002022401f807f1cb20004350869f001a022433c86730d3a))) (q (ReplayFast.packedGroup 6 0x4dc0f7909100060ff42198a6500aa001a001ca5d00322bb2000c009000a004c0068137003a305c132803d005200040018796800b00240098017001a009c00f8021026e00140ca402186c6003409b880305fa008400a8a9e804300240a09090803f009c02f819e803301a4003400d801a00245e9801900222a3c005800f152a009c03193e08033003c5ed800b0012017c5f0801906c500763338b44803701548484019804e004a00ac01b0029005e00a800d032d005600c8017002900069e1800080370d3c00040198d5a000200bc6f5000100563628000800b169400240138026003c68840138002004c2818d0a802700042b680130dea141c5e08ae1072a086c0f781410412294483e80690105004e2b6801103de05041a88209210900462858000801f0074000400d8a060002005c5070001001e099803102e900162d18bbc80030024021800b000201d446e800f0c6e001438186d524be001c009831900060b72003c005001e00548ea4005800e00143178046800b001401d40078056001600380050c4a0032003c04f00d600cc00b801b005e003c09b800f05fe00cc0088025096e013c16a8c13007e0f14a1888e9164100060008019008a001a00cc04100b9001e0038017000a003431280710046003a003c043002e0014006862500e21a5c00f4001802e0014006862500e21a5c016819d000200549f740018da20dec003805b0001001e0038021060e10c4130802d033a005c002800d0c4a01c434b837b0da200dc36a8755001e00642fb8044803300640de40378c4a1962010c017000a0034038800f001200543128020805b002400b8005001a1894003800f06f60dcc17d869700e21b543c580150629008e00a8020803f005400f4021a63a008a005c00f004200b4038800b00670034314804680171a6c0048763216a22243d7866f0426002c07984ca805b02240388079111100860048014803304dc03740158096006a004c4fd09f6005402884fd09fe13e40048686802b18cc00c87c509f213ec27e80090966528400a84ff1b3223a497884db00421a3433f86e30de203bc06e80ed16421daca2480670f72519c7b5839706b2053a00ac4fb09fa13e400484ff002a0fb49518076802b00cc27e84ff09a613ec00c87c509f2002425984ed02da00b40908037002a050c0238a7f00f609ec1ac9486806f13440308064806713fc1f68633294213e427d84fd001212cc06f80ed006e13b40f0816728be1dec01987d1040600e201bc0d90d5201da010ca7f0fde192c3f4401989f613f400484ff09ae18cca50804f11d22c841ac81ef228e452402b82371f550026010801d0042012427c84ff0012013402c8019004201240048059075100660f783ed0c6623a41ad91471f5602cc02b91488013008402483ed0966136c01b84ff09f21f1427d800903de00649db8d5f29ee0e6a024c4ff011a01f427f804909f207bc18b404980421ad400484b31b46046c0a580490b2a360445140499b4613fc0fa402189fa014c2a8800900e62de40028009006e1b2c2a687630f6a00842bb8048804300dc365870324be13fc0468551004201b403f940480431b2c056802108c5014e27e800f16f2020400284b30c5a08742d8805281030024023402189f60082009c1370025014e0388702806b00d429d404b826e003a005c0530096085c005407f825e01b203ec12f001d01ee27e806080ef07bc1ac84d7011d0186213806100a3001402f805080c30144027806129920f9c53f93b7260a4a5403b831f026a237c4358651083a179a030c4fd01160144043806107c60012035c50900d5015e20b805680d301ec02b40618bf2015a02fc5ff00ad015620d8056806f152401b40418a8e00da01fc4bb006d00f63678036804b007401240358b421322015c02b010900861e48056802b00740154007802a001c0008015002e008200ac37b0c6e005401e82b705da00d41bf800d002e021402a403d806a0dfc109800d002e0214364800511ba00fc30d8040806b127c02b800700c10056003837f001a1b2401e8015006e017c00b88dd000a189402084af00d2015c01a8e4480d3127c01e405f89f6017c02b403d802e021401e82ed001a0dfc02ac6c916f200fc002870324161f3c02a82670042323201ac0050bfe00d201ec00d06da098400b8005007a00dc0d9896f0c7e10bc3f48f14807b00f400b808516f20014006826106fe1b24431803e807b001c01e805700c30dfc02fc015006e00343648017000200145bc86250e061f3c5bc80052186010640b8c8c807f205c02f403d893e003400b80050b2218945bc836d05c2027c130800d0d920dfc1968e0b0c7e1fa425387e30082205c03f40078c6e0dec03080370da217dc37b8007009e00f401f80ed071a07840ee81e506a6020403e806902a219041c4808e80fb140403e40818c6e0dec03086f7000e4eea01fc37b00ba11c41cb83070e0d00f60eb803d010200fc7604081807a075c971403d82b600f203bc04f24e500f601e81d724e500f601e8103094a12742508081022603ec15a403d8c6e0294001803c807f1bdc2c0803e808b000402280208003011400680050c4a2de436486d50eb61e6403b8001052a072203bc75501461cec7b9812b038500062a8837b0da218dc22c800100ed01160228024800b001469f406b800a) (q (ReplayFast.packedGroup 1 0xe0048011028227bc000801300060024008814113de00041f780172111000e004800d006a001c00b801a800312840048001002a05040028013001a) (ReplayFast.packedGroup 0 0x2c00780110012000c00083ef001a050400980270012004c09b83992111)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38233 : (runProg 6 (evenMask 217) (s38233,get4 s38233 0) p38233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h63 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R Z6847 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4803,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5465,Z1788,Z1788⟩,⟨Z2686,Z6172,Z2686,Z2686⟩⟩,⟨⟨Z164,(R Z4134 u84 84),(R Z7070 u16 16),Z164⟩,⟨(R Z1075 u117 117),(R (R Z5069 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6350,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4316,(R Z7293 u16 16),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1244 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5761,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3322,(R Z6538 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z579 108),Z4628,Z7546,(R u108 Z579 108)⟩,⟨Z1554,(R Z5328 u90 90),Z1554,Z1554⟩,⟨(R u108 Z2493 108),Z5996,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3563,(R Z6749 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,Z6888,(R u65 Z25 65)⟩,⟨Z897,(R Z4830 u96 96),Z897,Z897⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5511 u96 96),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2745,Z6222,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7116 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5648 u96 96) u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6392,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4404,(R (R Z7401 u16 16) u28 28),(R u65 Z427 65)⟩,⟨Z1355,Z5223,Z1355,Z1355⟩,⟨Z2306,(R (R Z5827 u63 63) u127 127),Z2306,Z2306⟩,⟨Z3375,(R Z6596 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z609 14),(R Z4680 u117 117),(R Z7603 u116 116),(R u14 Z609 14)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5357 u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2560,Z6032,Z2560,Z2560⟩,⟨Z3614,Z6776,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z6910,(R u1 Z41 1)⟩,⟨Z961,Z4857,Z961,Z961⟩,⟨Z1895,Z5544,Z1895,Z1895⟩,⟨(R Z2848 u56 56),Z6264,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4232,(R Z7191 u16 16),(R u7 Z302 7)⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5685,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3107 108),Z6440,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4474,(R Z7437 u16 16),(R (R Z489 u78 78) u90 90)⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨Z2345,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2345,Z2345⟩,⟨Z3437,Z6650,Z3437,Z3437⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4752 u84 84) u90 90),(R Z7690 u28 28),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6070,Z2613,Z2613⟩,⟨Z3666,(R Z6796 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z4012,(R Z6961 u28 28),Z88⟩,⟨Z1023,(R (R Z4888 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1949 u46 46),(R (R Z5576 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2940 57),(R (R Z6311 u16 16) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4276 u90 90),Z7231,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5712,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3201 126),(R Z6488 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z525,Z4536,(R (R Z7472 u16 16) u116 116),Z525⟩,⟨(R Z1469 u30 30),(R (R Z5302 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2428 107),(R Z5969 u16 16),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,(R Z6721 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),Z4778,(R (R Z7757 u28 28) u116 116),(R u71 Z748 71)⟩,⟨Z1751,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1751,Z1751⟩,⟨Z2659,(R Z6111 u16 16),Z2659,Z2659⟩,⟨Z3753,(R Z6819 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,Z6856,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4809 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R (R Z5472 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2722,Z6180,Z2722,Z2722⟩⟩,⟨⟨Z189,(R Z4142 u84 84),(R Z7074 u16 16),Z189⟩,⟨Z1080,(R (R Z5074 u84 84) u90 90),Z1080,Z1080⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5613 u96 96) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2960 121),Z6358,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4340,(R (R Z7297 u16 16) u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R Z5195 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5770 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3328,(R Z6558 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z584,(R Z4636 u117 117),(R Z7576 u116 116),Z584⟩,⟨(R Z1579 u63 63),(R Z5335 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2499 108),Z6002,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3569,Z6756,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z6892,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4837 u63 63) u96 96) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1857 104),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2781 62),Z6230,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4191 u90 90),(R (R Z7135 u28 28) u116 116),(R u14 Z262 14)⟩,⟨Z1108,(R Z5107 u84 84),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5659 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3033 57),Z6404,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,Z4416,(R Z7412 u16 16),Z436⟩,⟨Z1361,(R Z5231 u117 117),Z1361,Z1361⟩,⟨(R Z2316 u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,Z6608,Z3385,Z3385⟩⟩,⟨⟨Z638,(R (R Z4692 u63 63) u127 127),(R Z7616 u116 116),Z638⟩,⟨(R u1 Z1666 1),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,(R Z6042 u16 16),Z2579,Z2579⟩,⟨Z3619,(R Z6782 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3980 u84 84),(R Z6933 u16 16),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z4862,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R (R Z5550 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u120 Z2858 120),(R Z6288 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4248,(R (R Z7200 u16 16) u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5692 u63 63) u127 127),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6448,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,Z4494,(R (R Z7446 u16 16) u28 28),Z493⟩,⟨Z1391,(R Z5273 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z5915 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R Z6666 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4756 u84 84),Z7717,(R u7 Z719 7)⟩,⟨Z1724,(R Z5395 u90 90),Z1724,Z1724⟩,⟨Z2622,Z6080,Z2622,Z2622⟩,⟨Z3675,Z6803,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,Z7016,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R (R Z4897 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u104 Z1954 104),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2944 57),(R Z6318 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4290 u90 90),Z7242,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5170 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5728 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3205 126),Z6500,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4552 u63 63) u127 127),(R Z7499 u116 116),(R u107 Z535 107)⟩,⟨Z1479,(R (R Z5312 u63 63) u127 127),Z1479,Z1479⟩,⟨(R u107 Z2440 107),Z5974,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,Z6728,Z3519,Z3519⟩⟩,⟨⟨Z791,(R Z4787 u90 90),(R Z7817 u116 116),Z791⟩,⟨Z1756,Z5426,Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6120,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3759,Z6826,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R Z6867 u116 116),(R u1 Z17 1)⟩,⟨Z859,Z4816,Z859,Z859⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨Z2729,(R Z6194 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z194,(R Z4152 u84 84),(R (R Z7080 u16 16) u116 116),Z194⟩,⟨Z1088,(R (R Z5080 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5626 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),Z6366,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4367 u63 63) u127 127),(R (R Z7305 u16 16) u116 116),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R (R Z5204 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2282 108),(R (R Z5778 u63 63) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3351,(R Z6568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4647 u63 63) u127 127),(R Z7588 u28 28),(R u108 Z588 108)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5341 u90 90) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6765,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z6898,(R u65 Z33 65)⟩,⟨Z917,Z4843,Z917,Z917⟩,⟨Z1873,(R Z5528 u117 117),Z1873,Z1873⟩,⟨(R Z2795 u56 56),Z6238,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z285,Z4197,(R Z7156 u116 116),Z285⟩,⟨Z1119,(R Z5113 u84 84),Z1119,Z1119⟩,⟨(R u57 Z2093 57),Z5666,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4422 u96 96),(R (R Z7421 u16 16) u116 116),(R u14 Z453 14)⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨Z2322,(R (R Z5846 u63 63) u127 127),Z2322,Z2322⟩,⟨Z3422,(R Z6624 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z647 u78 78),Z4704,Z7631,(R Z647 u78 78)⟩,⟨(R u1 Z1678 1),(R Z5371 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2585,Z6052,Z2585,Z2585⟩,⟨Z3642,(R Z6786 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3988 u90 90),(R Z6937 u16 16),(R u65 Z65 65)⟩,⟨Z974,(R (R Z4867 u63 63) u127 127),Z974,Z974⟩,⟨(R Z1923 u117 117),(R Z5562 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6298 u16 16),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4263 u90 90) u96 96),Z7208,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2164 108),(R (R Z5697 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6460,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4506,(R (R Z7452 u16 16) u28 28),(R Z515 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5288 u117 117),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2391 126),(R Z5947 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,(R Z6704 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R Z4762 u84 84),(R (R Z7739 u28 28) u116 116),(R u7 Z725 7)⟩,⟨Z1735,(R Z5401 u90 90),Z1735,Z1735⟩,⟨Z2632,(R Z6096 u116 116),Z2632,Z2632⟩,⟨Z3712,(R Z6808 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,Z7041,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5057 u84 84) u90 90),Z1049,Z1049⟩,⟨(R u104 Z1965 104),(R Z5591 u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2948 57),(R Z6326 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4298 u90 90) u117 117),Z7266,(R u71 Z333 71)⟩,⟨(R Z1205 u56 56),(R Z5176 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2230 107),(R (R Z5737 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),Z6512,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z548,Z4568,Z7515,Z548⟩,⟨Z1495,(R Z5317 u90 90),Z1495,Z1495⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5980,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3525,Z6737,Z3525,Z3525⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4794 u90 90),Z7831,(R (R Z808 u78 78) u96 96)⟩,⟨Z1760,(R Z5433 u96 96),Z1760,Z1760⟩,⟨Z2669,Z6136,Z2669,Z2669⟩,⟨Z3764,Z6832,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,Z6884,(R u65 Z21 65)⟩,⟨Z877,Z4824,Z877,Z877⟩,⟨Z1828,(R (R Z5502 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2740,Z6202,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4167 u84 84),Z7096,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5636 u96 96),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6376,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4384,(R Z7354 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5212,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2286 108),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z592 108),(R Z4658 u117 117),(R Z7594 u28 28),(R u108 Z592 108)⟩,⟨(R Z1605 u127 127),(R (R Z5350 u90 90) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),Z6028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R Z6769 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z6903,(R u1 Z37 1)⟩,⟨Z942,(R (R Z4848 u63 63) u127 127),Z942,Z942⟩,⟨Z1885,Z5534,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6252,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4211,Z7179,(R Z295 u78 78)⟩,⟨Z1125,(R (R Z5121 u84 84) u96 96),Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R (R Z5671 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6422,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z470,(R Z4452 u96 96),(R Z7428 u16 16),Z470⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨Z2336,(R (R Z5856 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7667,(R u14 Z657 14)⟩,⟨(R u65 Z1695 65),(R Z5376 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),Z6060,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,(R Z6792 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,Z6947,(R u65 Z69 65)⟩,⟨Z982,Z4881,Z982,Z982⟩,⟨Z1934,Z5567,Z1934,Z1934⟩,⟨(R u57 Z2935 57),(R Z6306 u16 16),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4271 u90 90),(R Z7217 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R Z5703 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3197 126),Z6468,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4512 u63 63) u127 127),(R Z7460 u16 16),(R Z519 u43 43)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5296,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2405,Z5960,Z2405,Z2405⟩,⟨Z3491,Z6713,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z740 71),Z4769,(R Z7745 u28 28),(R u71 Z740 71)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨Z2655,Z6104,Z2655,Z2655⟩,⟨Z3735,Z6815,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4126 u84 84) u90 90),(R Z7053 u16 16),Z160⟩,⟨Z1070,(R Z5062 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5600 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R (R Z6342 u16 16) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4309 u63 63) u90 90) u127 127),Z7280,(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5181 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5746 u63 63) u127 127),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩,⟨⟨Z575,(R Z4575 u117 117),(R Z7524 u28 28),Z575⟩,⟨Z1499,(R (R Z5323 u90 90) u117 117),Z1499,Z1499⟩,⟨(R u108 (R u104 Z2485 104) 108),Z5988,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3545,Z6742,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z4799,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1764,Z1764⟩,⟨Z2676,Z6146,Z2676,Z2676⟩,⟨Z3780,(R Z6841 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,Z6849,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4805,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),Z5466,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2687 u56 56),(R Z6174 u16 16),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z165,(R Z4136 u84 84),(R Z7071 u16 16),Z165⟩,⟨Z1076,(R Z5071 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5609 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6352,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4319 u96 96),(R Z7294 u16 16),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5763,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3323,(R Z6542 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z580,Z4630,(R Z7550 u116 116),Z580⟩,⟨Z1555,(R Z5330 u90 90),Z1555,Z1555⟩,⟨(R u104 Z2495 104),Z5998,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3564,Z6752,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,Z6889,(R u65 Z26 65)⟩,⟨Z909,(R Z4832 u96 96),Z909,Z909⟩,⟨(R u104 Z1851 104),(R Z5513 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2772,Z6224,Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4182 u84 84),(R Z7126 u116 116),Z247⟩,⟨Z1104,(R (R Z5102 u84 84) u96 96),Z1104,Z1104⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R (R (R Z5649 u63 63) u96 96) u117 117) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3018,(R Z6394 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4406 u117 117),(R Z7404 u16 16),(R u65 Z428 65)⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨Z2308,(R Z5828 u117 117),Z2308,Z2308⟩,⟨Z3380,Z6600,Z3380,Z3380⟩⟩,⟨⟨Z615,Z4688,(R Z7610 u116 116),Z615⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6036,Z2572,Z2572⟩,⟨Z3615,(R Z6779 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z6911,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z4858 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5546,Z1897,Z1897⟩,⟨(R (R Z2849 u56 56) u63 63),Z6268,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4236,(R (R Z7192 u16 16) u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5132 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R (R Z5686 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3116 108),(R Z6442 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z490 u90 90),Z4475,(R (R Z7442 u16 16) u116 116),(R Z490 u90 90)⟩,⟨Z1388,(R (R Z5267 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2346,(R (R Z5868 u63 63) u127 127),Z2346,Z2346⟩,⟨Z3441,Z6652,Z3441,Z3441⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z4753 u84 84),(R (R Z7695 u28 28) u116 116),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1706,(R Z5390 u90 90),Z1706,Z1706⟩,⟨Z2617,Z6074,Z2617,Z2617⟩,⟨Z3668,Z6797,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4020,(R Z6972 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,Z4892,Z1030,Z1030⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5577 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2941 57),(R (R Z6312 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4283 u90 90),Z7232,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5165 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3202 126),Z6492,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4539 u117 117),(R (R Z7488 u16 16) u116 116),(R u107 Z526 107)⟩,⟨(R Z1470 u30 30),(R (R Z5306 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2432 107),(R Z5970 u16 16),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,Z6722,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R Z4784 u90 90),(R (R Z7768 u28 28) u116 116),(R u71 Z749 71)⟩,⟨Z1752,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1752,Z1752⟩,⟨(R Z2660 u116 116),(R Z6112 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3754,Z6820,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,Z6857,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z4812 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),Z5481,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2723,Z6184,Z2723,Z2723⟩⟩,⟨⟨(R Z190 u84 84),(R Z4144 u84 84),(R Z7075 u16 16),(R Z190 u84 84)⟩,⟨Z1082,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5615 u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2961 121),Z6360,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4352,(R Z7298 u16 16),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1277 121),(R Z5197 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z5773 u63 63) u127 127),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3333,(R Z6560 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z585 108),Z4644,(R Z7578 u28 28),(R u108 Z585 108)⟩,⟨Z1590,(R (R Z5336 u90 90) u117 117),Z1590,Z1590⟩,⟨(R u104 Z2500 104),Z6004,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3570,Z6758,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,Z6893,(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4838,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),Z5522,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2789 62),Z6232,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4192 u90 90),Z7145,(R u14 Z265 14)⟩,⟨Z1113,(R Z5108 u84 84),Z1113,Z1113⟩,⟨(R u104 Z2078 104),Z5661,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3046 121),Z6406,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R (R Z4418 u63 63) u127 127),(R (R Z7413 u16 16) u28 28),Z440⟩,⟨(R Z1363 u28 28),(R (R Z5234 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,Z6618,Z3386,Z3386⟩⟩,⟨⟨Z641,(R Z4694 u117 117),Z7617,Z641⟩,⟨(R u1 Z1672 1),(R Z5363 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z6044 u16 16),Z2581,Z2581⟩,⟨Z3620,(R (R Z6783 u16 16) u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3983,(R Z6934 u16 16),(R u65 Z62 65)⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨(R Z1920 u117 117),Z5559,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6292,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4256 u90 90),Z7203,(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z5693,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6450,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z496,Z4496,(R (R Z7447 u16 16) u28 28),Z496⟩,⟨Z1392,Z5275,Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z5918,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,(R Z6668 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R Z4757 u84 84),(R Z7734 u28 28),(R u7 Z720 7)⟩,⟨Z1726,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1726,Z1726⟩,⟨Z2623,Z6090,Z2623,Z2623⟩,⟨Z3677,(R Z6804 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4032,Z7021,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z4899 u117 117),Z1044,Z1044⟩,⟨Z1957,(R (R Z5586 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6320 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4291 u90 90),(R Z7248 u28 28),(R u71 Z330 71)⟩,⟨Z1177,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5730,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3206 126),Z6504,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4560,Z7501,(R u107 Z538 107)⟩,⟨Z1481,(R Z5313 u90 90),Z1481,Z1481⟩,⟨(R Z2451 u127 127),Z5976,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,Z6732,Z3521,Z3521⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4791 u90 90),Z7820,(R (R Z805 u78 78) u96 96)⟩,⟨Z1757,(R Z5427 u117 117),Z1757,Z1757⟩,⟨(R Z2664 u116 116),(R Z6130 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3760,(R Z6827 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,Z6868,(R u1 Z18 1)⟩,⟨Z864,Z4818,Z864,Z864⟩,⟨Z1818,(R (R Z5493 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2732,(R Z6196 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4160 u84 84),(R Z7081 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R (R Z5081 u84 84) u90 90),Z1089,Z1089⟩,⟨(R u71 Z2021 71),(R (R Z5628 u96 96) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2965,Z6368,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4368 u63 63) u127 127),Z7309,(R u1 Z392 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2283 108),(R Z5779 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩,⟨⟨Z589,(R (R Z4648 u63 63) u127 127),(R Z7589 u28 28),Z589⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5342 u90 90) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6022 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z6766,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z6899 u116 116),(R u65 Z34 65)⟩,⟨Z926,Z4844,Z926,Z926⟩,⟨Z1874,Z5530,Z1874,Z1874⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6240,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z289,Z4200,(R Z7161 u116 116),Z289⟩,⟨Z1121,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5667,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),Z6416,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z456,(R Z4423 u96 96),(R Z7422 u16 16),Z456⟩,⟨Z1370,Z5253,Z1370,Z1370⟩,⟨Z2330,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2330,Z2330⟩,⟨Z3424,Z6626,Z3424,Z3424⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4707 u63 63) u127 127),Z7637,(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2586,Z6054,Z2586,Z2586⟩,⟨Z3644,(R Z6787 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3996,(R Z6939 u16 16),(R u65 Z66 65)⟩,⟨Z976,Z4877,Z976,Z976⟩,⟨Z1924,Z5564,Z1924,Z1924⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6300 u16 16),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4264 u90 90) u96 96),Z7209,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2173 108),(R Z5698 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3181 62),Z6462,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z516 u43 43),Z4508,(R Z7453 u16 16),(R Z516 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5290,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2396 u78 78),Z5954,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3456,Z6708,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),(R Z4766 u84 84),(R Z7740 u28 28),(R u71 Z733 71)⟩,⟨Z1739,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1739,Z1739⟩,⟨Z2637,Z6098,Z2637,Z2637⟩,⟨Z3713,Z6809,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4046 u63 63) u127 127),Z7042,Z141⟩,⟨Z1051,(R Z5058 u84 84),Z1051,Z1051⟩,⟨(R u104 Z1966 104),(R Z5596 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2949 121),(R Z6328 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R (R Z4299 u90 90) u117 117),Z7272,Z334⟩,⟨(R Z1207 u56 56),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2232 107),(R Z5739 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3210 126),Z6524,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4570,Z7516,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1496,(R Z5319 u90 90),Z1496,Z1496⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z5982,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3527,(R Z6738 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4795 u90 90) u117 117),(R Z7832 u116 116),(R Z809 u96 96)⟩,⟨Z1761,(R Z5437 u96 96),Z1761,Z1761⟩,⟨Z2670,Z6138,Z2670,Z2670⟩,⟨Z3775,(R Z6837 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z6885,(R u65 Z22 65)⟩,⟨Z879,(R (R Z4825 u63 63) u127 127),Z879,Z879⟩,⟨Z1834,(R Z5504 u117 117),Z1834,Z1834⟩,⟨Z2741,Z6204,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4168 u84 84),(R Z7097 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5089 u84 84) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R (R Z5637 u63 63) u96 96) u127 127),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6378,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4390,(R (R Z7360 u28 28) u116 116),(R u65 Z421 65)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨(R u108 Z2288 108),(R (R Z5788 u63 63) u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩,⟨⟨Z593,Z4666,(R (R Z7595 u28 28) u116 116),Z593⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u121 Z2547 121),Z6029,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z6770,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z6905,(R u1 Z38 1)⟩,⟨Z943,Z4849,Z943,Z943⟩,⟨Z1888,(R Z5538 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z6254 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,Z4214,Z7185,Z296⟩,⟨Z1126,(R (R Z5125 u84 84) u96 96),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5680,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6424,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z481,(R Z4464 u96 96),(R (R Z7432 u16 16) u116 116),Z481⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨Z2339,(R Z5858 u117 117),Z2339,Z2339⟩,⟨Z3430,Z6644,Z3430,Z3430⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7672,(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5377 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),(R Z6062 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,Z6793,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,Z6948,(R u65 Z70 65)⟩,⟨Z983,(R (R Z4882 u63 63) u127 127),Z983,Z983⟩,⟨Z1943,(R Z5568 u117 117),Z1943,Z1943⟩,⟨(R u57 Z2936 57),(R Z6308 u16 16),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4272 u90 90),Z7226,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2187,Z2187⟩,⟨(R u126 Z3198 126),Z6470,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z520,Z4515,(R Z7461 u16 16),Z520⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5297 u63 63) u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2423 u43 43),Z5962,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,Z6714,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R Z4771 u96 96),(R (R Z7746 u28 28) u116 116),(R u71 Z742 71)⟩,⟨Z1746,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1746,Z1746⟩,⟨Z2656,Z6106,Z2656,Z2656⟩,⟨Z3738,(R Z6816 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4127 u84 84) u90 90),Z7062,Z161⟩,⟨(R Z1072 u117 117),(R Z5065 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5601 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R (R Z6344 u16 16) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7281 u116 116),(R u71 Z361 71)⟩,⟨Z1235,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5748 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3318,(R Z6534 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z576 108),(R Z4576 u117 117),(R Z7525 u28 28),(R u108 Z576 108)⟩,⟨(R u126 Z1535 126),(R Z5325 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2487 108),(R Z5990 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3546,Z6745,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z4800 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z5453 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2680,Z6158,Z2680,Z2680⟩,⟨Z3782,(R Z6842 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,Z6850,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4807,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z5467,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2691 u56 56),(R Z6176 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z166,(R (R Z4139 u84 84) u96 96),(R (R Z7072 u16 16) u28 28),Z166⟩,⟨Z1077,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5610 u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2958 121),Z6354,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4320 u96 96),(R Z7295 u16 16),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z5767 u63 63) u127 127),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3325,(R Z6546 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z581 108),Z4632,Z7551,(R u108 Z581 108)⟩,⟨Z1574,(R Z5333 u90 90),Z1574,Z1574⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6000,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3566,(R Z6754 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,Z6890,(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4834 u96 96) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1853 108),(R Z5514 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2777 62),(R Z6226 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z259,(R Z4184 u84 84),(R Z7128 u28 28),Z259⟩,⟨Z1105,(R Z5103 u84 84),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R (R Z5652 u63 63) u96 96) u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3020 57),Z6398,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4407 u117 117),(R (R Z7409 u16 16) u116 116),(R u65 Z430 65)⟩,⟨Z1359,Z5225,Z1359,Z1359⟩,⟨Z2310,(R (R Z5831 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4690 u63 63) u127 127),Z7612,Z625⟩,⟨Z1659,(R (R Z5359 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2573,Z6038,Z2573,Z2573⟩,⟨Z3616,(R Z6780 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,Z6916,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4860,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z5547 u117 117),Z1899,Z1899⟩,⟨(R (R Z2850 u56 56) u63 63),Z6272,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4239 u117 117),(R Z7194 u16 16),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5133 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨(R Z3119 u116 116),(R Z6444 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4484,(R (R Z7444 u16 16) u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1389,Z5270,Z1389,Z1389⟩,⟨Z2347,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2347,Z2347⟩,⟨Z3443,Z6662,Z3443,Z3443⟩⟩,⟨⟨Z705,(R Z4754 u84 84),Z7712,Z705⟩,⟨Z1712,(R Z5391 u90 90),Z1712,Z1712⟩,⟨Z2619,Z6076,Z2619,Z2619⟩,⟨Z3670,Z6799,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R Z6994 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z4893 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u104 Z1951 104),(R (R Z5580 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2942 57),(R Z6314 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4284 u90 90),Z7237,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5167 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5715,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3203 126),(R Z6494 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4548,Z7490,(R u107 Z529 107)⟩,⟨(R Z1472 u30 30),(R Z5308 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2434 107),(R Z5971 u16 16),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,Z6724,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),(R Z4785 u90 90),(R Z7780 u116 116),(R u71 Z751 71)⟩,⟨Z1754,Z5421,Z1754,Z1754⟩,⟨(R Z2661 u116 116),Z6114,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3755,Z6822,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,Z6863,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4813 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5483,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2725,Z6188,Z2725,Z2725⟩⟩,⟨⟨(R Z191 u84 84),(R Z4150 u84 84),(R Z7076 u16 16),(R Z191 u84 84)⟩,⟨Z1083,(R (R Z5076 u84 84) u90 90),Z1083,Z1083⟩,⟨(R u71 Z2016 71),(R (R (R Z5616 u63 63) u96 96) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z6362 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4356 u117 117),(R Z7300 u16 16),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1279 121),(R Z5198 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2279 108),(R Z5775 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3337,(R (R Z6562 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z586,(R (R Z4645 u63 63) u127 127),Z7581,Z586⟩,⟨Z1591,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3572,Z6761,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z6894,(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z4839,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5524,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u62 Z2790 62),(R Z6234 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u14 Z267 14),Z4195,(R Z7150 u116 116),(R u14 Z267 14)⟩,⟨Z1114,(R Z5109 u84 84),Z1114,Z1114⟩,⟨Z2083,(R (R Z5662 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6408,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4419 u63 63) u127 127),(R Z7415 u16 16),(R u14 Z446 14)⟩,⟨(R Z1364 u28 28),(R Z5245 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u46 46),Z5841,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3388,Z6620,Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z4696 u117 117),Z7622,Z644⟩,⟨(R u1 Z1674 1),(R Z5367 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2582,Z6046,Z2582,Z2582⟩,⟨Z3632,(R Z6784 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R Z6935 u16 16),(R u65 Z63 65)⟩,⟨Z971,(R Z4864 u117 117),Z971,Z971⟩,⟨(R Z1921 u117 117),Z5560,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6294 u16 16),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4259 u90 90),Z7204,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5138 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5694 u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6452,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z499,(R Z4498 u117 117),(R (R Z7450 u16 16) u28 28),Z499⟩,⟨Z1393,(R (R Z5276 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z5930,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z6670,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R Z4758 u84 84),(R Z7735 u28 28),(R u7 Z722 7)⟩,⟨Z1729,(R Z5397 u90 90),Z1729,Z1729⟩,⟨Z2626,Z6092,Z2626,Z2626⟩,⟨Z3708,Z6806,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4035 u117 117),(R Z7025 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R (R Z4900 u63 63) u117 117) u127 127),Z1046,Z1046⟩,⟨(R u104 Z1961 104),(R Z5588 u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2946 57),(R Z6322 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4292 u90 90),(R (R Z7255 u28 28) u116 116),(R u71 Z331 71)⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5731 u63 63) u127 127),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3207 126),Z6506,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z540,Z4562,(R Z7512 u28 28),Z540⟩,⟨Z1487,(R (R Z5314 u90 90) u96 96),Z1487,Z1487⟩,⟨Z2454,Z5977,Z2454,Z2454⟩,⟨Z3522,(R Z6733 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R Z806 u78 78),(R Z4792 u90 90),Z7822,(R Z806 u78 78)⟩,⟨Z1758,Z5429,Z1758,Z1758⟩,⟨Z2665,(R Z6132 u28 28),Z2665,Z2665⟩,⟨Z3762,(R Z6829 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z6871,(R u65 Z19 65)⟩,⟨Z866,Z4819,Z866,Z866⟩,⟨Z1821,(R Z5495 u117 117),Z1821,Z1821⟩,⟨Z2735,Z6198,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4162 u84 84),Z7084,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R (R Z5082 u84 84) u90 90),Z1092,Z1092⟩,⟨(R u71 Z2022 71),(R Z5630 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6370,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4376,(R Z7322 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2284 108),(R (R Z5782 u63 63) u127 127),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3353,Z6572,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z590 108),Z4650,(R Z7590 u28 28),(R u108 Z590 108)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5344 u90 90) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6024 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6767,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z6900,Z35⟩,⟨Z938,(R Z4845 u117 117),Z938,Z938⟩,⟨Z1876,(R (R Z5531 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6244,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z292,(R Z4203 u96 96),(R Z7170 u116 116),Z292⟩,⟨Z1123,(R (R Z5117 u84 84) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2115 121),(R Z5668 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6418,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4431 u96 96),(R (R Z7424 u16 16) u28 28),(R u14 Z457 14)⟩,⟨Z1372,(R Z5254 u117 117),Z1372,Z1372⟩,⟨Z2332,(R (R Z5852 u63 63) u127 127),Z2332,Z2332⟩,⟨Z3425,Z6628,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4708 u63 63) u127 127),(R Z7645 u28 28),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5374 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6056,Z2596,Z2596⟩,⟨Z3645,(R Z6790 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3999 u96 96),(R Z6940 u16 16),(R u65 Z67 65)⟩,⟨Z977,Z4878,Z977,Z977⟩,⟨Z1930,(R (R Z5565 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6302 u16 16),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4266 u90 90),Z7214,(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5146 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2175 108),Z5700,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6464,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4510 u63 63) u127 127),(R Z7454 u16 16),(R Z517 u43 43)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5291 u63 63) u127 127),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3458,(R Z6710 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4767 u63 63) u84 84) u127 127),(R Z7741 u28 28),(R u71 Z736 71)⟩,⟨Z1741,(R Z5403 u90 90),Z1741,Z1741⟩,⟨Z2651,Z6100,Z2651,Z2651⟩,⟨Z3715,Z6811,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z158,(R Z4123 u84 84),(R Z7043 u28 28),Z158⟩,⟨Z1054,(R Z5059 u84 84),Z1054,Z1054⟩,⟨Z1975,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2950 121),(R Z6338 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4300 u90 90) u117 117),Z7275,(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5178 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2233 107),Z5741,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6526 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4572,(R Z7520 u116 116),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1497,(R Z5320 u90 90),Z1497,Z1497⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),Z5984,(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3533,Z6740,Z3533,Z3533⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4797 u90 90),(R Z7852 u116 116),(R (R Z810 u78 78) u96 96)⟩,⟨Z1762,(R (R Z5439 u96 96) u117 117),Z1762,Z1762⟩,⟨Z2674,Z6139,Z2674,Z2674⟩,⟨Z3776,(R Z6839 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z6886 u16 16),(R u65 Z23 65)⟩,⟨Z882,(R Z4826 u96 96),Z882,Z882⟩,⟨(R u104 Z1845 104),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2743,Z6208,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),Z7100,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1099,(R Z5092 u84 84),Z1099,Z1099⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5641 u96 96),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6380,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4392,Z7367,(R u65 Z422 65)⟩,⟨Z1352,Z5216,Z1352,Z1352⟩,⟨(R u108 Z2294 108),Z5818,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3372,Z6592,Z3372,Z3372⟩⟩,⟨⟨Z599,Z4674,(R Z7596 u28 28),Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5353 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6030,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z6772,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z6906,(R u1 Z39 1)⟩,⟨Z954,Z4853,Z954,Z954⟩,⟨Z1893,(R (R Z5541 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R Z6256 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4215,(R Z7189 u16 16),(R Z297 u78 78)⟩,⟨Z1127,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5681,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6426,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4466 u63 63) u96 96) u127 127),(R (R Z7434 u16 16) u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1378,Z5263,Z1378,Z1378⟩,⟨Z2342,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2342,Z2342⟩,⟨Z3433,(R Z6646 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R Z4731 u63 63) u127 127),(R Z7676 u116 116),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R (R Z5378 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6064 u28 28),Z2611,Z2611⟩,⟨Z3663,Z6794,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R Z6949 u28 28),(R u65 Z71 65)⟩,⟨Z986,Z4883,Z986,Z986⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5571 u63 63) u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u57 Z2938 57),(R (R Z6309 u16 16) u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4274 u90 90),Z7227,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5707 u63 63) u127 127),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3199 126),Z6472,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z522,Z4524,(R (R Z7466 u16 16) u116 116),Z522⟩,⟨Z1447,(R Z5299 u117 117),Z1447,Z1447⟩,⟨(R (R Z2426 u43 43) u63 63),Z5964,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),Z4773,(R (R Z7752 u28 28) u116 116),(R u71 Z745 71)⟩,⟨Z1749,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1749,Z1749⟩,⟨Z2657,Z6108,Z2657,Z2657⟩,⟨Z3739,Z6817,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4128 u84 84) u90 90),(R Z7068 u16 16),Z162⟩,⟨(R Z1073 u117 117),(R Z5067 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5602 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z6346 u16 16),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7282,(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5185 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3319,(R Z6535 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z577,Z4584,(R (R Z7529 u28 28) u116 116),Z577⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u104 Z2489 104),(R Z5992 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3547,(R Z6746 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z4801,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z5462,Z1768,Z1768⟩,⟨Z2681,(R Z6162 u116 116),Z2681,Z2681⟩,⟨Z3783,(R Z6845 u28 28),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3805,Z6853,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4808,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),(R Z5469 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2692 u56 56),Z6178,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4140 u84 84) u96 96),(R Z7073 u16 16),(R Z188 u84 84)⟩,⟨Z1079,(R (R Z5073 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5611 u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4322,(R Z7296 u16 16),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1274 121),(R Z5193 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5769,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3326,(R Z6548 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z582 108),(R Z4635 u117 117),(R Z7568 u28 28),(R u108 Z582 108)⟩,⟨(R Z1578 u63 63),(R Z5334 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6001,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3568,Z6755,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z6891 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4836 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5519 u96 96),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u62 Z2780 62),(R Z6228 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7130 u28 28),(R u14 Z261 14)⟩,⟨Z1107,(R Z5105 u84 84),Z1107,Z1107⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5657,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3022 57),Z6400,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4408 u117 117),(R Z7411 u16 16),(R u65 Z431 65)⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨Z2313,(R Z5833 u117 117),Z2313,Z2313⟩,⟨Z3384,Z6604,Z3384,Z3384⟩⟩,⟨⟨Z637,(R (R Z4691 u63 63) u127 127),Z7615,Z637⟩,⟨(R u1 Z1663 1),(R Z5361 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6040,Z2576,Z2576⟩,⟨Z3618,(R Z6781 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3979 u84 84),(R Z6932 u16 16),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z4861,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z5549,Z1902,Z1902⟩,⟨(R u120 Z2857 120),Z6284,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4240 u117 117),(R Z7195 u16 16),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5691,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3124,Z6446,Z3124,Z3124⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4486,(R (R Z7445 u16 16) u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨Z1390,Z5271,Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z5890,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z6664,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4755 u84 84) u96 96),(R Z7716 u116 116),(R u7 Z716 7)⟩,⟨Z1723,(R Z5392 u90 90),Z1723,Z1723⟩,⟨Z2620,Z6078,Z2620,Z2620⟩,⟨Z3672,Z6800,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z4894 u117 117),Z1038,Z1038⟩,⟨(R u104 Z1952 104),(R Z5582 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2943 57),(R Z6316 u16 16),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4286 u90 90),Z7241,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5716 u63 63) u127 127),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3204 126),(R Z6496 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4551 u63 63) u127 127),(R Z7491 u28 28),(R u107 Z532 107)⟩,⟨Z1476,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1476,Z1476⟩,⟨(R u107 Z2438 107),(R Z5972 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3517,Z6725,Z3517,Z3517⟩⟩,⟨⟨Z754,(R (R Z4786 u90 90) u96 96),Z7802,Z754⟩,⟨Z1755,Z5423,Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z6118,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,Z6823,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,Z6866,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4814,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R (R Z5487 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2726,Z6192,Z2726,Z2726⟩⟩,⟨⟨(R Z192 u84 84),(R Z4151 u84 84),(R Z7079 u16 16),(R Z192 u84 84)⟩,⟨Z1086,(R (R Z5078 u84 84) u90 90),Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R Z5625 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z6363 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4364,(R Z7301 u16 16),Z387⟩,⟨(R u121 Z1280 121),(R Z5202 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2281 108),Z5777,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3341,(R (R Z6564 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4646 u63 63) u127 127),(R Z7586 u116 116),(R u108 Z587 108)⟩,⟨(R Z1600 u96 96),(R (R Z5340 u90 90) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z6764 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z6895,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4841,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5525,Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6236 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z270,Z4196,Z7155,Z270⟩,⟨Z1116,(R (R Z5111 u84 84) u117 117),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z5664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6410 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4420 u63 63) u127 127),(R Z7416 u16 16),(R u14 Z452 14)⟩,⟨(R Z1365 u28 28),(R (R (R Z5246 u63 63) u96 96) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u46 46),(R (R Z5842 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,(R Z6622 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u78 78),Z4702,(R Z7630 u116 116),(R Z646 u78 78)⟩,⟨(R u1 Z1677 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2584,Z6048,Z2584,Z2584⟩,⟨Z3633,(R Z6785 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3986 u90 90),(R (R Z6936 u16 16) u28 28),(R u65 Z64 65)⟩,⟨Z973,Z4866,Z973,Z973⟩,⟨(R Z1922 u117 117),Z5561,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6296 u16 16),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4260 u90 90),(R Z7205 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5141 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2163 108),Z5696,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z514,(R Z4499 u117 117),(R (R (R Z7451 u16 16) u28 28) u116 116),Z514⟩,⟨Z1430,Z5287,Z1430,Z1430⟩,⟨(R u126 Z2388 126),Z5942,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3452,Z6672,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R Z4760 u84 84),(R Z7738 u28 28),(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5399 u90 90) u117 117),Z1734,Z1734⟩,⟨Z2631,(R Z6094 u116 116),Z2631,Z2631⟩,⟨Z3710,Z6807,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4036 u117 117),Z7039,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R Z4903 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u104 Z1963 104),(R Z5590 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2947 57),(R Z6324 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4296 u90 90),Z7262,(R u71 Z332 71)⟩,⟨Z1193,(R (R Z5174 u84 84) u117 117),Z1193,Z1193⟩,⟨(R u107 Z2226 107),Z5736,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3208 126),Z6508,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z546,Z4566,Z7513,Z546⟩,⟨Z1490,(R Z5315 u90 90),Z1490,Z1490⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z5978,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3524,Z6735,Z3524,Z3524⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4793 u90 90),(R Z7830 u116 116),(R (R Z807 u78 78) u96 96)⟩,⟨Z1759,(R (R Z5430 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2668,Z6134,Z2668,Z2668⟩,⟨Z3763,Z6830,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R Z6883 u116 116),(R u65 Z20 65)⟩,⟨Z875,Z4821,Z875,Z875⟩,⟨Z1822,(R (R Z5498 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2738,Z6200,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4163 u84 84),Z7088,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R (R Z5086 u84 84) u90 90),Z1095,Z1095⟩,⟨(R u71 Z2023 71),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6374,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4380,(R Z7353 u28 28),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),(R Z5209 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2285 108),(R Z5784 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3355,Z6574,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z591 108),Z4654,(R Z7591 u28 28),(R u108 Z591 108)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5348 u90 90) u96 96) u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z6768,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R Z6902 u16 16),(R u1 Z36 1)⟩,⟨Z940,Z4847,Z940,Z940⟩,⟨Z1879,Z5532,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6248,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4208,(R Z7172 u116 116),(R Z294 u78 78)⟩,⟨Z1124,(R (R Z5119 u84 84) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6420,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z459 14),(R Z4440 u96 96),(R Z7427 u16 16),(R u14 Z459 14)⟩,⟨Z1373,(R (R Z5257 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2334,Z5855,Z2334,Z2334⟩,⟨Z3427,Z6630,Z3427,Z3427⟩⟩,⟨⟨Z651,(R Z4716 u117 117),(R (R Z7650 u28 28) u116 116),Z651⟩,⟨(R u65 Z1694 65),(R Z5375 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6058,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,(R (R Z6791 u16 16) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4000 u96 96),(R (R Z6944 u16 16) u116 116),(R u65 Z68 65)⟩,⟨Z980,(R Z4879 u117 117),Z980,Z980⟩,⟨Z1931,Z5566,Z1931,Z1931⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6304 u16 16),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4267 u90 90),Z7216,(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5149 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2177 108),(R (R Z5701 u63 63) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3195 126),Z6466,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4511 u63 63) u127 127),(R (R Z7459 u16 16) u116 116),(R Z518 u43 43)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5294 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2403,Z5958,Z2403,Z2403⟩,⟨Z3489,(R Z6712 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z739 71),(R Z4768 u90 90),(R Z7742 u28 28),(R u71 Z739 71)⟩,⟨Z1743,(R (R Z5404 u90 90) u117 117),Z1743,Z1743⟩,⟨Z2652,Z6102,Z2652,Z2652⟩,⟨Z3733,Z6812,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,(R Z4124 u84 84),(R Z7051 u116 116),Z159⟩,⟨Z1060,(R Z5061 u84 84),Z1060,Z1060⟩,⟨Z1977,(R Z5598 u96 96),Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z6340 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4308 u90 90),Z7277,(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),(R (R Z5179 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2241 107),(R (R Z5742 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6528 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z574,(R Z4574 u117 117),(R Z7523 u28 28),Z574⟩,⟨Z1498,(R Z5321 u90 90),Z1498,Z1498⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),Z5986,(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3534,Z6741,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R (R Z4798 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨Z1763,(R Z5441 u96 96),Z1763,Z1763⟩,⟨Z2675,Z6144,Z2675,Z2675⟩,⟨Z3778,(R Z6840 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z6887,(R u65 Z24 65)⟩,⟨Z887,(R Z4828 u96 96),Z887,Z887⟩,⟨(R u108 Z1846 108),(R (R Z5508 u63 63) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2744,Z6212,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R Z7105 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5098 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6390,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4395,(R Z7398 u16 16),(R u65 Z424 65)⟩,⟨Z1353,Z5220,Z1353,Z1353⟩,⟨Z2295,(R (R Z5822 u63 63) u127 127),Z2295,Z2295⟩,⟨Z3373,(R Z6594 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z606 14),(R Z4679 u117 117),Z7598,(R u14 Z606 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6031,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z6773,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z6907 u28 28),(R u1 Z40 1)⟩,⟨Z958,Z4854,Z958,Z958⟩,⟨Z1894,Z5543,Z1894,Z1894⟩,⟨Z2825,Z6260,Z2825,Z2825⟩⟩,⟨⟨(R Z298 u78 78),Z4231,(R Z7190 u16 16),(R Z298 u78 78)⟩,⟨Z1128,(R Z5127 u84 84),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5683 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6428,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4468 u63 63) u96 96) u127 127),(R Z7436 u16 16),(R Z488 u78 78)⟩,⟨Z1381,(R Z5264 u117 117),Z1381,Z1381⟩,⟨Z2344,(R (R Z5862 u63 63) u127 127),Z2344,Z2344⟩,⟨Z3434,(R Z6648 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z4732 u63 63) u127 127),(R Z7688 u28 28),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5380 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),Z6068,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3665,Z6795,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z4010,Z6953,Z87⟩,⟨Z989,Z4887,Z989,Z989⟩,⟨(R (R Z1948 u40 40) u46 46),Z5575,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2939 57),(R (R Z6310 u16 16) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4275 u90 90),(R Z7228 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5155 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5711,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3200 126),Z6484,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4531,(R Z7468 u16 16),(R u107 Z523 107)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R (R Z2427 u43 43) u63 63),Z5968,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3501,(R Z6716 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),Z4774,(R Z7753 u28 28),(R u71 Z746 71)⟩,⟨Z1750,(R (R Z5413 u90 90) u117 117),Z1750,Z1750⟩,⟨Z2658,(R Z6110 u16 16),Z2658,Z2658⟩,⟨Z3741,Z6818,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z163,(R Z4131 u84 84),(R Z7069 u16 16),Z163⟩,⟨(R Z1074 u117 117),(R Z5068 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5606 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z6348 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4313,(R Z7292 u116 116),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z5752 u63 63) u127 127),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3321,(R Z6536 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z578,(R (R Z4587 u63 63) u127 127),(R Z7530 u28 28),Z578⟩,⟨Z1553,(R (R Z5327 u90 90) u96 96),Z1553,Z1553⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5993,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3550,Z6748,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z4802,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),(R (R Z5463 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2682,Z6166,Z2682,Z2682⟩,⟨Z3789,(R (R Z6846 u28 28) u116 116),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38233 ok38233)
