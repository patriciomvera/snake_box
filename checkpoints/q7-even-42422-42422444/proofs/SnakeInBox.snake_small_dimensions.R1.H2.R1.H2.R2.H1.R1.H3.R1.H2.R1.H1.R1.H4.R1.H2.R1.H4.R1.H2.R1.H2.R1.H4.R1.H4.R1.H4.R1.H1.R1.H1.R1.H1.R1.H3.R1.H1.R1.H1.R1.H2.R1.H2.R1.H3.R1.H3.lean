import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32139 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13691486284) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 123158993305676) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510599237843) (lf 1130534359494672422) (lf 121510599237843) (lf 121510599237843)) (node (lf 25233924214) (lf 7969876236634862157862) (lf 25233924214) (lf 25233924214))) (node (node (lf 7527046280383705464964) (lf 112161729380392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 131954281267312) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558295504352788506) (lf 738672804676943880) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 1117018059967332392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 1035947768177016922) (lf 105565935485086) (lf 105565935485086)) (node (lf 1035953273856082082) (lf 6493920523659648335884) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539301)) (node (node (lf 14966579355) (lf 1080990365949755494) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 1130514567077117972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105565330522123))) (node (node (node (lf 1597587) (lf 954875281658249292) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 126458199326806) (lf 94569476931722) (lf 94569476931722)) (node (lf 12618104422856315822162) (lf 134702926594110) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720444884563640382) (lf 972885284000301124) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433759) (lf 1035927976698888232) (lf 1433759) (lf 1433759)) (node (lf 417813) (lf 8486511192379956658252) (lf 417813) (lf 417813)) (node (lf 14832803997) (lf 972865486348091400) (lf 14832803997) (lf 14832803997)) (lf 3473717)) (node (node (lf 5972959253) (lf 13691617356) (lf 5972959253) (lf 5972959253)) (node (lf 15235326147) (lf 1117015861346893920) (lf 15235326147) (lf 15235326147)) (node (lf 1612353545167495266) (lf 882806691430170636) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3441009)) (node (node (lf 1008894837821505680) (lf 12214845494) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 121509793800333) (lf 1130534358420930582) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194289) (lf 909809593470238742) (lf 16175194289) (lf 16175194289)) (lf 16643981323))) (node (node (node (lf 13221798021) (lf 981902376980660310) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 136354475212896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 8781623064364780814404) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 119859653066792) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 8855419056655101018196) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162959) (lf 101166881308680) (lf 123710025162959) (lf 123710025162959)) (lf 3260747)) (node (node (lf 981870491076804746) (lf 963882481986748492) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289221) (lf 138001460477960) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081639) (lf 7969732111551181389844) (lf 16712081639) (lf 16712081639)) (lf 3187075)) (node (node (lf 15235080355) (lf 8043744286519220420662) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 1130500274231050272) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 101165807829024) (lf 2023651) (lf 2023651)) (lf 112160655638568))) (node (node (node (lf 1400971) (lf 1117015863360159840) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 981901279884951636) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 882782497342062600) (lf 8120967257) (lf 8120967257)) (lf 3522841)) (node (node (lf 12013756563) (lf 981902372551442472) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 8486511197877514797142) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 972885277557686280) (lf 123710025179297) (lf 123710025179297)) (lf 3391835)) (node (node (lf 2214846491) (lf 1026938374328189014) (lf 2214846491) (lf 2214846491)) (node (lf 126458200178882) (lf 1130500272888872972) (lf 126458200178882) (lf 126458200178882)) (node (lf 16175177901) (lf 1071957876316946452) (lf 16175177901) (lf 16175177901)) (lf 11543863336)) (node (node (lf 125355869642884) (lf 100064014712886) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430150867) (lf 1130514568150859812) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 999900283352629284) (lf 8121147479) (lf 8121147479)) (lf 125355869569124)))) (node (node (node (node (lf 286739) (lf 15033663584) (lf 286739) (lf 286739)) (node (lf 1333091880732508196) (lf 136353133035596) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 117112149942421) (lf 1130514568553513002) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 101166478917674) (lf 16712130745) (lf 16712130745))) (node (node (lf 253963) (lf 125355869110312) (lf 253963) (lf 253963)) (node (lf 132504104607889) (lf 8855392030659290234956) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 882787994900283400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522857)) (node (node (lf 100066162565266) (lf 126452293746728) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691323553) (lf 119855224012890) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 1318945) (lf 11543756906) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 1130491477466808342) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058063) (lf 828759098526138390) (lf 132507192058063) (lf 132507192058063)) (lf 14362001419))) (node (node (node (lf 872488965) (lf 112160655884364) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 14362329174) (lf 130304007577771) (lf 130304007577771)) (node (lf 14967054551) (lf 16443179088) (lf 14967054551) (lf 14967054551)) (node (lf 3195139) (lf 972888582535184458) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 13690830888) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8855464088253328293964) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 909817289648668680) (lf 53332690034775) (lf 53332690034775)) (lf 3408183)) (node (node (lf 1261056275651919880) (lf 15033794656) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14161633475) (lf 137998104625160) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 7969903243938975268876) (lf 1892579) (lf 1892579)) (lf 3539313)) (node (node (lf 1008911880453062800) (lf 7896125297933001785398) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1062962225558880396) (lf 1130496975293464602) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931)) (lf 12885934091))) (node (node (node (lf 319495) (lf 117658214187094) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 138002265931850) (lf 6510288983) (lf 6510288983)) (lf 3162383)) (node (node (lf 1543675923) (lf 12885934120) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 9150593983432754987092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708973726) (lf 972874282441244680) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490125)) (node (node (lf 86322065875085) (lf 1080976072298594380) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 134704670638088) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108011748) (lf 747678907372978196) (lf 16108011748) (lf 16108011748)) (lf 3383707)) (node (node (lf 1351717) (lf 8265123229802647207990) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 1130514567882424352) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 7969876233336327274528) (lf 2056403) (lf 2056403)) (lf 125354795368488))) (node (node (node (lf 9887797105876965343236) (lf 125354795581540) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 119859653197914) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 675621309442588680) (lf 123709622509781) (lf 123709622509781)) (lf 3277083)) (node (node (lf 172037) (lf 1008926169741606952) (lf 172037) (lf 172037)) (node (lf 16644571321) (lf 1008923972731666518) (lf 16644571321) (lf 16644571321)) (node (lf 123709958095008) (lf 972888576092618760) (lf 123709958095008) (lf 123709958095008)) (lf 3277151)) (node (node (lf 2080595991) (lf 117659287928918) (lf 2080595991) (lf 2080595991)) (node (lf 5973352457) (lf 137998105182220) (lf 5973352457) (lf 5973352457)) (node (lf 1080994217999302828) (lf 909808493958610964) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 126453166161960)) (node (node (lf 88859811084653856798556166) (lf 14362869846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 1130534359360454692) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 8191327236412815376420) (lf 8523800631) (lf 8523800631)) (lf 11544002686)))) (node (node (node (node (lf 1138821) (lf 16107405424) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 1130534359763107882) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 909828291610361904) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 136350985551912) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880016) (lf 8486466156383682871372) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101305051) (lf 101165404733448) (lf 15101305051) (lf 15101305051)) (lf 3260715)) (node (node (lf 963870386419851410) (lf 136347898544168) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115624272032) (lf 8855464099248444571744) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789605) (lf 8781316788803793485836) (lf 15369789605) (lf 15369789605)) (lf 3457387)) (node (node (lf 106113677910173) (lf 12886392886) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 1130500273559961622) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436039342) (lf 972878684648833046) (lf 131957436039342) (lf 131957436039342)) (lf 15033524320))) (node (node (node (lf 4630618117) (lf 963886878959517780) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 14630600794) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415255) (lf 134705074077790) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 999917876880851032) (lf 3285391) (lf 3285391))) (node (node (lf 5435957261) (lf 15033172008) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 9150666036628746534988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 101166210138120) (lf 69825498701855) (lf 69825498701855)) (lf 3309887)) (node (node (lf 10404368998033136959498) (lf 16107536496) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6778626117) (lf 137999446966280) (lf 6778626117) (lf 6778626117)) (node (lf 16040911015) (lf 828744804740546580) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 6644080675) (lf 7896161326730020814902) (lf 6644080675) (lf 6644080675)) (node (lf 1695823) (lf 1130514567479771162) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 6125057710773940551712) (lf 679987) (lf 679987)) (lf 119856096591962))) (node (node (node (lf 335881) (lf 119857237278810) (lf 335881) (lf 335881)) (node (lf 7449468971) (lf 16643981418) (lf 7449468971) (lf 7449468971)) (node (lf 729175) (lf 138003205521488) (lf 729175) (lf 729175)) (lf 3293455)) (node (node (lf 5570256915) (lf 1026932871938015272) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 9150611997831264501844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 12348686344) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 121506840682637) (lf 1008922876307046484) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964839556) (lf 1103463281961631756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 828759098391920660) (lf 61030076604459) (lf 61030076604459)) (lf 3506559)) (node (node (lf 10773348921001831055364) (lf 981884782781349942) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096337) (lf 1130534359092019232) (lf 7584096337) (lf 7584096337)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691)) (lf 100067102130230))) (node (node (node (lf 112710479126669) (lf 136349911810154) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695688745) (lf 125357211336804) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159866687700) (lf 792714901499052040) (lf 123159866687700) (lf 123159866687700)) (lf 3211553)) (node (node (lf 85771907383428) (lf 119855223881768) (lf 85771907383428) (lf 85771907383428)) (node (lf 1432213954964602910) (lf 8855473100950141190230) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 6913040483) (lf 999917870841004040) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 6375596055) (lf 1080983768879988826) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658411016) (lf 1130491477332590612) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 62129856929871) (lf 8191327227616722354196) (lf 62129856929871) (lf 62129856929871)) (lf 12886310919)) (node (node (lf 127005338427555) (lf 15436611686) (lf 127005338427555) (lf 127005338427555)) (node (lf 8043744303020015894674) (lf 138001058676774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 855785095410728998) (lf 16712130791) (lf 16712130791)) (lf 963870386285101110)))) (node (node (node (node (lf 1204363) (lf 125357211746404) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 136353669906516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002017000365523092) (lf 138000521101360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 972874282441506864) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 954863182198259752) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 981896876067078220) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 792721498568917000) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 2214780937) (lf 981884785868357686) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 1035951068054077536) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 675616915288408076) (lf 15369543845) (lf 15369543845)) (lf 3309935)) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495237412451287052) (lf 1130514567211335702) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713616) (lf 8191210135125922136086) (lf 202317723713616) (lf 202317723713616)) (lf 868363))) (node (node (node (lf 11074117765) (lf 116558702395476) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 125359358771296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967038103) (lf 1130514569895690302) (lf 14967038103) (lf 14967038103)) (node (lf 3482023) (lf 909834882237677636) (lf 3482023) (lf 3482023))) (node (node (lf 3288604689) (lf 16107044904) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 8486466160781729382484) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658228184424664121374) (lf 792726996127137800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457353)) (node (node (lf 120407060603027) (lf 116561118855252) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 138000118136840) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 6125057704176870785044) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 12013838499) (lf 8486457137089800208438) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1130534358689366042) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 6494001599448057430048) (lf 2007267) (lf 2007267)) (lf 11544002600))) (node (node (node (lf 352267) (lf 1026943870812586080) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 16644030584) (lf 11879702699) (lf 11879702699)) (node (lf 6510288981) (lf 1130534363252768862) (lf 6510288981) (lf 6510288981)) (lf 3277079)) (node (node (lf 14161191059) (lf 981901273039798312) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8412697199984778100822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315920) (lf 882809985133166600) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539285)) (node (node (lf 990879889489084556) (lf 1117009267364134996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14362984642) (lf 1130491476795719692) (lf 14362984642) (lf 14362984642)) (node (lf 1630363545428901930) (lf 882806691967041556) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116558702215179)) (node (node (lf 125355869642914) (lf 9150593966940080570422) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107603027) (lf 134702523777060) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7969786163542802956324) (lf 2007253) (lf 2007253)) (lf 116559776546900))) (node (node (node (lf 112711552835717) (lf 136349911859320) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155862660497424) (lf 1080990367291932774) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1794139) (lf 972858889278226440) (lf 1794139) (lf 1794139)) (lf 3260709)) (node (node (lf 116558702747780) (lf 1080987063388209192) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691372703) (lf 1008926170412744794) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635)) (lf 3391845)) (node (node (lf 12819112095) (lf 1117015864433901664) (lf 12819112095) (lf 12819112095)) (node (lf 58829979607107) (lf 1130500273425743892) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 828750302432985110) (lf 69826438324327) (lf 69826438324327)) (lf 11543592971)) (node (node (lf 126455515504802) (lf 1572990) (lf 126455515504802) (lf 126455515504802)) (node (lf 1531272257522515988) (lf 137999850012710) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943)) (lf 100066027978806))))) (node (node (node (node (node (lf 548871) (lf 14228357204) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 125358016593996) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530437) (lf 1130500274902138922) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 972868784883367974) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046286980976582794) (lf 116559775957032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 8043735291414593568844) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 747680004065902600) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 100615985488019) (lf 125352782102568) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015575691422) (lf 8855473103149164445786) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 12819095703) (lf 1117019162968784998) (lf 12819095703) (lf 12819095703)) (node (lf 8043708269824413548682) (lf 1130525562193559572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361578709332567638062) (lf 7969741119849947774998) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1572875))) (node (node (node (lf 1597603) (lf 981896879422521420) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 14362165334) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511432038939215151126) (lf 138001461477438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563509310) (lf 999906881764573252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695903) (lf 100062672109608) (lf 1695903) (lf 1695903)) (node (lf 303125) (lf 9150593979034708475980) (lf 303125) (lf 303125)) (node (lf 14832738461) (lf 792723697592205320) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 5972860937) (lf 14228488276) (lf 5972860937) (lf 5972860937)) (node (lf 1663171) (lf 1035953267077333092) (lf 1663171) (lf 1663171)) (node (lf 13208400242012121219110) (lf 909828289194442764) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457393)) (node (node (lf 1008911880453079196) (lf 918839889314283574) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 130305886822541) (lf 1130491477735243802) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177905) (lf 972859988790345750) (lf 16175177905) (lf 16175177905)) (lf 1032203))) (node (node (node (lf 882795696851353733) (lf 1008923974744932438) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 15033417824) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 134703328395332) (lf 5973401685) (lf 5973401685)) (lf 3244301)) (node (node (lf 11879587985) (lf 123158187999272) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 8412724220483030745172) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025162911) (lf 855780690384781320) (lf 123710025162911) (lf 123710025162911)) (lf 3342667)) (node (node (lf 981871590588432522) (lf 1008918478260535372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 138001863180296) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081637) (lf 8191093040436098662420) (lf 16712081637) (lf 16712081637)) (lf 3219847)) (node (node (lf 12013887651) (lf 8265105215404137693238) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 134702523744288) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 972878685319921696) (lf 2023635) (lf 2023635)) (lf 116558702215208))) (node (node (node (lf 1663115) (lf 123155772325984) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1008922877649223764) (lf 12819226795) (lf 12819226795)) (node (lf 794713) (lf 909804095508938760) (lf 794713) (lf 794713)) (lf 3162395)) (node (node (lf 14161240211) (lf 1008923970718318632) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 1008923971389489238) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890961569) (lf 999906875724562440) (lf 123709890961569) (lf 123709890961569)) (lf 3440987)) (node (node (lf 2214846487) (lf 1035945573582946390) (lf 2214846487) (lf 2214846487)) (node (lf 5973352517) (lf 138001058463756) (lf 5973352517) (lf 5973352517)) (node (lf 15906676941) (lf 7453367392674450538516) (lf 15906676941) (lf 15906676941)) (lf 327687)) (node (node (lf 1368103) (lf 1080963974583681078) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 134701180911652) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 882795692287361060) (lf 8121147447) (lf 8121147447)) (lf 126455381196902)))) (node (node (node (node (lf 548883) (lf 15302099044) (lf 548883) (lf 548883)) (node (lf 1333088032240467976) (lf 13691240524) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510599237829) (lf 138000118448170) (lf 121510599237829) (lf 121510599237829)) (node (lf 16711884985) (lf 972878685991010346) (lf 16711884985) (lf 16711884985))) (node (node (lf 253959) (lf 126455380754472) (lf 253959) (lf 253959)) (node (lf 864788446912544912) (lf 9150539935839179931724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029609626) (lf 82468740972552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162411)) (node (node (lf 117658348609682) (lf 131948912394280) (lf 117658348609682) (lf 117658348609682)) (node (lf 106115288670369) (lf 1080983765792981082) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 666609716033650700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359083)) (node (node (lf 6509830175) (lf 1117024660526923888) (lf 6509830175) (lf 6509830175)) (node (lf 1679437) (lf 1130493676490096662) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 7969786155846221561878) (lf 132507192058031) (lf 132507192058031)) (lf 14362435670))) (node (node (node (lf 2483101701) (lf 1080976071224852556) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 123159932829786) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881943) (lf 16845832272) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 118759604551760) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 14227767336) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 9150611993433217990732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034767) (lf 90165322481672) (lf 53332690034767) (lf 53332690034767)) (lf 3473719)) (node (node (lf 1261056276323008520) (lf 15302230116) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 15235375299) (lf 137998641561608) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 5903633724897170210836) (lf 15504007335) (lf 15504007335)) (lf 3359091)) (node (node (lf 1335331) (lf 8412634131997808754742) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 1130500273828397082) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974899) (lf 882806692369694746) (lf 974899) (lf 974899)) (lf 1026932871938015243))) (node (node (node (lf 2751602697) (lf 1008926173768187994) (lf 2751602697) (lf 2751602697)) (node (lf 7449485359) (lf 15301853284) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 1130522267282505802) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 1812111379) (lf 954875276826345512) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1008922873220038740) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708908190) (lf 1071953475719790600) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178833)) (node (node (lf 121506572230797) (lf 1117004869317623884) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 138003205521416) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16644882660) (lf 7969741118750436147220) (lf 16644882660) (lf 16644882660)) (lf 3408255)) (node (node (lf 2751766563) (lf 8412697182392592056374) (lf 2751766563) (lf 2751766563)) (node (lf 6510223437) (lf 137999447359520) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 7969903254934091546656) (lf 2056371) (lf 2056371)) (lf 10469851176))) (node (node (node (lf 9887797105876965343236) (lf 126454307045478) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 1117012567241195610) (lf 16040583343) (lf 16040583343)) (node (lf 136903762043093) (lf 720657306387382280) (lf 136903762043093) (lf 136903762043093)) (lf 3293467)) (node (node (lf 696341) (lf 1035947767908483112) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 8486529212276024311894) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 118753162035208) (lf 123709958062240) (lf 123709958062240)) (lf 3318163)) (node (node (lf 4228112411) (lf 1008926174841929818) (lf 4228112411) (lf 4228112411)) (node (lf 180325813190724) (lf 1130525561656688652) (lf 180325813190724) (lf 180325813190724)) (node (lf 1957999) (lf 972858889278717972) (lf 1957999) (lf 1957999)) (lf 9329000488)) (node (node (lf 88859811120682653817520134) (lf 14631305306) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134467) (lf 1130496976098770982) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679)) (lf 12215091254)))) (node (node (node (node (lf 1204357) (lf 16644276344) (lf 1204357) (lf 1204357)) (node (lf 1342097980609806346) (lf 126458065109076) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002018649834406084) (lf 138001058758704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 1071957878195994672) (lf 2056413) (lf 2056413))) (node (node (lf 1187979) (lf 11543756840) (lf 1187979) (lf 1187979)) (node (lf 1080969475564863632) (lf 8855401037858544992332) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853205) (lf 84667764260872) (lf 14832853205) (lf 14832853205)) (lf 3309867)) (node (node (lf 2214780949) (lf 12215222326) (lf 2214780949) (lf 2214780949)) (node (lf 106115624206496) (lf 1026943868799320160) (lf 106115624206496) (lf 106115624206496)) (node (lf 125909316706469) (lf 828744804203675660) (lf 125909316706469) (lf 125909316706469)) (lf 3506539)) (node (node (lf 123705863954589) (lf 116560447045686) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 134702523662358) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 999900282413105174) (lf 131407076245678) (lf 131407076245678)) (lf 15301640199))) (node (node (node (lf 4630683653) (lf 981901277469032532) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 131956025983066) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038163) (lf 138003608961118) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 1071975470918910040) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 15301640232) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 1117004866230616140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 882796790993436680) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 1270064574955216906) (lf 16644407416) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 6778691653) (lf 134701180551176) (lf 6778691653) (lf 6778691653)) (node (lf 2023655) (lf 7969669061156398088212) (lf 2023655) (lf 2023655)) (lf 3375481)) (node (node (lf 2886000675) (lf 8043735279319965663286) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 137999044706330) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 6493992592248802672672) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080989262411497483))) (node (node (node (lf 1138699) (lf 1080983767806247002) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1032298) (lf 4228243495) (lf 4228243495)) (node (lf 8120901719) (lf 138003608223824) (lf 8120901719) (lf 8120901719)) (lf 3326223)) (node (node (lf 10134659219) (lf 112157300195368) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8855473099850629562452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 118759604551688) (lf 53332690018385) (lf 53332690018385)) (lf 3424597)) (node (node (lf 121506572181645) (lf 1026937274816561236) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843523) (lf 1130484879725854732) (lf 15503843523) (lf 15503843523)) (node (lf 58830516477995) (lf 792714903646765076) (lf 58830516477995) (lf 58830516477995)) (lf 10469310475)) (node (node (lf 125905692565667) (lf 8412724203990356328502) (lf 125905692565667) (lf 125905692565667)) (node (lf 101553901350691461298487312) (lf 1130494776941264932) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9224480056518695862450) (lf 747687703466000420) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1409180))) (node (node (node (lf 112711552868493) (lf 10470015082) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695639569) (lf 1080989267780304996) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354006221012) (lf 101165002031112) (lf 136354006221012) (lf 136354006221012)) (lf 3277089)) (node (node (lf 954848892909928580) (lf 1026943867054456872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719070564040734) (lf 1035945570495938646) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181475939) (lf 1071975465952673800) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 6375858207) (lf 1117012565899018330) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1130493676355878932) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 7010456384819777716246) (lf 62129856929839) (lf 62129856929839)) (lf 112161729380363)) (node (node (lf 127005875298467) (lf 1572970) (lf 127005875298467) (lf 127005875298467)) (node (lf 1744981) (lf 1130507971215212582) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 882806693175001126) (lf 16712130775) (lf 16712130775)) (lf 981884784794615862)))) (node (node (node (node (lf 1335435) (lf 12886179946) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 14228111444) (lf 96218878664867) (lf 96218878664867)) (node (lf 9003002018649834291348) (lf 1130522265537675312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329968348) (lf 104465953325118) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302667) (lf 981884780365135912) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 8855419052257054507084) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 101165807435784) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 5972959255) (lf 1026920782142144566) (lf 5972959255) (lf 5972959255)) (node (lf 1614019) (lf 1080987063388291168) (lf 1614019) (lf 1614019)) (node (lf 130307497435301) (lf 7969669056758351577100) (lf 130307497435301) (lf 130307497435301)) (lf 3342703)) (node (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920055308) (lf 137998776270870) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713584) (lf 7453367393773962166294) (lf 202317723713584) (lf 202317723713584)) (lf 1138794))) (node (node (node (lf 13221601413) (lf 1080980469271363668) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 126458870415456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577650839) (lf 138001460625470) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7969903274725300846660) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 16643981352) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 8412697198885266473044) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 101166478606344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490121)) (node (node (lf 711654513434574986) (lf 125357211877476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 138000520839176) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781927) (lf 6493992585651732906004) (lf 16577781927) (lf 16577781927)) (lf 3473785)) (node (node (lf 15235063971) (lf 8855392018564662329398) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 1130493677161185312) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251)) (lf 100066027552808))) (node (node (node (lf 614411) (lf 1035951070067343456) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1008918479602712652) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 666609712007053320) (lf 8120901717) (lf 8120901717)) (lf 3293463)) (node (node (lf 10403111059) (lf 1026937269984591912) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8486484176279750525014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315872) (lf 1071961172301299720) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359063)) (node (node (lf 990878240020267148) (lf 116559776301140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15436726466) (lf 1103472078054785036) (lf 15436726466) (lf 15436726466)) (node (lf 1630361895557480490) (lf 101165002522644) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119857237147659)) (node (node (lf 1026915284114751620) (lf 1008906380545622070) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933443) (lf 138001058660388) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 882806693040783396) (lf 2023543) (lf 2023543)) (lf 117659288174678))) (node (node (node (lf 112711552966797) (lf 100067101294632) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795094032) (lf 131954281152618) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909840411) (lf 999880487445102600) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 1237015) (lf 1035953265466703912) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 8855446081551400173658) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (lf 3424613)) (node (node (lf 14966595743) (lf 1080989266438127716) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 134702523645972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 7969714098252183502870) (lf 61030076833871) (lf 61030076833871)) (lf 11543863402)) (node (node (lf 126456052375714) (lf 116561923440716) (lf 126456052375714) (lf 126456052375714)) (node (lf 12544182333624451366932) (lf 1103500667102363686) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577650871) (lf 999900283486847014) (lf 16577650871) (lf 16577650871)) (lf 1080963976596946998))))) (node (node (node (node (node (lf 155659) (lf 14362574934) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 13691076684) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530389) (lf 138001058709546) (lf 119311307530389) (lf 119311307530389)) (node (lf 25233924184) (lf 8191327237512327004198) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046286980775231620) (lf 119858310889512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 8265096220299510841420) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245001371) (lf 792716001010696200) (lf 122610245001371) (lf 122610245001371)) (lf 3408169)) (node (node (lf 118209782145171) (lf 126450951569448) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 1035947769519194202) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542276) (lf 7010429357724455305228) (lf 195719848542276) (lf 195719848542276)) (lf 3408231)) (node (node (lf 14966579351) (lf 131952938975338) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 1130534358286712852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332299202606) (lf 828755799991205910) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13691347020))) (node (node (node (lf 873787397950750852) (lf 1008918477186793548) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292645) (lf 131955757547606) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564384979) (lf 134703329247300) (lf 14564384979) (lf 14564384979)) (node (lf 1720444884026638398) (lf 1071964475802632260) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695919) (lf 100064014286888) (lf 1695919) (lf 1695919)) (node (lf 169328146415636) (lf 1008918475173527628) (lf 169328146415636) (lf 169328146415636)) (node (lf 8265136760400524181660) (lf 101166075904008) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522869)) (node (node (lf 5972959241) (lf 14362706006) (lf 5972959241) (lf 5972959241)) (node (lf 1728707) (lf 1080990362862747750) (lf 1728707) (lf 1728707)) (node (lf 1612353544697692198) (lf 101164465651724) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3482023)) (node (node (lf 8265006124671624773776) (lf 1080969475899916342) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1062970472097464516) (lf 1130493676758532122) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507124990128) (lf 999881586957221910) (lf 132507124990128) (lf 132507124990128)) (lf 1138814))) (node (node (node (lf 73735) (lf 1026938373254447190) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 15301689444) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103500669115629636) (lf 66526426882133) (lf 66526426882133)) (lf 3260685)) (node (node (lf 96767761850508) (lf 125357211287592) (lf 96767761850508) (lf 96767761850508)) (node (lf 135802102669463) (lf 1008922871877861460) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708973774) (lf 882802288551657480) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391821)) (node (node (lf 88521223397525) (lf 1026932876770050124) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 138002265882632) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549855972) (lf 6494001592850987663380) (lf 136355549855972) (lf 136355549855972)) (lf 3416479)) (node (node (lf 15235113123) (lf 8412679167994082541622) (lf 15235113123) (lf 15235113123)) (node (lf 1827023) (lf 138001058627616) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 1071957877122252832) (lf 2023603) (lf 2023603)) (lf 119857237147688))) (node (node (node (lf 1155085) (lf 1080989265364385892) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1117009268706312276) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 76971182751752) (lf 8120967257) (lf 8120967257)) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 1026938369496236072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 8855446079352376918102) (lf 16644513974) (lf 16644513974)) (node (lf 123709958095064) (lf 1071964470836232200) (lf 123709958095064) (lf 123709958095064)) (lf 3473755)) (node (node (lf 4228128799) (lf 1080981569856733270) (lf 4228128799) (lf 4228128799)) (node (lf 5436383241) (lf 1130507969470382092) (lf 5436383241) (lf 5436383241)) (node (lf 15906676909) (lf 882786896194338836) (lf 15906676909) (lf 15906676909)) (lf 112155286634503)) (node (node (lf 56628540153895) (lf 13691781196) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 137999715794980) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 7969876235535350530084) (lf 8523800679) (lf 8523800679)) (lf 11544002666)))) (node (node (node (node (lf 548899) (lf 15436316774) (lf 548899) (lf 548899)) (node (lf 1333091880732508168) (lf 117661971955796) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510599237781) (lf 1130522265135022122) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 882798990822244394) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 11543593000) (lf 385055) (lf 385055)) (node (lf 1080969475564880044) (lf 954875279644983372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9224362949183415074970) (lf 972859988789870600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195179)) (node (node (lf 117659959222418) (lf 8456585256) (lf 117659959222418) (lf 117659959222418)) (node (lf 869299194036617376) (lf 1117012562812010586) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848296484) (lf 7969660049559096819724) (lf 195719848296484) (lf 195719848296484)) (lf 3391851)) (node (node (lf 6509830161) (lf 131952939090032) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921925) (lf 1130494776001740822) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436235982) (lf 882806692101259286) (lf 131957436235982) (lf 131957436235982)) (lf 14630469643))) (node (node (node (lf 1409392645) (lf 1117004868243882060) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 125358956118106) (lf 130303739125925) (lf 130303739125925)) (node (lf 16577667287) (lf 134704671424600) (lf 16577667287) (lf 16577667287)) (node (lf 3227907) (lf 122058139484240) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 14362001448) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 8855473095452583051340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 972867685371379720) (lf 69825498701915) (lf 69825498701915)) (lf 3244351)) (node (node (lf 1269787) (lf 15436447846) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 137998775795720) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 6124994653782087483412) (lf 16577847527) (lf 16577847527)) (lf 3391859)) (node (node (lf 2617548835) (lf 8855355989767643299894) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 138001058578458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 101165405175834) (lf 811091) (lf 811091)) (lf 112157300195339))) (node (node (node (lf 139273) (lf 1026940572277702746) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 6510288983) (lf 1130525565817438282) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 1812127763) (lf 981896874993221672) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 8486529211176512684116) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008928926440472734) (lf 107764488110088) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342673)) (node (node (lf 88521223348365) (lf 963886880033259604) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 138003608223752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644964582) (lf 8191102047635353419796) (lf 16644964582) (lf 16644964582)) (lf 3441023)) (node (node (lf 6778298403) (lf 981884781439172662) (lf 6778298403) (lf 6778298403)) (node (lf 7583965261) (lf 1130522264463933472) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 972865486348484640) (lf 1859795) (lf 1859795)) (lf 131951865233448))) (node (node (node (lf 95117487743109) (lf 1080990364876013670) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651750) (lf 119859653361754) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930391) (lf 738671705165299720) (lf 136904298930391) (lf 136904298930391)) (lf 3326235)) (node (node (lf 117108525670547) (lf 119853881704488) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216672799) (lf 1026938371241181270) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709823844512) (lf 122052099571720) (lf 123709823844512) (lf 123709823844512)) (lf 3375457)) (node (node (lf 6375596059) (lf 1026940573351444570) (lf 6375596059) (lf 6375596059)) (node (lf 180325813092360) (lf 1130485979774369812) (lf 180325813092360) (lf 180325813092360)) (node (lf 62129856929895) (lf 999880487445594132) (lf 62129856929895) (lf 62129856929895)) (lf 1409035)) (node (node (lf 88859811120685952419553286) (lf 15033958496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430134419) (lf 1130500274633703462) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647)) (lf 918834390011314230)))) (node (node (node (node (lf 1335429) (lf 1278078) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 14227947604) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406036) (lf 1130507971886301232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 882802289357127728) (lf 2007277) (lf 2007277))) (node (node (lf 1302673) (lf 12214255656) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 8265123241897275113548) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 738678302235164680) (lf 14832853197) (lf 14832853197)) (lf 3326251)) (node (node (lf 1543675913) (lf 954863188104085558) (lf 1543675913) (lf 1543675913)) (node (lf 106115221553312) (lf 1035951066711900256) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676933) (lf 7231799293808627335180) (lf 15906676933) (lf 15906676933)) (lf 3260783)) (node (node (lf 123708011454623) (lf 119858981978166) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495239061920104516) (lf 138001058545686) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 1071957876451164182) (lf 1974385) (lf 1974385)) (lf 15301640203))) (node (node (node (lf 4630814725) (lf 1026937273742819412) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 136354072559706) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134423) (lf 134706147819630) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 882809985938522174) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 15435874344) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 8043744303011894837332) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 91264834125832) (lf 69825364451407) (lf 69825364451407)) (lf 3547567)) (node (node (lf 10404368998033136959498) (lf 1409150) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 137999715434504) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892519) (lf 828750302298767380) (lf 1892519) (lf 1892519)) (lf 3408249)) (node (node (lf 11208532131) (lf 8265096208204882935862) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1130522264061280282) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 828752502127362080) (lf 2023669) (lf 2023669)) (lf 131948912394251))) (node (node (node (lf 106507) (lf 1117012564825276506) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 138004682096720) (lf 6510288981) (lf 6510288981)) (lf 3211543)) (node (node (lf 10403094675) (lf 1080976068271767592) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1080980467258097748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 122058139484168) (lf 53332690018337) (lf 53332690018337)) (lf 3473749)) (node (node (lf 720662262378037388) (lf 116559776137300) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503909059) (lf 1130485979237498892) (lf 15503909059) (lf 15503909059)) (node (lf 1630363545429098570) (lf 7969786154746709934100) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1277963)) (node (node (lf 125905692565637) (lf 1008906379203444790) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 1130496975964553252) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7969741127546529169444) (lf 2040053) (lf 2040053)) (lf 12886311068))) (node (node (node (lf 95118293049477) (lf 1117024659453182064) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842846736) (lf 125357211500644) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 136354476007638) (lf 882786895388639240) (lf 136354476007638) (lf 136354476007638)) (lf 3293473)) (node (node (lf 116558702747794) (lf 1035951066443415592) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732696719070564040734) (lf 8412724223781565628506) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 10805829787) (lf 1026943871886327904) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 8191048005539336503318) (lf 69826572574823) (lf 69826572574823)) (lf 119858310889479)) (node (node (lf 127005875364007) (lf 16107700336) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734814781461) (lf 1130514568285077542) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 909828290939273254) (lf 16712130743) (lf 16712130743)) (lf 1008906382558887990)))) (node (node (node (node (lf 1597579) (lf 131954281513072) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 119861129461846) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761367) (lf 1130525564072607792) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 909834889216999492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 1008906378532012072) (lf 1433739) (lf 1433739)) (node (lf 100067571941522) (lf 981896877409255500) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101304989) (lf 882793492458504200) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 5972877321) (lf 100067101884470) (lf 5972877321) (lf 5972877321)) (node (lf 13624713411) (lf 9150666047623862812768) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 828753600296828940) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375473)) (node (node (lf 123708011454609) (lf 12214681654) (lf 123708011454609) (lf 123708011454609)) (node (lf 130305886871749) (lf 1130522263792844822) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723467824) (lf 882787995705966614) (lf 202317723467824) (lf 202317723467824)) (lf 16107044875))) (node (node (node (lf 11074183301) (lf 1117009266290393172) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 15033253984) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 1130522266477199422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 972885277557784644) (lf 3383707) (lf 3383707))) (node (node (lf 5436219409) (lf 1032232) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 8486484175180238897236) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 882798990016725000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162443)) (node (node (lf 8043492070650799079562) (lf 12886311018) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 16443179016) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175128805) (lf 828752501322055700) (lf 16175128805) (lf 16175128805)) (lf 3506553)) (node (node (lf 11476983971) (lf 9150539923744552026166) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 1130494776672829472) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7969741125347505913888) (lf 2007219) (lf 2007219)) (lf 1277992))) (node (node (node (lf 1155211) (lf 123155772162144) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1026932878112227404) (lf 12819243183) (lf 12819243183)) (node (lf 729173) (lf 738667307118723080) (lf 729173) (lf 729173)) (lf 3424537)) (node (node (lf 12013723795) (lf 1035944469373550632) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 981902373625217110) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401054597152) (lf 909834881834975240) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424599)) (node (node (lf 990879889489035404) (lf 981902378054402134) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15436792002) (lf 1130493675819008012) (lf 15436792002) (lf 15436792002)) (node (lf 16175177957) (lf 972878684514615316) (lf 16175177957) (lf 16175177957)) (lf 10469851143)) (node (node (lf 125355399856260) (lf 1026920779055136822) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933395) (lf 1130507971080994852) (lf 5704933395) (lf 5704933395)) (node (lf 8523817079) (lf 101166076264484) (lf 8523817079) (lf 8523817079)) (lf 119858311430234))) (node (node (node (lf 6346382602072256233604) (lf 1409064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 136352327729258) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275530) (lf 693636807732150280) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 3691241495) (lf 125351439925288) (lf 3691241495) (lf 3691241495)) (node (lf 105565935550638) (lf 1008926171754922074) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 10671579287) (lf 1117018063457157220) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 138001058529300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 828752501456273430) (lf 69826438324303) (lf 69826438324303)) (lf 131952938975243)) (node (node (lf 126456052433063) (lf 117661435084876) (lf 126456052433063) (lf 126456052433063)) (node (lf 1531270608053633044) (lf 1130522264866586662) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 1071957877524906022) (lf 2039929) (lf 2039929)) (lf 100066028142646))))) (node (node (node (node (node (lf 286731) (lf 14631010394) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 131955086458956) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785989) (lf 1130507971483648042) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130777) (lf 828759099868315690) (lf 16712130777) (lf 16712130777))) (node (node (lf 253969) (lf 123156845821992) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 8486457149184428113996) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675210) (lf 101165136265224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457321)) (node (node (lf 118209782210711) (lf 1080990361923141672) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691389089) (lf 1080983764853407834) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542244) (lf 7231790286609372577804) (lf 195719848542244) (lf 195719848542244)) (lf 3424615)) (node (node (lf 14966841503) (lf 136350985551978) (lf 14966841503) (lf 14966841503)) (node (lf 981897982156300426) (lf 1130488178931875862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 110621361574202983892762670) (lf 7969759134248457289750) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 14227767307))) (node (node (node (lf 1089541) (lf 1035940074951065676) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 136353804124246) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748119) (lf 138002266783818) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 111063023091786) (lf 3187075) (lf 3187075))) (node (node (lf 927837191354318986) (lf 1572904) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 8486529206778466173004) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 882795691481792520) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 1261056276323024916) (lf 14631141466) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1859779) (lf 136347898544234) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 972878683977744396) (lf 16040911075) (lf 16040911075)) (lf 3506545)) (node (node (lf 1008911880453079184) (lf 7822338321638029361206) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 990904631520952460) (lf 1130494776270176282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 8191327228716233981974) (lf 974947) (lf 974947)) (lf 125357211287559))) (node (node (node (lf 188423) (lf 1035945572509204566) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 131956697071716) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 1130534361507938372) (lf 5973401685) (lf 5973401685)) (lf 3293453)) (node (node (lf 1204243) (lf 12885770280) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 8855446078252865290324) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265145767599913156766) (lf 96762392346632) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457357)) (node (node (lf 88521223397517) (lf 112161729626188) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964839618) (lf 16844980232) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355549855972) (lf 828753600833699860) (lf 136355549855972) (lf 136355549855972)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 963870384271835190) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1958095) (lf 1130507970812559392) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 882793493264105504) (lf 2056419) (lf 2056419)) (lf 123155772080168))) (node (node (node (lf 1206973497100812292) (lf 1117018062383415396) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226791) (lf 1008926176184107098) (lf 12819226791) (lf 12819226791)) (node (lf 991321) (lf 972854491231649800) (lf 991321) (lf 991321)) (lf 3244315)) (node (node (lf 1220629) (lf 1035945568885194792) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 9150593984532266614870) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764448) (lf 111056043720712) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490139)) (node (node (lf 6375612447) (lf 1117010366875762774) (lf 6375612447) (lf 6375612447)) (node (lf 5973254153) (lf 1130514566540247052) (lf 5973254153) (lf 5973254153)) (node (lf 15906480301) (lf 7969876226739257507860) (lf 15906480301) (lf 15906480301)) (lf 112155286634507)) (node (node (lf 88858040197222780681601030) (lf 14228652116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 1130525563267301412) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 972867685371740196) (lf 8523800663) (lf 8523800663)) (lf 131952939335792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1278058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 119860995244116) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307415701) (lf 1130525563669954602) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 7969876238833885413418) (lf 2056411) (lf 2056411))) (node (node (lf 647199) (lf 131952938975272) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 8265105227498765598796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956382669815962) (lf 720660604922314760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244331)) (node (node (lf 117659959279767) (lf 131949851967528) (lf 117659959279767) (lf 117659959279767)) (node (lf 106115624272048) (lf 8486529217773582450784) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 8191020978444014092300) (lf 15369789637) (lf 15369789637)) (lf 3441003)) (node (node (lf 1297089471455674384) (lf 136350985601144) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921869) (lf 1130496975025029142) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235950) (lf 101165136740374) (lf 131957436235950) (lf 131957436235950)) (lf 14630871130))) (node (node (node (lf 2483134469) (lf 112160656048204) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 126458467762266) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564384919) (lf 138003206307928) (lf 14564384919) (lf 14564384919)) (node (lf 3252619) (lf 130854232637520) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 14630469672) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1080976068272013388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1071946878649925640) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 1270031589404983306) (lf 1409130) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 5704884293) (lf 137999044263944) (lf 5704884293) (lf 5704884293)) (node (lf 1958119) (lf 6493929535256949604372) (lf 1958119) (lf 1958119)) (lf 3506547)) (node (node (lf 2885984291) (lf 918834387998048310) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097415308) (lf 1130507970409906202) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 8191210137324945391642) (lf 811059) (lf 811059)) (lf 1008926172627337306))) (node (node (node (lf 2751602697) (lf 1035947771532460122) (lf 2751602697) (lf 2751602697)) (node (lf 4228243499) (lf 16107044970) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 1130534361910591562) (lf 8120901719) (lf 8120901719)) (lf 3260687)) (node (node (lf 3422773267) (lf 1008918473160097832) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322647) (lf 8855464092651374805076) (lf 135802505322647) (lf 135802505322647)) (node (lf 1004422578034032798) (lf 111063023042568) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375445)) (node (node (lf 121506840682645) (lf 981901278542774356) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172895966150788) (lf 138004682096648) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16644964580) (lf 7969759133148945661972) (lf 16644964580) (lf 16644964580)) (lf 3473791)) (node (node (lf 6778331173) (lf 8855419040162426601526) (lf 6778331173) (lf 6778331173)) (node (lf 62128917192781) (lf 1130525562998865952) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 8191327234213792120864) (lf 1859763) (lf 1859763)) (lf 10470015016))) (node (node (node (lf 95118293082253) (lf 131951865233514) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1117015865776078944) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 747678904554258440) (lf 136904298930389) (lf 136904298930389)) (lf 3178785)) (node (node (lf 117108525670533) (lf 1080983764853276712) (lf 117108525670533) (lf 117108525670533)) (node (lf 1432179319744348190) (lf 1035945569153761366) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1859683) (lf 130849266335752) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 4228112407) (lf 119858311020634) (lf 4228112407) (lf 4228112407)) (node (lf 180325813190664) (lf 1130488178797658132) (lf 180325813190664) (lf 180325813190664)) (node (lf 69826572574827) (lf 1071938082557263892) (lf 69826572574827) (lf 69826572574827)) (lf 1409163)) (node (node (lf 88859811120685952352403462) (lf 15302393956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 134702523793446) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 7969786164642314584102) (lf 7986667575) (lf 7986667575)) (lf 954863187030343734)))) (node (node (node (node (lf 1597573) (lf 119859653607514) (lf 1597573) (lf 1597573)) (node (lf 1342130966160039946) (lf 131955623329876) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 9002984002601856041108) (lf 1130514568956166192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 7969876242132420296752) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 918834384642424872) (lf 1433745) (lf 1433745)) (node (lf 450611) (lf 8486484170782192386124) (lf 450611) (lf 450611)) (node (lf 14832853149) (lf 747685501624123400) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 5972877333) (lf 963870387358842934) (lf 5972877333) (lf 5972877333)) (node (lf 1597507) (lf 8855473106447699329120) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 7453160222693544607756) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 106113677893777) (lf 123157516910646) (lf 106113677893777) (lf 106113677893777)) (node (lf 1495239061920104460) (lf 1130507970141470742) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 7969849206241004863510) (lf 62129856716849) (lf 62129856716849)) (lf 868359))) (node (node (node (lf 10000375941) (lf 1035944472997576788) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 14630764634) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577716439) (lf 138004682702958) (lf 16577716439) (lf 16577716439)) (node (lf 3449251) (lf 7969876249829001691198) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 868392) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 8265105231896812109908) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 972868784883023880) (lf 69825364451359) (lf 69825364451359)) (lf 3408201)) (node (node (lf 120407194837147) (lf 112163072344140) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128261) (lf 137999849668616) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007335) (lf 7969714097152671875092) (lf 15504007335) (lf 15504007335)) (lf 3424633)) (node (node (lf 11476967587) (lf 8412670160794827784246) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 1130525562596212762) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 7969732118148251156512) (lf 2056437) (lf 2056437)) (lf 8456585227))) (node (node (node (lf 221195) (lf 119857237442650) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 16107159664) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 1130534362850115672) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 12013707411) (lf 963886874261880872) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1117009264277127252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 130854232637448) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 990879889489084564) (lf 1080980470345105492) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909071) (lf 1130488178260787212) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545429098538) (lf 855785094202769428) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1278091)) (node (node (lf 94569074278532) (lf 8855446061760190873654) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839167571) (lf 1130500274499485732) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 828759099465662500) (lf 2007269) (lf 2007269)) (lf 112161730035788))) (node (node (node (lf 112710479093893) (lf 131951865348208) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795094032) (lf 126456722964582) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136354476007636) (lf 81369229328392) (lf 136354476007636) (lf 136354476007636)) (lf 3227941)) (node (node (lf 116558232961156) (lf 123152416636968) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 8486511200076538052698) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (lf 3375461)) (node (node (lf 10805829783) (lf 1080987067414872160) (lf 10805829783) (lf 10805829783)) (node (lf 58829979639883) (lf 1130496974890811412) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 6051252714582900473878) (lf 69826572574799) (lf 69826572574799)) (lf 125355869110283)) (node (node (lf 100067236438178) (lf 16644571256) (lf 100067236438178) (lf 100067236438178)) (node (lf 1531272257522516036) (lf 134701315129382) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 101166210482214) (lf 16577781975) (lf 16577781975)) (lf 1035927980323160118)))) (node (node (node (node (lf 1335443) (lf 136352328024184) (lf 1335443) (lf 1335443)) (node (lf 95669055742090) (lf 123159664394326) (lf 95669055742090) (lf 95669055742090)) (node (lf 52232775720983) (lf 1130534360165761072) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640414) (lf 107764488208452) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695883) (lf 1026920777309929512) (lf 1695883) (lf 1695883)) (node (lf 417829) (lf 8412724216084984234060) (lf 417829) (lf 417829)) (node (lf 14832804045) (lf 87966299193352) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 2214764553) (lf 1573036) (lf 2214764553) (lf 2214764553)) (node (lf 14161584323) (lf 1080987064327864416) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 864779649745649808) (lf 131953610063926) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713566560397) (lf 1130525562327777302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 7969876227838769135638) (lf 16175194349) (lf 16175194349)) (lf 16107266160))) (node (node (node (lf 13221666949) (lf 116558702559316) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 131956428636256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 1071964470836330564) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 112163071557672) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 981901274113589332) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195735) (lf 972870983906312200) (lf 123710025195735) (lf 123710025195735)) (lf 3195211)) (node (node (lf 981871590655615114) (lf 954875282731991116) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377247941) (lf 16845832200) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 738671708118220820) (lf 16711999717) (lf 16711999717)) (lf 3539321)) (node (node (lf 12013854883) (lf 954863185017077814) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 1130496975696117792) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 882806692772347936) (lf 2056439) (lf 2056439)) (lf 12886179880))) (node (node (node (lf 1269899) (lf 1080987066341130336) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1117004870659801164) (lf 16040468655) (lf 16040468655)) (node (lf 8120901717) (lf 101164465094664) (lf 8120901717) (lf 8120901717)) (lf 3490073)) (node (node (lf 14161207443) (lf 116556688949288) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 8412724221582542372950) (lf 12886417590) (lf 12886417590)) (node (lf 123710025212065) (lf 107757508788232) (lf 123710025212065) (lf 123710025212065)) (lf 3490135)) (node (node (lf 1302559) (lf 1008923975818674262) (lf 1302559) (lf 1302559)) (node (lf 15436792014) (lf 1130496974353940492) (lf 15436792014) (lf 15436792014)) (node (lf 16175177933) (lf 999900282278887444) (lf 16175177933) (lf 16175177933)) (lf 11543052299)) (node (node (lf 1026915284114751620) (lf 1035927978309894198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 1103489671851704356) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 972878685588357156) (lf 8121147495) (lf 8121147495)) (lf 123156846313568))) (node (node (node (lf 7526974222789667537028) (lf 12886310952) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 12885934186) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224209946) (lf 720658405899026440) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227943)) (node (node (lf 5838921751) (lf 1080989262411497512) (lf 5838921751) (lf 5838921751)) (node (lf 105565935550622) (lf 1026940570264436826) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 12819095707) (lf 125355869323364) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 1130507970007253012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 7969732112650693017622) (lf 69826438291535) (lf 69826438291535)) (lf 12214255627)) (node (node (lf 1035927981531652258) (lf 119860458373196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1531272257522401300) (lf 1130525563401519142) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 882796791798988838) (lf 206716307161176) (lf 206716307161176)) (lf 1573020))))))
set_option maxRecDepth 524288 in
private def p32139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ec3ba8efa9ddb184411d80470c4a3bb479bc25100b2305c5e48c4d01723cce1de8efa9ddb15444464625977e300c5d48c0f181202e41258057019a000e1de847b00050bfe30886251dda017417f8ef304ce3ccc11d8f35837a088a799cef31e0630da789c1cf15bd3c0e18282bb05f93bce17f8be918023bcc1018b4e9de70bfc5f48c01035a012431286111de6021c046815f1e062f447938c1f0476098c1818f0d854e3cc277bce9304e93bce17f8be9180206b40248eed00ba3bdc3128f13183e09741138c1100b209347798f0d06060a9c0f3867f0e62193405383b101213c363128eed044e304412680590092061c62c8eef01221934317867f1dfe0a9c7864ef39e26307c7938ef317a13c3678682fc9e270bfc6008eed00ba1894308826f0476098c111801f1e2e2ee402b8f131dba02e45e88f1b186d3c4e1318eed00ba3bdc1d88eef014e061c62c4edd848e261e0248efa85ff3bb4312822b0462304460f8059048a0bfc0af8187030605e462c8ba117a23bbc02380b91dba30044c38efa9dbb099c0da8edd03ed3c4613382d685ff3c447768b4f05fe2f4477b8f13033e05345c28c37022a0af45d04f1385fe3c4a78ac1471e453c4617f8bd11e220bf217fcb4f1e2a046417f4f3184ea3a4c0f34eed8c4a3cb47938bd11e62060c7768ba09e631894796825d1e1a0c02797c7430cc93cb63088f2b847a090403082631e513bde31286110126025404b830105063bdc11e82411e5306dc1114ef78c4a025404b83010506307c77180990126183c03980bf070e31545e88315169e313c78182bb008a016c6008247040a3bda360c6650c631d0c325400382621994334862b0c62192c360809100060dea793c17904ba0c241804f258cd21c5c3604f238c1e3c8602f813e9e3f0bf478ec30304ba0c5278dc179060e0c0278cc11917413c5e0bf8ee89e2b047c08c8b8517423bd606981088cb3196438b86808c4b3c5c61b8305183e3bd443e862503b22fa41008c011e2a0aec1814f179dea0c0478ac87d0c4a099c12e8c01183e08040ec8be89deb183c0c3817f18b23bd44c14f1397a23c461838c369e1f1d243954f0d860a30da0f0c06103c139fe0318e7e9e1718cc341474b8e961c363a2870c9e130af40844f078d06024431986509dfb183c77e41e184c6087a0ecc1d9002a0782782c2bd060e0bf2781c15f0c1e05840b18bb917423c0602f8efc811702340458eff8366079a17fc2ff17413bf606d81429df709d477cc0910d2e1d043244ef78c1e02f413a86970c4e192404883b313053bd65dc860f08f6249a779c0bb18a93bc601b807c9ddf183c1dc89839d3a313a312c98305d61894133825d1802307c4c388911c9e224a312c6250606060c0bc8ba117a23bb608c8b4e9dd7262c5f44ee3812a025c181498f84ce262e0da81f6930718944c14987840a2d3a4c1c2fd186e182c1838c5717a204945a74625930618943058c368e4706d40fc46398c721c8a4c1c983169e014444849838c4a10fc175870b112601445a74967862a0c02385c5dd1d961882312cee30e1618944c3470b8b7e16dc306853f057a315c62a8363188e18f618d8ee08c6f005c01181d68c4b3b8c4c78625131614f44c185e509ea18f43a686370e0e148231ec98f05d61882312c60f1dc625cc4c782eb0b9216fc77585990e3a18f438587470c4a188425384b30b4e259c2aa843d08f6060c0828ee917713bae62b8369169d3ba63078ee780be050a772c43d078a1322771c46718ad393e2ee8e4e9dc317242df835b06ba0f1421e4edf86b60f142724edd857630da17fc2bd186d0bf617f80a105f93b6e13585931db3028c1804ed78bb211ac3064ed5837e07042e94ed387f218ee36b86030c761cf2765cecb0e8d3b462ef85fe9d9f17743114ecd8e6a1a7e3a2869e9d9718f439986029d9317d42ea82dd0c193b1e2ee86029d8b3a140124ec38da60fe2353c7490d4d3b0626c8ebf8da21d143774ebd87b20fe275dc0ff055d1b4e39c86d28cbf18ec32f4eb980a211446464eb7833613b236dc7490db50a261448281014d167e2cf861a9d6b17bc22680ff08453ace2e385b91cb50876130821c9d63127c2b1833f07493abe30f85990e8e1d2438e4ead8bfe3aae26c87370e721bc2754c4431d4f0f5c1fb4ea5802600841a44ea38932068c0d08179061d3a8606b80f09d3f0c8c7334e9d80c60efc19183889d37034c0784e998a52174a74bc0f1003e077274ac2771d2719ec3a086969d23026405181a09d1f0d6c2fb83589d1b0efc745c35b1d1314a429985d29d0f027c0124e85837206ec2e94e83877e0d62740c063169a39fe1e083889cfb17cc2624e7b8c1611da73cc55f0ace25ea73bc3c9014d39d624d83aa9ce717042e6843c9ce30ecc1e94e6f82ee06820d4c49b075d068e0d48095034539b62b3861a9cd7153c2a485f10c1939a6061830b0521399e03183bf070539962df843d1445398e5a2847b169939860bd81a109be186a264c31b06b5131626480a30989397e2b38e5d8b9216ec72dc4a30c3539661ba85589caf18042838e558e6a1be63a286f89ca7126c30d4e5181b2038c0ab4e4f8c0218843998e4d8e921d1a725c0e3027939261f283e7004915ce2b885730121391e0de826103fd391625483df08f9390e22483cb06d52a8e1e683d11545) (ReplayFast.packedGroup 6 0x199473181308caf016c0bc804904962144048864b0c561a347c48b8f16c6195c0a289849f13016c1258f8183663d3e2a88214930b2e3c5bb81151671214605a80af165118be7a3804901221934317867f1dfe2e3c5b1865718111d761008205166918ce0c182bd1e0a0c0c04e80a504c618cc5df810901a62ddc08f8b388c671dd43198ba30eea04240698b6f023e2cba319c7750c26183c084810f0042034c1c4815710a218cc595875d170121465988bc90ebb08142a888b68c67183c08f8121168a2d2c2a8842b1cc62142313c60f1d3a2d12029c2ff0496000c7c380530c66060c15e8f0506060274052826317d604243ba8ba7177a05847c686130c1e0084069838902ae2fd42a8875d10a2024423d864917fe189c265866f09a2063a319c00300a63e1c17f86110c1e2e34319815f02c605a45de8ba71e36017c7748f15014a098c0108f2d0b4a2fe45f583890b2e2fd42a8898480a7014c02b8059174e2fac0bf8f4e8c673e240018b8d1f02011c17f8f8d0496184430780910ca218cc38c8f9317d63e3c5de81791e360c1c05282fd054e3d5c20e84cf17fe3a745fa85510b4a2fe42cb858309662c1a7c9c06104c6088c0db8bd3040e2cda7c4c003171a3e245f582631ef63e427c4c003171a3e247c8cbbd1f1f046459b4f8b9d3a2fd27c4c05900063e0417f824b02f23c6c18380a505fa0a9c7c38f891f163d5c7c6c3b717f13e2e307816902e22e9c5ff8f23028a132c2708b75022e2ff27abc04701223d5c0804f898c1e10742678bff1d3a2fd42a888ed096624327c3c0b5166d3e0606380cd1f013e1605e80909f070c741d74f819e2e2e9a7bfc0a3060529e63078e9c94ef29dc53c857514fd195e02d860f1de22ea4048864b0c9a18ac31786650cae04c4080847b083a133c607498983c205fc77480d516ee012412583071e2a0bf45af82a7005a019c31f86410c4e18ac33d869903da09dc2b6857513113df60b1816917453dee2e585bf02f23c6c16b83029ef31d0c3204ef99df209da7bbc60f15013dd672686f69ee73d446294f0f8b663c3c37b4f71807201f27b7c059009206cc7ac82151edb19f47b5c7430d193d567aa867e9ed3066c18a4f6780923d627a8c3c51ea13d965fa8b451eb202d474a4f6382c23d860488f5f80d219243a0863e930315bc4c04635812218d43294f5d8c9a02427adc1ab04453d660d981e89ea7172c2df82d7062a0bf27a8c60f1e753d3e77482631e9b007c1114f4184c6088a77ec2a71dfa0bf279fcf1517813cee21c84ce9dfb0c1c609477b8c1e0eec74e8c168eeb017c77e400380063cb40f082ff0eea1dec6024b63818e033478b8ba88ef70bfc00187750ef60c5417e82cb1ea52a0674e8bb08ef72a0417f80030eea3cb4133817906020c0c165877b16c53ce67a780908ef72e5412880591e7605a43bd498d9ea225c61db8b468ef7011c057825100b21dec4b880a707623ce24b8c6110c1e02640ce85a51856132c2cb8c33131a25c425689768ef7018c3bd8551184d3cee5d68ee90026007c0eb8bdb015e00bc79d8f3780ce09d43208eed8e861a62540c2ff0006304c3bacf2d03c2099c309860f05763c6c18181f70136028c0af818702fe008c0d581b502b20e243ba8eed175630745408c169ddb011c7768f3f008e2f847a08f369ddb184c0ac860f175230246078a8188f61f723bac183013607847768b8e8007099c00181b50eea3d340c181791ea529ee398865694f32a0453d857914f13d5e32b8f558e6219327a9cb95167e04645e24f4d84ce259c02e8f3505fe0c0418180a7062a0b2c78a8f471e9a304c12583b1172a011c7a980b51e73024432486270d2e3ce413c4f53808e0ec47a8c24b1e7a2d1c04885971e9f194413c869d8c661a727a6cb9502d22eb27a5cf4b176e05c45c34f4b82d205b45cf4f498aa22e627a3c05700b22ea279ec0bd016a2d1a001c26700ba3cd417f800306020c0c15d82cb12ce0c540538f151e7a30145ca8c13175a09440b480570762011c77d80bd18553d0e5d5816917213bc65d48169171d189602e814d1de1000e0018267030605e47a1862503ee0aec79d4f4397162eec08c8b348c4b05e40c1862517822e4408c8b3a8c4b0bfc133805d1e6a000c31281790306061c0af87751e863d1605c80bd17953d0e12880591e861a5c3138649172a30cc02383bd01213d0e12882771e73165c6154f2584ce1dd615d81f68c4b099c0fb82bb1809000e308826700ba3cd411d82ff0c1e005400f80231e2e1dd479e80950146057c0c3817901020e241c5800303061892001c01f1e2e06ac30882671e6a08ec02c82511e72011c0018f411756307460b80cd077a11ec2a8837f1e4a04c2334c7170cd13d061038b451e7f094402c860f077615444b782150d1a18ac325809101722e8c23d8bce80072f5c5d28bbb17ce2f8406680b900053cf6133830305762f6c79dcc13040e2cfa79cc61104ce3cd411d8eed06060aec1658b949ddb007c78b80230c1e028c0c3818307122e1c5cc8b9f0aa211ec4b746258c4a2e3a3bac61104ce017479a823b05fe1dd40f9888a92cf025405f896691172234449857911151dd600f8f1700460054308826700ba3cd411d860f1dc60c0c04080a302be061c0c1817907160e247768b91171e2e245cf8b871732092c02c80b9077a)) (q (ReplayFast.packedGroup 6 0x3540ae80650eea3b3c5b68fa3823e2e227b8cb2f00a222da78fc6930dd6191a782c0b717653b4e06082310515399602e80c104623dc2366cf27175518d631a86cc982706f4130822297b703ac41c4b8384b607da343c7250d0d2dbe5b78b89024a2cb25b7c11d02362cc2370cb9d179a04645a545b78c160b92044c60f14a628c404486e1170e16dc069810902ee06145db84ad16de28f22dbc0890dc22e1c4f986130b6e183c2e48bdb176e2e0c51e84c5085610545da845914292e0e3098b831f612f6e3078a3114a627cc25384ad147a2dbc5c1c19b101d2dbe30984e88dc3203c3ba80890c1e28c452986130dc203540a28ee903022e7c25684e914791b8604487750c2616dc2e486e1082a2dbc1728fa896df183c5188a5308d611bc51184c51e091b8650a8775011203ac5b640fd87b2117c7694089933a022415489f305d622dc07e8bad174e1b841858fa3175609a40fb8b2f036a081c5d246e196de2e8a07ec99d01fe288c07d879b0c1e28c452985c901fa03540a08ee9028a06041888e6505ca11b451e8051095a2d3207ec0fd16ea1b845b8811916551b863cd860f1462294c0ba8143027e007c0cd81f7147a029425684cb170503f64ce80ff1446184c2db85c901ce04540758a15082a11ac1728b3e811322dc0448fad175e308c07d86e116fe0b7c08980fd06162f1a370c60f1462294c2e480d51dd2060461f84b3095a288c7328a3d08da0b9207ec611182a0c4c37081751e2a090449740898f3622dc17e80891f6e05fc181826704ba03f478f8bf1182608045ed40fd933a0bf445b879b011203f47dbc613175a0c1c7d8c157101d0226308808b175a3ed45d58fb1174a08040448ba70476099c79a4fb181163ed45d5898f1f622e9a7dac30505f93ece2ee86009e3f3c7c5d681791e4e3c5c78a801f00263cb40eb4f1f9e3e05fc5d64fb1840a2cba5b7c119165d1b8602f860f0c2209bc189817502863c5400f801303ae08f45a08223040a09845f9405380a62fb2315c7450dc103f63ba86130c1e0c1c182817f027e0c0c0ae826b00ca2dbc07e8ecf0c562cea5b7cb8916de047c59647378e721cda7d7c65101213eb65d78775172d3eae7938f2c96df3eac0c18775057a04240698b6e9f572e1c0458b6c9f532e547d3c77517591b463a286d09f4b088c6034fa397722eac3088bb30b4a3e862cb8a4e9f3f066c1894f9d8bce12bc3114f9b94f230e27c9c05f1f253e560bf83029f27088410f801f01423ba23bac17d0ee93e4602f860f01aa05240a04625817e1892767c119022a2dc478a8b528e8f1d243a38ece9ea73d4c43e4f87975215445d84f5384de3d4c00180891f0d3d4e0448f5310fa3e1e5f88205167d398e7318b2e9ea709ac7a983030112078416585310b1e164c0fc859507620f2400f8f171e8e3d2c18182cb172a011c6028c2b048a02f479c4f5384d6022413780a3030605e42c985391ea53df6122824717d50dde1e484ca811309bc044805304d62f4c78d837705763e445c64377811209bc029887d06ee09ac78d8bd31de207847a3860f0606028c0c385930b2216542988b8d17d63e1c5ff8047048a3ce47bbc3b91f153c162598b9e97a7060c15e830286ef09bc029826b02fe3c5c181801f00260aec59b81d7040e2f4a045c0d51e2d0226045808904d63c6c0f08f4506ee004c78b8f471e123c144c482050eba2cc4596803d1ecb044c5954f0983063c221bbc1e106ee3c5c7a3808904d63c6c7a2808b048e0124297858f0b2616541d88f389e0b2ce47c48bbe931309ac12380491dba0ec42c985910a3e165474a8f5886ef008400c801f011209ac78d8f450116091c0f1804903c2183c0eb875d110a22343af8efb07620ddc2c985910712147c2ca8f651811022e044826b1e36091c0f0815f010e25c418182a7057a3bc4774801f0026075c3ae8ef70115222e5e4816317310226497868b02be0bfc12381e300920784307808912e215444c48ef11dd2007c00981d70eba222a778cf7d170e05845c4498985fe0784345808912e215440af860f057a1dd418180a51eee05b40b08f3b179d25c60af8bbf02c2058c5d48775171d02263458089010e0bfc0f08f051e36027405289711de22ce4102898892e3091c0f180490c1e15444b882051117222c449851f0ade3a747b2497182be183c5968b4502d20e2459780211dd11a2e137862a8aff01243278681012215fc0f74633842a18c604886310d1918be3a0868a8c5718bc17f80530c663e4c4b882ff00a618cc3178f93017201241258f9516720164048864b0c561a3412581b300b208542a886269f2b0184131821f04463cb4115801f0eba3c5c76e8057165d3e4e05c82051f2601841318223003e008c78b8f951dba015c08c8b869f2b183c1d883b707760e246244f939f2a3e4c1dd8a791f3304645cc4f978c1e3a746044f9580b23e227c9c20501723b727c4c119171d18be02982ff0c1e18bc7a28b31040a3e247c7ce9d17913e2602d8b6387763b72317c1791e360c1c04b819f0c5e0edc1dd8a79189118be3078e9d060e0bf41538f1b04c60124125862f168a302405a820500b202447aa8efe8caf1cc433f462f860e0bf41538f1b04c602940bc86330496016c32b8f151e7a18bc1028b2d165e0334024860f012218bc7ab864b040a10743158b2f099e) (ReplayFast.packedGroup 6 0x2f2423d805702be3f7434186eb0cd604c2805cc3f1ef62f3a318c05704a6057c04a80a1008a08141018c1d17ce0a447de8ed30b42303c5b58c5918a606cc05583b70c62084a801cbb702f62e8a7c5c0cd00ae057c4d084b5096601347ab4f7782322ef40bd8bff1eee028407d8f7b17e61a045d3805702be028c04d80450c1e400c60085910b2a3e2c5f58223043e008c1c48bf508f640141428bed016a092479c50058c1e27aa7c5c119177a05ec5ff8681174e183c8028f8b13d5401605080fb02322ef47bd8bf3049e028c8018c010b2216540bd8bff1eee40145f6830b17e140163408ba700ae057c02280b51e71400e08c8bbd02f62ffc05080fb1ef62fcc3408ba70c1e187451b8f8b88f63e2a7fac51f06bd3fc674e8f869f4b028404d81ab03663e927f3c31b06b13ee601480669f47147c2c94b7198223ef45f4468182ea1a047dc8ff5014602847df90031f463fc45b84fa380b2016c7cb4b719f7e3ee40ba8b7102322efa5b8cfb902ea05fc3ba815f008a40147d18119178e2dc4127802901223f9c3245009849e091460a5007849e094429c8c4096e32d647c88b70a00b05d47fc50039f7205d40c08f549fff3ffc800ce9d18993ffe05180a1077614e462c4ffd8aa231327fac11917793fce29785929eef183c7bb4ff1877a14e47774fe984ae30425eacfbf17aa262e050898a9dd70a9c0508eea9f731a04096813f0eea2e347df8b8f14f22e642a88ba116db028c05085388d0305d40c0817f0eea057c05080450d022e245cb8b9f0166094c7f68fb91fe22db40488b550c9200a47f3c7410c7e019a7adc0a101363bfc0f38f5b171d3ee63ba817f0d022e5c1298175171202cc7f485cb0b7e078c16d804506262e4410287811fe91a060ba86811f7202cc7a28bc09f731a040ba8fb9040a04645e04fb99fd205d40c0877502be01147f382531f4604645b88bcf1f222d6402a8fdd1f721a0a7eec0a101363bfc0f38f939eb62efa340c17503021a047aac119179d2d761de8eee8d031a047f38fe90eea05fc2e585bf03c60b6c08c8b5d11492f967aa81ec96bb05d405180a11fe51a06096813f02fe080c3408b5d1f062f725aec0a1012a1a041488b5d02ea04645afc5a117a12d760ba8203025a04fc05081811fd21dd40bf85cb0b7e078c16d80950d020a445ae855102ea183c08c8f8e96bb184c5dd8b5d1f7a3ffc6074b5d8c262f9c2d08be91ffa2f92340c17504063fe47f4877502fe172c2df81e305b606040af80a30142026c0228fe704a61a045dd8b5f17aa2f9c7c98fcd04460a145ae81ab0b2201547ee8be90c3a0bca5afc1750302184c7de8c0f16be3ffe2d08c1118163ff6274861d09ae276a5afcfbd02be028c04a80a1051e16441188c1116be0ef430e805501220bcc3278ffb8e2e1aba5ddcbbf1f7a2eea7fcc0b3016e2f2a340c2531fd204b409f81750302057c05180a1008a1a0438b86af05e604645e78ff38c3a3f245e84fe782ea05fc7f34fe99fd23fca7fbc5511d3a30e27c1cfbd180e028c04a80a10136184c307861105223b4c2d08c410aa230e41c38f8307113fce0ba817f0eea01145c48b970166094c7f983131fca08143c18ff58eea06045cf8fed02be3bea7f9c77503022e7c7f6817f172e094c0ba8b890166057c05180a1013601143078ff1012219243a0863f16da2d54014806907160e1c5cc838f17352db63ba817517123e4408f8b6c9fe3016402a8b8f1fdf3f345aa4fed8c1e0ee47f5ce9d17313fa60ba817f05523f9e08c8bc69fcb30541548b908d0309340d980590c9e1a0404881ef0a3e15ec2c98eef18b129ee12e8f948ccf29ec33346938dd61a4a794c5a10b1d2f5e5eb8c0300c23ca27f1c2bd1f693f865e3830505d13f7e0d982ef1fbb1ab435887310dd619fc32881ef0122147c1de8eef04be164a7dec1b71f793f6e1c48be09fb30614215810a9f8f05ac02b8fc69faf07747eac1b704793f4e0698f089fa30c4c1744fcf8b420a427e6c05d044e087a7e5c25f1f9316842c84fc785de04bc35886eb0cd53f1601c822b036e075a7e1c64b01211b0604886c1025d3f0618582e89f7f01846094fbd80c208941104fa3822a3e8a7dbc2bb06253c960da8f248dc32dbc3704fb181a6060c0844f35822a2df25b9c4a9162529f60bf873f84ba0c02255c3d907ed082602c8212827f22dc0448fb114a63dc409f8b731f7a12ac3ba805f0b9616fc30881751e2a3eac16a82db03c6304c11e826f01860c2c12d829103f2150410486890d6a1cfc7d98a7c96e704fc7b8805f095605d47748f15003e3cd209fc4ab1ee21dd47d88fb71716017c3078175027e051408a8b729f6f3dc40448fb703ae3ef63ba85cb0b7e007c0da8f1705b53eee091811d16d93ede02f86130c1e004c01e80390282050c0ba815c9f6312ac7b8805f039205d478a8ee9003e24bc79ac611048208fc3dbc259044512ae0228f710eea017c04482a7116e183c2e585bf1f6202840af817f03020b6c79a804b1f6e2c243db8fbb02323eb45cf8b8f049e0bcc35886eb0ca219d404884ab031d3eee0228bc7179e2efc12782f30d623ee6375865101220ee453c8bc89f6f05fc0c080a301423edc5e38bcf0c3a14e45e84fb78eea05fc0c080a3014204647d68b9f0c3a2e8429cc5390b253ec67b88ecf80be183c09f86131dd2))) (q (q (ReplayFast.packedGroup 6 0x1cc433f88e91822088c0d581b717d2080c0f38125054e30dc2db8c5691d31a045dc805702be0114777868f8122192c3a1868d0366084a25ec69b0ae6183c25e8bff0d1e23361dd90008d1f1a3c60781b30d022edc02b815f008a183c048864b0e861a3410c855120011a3e3408bb700ae057c05180a1013601143078223004606ac0db838917ce313410183bb139112f634d863102ee060c30788e906261a3c5af88cd097a2fcc5fa861d14d912f60508a77097a08141018bd694ef060c0bb83130142026c30781ab1f4a088c30e8c0914db11ec53644bd877a057c02280570122193c38b86e90c921d0434b818302ee0c4c3568a770a3e0ef40af80a30142026c61c8c07182a11ec111802306c209dc20e8575097929de30e8057077a183c5368a7708f6305a5afc631030605dc18983bd0d02057c050809b174e2ebc5d58ba90c3a081411187a9035629da347c631030605dc4748313077a1a040af80590d1e2e9c5d581b3040a29da474c3bd0d361a0430788e9027e2e9c7f8868102be028c050809b008a088c7e68fbd004606ac5ab8ba500aa2d5610189c991821ab2474c3bd0d3618c40bb818302be028404d804500ae0244326864f0e621c5c33f86e90d1e23344748bbd178e2f245df8bbb0c3a11ec1118203097a007c7ee841d054e0432474c3bd0d36057c022805701221a3c466864f0e2e1ba432487410c7e18c40c180a113921874474847b18123f347dc8b669393015c0508c071f9a3ee45b248e98c6205dc0af84b909ae302c34080a10c26183c7e6815910ad233605180a10136183c1b983890046088c7cb468f877a1a6c0af804500ae024432787170d5e18c40c1860f1d3a057c30787810d1e30e23c0c61d05e11a6e31881771ff118c62b986310d02057c050809b008a2e1c5c68b9f00ae191c7f6869b171e088c01181b71716080c3c08ba104aa233435680b501563fbc5c848cd8146230628f835a8f0318c43408b870ae62e7c04d80a30c1e028434d8b8f0446008c1c48b9908f62e340db8b8b04063fb4323805702be011430985930a3e1e043568253172e3dec5c48b9b09d2135c47446ad9e0e07a234dc6310ae62e7c7f68b8d0c8e1a045c3805702be028c0508045049a1a6c5d085930a3e1ab40f486830dd619440488781816e2e6a356c2051d2a2e4234dc6310ae62e7c3408b870c1e29e45cc868f88f615ee2a88a308ae718c40c28b8d0ae608145c88e950d022e1c0c38b9704062e2c7de8b8f0c8e015c129817b171202cc0af80450af62e8430782190d1a1d0c74e864b17320eec048457b830a18c45c68573040a2e4474a8ba104062e2c7de8b8f0c1e15447f545738c6206145c686470d022e1c02b8187172e094c0bd8b890166057c05180a1008a183c2b981e90a3e15ec2c98b9117423a745cc83bb0122192432587410e8618fc34688c11e9e2e3a2bdc6470d022e1c02b8b890166057c022826f062627cc34d8ba10af629da323c0a1013606ac0d98223171d15ce0228631030a061c5cb8681170e2e340bd8b8901661e0402b825302be028c05086830cf61bac3a086510d2e191c7f2831304f627cc2ca85730b222e82323c1850c6205ec5c480b30d022e1c02b8b8d030e2e5c129815f008a1a0c3758651012219fc39886ad0d1e191c05180a111822e3c0d982f1043215f47e48ba091831a040c28b8700ae05ec5c480b301423f347dc8b548f03094c0af8f5b0cfe1cc435682ee832b057c30786830cfe1bac398865b0d5a040417984af096640140ca89c88cd7183c1dd8f8e8c6304647bb866b055203ec2e585bf05d60b6c44a82a904a61a040af80a3008a081410186311746400c5d68bab174a0c2c7de8f050f023f7c5d4463184060814154825302be028c050804500ae18c45e08ff9177606cc4d082ef0d5a1abc39887170cfe15fc0f78fa317a118c610282a904a605ec460863118660c2c60e48c18c1e3e2c4ca466b9eee046407d868101422f34805866b178e2ebc02b88c1040a080c6118c1506163b4a460c6810cd62ebc08c8bc71eee03ec2e585bf05b602845e6900b119a308c5af88c09d2b028c0508fc891831a045d7860f1d3a30e423d88c094ef095402280b50122192432687410e621a5c33f827b03d216542b6851f14ed2d7e3408baf00ae3e940af804506163f9405a82470d363ccc620469b848e028c05085930b22147c2ca8e9503d119ae05080fb02322f348058f770d02028c7bd8ba316be19ac34d8247049a09545e08bbf17a2078414285908d371a045d1805702be028c050809b008a2f141828bc1016a3e0c5e885930b22147c2ca827b0d361cc433f81e91eb23e4a7c1cbc1077a3b725afc6811746033402b815f012a02841028203178a2f045dd8fb5060a2d7a5e6c17b030e2f1a5afc2a705223fe41268b5f077a3d5c20f8bcd0c163f82769c15f012a02840228fa5182a2f741488fbd1da616847c18c0716ca310412680ab077a18ca171c60b05c52d663a2872d8e5a16ca466cfa500ae057c022860f119a079c34186eb0ca23a7461c83b9012202dc61d48cd8146028404d86130c1e1844123824d182a301c1118fcd00462d941c48c3b075630e41c788968cd73ddc08c80fb0142184c30786111ef60bf41538a79179211ec3358247049a2f045df8fcd16b22f2c1d5838f119919ae02280cd14f2) (ReplayFast.packedGroup 6 0xeec6118c3f0ca2303c2a88bbf17fe15c40014bbf842619ec60e8205116d19ee178825d177e0c02328c05705e201140308c1304c62ffc111830304aa06ac0db82a717ce080c0f386830cf61bac3a086510d2e024413a8161183a3c9c5e74c238cd6084c62c83bb00ae01140b582570122192c3a186650d1a308c7df8c0f0aa20864004812e984719ac1098c590776015c0b5804504ae024432587430d1a2ffc6118f81181d308e1098bff0cd631641dd805702d6011412b8091184630741028c270b2e314a613c2571df1308e32487410c7e084c02b82591f9a3ee45b54be19e0630aa5e5c09905212f2605980b5016e30ec60c8f2717952eee0298bf08f030c7406083ae8427183c74e82128d030bfc620406b805201aa109c66b08f62d740b68057008a312405b82130486024432787170d5e1a0460487811872099c12e8bf5182e2d7e1028edc8d033124627861104c6096461c85a5182e18745dd421388f6312405b866b189e2d740b6805705e201143408b5518120944048864b0e861a341098b5f18720c0c00182cb1e4e262c08c8bc896bf312462786110c3a1e940538b5f0186169460b8bbb8b2e295a5afcc490c2613a45e484d71485084e5fa81b304a2015c1094b55808a0184609822317ea008c0d581b704aa2d545f0468188f6312405b866b189e2d740b6805705e201143408c0904a20244326864f0e621c5c33f86af0f022eec1818301054e2d7c5fa82bb184d2d7e0228eff040a309c1828c168f0311ec627816d04a21e02340c09f0cd611ec6278b5d02da015c17880451826088c5fa801f035606dc12a8be10122080c32687310cfe079c15381090606262c1548c388cd7183c74e8681189a015c0228c53016e0ecc33580a50486097c134826b04ca30745ff8c3f181e08140d9816b16bd30162c685951df12f06102827b1d263bfa5dfc30518652d8605a80ab16c11a06335826904be090c052847b02da015c30786811d3a01146248c1717ea02dc1da81b3040a2d7e04886ad0c92147c3a0858d0d2e165413b46818cd6099423d8f968cd70f1c7f944bd878e164a178c04d097a028c050860f05e23a7429c8b5e85e31a0425e8fbf1e8e057c05180a1008a19ac178817902f62efc5e08be98122192c3a18665026529b65d080cd02690bc63358681097a3efc7a3815f01460284022860f05e2061c0c28bbf14da3a7409986650e86192c0488bd5146e28c408c857d17a12f765cb8b9906f20e02178c4bd1f7e2f7453680a101462efc17f825105e23c0c6024bdd897a2f0433586811f7e3d1c0af804517ba02425cacbc502322e525eec64b0e8619947a3815f02652e2e30e8ffc8ca7194c048466b8d0212f47df8f4702be028c05080450c1e19ac0bb817902f62efc5e080910c961d0c3328e9d13160334097498b973e11ec5cc466b897a028c050860f1716061c0c28bbf13163a7429c8bd5023219aa5eacba107762e625dfd0071f7e301c29c877a93172e2c0c28681097a3efc7a3815f01460284022860f0122192c3a186650d1a3a7429c898b025e002406682191e922e824c5c4bd1f7e262c5df466b8cd62f425e6c3b318a92db63bd8b6c97172e2c5e68f55173d2f365c5860f08f63a747cc8bc8971712f45e08fbf17161a047a3815f008a060c5dd824f0122192c3a186650d1a04bc00482129783028c050860f0a722d747ff49838c1e260a5ddc60f187e3a7423d8c3897173e5c23d8c0e96db301c1288c4096cf103c23b4b5f897a3efc3408a7f827e29de7c38bb8870315441c0498b897a3efc5b348e98c1e187423d88568ef7093c7f445719e0630ca178c4bd05e215c460a8b6d000515c625e82f10ae21dec5b68c1e8ae312f47df82f11806093c3408f4702be028c05080450c1e024432587430d1a3a7460b8539183e085e2a8821686f3093c005800d026a0de410c42f1897a2db42b88681097a3efc7a3815f008a000c34d82f1179a2f1c5d78c41187e05dc3358b97012203343258f9b0e8611ec332813485e312f47df80030d3615c453f866b05e22efc18989f913e61544474466b877619aa178c17b0ae212f40018fbf0d3629fc3408f4702be011404886490c9e1d0438b86970d5e0bc430e82ef054e262c53b8be685e31a0425e8fbf1e8e000c34d815f008a024432787170d5e0bc253fc681097a3efc7a3815f008a2f440bd8c591dde0244324864f0e821c5c34b86af05de3bac53bc20704e923a6307861d11d205ec7c748e98c1e4002335c60f0cd60ef40bd90008aef14d40fc457194ee12f405180a10b22000c0c4831316be3efc34d86110aee15c448f823b036a12f405081f7186e0b0478c45718d0212f47df8f4702be028c050809b008a183c2b88efb040e23a40fb8bd513e6008c0da85511fb523a634084bd1f7e3d1c0af80450ae2024432787170d5e0a9c17745778d0212f47df8f4702be0114620857111d23bea2b8c5710aee29fa5b3c1851f112d7e25e80a3014229dc2c8800303120c4c4fa48e9840e23a408c8b9694ef18442d28a6d96da12f24e4c649012123a65ee8c230582262a34dd0090492301a318c60f07722a022dbc3b50772312225ec0a301423fcc3188183097a15ce2b9825504ae2fca2b9cc0104a6310225ec69b0c6205dc2b9868102be028404d8045097a30045dc8bd118b23bbc02b80910c9a)) (q (ReplayFast.packedGroup 6 0x93c5f4438182d605b461f400b85e2172c2df800b04ba0c04181830505ae0e041d8867b1f962d747b9467b87623ccc25c4381919a1ec4005825d05e20c0479382130c26183c79984e907022ef45ff84d715fa2be43d782890b222bec2b782fe87033c9c1c0825d05d619ec7e486808f631ec4466c00b05e2097461547b1813e002c12e82f11e4e1ec461b83808f63002c1e382ff013e09741788301060a2fc412e82f1186e19ee46682f104ba0c0c1538f270c2613a43d8867a919b0bc412e8301060a3c9c5e247b180ae011412a82130c1e135c57e8af90af201445f28090870305b40b08bce8017002c61d800b04260bc430785cb0b7e0e041d887b11f963a747a882db17aa31547c682a913a215f44e647b18c1e1ec45ae88cd18b11ec61d88fca87030e045fe838100160f141788fcb0ae6183c267841d094e15c4611438180160e047e582130c1e3a7462a87b114622e2c51b47b18c1e3a740b5805718a61ec47cb825916a91ec610982f10c1e18743d888e9014e096460548e9825a184c06080c302b223a21c0c00b0426183c1e38c5317a23152005c38100160bc430783c5187a133a5b5c7430d7d0e061c083b1076e0ecc7e58982870305ac005821300ae0bc402286130c1e0e0426784cb083a3f2c2b980910c961d0c332868d0d7e306c5fe8e9d1ea210a42b88bdd09da30cc0618b6580c209640534a6d80c60e1a1c0c3c50017084c02b80450c1e002c25c8381187e2fcc0b68e9d18723f2c2b986810122192c3a186bf16d62d9225cc60f076a0ecc80043818016084c3078fcb0ae63bf43078e9d00ae05ac02280910c961d0c35f821306d23d5425c8a37070205ac02b82130c961d0c3328135018e0bc45368c5716e310bc08544b98c9e1c5c374864b0e861afc0b5821300ae12e45b84f5580ae05ac0228b6b862e00341ad851f00a21ab21c0c38116d53d3e030821f1e930a1c0534f1981860682005c21300ae011430783b11e3230fc0b68e9d078e30e42b986810122192c3a186650d7e002c5b2c38106f6301c1c7865116c92dae30e8c4c8973184c307861116d6187425c83cb06f62a747cb865107552dae6268c0f06f619441c78b6a9e3301141e383b100ae05ac2b98bc997920242005c00b02693bf65ff8c0117a3187451b4bc98c961d0c332816b0267084c02b813296c7184c27482130c1e31645e8890b89ae28aa365c51f1e51084e3658bc912162d8c1098f4904ce14e400142139dfa183c10982f11216132c26786cb1da6184c77f4b639dfa084c2538f4f1e32015c178860f17f2306461182051d3a05a45b18c489e333c6410982f112163cca7a7c90b0d961a047828f498d9630ec77ec90b1dfa309c7a480031e313d2648582130c1e0bc426784cb0c263c647938eff885213b277ec60f04260bc448584cb099e107436586130c223bfc34083b71e323ccc2d28b691ea210a42768efd0b2e3d240b48b8d040a22e27a4c3b700ae2d7c5fe4efd80ae04b47a18b91019a3bf47ab4f338c1e132c26786130b9616fc12e8f2706020c0c276830508560b5a78cc2130c1e0bc448584cf0d9630f67a88429172e047461e4eff92163bfc782c26b1fe53bfe109860f05e2242c26786cb08520da461e4bc7825a05847788bc71ddf0b2c1814eeb81823142769cf27187539c63078c4b80c60e22485c3c50425241e483890b0af2243a615c301060a30aa5b4c24b04aa2fb2365c21305e21b2c05480b5015602dc60c8c4b16d201741e28c5114f239c2749c2a90aa22672738c3c505d6129c2e585bf18923dcc6118bf905b60aa47e5899d0aa23152628c25b014d312e5b486511815085e3468216981b0edc61389828d97183c74e821305e2183c36583b1099e30347a8842918962e62606c2130d960ecc30782f10762133c25382f10852308c08e8c508d973034127816b0426015c17880450c1e024432587430d1a1b2c10b8f51078a2e6426784291897047462546cb981a093c10982f10c1e0f14267841d1836309c5fe86cb0ae23d445cc4c1b8c1e0bc41e284cf183610a408e8c569883096c7e446cb8c1e084c17883c509961344267841d181a093c02b816b008a024432587430d1a19243a086cb094e2ff40d9821906ea15c460d852f0b1a16547388c239ee62e6a60dcf51174115c60b580570ae1085e1278057042d303653c8c23181a0edc1dd8c48981b084c178860f18363efc7a883c5171e133c214811d1819306e611821318663104109816b00ae306c5fec2f10c1e3d441e28b8d099e10a408e8bfc9837095c02280910c921d0434b82f10c1e3a4c05284cf1ea210a460d820504e9306e60d811d17213a4e03082f10c26183c308821f044606dc12083c5099e132c0538429017e13b2620c06104260bc412c8c378c26183c1e284cf0996029c21480c309d930ce12b805702d60bc43078beb1ea20f146198b8e9847084c6118c4f179a30440308c1318020bac2b9816b00ae0bc43078f51078a2e84619c4cf019a0aa420e8f5696e31934398867f182201846098c0105d615cc178804516e2096410181ad0446079c00f82a7055204245d04c2784d214e2611c60f05e20f242678f5108522efc606811d171d2f9e124825317d92efe1328ff28cd70f247e54571819a0aa47ab421394f2084c2b880b718a5194612c8fcc8ae319ac1098c59189a) (q (ReplayFast.packedGroup 6 0x3e9c16b40d1801603447d68baf0c1e017c178814301aa04545bf42778792309a068c60f1d3a0342109c3c3184d034606882131f7e1cb4307805f05e2050c06a87750e0a03441098fbf0e5a183c02f82f1028603543ba800b027e3efc332869b0aa22612109c0d10426002c178860f0ae609dc02f877502860354324816f00960f1426784291f762e72324c21301a215cc13b860f00be0bc40a180d50eea1c140688573042609dc32486bf87762f32324c60f00be0bc40a180d50cf61dd432486bf171a04545ba46bf80b61ec2324cb91022a2de213bc00b05e22ee45d58bb1174e016c1dd827702de012c7a88b8684ef02d402280910c921d0434b8205016a002c13b8597176519963328ba08c63305c6018551183d03461e38c2704260f1c068805f05e2183c0a180210a5e0d6a068cbe700160bc43078bb1174e0344267843908522e1c08e8bb481a3002c02d8bab040a02d4022804b176e18c4068467b85e202cc05a8f3f16c10e26307805f05e2050c06a8775121d0e1e29881f88427002c09f860f0aa60e1c3408ff7070e084c12c8c06870f154c17886130c1e184433d86bf1f7e096c1bc872d00c60e1c1c4878118a11afe3078e9d0aa615cc33d82f1119a0de412c860f00be0bc40a180d50eea1afc382860f00be0bc40a180d50eea002c09f8551121f2ddc08a8b8e8d7f183c02f82f1028603543ba86be919b002c09f82f1008a2ee45d38bb10e5a016c1dd80611f7a194412c8f4f186e2e945ab804b176e06b410180ab0c3a1ab43bdc56d121d0de6309860f06f11cb60058a7e8cf7002c33d80a5013e154c178860f0e5a2eca33dc0a5013e154c00582f10c1e0f1402588cd1f7e1dec33d88ef8286007c2bb48cd80160f1402585530ae6029404f82f10c1e19ec396c7750286007c06a82231d3a002c09f89850d7e1544382cb99022a2e0235fcba10d3704545c2467b816e0ec4005813f008a183c5dc8e9d1f0e2ec47de865100b62e945ab809100560e3c7af46658aa22e3a2bdc25317d50de602f8f23028603541bc80a68aa70f1c7e543798182030c0ae421380160bc43078baf180e017c7a68142809705bc0b98b9f0eea2eda005c2130c1e22bc025800b0cc9033e0228bc08017002c1bc80cf0aa615ec1d8808f00ae30646138bf9040a26222bdc67b1831154e33280cf07620de410982f10c1e172c2df8c3b184e2fe474e8c490772308c7b982a905b62652099c3b1177d033e00582130af604cc06780030aa6183c457467b9816098c1788303054e011460580611826088c5fc81ab040a091c798466586f2002c109860f146e28c430885a50cf63152099c3790e0a015c022857b00161afc7df869b0122192c3a1866502651c160b58c3a8d7f15ec1bc8bf91876094c0b588cc8af70de40058c1886f3084c178860f0b9616fc1bc83b1076e0ecc25c8983181a3c1474e8f5118722fd416d8b9906ff0aa44ca43798016084c3078611019e16941bc80031de60dfc2cb88ef0aa708145dd437f8016033c1bc80031de614e430885a500ae04b4178804517da0dfc048816d1e863d4460e437f85e20114325864d0e861cc435f867f06fe300c030826304460c0c5eb81ab054e080c0f3437f8c1e3a7460b821300ae15441bf83cd160d0de60058611019e1694109860f0e0a2bf406785531f7e2db402b80450426002c30885a50e0a27340b580910c961d0c35f868d0cca183c1bc45538af60bc43078553019e15cc3828057008a2b740678705001618442d282130c1e1cb457ec59714651cb606785730af630041b4836518ae311c18d8359083a10bc2b88ba08af71c140058611019e1694109872d1f7e2db44e6816b0af527363078681180e165c74e89cc8af7015c02280910c961d0c35f868d0cca3efc0058611019e1694109860f078a15ec3d783788e5b0f141c080cf0e0a15cc02b80450e5a2b763408bf30b2e081477c472d8426033c00586110b4a0f144668c010e5a2ffa466c0570f6301141028efa86f3260c608837914660f341bd472d8c1e165c30e8b0a8e0b002c30880cf0b4a084c3d840cf819e0f1c78240cf819e0f1c61340cf85e2183c1e380cf0aa705ac0b488cc819f154c1e38057008a033c5f98205048e03462978c04819f154c2b5821300ae011430782490122192c3a18665146228dc09a80d1019e14bc51784f50bca14845ac87048aa715ac005821300ae01143078c1502d63a741e38bbf182e309c6018be7146228dc29780910aa628bc32585e50e8614843328705026a1d1406880cf0e59273661c8551160d1ec63078c1f146228dc33dc56f146514e62b98b691de5002e0058fbf04b619ec1d8853916ba2b7233dc00b04b60bc43d8867b02d63b4c5e3467b8f62002c5f087b100163efc109804500ae30ec33d8c0a919b0e0479d8b968f631ec400582f104b627323d8c7b100162334613825b1f7e2b7610982f10c1e15ec3c78c368af7183c6078c591d3a15ec62648cd80163efc109860f15fa2b744664afd8f6231040054add8f62002c12d821305e2183c56e80c30f1e029a56ec4a70426183c5e88b628f63002c12d82f10f62273679383031e060b2c5ca48e996122be42578adc8f631ec41e283808f63002c7df83c70426183c3d888cd980e1a0474e857b18711ec60058fbf078e2db402b804517911ebe3078bd08cf7) (ReplayFast.packedGroup 6 0x2d0402d81751e46051478a877500162cec596885116522cac124804702de00b403386410e86192c1bf8b46812302240488fbf062602343ba800b165a2cc47b286111f2208f448f4091811a1dd42e585bf05b6022418982de8113085c12d808d00be183c044817511dd02260a1808d025a024404482171f7e002c5a28b390aa615445a7463180420d3a048c217011a002c5a28553169e002c7df8b390776093c3ba8b2d008e2cc40b2805b04b60344048864f0e2e1abc127800b16620594153805f05e618745a68181186d085e04682170eea172c2df82db00162d040ba8f15025a02243ba86310c9b002c59f46318616401400586130c222cdc5a28b2d05520dd41d589a2842f050c04687750b9616fc16d821685e3073c72b4277808e01245c64217825a02243ba805f0016183c59b8b4516622cb4024825300b605941548195169e0eec2a88b391f7a194412c8223166a2ca400f80ad005e3d8477483750302274430e8b4c832b016c024800b04be2d1c06883b301221934398867f032a07bc0d581b304462ce20cac25f0d9502361098143032a085c0468fbf0c1e18c417889eb001609dc73142f1811a0de400a82f08c63002c59d8b450c222d3c2d2863085e33efc17880bf00ba002c307861104d20de40da823b00fa249c0c88e771cc50de6134838685e3002c5a286130c1e184411e892f124e0eac1784195842e0234341837904b6002c5a28b4f032a15440bd879b186d1a0e2a9808c8cf705dc053466b80160c2c59f455384b614c47944379811a0b2e7df80ce842f002c5a2808d042e0c4c7df855304ee0b2a10bc143027e0de40468fbf1e8e05ac7df8b6d00162d3c59c83bb0aa21e5c10b83898e86192c1c44379811a096c1bc83c91f910236109808d0285196e13285928c63002c59c8b470aa23e820cac00b1cc61ebc5a6408d811a0654318857a8c93002c598463180162cdc2be816b00ae0124005898c8afb002c5a742cb80162d3c59c855113e50656318808d059601841328223036e15f40d58be70b9616fc05181770b260b6c28f857b02f605dc0058b37169a1d74596804903d2033415481948c63184404682cb00c2099410f8223036e09042be80bf078e029a2bec08d059601841328223036e2f9c0b58057001604cc59d800b166e3d143ae89868597002c1658b448af7002c59d45738c9e02422a9c00b0c1e398c4f542cb811a0b2a1bfc3b31f090bc61ba892085972f9c0b5805700162cdc5a38b391676012405e83b30d1d0236109800b1682002c5a285530ae6023430985cb0b7e0dfc16d82f102f60b2c7de865102b2015c005860f166e2cb45a78b31166a2ca402482a9077600bc05687f91ec60dd43f942cb8b9616fc1bf82db0aa60b2a178c5cb0b7e0dfc16d85530016183c59b8b2d169e398c5a682a905e1154e74a808c87130344048437f811a06140bb83798c2613a4005860f1cc62d345a3890b16610b2e005837916710236046821380162cba046c08d0287002c5a0408d80ae084c04686511f7a05ac0058b4500162d3c1dd8b370092050a109c08d078e09647a785908287002c59b8b47166a2ca4129802f071e02c47b0408d811a050c109816b02d20e047a88b968287050c5d7866b0095050e3358380811b002c0a182cb0426033c5a085cb0b7e0b6c046860f06fe2fd45cc8c4f009206cc06682a91342267430e8579189a07bc1e284cf0d061074375865b02010dfe2e585bf05b60de60058b37165a3a4c5a742f18c3a2742165c1430cd6172c2df82db0016183c59b8b2d1682398c1bf4143819e154c0a1421394ee3dc20a1c00b0c1e2d145a7855114623d44731413f80162d12068c00b166202ec5a340cf80162ce2046c08d049e09345f9408d8af6301a043c25f1f9d002e17880d10712002c13383030596021c0678f271de202341e08378819f021c005821301a1021e068800b05e2099c18182bb0602021c06783151e2a3cb47a9800b01a2033c00182f1010e017c1338f2306020c0c15d8315032e029c1e482cb07122e440b88c1c819f021c068800b05e2099c18182cb1f7e3c9c1bc857d011a0f2417f408781a2002c178826706060b2c7df83891e9609dc396400b8c1e3a7406882f10c1e021c02f8143003e3d0404382f10eea1924068800b027e033c17f86310afa3c547968f528afb0e24005813f12e2154444540cf81a21dd41358f7b011a0f24782408d8eea0e24046811902e22f3a046cb8902ce2e7a043c6490712021c04680d100160bc40228ba717560814067806104c6088c18181ab1e19033e0058389010e023406882f10e5a2ea41358303054e033c2ca83c70b21084e1098002871329e406883890afa022c06882f104ce0c0c15d8f3501a20bc413383030576002c7d4457d81a20e24178826706060aec0058bac871303442e585bf071215f43ba867b0d3729f453d830505ad15f605a80b301a2002c3668ba287130344178860f0d36017c0a1801f1e820e2432480d1001604fc38282ff0c623e342be820511791c161c483b11e0a03421c4c69b01a21c14131838900b2016c6044389801604fc32480d10d361c14131826b0c620bfc1c4855116be2fd2382c2f10eea03447bd8ece8d3719240058bab17622e9c34d83b317651a6e102800b1762016c76e464981a2002c17885cb0b7e09741808303060a))))) (q (q (q (ReplayFast.packedGroup 6 0x361dd855104a202c41c780690c7e18bc35a837d001a08622c1c5510b052f160308263014d2f0613381f6977f010428c81dc977b13f45ddc5f90ba52ee6141856700e608f213ac24504ea085e10b8208810b14742b18565010909ee2cb827a976f05f406d8110976b10a45c7c3c506bd1b9e1df8b8e8dcb1b9c3a886e50e2215bc2aa85a70c3d2ece11a829381820202146c293012e0a325d8c311029e186a5d7c4a300f605725d6c25d06052ea65d484af0d9e2e8e726861e88832e8c22084af17520bac36883110dde062426d4bab89e2141a5d4c3d708820fe25d1c3d717452e9e37c8506974b1bcc3a84ba388823e741fc86d30e992e8624c861a973f12642094b9b87d212225ccc0d5027503d607c801301e92e5e2b78620972b16fc30d4b9187c6104a5c7c32306b52e362b0854886a3141437a870e868f0d1c00b83509717171c30d4b8980760e7c18e8348970f12b426d4b8589260f8c20a4b818da21be428285ad07ed2dfe2eb861a96f30f8c20c4b778bf60b525bac3e1082d2da61f0841496c70cfc28e45598ade15625b0c19b06212d7e36884af16bb1bbc26c447f895a11fa5abc05700b612041ec8ec30dc52d5639a8602969f03bc20c4b4d89f613e40124b4b87c6121a0ccc27f1e91064e0cc8193014d2d1e1428312968b0a142d24b4180b601545a04b3f80b6016459f4b438e6e1c3a5a0c3cf072d2cfe279855a89030f642404b3b84c63e5259cc05d017e029a59bc01303ad2cd601d807e835329b4625831d03512cc601e81dc965f2cc40b48b2e96632cc46b981711b5d2cc60b7816b02e635d2597c16d02d63662595cb2b1986095c6654b2d8bae0772595c24b0492336a594c49d02b92c262b383ac8d63120c3584afd8132025c2c84add82fa042253fc0d502ea051409d4985863610e44c34031816200c44c24a7d8a02174a53dc49f14ef176430d4a6980ba056a4e8c4a10c350b1615c82c5139b0c9c19285d28d83016412786c093930c841a448ef82f223ba466c0c11199268e1da86bc9343060c05348cd9cca08c401c8081094623324cec1850211263612f85a1051d26260c38988931701041a442cf859e0b1c2e9498984d639da4c3c3c506b11ebe01480ab0f5d26161c980689307127c20a49718696008c0ee49679d0a0772487c0230695242e2ea861a91df05340cf48cd8c36158c0ec488b846e186a428c49f0c35205e1e384c88f6f0a9c16f47b186360d323d7c0671e3e08623cbc1510c350c86190831f0ba51e0637984d88e93091c10087428e8b03dc25081588e8702bc01787308e830f6419783f68e73182c2a642d98bf60b4a168c2d10b8a0b62398c0551e6d1cbe02a8f608d5b0124356457f84aa15fa2b8c3231d19094e12985708e5b1284751472b807a3a5a035c05500d51c961268f6e8e37002c7314053807a075a001c00300a51c6604b89668e2f183c740412f80ae04ba0f3c04903cd04d602b813480cf0154033437d80b60df20f5c04903d507be02481ee83d301240f441ed809207b2080c04702010dee02d837a80d301540344707879e0e5210cc05904311bee39c87068dbb1ce436e465d8e72197237ac7390df51b163a286c4801f1cc400746778e6219da35ec74113911ad63a086bc8d4b1ad435246898d6a1a22330c6b50cc11bce37a86f28dcf1bd437346df8dea1b7a36bc6f50dad1b2637a86c88d771bd435d47118e4a1c42384c7250e111b1e39286c68d731c9435c46fd8e4a1bf2316c7490c591c0e3a487028d671acc38d46eb8dd61c62374c7170dd119ce38b86728c531d0c31445b38e5e16ca316c72b0b65003e316800e8c5318a4007470584c6088a366c5f31dad0876030821c8d97158c73c46c3807a3a821c1c0630705021602e808481030174040438580c60e12111c0610445087e030821e8443018411044158bb21052244c60f0911122e307848a891b183c24644878c1e121a03fc05d00fd01f602e807c81070174041451d8bae147220dc5d90835105e2ec84168827176420944198bb21062306c5d50c191ac602f8e4a827b017c09e413b80be04ea0a0c05f0281123e307848e81130dcc04446af80c21eda025c16b0095189e00586268d370c8c741468f80162d32346c00b16951a0e0058b468cff002c5a1466580162cda331c00b166919460058b2c8c9f002c595464b80162ca2323c1771de919062b1861a871305dc084437f8ace08ea10bceed0d1908562b383a4832b05ec27081a08263103407c412d899613341f4848c815b1bac3584089805a172c2df80890eea1a6a044c02d01123ed43264091895e2572046c6b30d85022632682a7005a3c9c12e805b060a3f8c1808ef1030e022404882a7011a00b412e83050602061c7938fe31de209dc02d800b166e2d3459c83b9049a06cc10a83890d190236044802d04ba0c1418081871e4e3f8c778805b011a02467de865100162cbc5988e63166a2ca4066802f015a019c098863f0e82198a046c02d04ba0c141808f271fc63bc404d800b166e2ce41268551032a2d3a044c02d04ba0c14180818701463c9c7f18ef104ee183c5c68b871712191c5cf898b077202340448a68811b00b47f1825d060a0c040c38b8713163c9c309860f0ca2056440b408980b62e3c332824d0b262e6c28f80bb1e0e07ba016c64d011202340058091168a) (ReplayFast.packedGroup 6 0x1247c646e58ade1b925fcc5d91cc92fce12e8bf296e305ec5fc48ef817e23ba104c24f04112b760df8fde83b701040ed4a8187663ea23dac4a31e851ece0bb810a8f5b060c76147ab81b62dc2055c0db15b901ae055806a8e33030438c471780161c5a3bec0570c1e016c54047798c1e05040108f210146312c0bf802c8deb14ac7d046b183021ac2364c6c90de91dde1e284291fcd1bd63bc86f500b601543d5877d0aba3fbc3bb47ab8dea016c02a85650ac23fbc3d947798f6a15843bc476d85d63e7a3afc3cf09b11b263cc86c90aca1db2389c7370c011b2637a805b00aa01643af855b0e261b241e683968ee7066c6ce475f89e61e5237ac6f50aca158c3b946f58dea1eac2b387768deb1d7c2b387ad167e13cc38786f51fe61d9a3afc779167e13cc38786f51fe61d7a60cc0eb18313fce0e785069fe311bc3064fef967e1c4c364833107313fb6279874a9fd7096c0fe4fe9803e004c0ee4fe581a6004c0108fe1869a3d3c1a54fdf856e07ea7eec1b503f53f6e2ce8bd50c092f3e1838bce9f9f0f247e6c18709953a4e0d98e9283b7089428c81b703b53f2e1f184889f9306045cc4fbb81620edc3974fb98ba60c847d6c4ff00493b2e2ee8eca9f530c641c6837a9f4f14bc767421d837a08723f0c0db1e111ee63dc81cf0fc13e96145856105213e8e061819f034e0a2c148858f893a3d922c6c58d014a163a7d0c5c10b72171c2e68ed504b607e27cec03b00f93e6e251815c9f33127c20c4f97828e01fa765cecb0c3d3d8e0d68f62898f11e42634f95857e0ad42e94f9383ae14727c7c5c30ba20b6a171c2a705c53e3602c81b30c513e2e2fd82da9f13173420c4f87893e0f8420c4f85894e13a265cc24719713e0e5ea85989973093465c4f498e76181231ac3a11e910f4e31a83d29f0306b40f34f599eb20daa7bdc64d0c353dde2f086029ee71a2c2bd4f7183661ab27b3c24d1ecd3dbe3a38fb29ecb158430d4f6384023bf27b0c5610a9d3d7e044813e99cf158c7af4c6599ce0e446324f5f8abe153a6eec2031bb93d6e350868704153d6635d873c9eab153c2a684f70a393d466f382031c053d3e24f8b689e9b363408c8dbe9e930e8c30d4f478bba187a7a1c56700f60eba7a0c4930c353cfe14283149e77159430d4f3781d60ffa787c2971e1d3cd6100820319913cce17582da9e6335fc65681191b6d3ca610281231a753c8e642811718e136f66c181191b793c3e2788bab0bda3c3a78fc113190d35e66bc8119023e34c26bccd35022a35e278ac1ef0cb20402786c40d0c353c1e66a8d93022a357a5d1cba30dd91e0631187810ea13c0e7818eb49e0b125c30d4dd7840a080c6eb4f038db61bb2428c55f10a13bf612386ac9de717342e881c69ddf038406b815696e305f45b841e9835a09540f44eed81ee03c476ec4a108253b5e00b801d0046392420b4ed39d0e0d6a767c3c706b53b360518099034d3b0e1338eee9d770c741c14ea39daa07da35ac2450d693a860b480cd02013a5e02381711f5d3a5619585d29d2709340f74e8d807e0d2a741c345007a1472740c159165203547734e798326367273bc0eb106939961f08e638bf6174a72bc33307fe1b5436c86fd0d4a142c725c5af0549383e1998daf89e614126cec49d09d136661f486e7090d1d2e19885048b5716ac37e85070b4e16bc3008ecd054916ae350873b054a16ac30046e5895a1b942d685a90aaa1d2c30f4cdb85fe09ac2c746e5895a1b9466d4d7588aa0ccc5c04d738e3e167268cc6191a2b05640ab803701010d462b784f306a2155266dc4ad08f9332e2b684f50aa9330e2b3807b047918c6009863098b30c3c137859a98af00741ad4c559bd637d42a88dfc98a701446434c5181ce0a923c7cc130f1d1b3e36786db0845313e1e68598989b313468c838d1a2931361c783911b3926364c6830e9893006c0fb4c4788da3012620ce4d0c4130fe2ae861a987b128c1d547578eae0b9261dc05d00c208f411c8565180d30e637e86a09817017403082851815304602e805f182130de24c846916d130ce2c286eb1f5d309e2798506982312740cd81588eaf1d5c0318745060e00b418585d5184e128430d876f0022006c6088c2b8aca0772613c05d00320044030805f01ee056c30c823d0edd308e1ba847c983f116475e4c1d88d617541f08b690c263a2a609c06300be124c6094c1b8bde3aea60cc3d7088e0fe260bc3750ab5305635286d88e8b017400c801100be1d140aa4c1387c61232608c05d00c2017c11c823f0616303e30c8158981b004400d81d68a4f149c2e94c0b8ac208f2604c09d01260a42603c01100360772602c5f30c19300e13081bd03f11c8e12d8722980300ec0404bff91b60cc446541c5838607142e94bfd80b209147d74bf989c213325cdc385189612545cd44d380b60ee435e44bb89a612ea5fac5e50c412fce0618bed82f2029a5f5ce2106ca38aa5f4cd5b06ca35625f3c3c706bd2f9670782591c2d1d1e3a3873297c33954300443787d610dc19385d297bb0e3c1c68d06979f2f3c1734bd78b362f5631c873a979f17cc0bc8bce97a3343408e8cf4979f069c23682df0c190ace05f8d0a85570aac2d582b28f6f0c1c3db4bcd86d20d946cf4bc98d661a525e3c03d01ed1ad6033862f9e3e08221bec55106f904be0b480cd025d)) (q (ReplayFast.packedGroup 6 0x3b6c30d511b8076446404084a3223a029405183012235447601d91190102128c2c9826b223700b430d5119812e02642c94ac988ce2b22883c979095a25ca478c8f1220d445e14d8024a22b09a40fc4edb9db600b2889d0e722230ba432650f5a1ea443e250855d0bae0ba47bd510d87961372885c27f03f23d7c30d50f5807601ec848c31b069103f617480fd1bf2377c1018cd2959311742318ac89f17060c1804e1b9d9627cc2bc89f0922338bc30e8e1a91e3081c1008cb081fb244446f890911e203ac2ef80fc959717ec1f6829b0ba529be2508e49004a03b420a4a5f94be29ba535ca6b08b62b2a5a1d0f5148527667e784cb098a06147c549bd93b226f2532cb4314ca11545374b4388b64242535cad708aa2c8252fca6b14bd29865a184ad01d62982884c4af095a2382883cded1bae3302882c03f01ed30f603d8c3c94d729ac2568a6ea1ff17d487f5103893a242a880c0d701b2174a87fc29b05a543f60bd84cc9613128c58450fb9dce055287cc497090d43de14b8996a1eb282c8758a1aa1e7069c0aa4a5f94be29ac8548a64a1e30f2c877c60b1c3d43ae1e590eaa1db0fbc24450eb865e115471e4fa99f523d1a874c2e50619439e24e861aa1cb15bc757444f88b6113c4a6455b8422156a871c48d099d156e1b9855aa04f0c6c1ae4fc789e61552211c5e708452f5e2b78bd71d8d3eb60288cac8a4315b42904e5781d6395a799c4a70ee5299e04c84ce94c7128420a40cb81963f1a36dc5f70ba613f627e8fac8c47298c8138a6688471b6c72683df0966108c31180fb1e6543867d4907ea1bf17dc7dc47478bba1d1a7a4cf490a0d437612480bd1df5436e0288ca4a1b3157c1d750d7817a09d27a4c6fd1e91310662086049cab02f42cb824b1df1310672a8c268e3b310438e504f81d6413a86ac0771f35428e03180a6963f402c8518b1ea1a7073c44250d18d761bfa867c46b16d14336251906aa197128483c4ba3822a362a26dcba309b502462568090a19313cc2ab49818af22602863c4f50bda15b4862c1e50a450fc601183f0a18727341b050c1a03a143235ac1b30d6942fe21e83c509950e561e68394a17b055c0ac90bb806e03da367c3d70d9d42e604c84cc8e1f177c3878ccaa16f037c08650b5a14e1362781cf0309b139160288cea8dbb1b7472250b3878229b2858c32d1ea942be1f585d2a15b15bc83d4ea986e60cb41d24b5f88aa2d7c75450ab802a007c07b50a9865e0f2c22a8ec10955429e3798726a137426c852c03b02b53ad61ef84a91d691c0e381871ca14715b458c50a187820e1283bc32f1d513b4683b8bd51da1307e0758c1ea13b42741fb509f87b20dd422a832f07960fdc1ca909d8d8e1b5284dc15702b602fc0405099879e425e2b78598a12b005401183489777175c27b8bba9f43128c2b180771f41424e1e890769597119456549d988aa2762156c2970bc60ab2848c46114c526d622d89b49b87364466981191b853e4e011801709f23e4a5aec3cb16b9423e23a8412a11b0964845c0c1051d4226049809b034e1d12534c05f14d1421e0d38158a10b029404c828ea107055c0ad80bf034d30fe2eb8c3ea1030cfc18e8384a0ff15bc7a346e586ea1b925aec4a916ba39127c1cf831d8d41f627d84f71da541ee5eb8fb2a0f30f842358412a0ef15d42cc5075878e0d6230fc4b30c3d41ce74281d6a0e3158c72d506f863a399a36ec6dd0dc541b62ee85e313c141ae2af890aa06b12b481a5069839e221a833c5f909fe174a448c1cf112141962598adea0c739542ff50618bee174a7b1c0b91ec5417e24983e3168b010401e84188657157419543c38aba29b473383c3168a0caa82ec56116893aae7558ec697c32f846d7487f839e21fa82dc0eb07f14166020834ca0af15e42f2861ea0ab0cd45c04969923a03fc4b45053817e01f2828c49b09c9413e22e8e56a07b03ac81e86fe9127073c449504d895e187a825c7030e651b7e39d87090a41108636f85e707ae12bc21050498bf20b5a823c56b0b493a561948e948657008c00b832b063a3e4a822c3490a39410e01c807ea08309bc11d503f8b620ff281ec6d707fd40ee0e78baaa073073c3df503786460efc1c247a98c3a1ea281ac4af15b12d3e24f8341169d40ce06a80f0a0630f4426e502f803e008411180a518953a060cd8e80a0330284051901896bb18ac5ae502d81d640ae14b82a4a0530fac012502781d603f2812c2e917b1408e2f18600a043008400b80f6a03f126c485501d8dae1bfa80dc3c304ca4066111802318953ea67d4874c8e2716c41fc470f8e261c3a80bc7350c094056386871f0b31404e1e88598a02317942ba861e9fe713cc7f9500f8402148a806cbe918e5402e2b78579162d3ae607f8eb8a0130fb42e9500789662b82802cb810e69400e27982f0a0032fac6694fff802e07727fec3c30b4918ee31d83fe8e8f1d1c3014ff986663aa27fbc6d70e7a3b1a385c56f0e153fbe02083ae9fbf0d0c6b0c1d50a39355e6ab8d610c3a357a7d4c7371f652fd62ba8bf49f430d0c1d74d3584b20a425a1cd5b1a6a135c6af4559968615627c6c097012a088c00f813a8e5f0ef43974f439a6e35ac26b8d709d03127474046c182d61b02398c0af0e613b0e1e18b9a8d6b02bc35a4ba98bce2ea225dc3b509750bd612782f49ccb) (ReplayFast.packedGroup 6 0xcc3269120806703f4174855d0bae00cc7bd4a6582ea3b9a3d7c15d02b203545e3403381fa0ba45a180330aba125c24e8d2703a64024112872314ca11dc3d74a659cce29b40108bc714c9349e2ae904494cb028c76690fa8f5f16845328e0b1c5237e46938cd31c6609340d985510f5d421e536802ca08b09fc31ec4fb0c794026899823c9f2b17ec857427f847e090413f82229e3f028c2644d799af2326c78f8c729ea70f8486f4f2f9ea615ea76dc33d1ccb0f9420c4e63879601441b84d378bee4022699c1792246069a31ec55d0c792e26049809b210d10c60318430966f183c59b4b4381fa247a59bd11716192c9e2bd8f53005904e609c90ec9643096410f4b0d87d2398a096c12d09150cae195838492b30bac727462382fa042a07ec0330aba175c07e849d0336439c0ac815d0c46022c5a340fd806615742eb80fd0942186c3078959050a3cb456b49598bae1574250861b0c1e188c586857b1ea600b47fe832b1895188e2eb861b0b8e1d04311851c81fb15742eb80fd12b12c363078f2715af3a74016462382b20574885805281fb188c019855d01fa0a140e9823d0446099482e40fd8946125c07e4a6b99a6357408a8d9092f305fc7734973803e2cda311c55d0bae188c4acc61b08ee2b24346474182b2057402f910b01aa022c01f802d08630c7401240fd8a7a03f42188a6a81fb10c407e469d88c2116c50846759cce13e418e851c8c4700cc3118a6b0aba19d2311c69d092e128c07ec0fd0c0a1cd4368862281fb2b5c07e8b208d3b157401986758a72125c251853d086118f600a802320890d261a48d3718f204646994539850a09021a4c113191a047c6bd41138226045465040fd964e2acc84f8b0c81970b9479f403381fa175c2ae80330942186c30785c701962d8c1e1802d06920c1c326434981fa175c2ae84a10c3600b42e3851d00762d8c1a48f3f0e3202021a4c0fd0bae1574250861b005a0c142bd8f530ce2442c1a440cb81fa175c2ae80330942186c32680cb060a0c1c2bd83490b9212840a4851908310d26324821302c21a2c29e863c8197175c2ae84a10c3629e4016403381fa1574019853d0196125c24e84a302a214e401d8349004619c42ae843b180114e62ae853d0a3a13ec29c8671850a08ec38283128c7b09ac25e453988ee2d0c218c43112f2252c4b98959220e42a2218c9290862249c2568fa88197157429e805d0b2a175c30d85c70c9a14745c4802d060a0c1c2bd86491e8a032c0ab82131fa6058432880cd0c7a13440c786710cea3cbc34e81350e363d4c037823b04f2262460185388c7b2d9c31e40cb971200b478b8ea500f63d4a019c0fd0aba16542eb80391f8a032c24e819b21ce1464324864d019e14f401980590292084c0b082e5178e007c06981d70ca20a14023857b062609147a2868b05ee3ce41d885928d33154410c40cb8a3215742eb853d0196054c30d8477178e00840698ee0819714f407e85d71db600cc30984a302a2032c1428f3f062614447ca82e48c47286c51b87411415032e2ae862280673f1401c855d0b2a175c30d860f0cfe1934067864f0066032c0eb807b050a0f0c2bd802d027e09147928307063219940ab8f451e2e09e40638e650d31032e32781b50cca0934885815704260c1c1728143054e032a885c023003e183c7738f17014643d6738802c9db714f407e855d0bae172472e861b02a2188c79f855d0a7a188c142831305ca0bdc25e905c86530ca41c146238072188a5c5c2d705a6060c08540fd9db603f425090f50aba175c5c5910b0b96186a5c5c4a10aba175c5c5851ca21743d407e855d0bae1444885512f89423924209510b8942442c1f0841305d2193421685d2a21711d4885511387c211d2885c4a1082643e62e4861a936b11844da4f93865e0e6a533c09514cd3b6e2ae85d72225386e135859294c30f141ad4a5f8bae3c12311c0810877030488d414b8dce0e9207ec55d0a7a03f40a590f901820a2c170c0a506b5052e07e90f50aba3e4a07ed0f50a7a15742eb807b087603f424e90e70b8e183c28e8e6704623b6a07eca65225e13ec21d807500f6017407e83ef004903f6897851100f610ec8978e6709f601d429e855d0bae44d411d910b0dea054c0a8814b06ba017407e8a5f0b9e17342ee802501ca04141708e1b0c46129c53040fd88ee03f289ac2272267088c898c2650b490fbe24b83eea25f157487a851d046210ec29e90f99d9e1692782c60f1e090fbe1f7813921f244a6850848ca1f3125c87c8489070a04e4743443b8aba175c8898a652252157427c90f50a3a08c429e85d708760c8c76dcedb0b49370e09b84888877184c0a889cd0b4a2f9c2fd842d08760b846e1512da08e393a894c55d09f243d428e823100f614f42eb85cb2252186c24b912b9ffa29b2894c5a50b96439c03d8edb092e279c4f689eb13e6427c4f250f58a7a43d26ebc5f9222e174a6e8ca41095e289a478c8f1194a375c6e8512785ae449606f85d2a247025c04a8300a23744642d24911922238b287ad0f50076446c0608081073e0a2c12d8f5f2243128c61f511f8bf640224b5c4ab12d5446e87a855d0bae446c5c4831d073e300404c8e7113a1445e14c9116a237157488d85a4a23b028c1ad4431925a15e449744278862109c2e9511ba1ea15742eb911a9db7))) (q (q (ReplayFast.packedGroup 6 0x5ec0bc8cf519ee343c682804d1a0633f425d815f016e342a0afc2570c3a015c0af80a30ca6094c359841d1fea161217ac3bd05ea343c0c28bd085eb0ef41dd8d0f232a3422026c11919f2340c023804d02f2341412b817b1a1e18741de817519ee015c0af80a10ae6194c7fd86b30976161428f81fd18060a9c17a8cfe897702842ca8e691a02165c6854361878e0d820c1c18302210986061867a83df10a45b840099a22165c1db80bd0a3e090c052841d097633d4023816f000e33f41308cff17fa1bac2c085850aa218746848d0f1d3a10a48f4400782de011c15480051eba3d5c32b800903dd001600280071e2912ee1aa84baa3d30d548f38d11083a10e467a90a10a3e121467b91eb1a02343402c8243071647a468551eb8486096c12e8cfd1a0a06cc1548658a3d305a40238597017a118c1e9465983de196475051e78dd234428f2cd0d06d2316a892c0dd224941d668583b3076a0edc6848d0f1a220c8c21c9074a3c7046467c51e18232477e0848cf4a3bb47642988e46a3b70c1468142c18582340a5e4c25104322f242c051d98576340a7b8c0591ee11c5605e8d0a8dd30edc6854667848e012477c452d82be14b467c838901b6043c67b816b1a0a0c1c5e7809705f514b60b080ab19ed12ee12b83b706b20d6c20e8439085e147c6878d0d0c3a05cc2c284bb0dd21c52097cea10cce04ba293c52d0a4d34662af8d18a3af117c2328ac29a5710b421285d297bf047409181251a552d6e5f18bdf07262d6a8ead11716ed474e08391d18bf610f28e7c0eb0fb1370e24b8dc2a39b128c1d251cb9e9a33325eecbdd1ac935a68e58d690722342a8e5c393071a34228d4c6170baa17642748476984b46a42ea8285239e17548e685d9050a0d941b482e9184a30b48828473239610bc08a8b92984b17541748c24a39f0ba461450258baa40928e6c5d5050a0ba48d480210026175c2ec8c2906ca0d3461251cb8baa0ba45bd51a9850a17548d451c9807646822c1c2510b0520de0758836a38f038409d51c587c241828e1c09d012601740308291047947061e784dc888b0f5c22283f8a37f158c24f833f075904b6307809f0136018c02f812ca37b30ec0eb4e5b8ace396a398c0290e6146ee207834c9eb73d6c15251b98046008414e51b78ac2242a7c4c49f067e3e245b14351875e0eac196837306a146d63078a30a36715945bf4d618aca0d146b051b1847e46be060807ea35b13ec0e98b62a357175c2ea854ea0d3386c2d241eb835a080c0f54975a0d225d2789cf1311c546a61748b3ca34f01040ee8023069946960cd84e6a34706dc8a0519d803a46728d0c5d70bb21ec28cfc0eb1079467630b85d70bb21854008806307560d3a8cdc5f905b543162f690c4a33305d478c5041842241028cbc26f0e2127462ec89d0a32b10a434d51938bb20b4c16b8183224e2fe408550efa1de38f25aacb8116a9243e00a890ea3231594120518f86ca385a8c6c49f067e104a822d04500490ca61f48328a317184411d8b26a31305a40b08c7ea30f135c0c741b5836a2cc27a0c5d90c1e3d027a3c4ad1e8d46162f084a91d59460e4959181839e21f28bfd0f5063a00b28bec3e116d2104c8bdc03f1d3545e62ee8be0a0c7383c22d9062a2ef30dc24c846922eb00fc2094c2387be308a2abc56f0aad45ce1e4916aa2e3035406c8488a2df128420c516d84ca088a5eacbd50b39246e0e7891a98933124053516b84d61642642cc85024a04646c54c85a2da321289cd16b024a44e28b6c11b199145ae656811b190145a600f80f0a2cf00741a55165a20203c28b1ce85166129de24c8a76a2c3033409a515f893213a275dc3c11d7504f623c813ca2bb00fc078515b8bfa153a3bcc7790425455e0099156a2b306140874275835e09d28abc021069545561db8e54a2a71fd43e381e510b506f60de826103ed454689e81fd01be0284084514f82ee055a311c0db0c4545361df832306c11c8e37a87230a39452e1de83b709b1452602380490561451e2b0823aa28b034c086514384d207f289bc183021d43263688c189fef09bc2ce4c5987ae11147fb83f897eb0f041c14bab8aea2eac5fa86f905d61c7c62c4e4f9c9e432483d50dd8ade2f847e3838d0b31432617591369eeb0ed40b990dc8e9f1c243a74f599eb217fa5facbf51eea2eaa36fc56f0bba13d436f8fb2a02b02f41da8efa8e2313cc37e87112192141a4acc56f12b20c4c137907a8aab40542aa5141808210c289fc6f90da2143415183fca27b3b540fd513b8a6a1322861cadd06c2430c01182c303f53f2e2498fcaa27304646bf4bd597aa1802864d0c90392084411d513784de0c3a89ac5651f121472899c1c504450bd60b582f4961301ec5844fdf8ace3f7a5b1c56316c523be18388ee8273125c09c4b9189262e42794c0d30f650ea61018f28874f0ea430c83a6a2430a0c13e80a6a23f00fc75280f2a21f3a9488251078df2143287dcc2d0c3543ce1c68dcc958b116c2308ac4a1db090411f827d0445437e05080a30b212e2602f805d17110eb602e8063075942be0828a61087942a608282d6a08b445c88f500980be0174049809b21e538a6793802c9c17066c59449bd87b20ff24dac9b5137903f61f183e71dcd00ce07e910f0065349e733802c806714f40194b439f5600b2019c0fd05d2) (ReplayFast.packedGroup 6 0x94c0038cf70a3e04ec773849708523662043c08703810026004816f078a057c687416f82de342c62d817986ca3f9c683416f8012342c62d808719ea05c416040879a16316c21782608013342c62d8225063605bc67f80611a16021c026817906b62f1405383591a0a0994004417998b601140438715011e33f412383bf1a1208141e28d0f09a61a5c68583c704f634420b7cd0b02d6021c0478cfd048e316c1028715008a01647b8851f06ca341c18d8ecf1caa34420b5cc5b20ea2f440b5877705e505ae0bc8d0e811f342c04780a502d6316a047c08f1a15057e1458d02811f14d40df408798b634040438cfd0a6a057a043cd0b1a02013415b8087076e0ecc6888d0904be428a043c08f056e076c67f824d00b2316c6818d0b05ea34041048045009a3d7432b8e93054e05bc688825f010e1d5c053416f9a0208240ed8cff049a342c17a8c5b008a023c02c8f5d0cae3a4c15382b701b601340b78d0900c6029c12e8d050552477a0b7c1db19fe093468582f518b6011404781b30501023e15b81db19fe06cc6818d0104120134047816f04ba0c1405380870522018c68885951a1215445e442b783b633fc0d9824d18b6340c68582f5008a0ec41e283bf078e343c6848d1105020a2e296817119e90a0602c8faf0d2615ca0edcc5b0502080c67d8d0b03b63402140cd0b05ea3404104804d1a060a2c5b2828107620f141df83c719f6343c6848d11035a016c0f482551e160b0c356428b9a06342c17a8d010412316c022804d19fe01641268f670cae3c2c15b828b014e0ec41e28faf1a1e0b0e2968e9719e90a2e67f80630ed20a2c68442b799fe016417a8c5b008a097c12e8d111a0a05bc25f428b8a5e34442a8876a8503342c6808c5b03b7076c112c3651a0d08266858281010e34441048cfd0a3e1b9c68483bb00b6095462d804501b601345a98b5105ea0adc12c8b651f4a0a2c1e282251a1e33ec30d8203035a0da468682c31eba195c0f38fa3054e0bee8f08cf88587059c67c84e31d990ade17a8281010e34441048cfd0a3e1b9c68483bb00b6095462d8cff03660d94683831b06ba2984687857306d21a4c6868e9709750a061048cfd0a3e0b0c2ca85a105020a146888d0b04aa0bd402686e918b6011415b86e7078a3424687805b23b6341430e81730ca61acc2c18b2119fd0b0e28f82c3051e029426482f39a0e342c1b28c5a858709f428f820919fa342c02686e7056e0f1416183c71a210b0e6878d090766016c17a8c5b008a09548ed8d050c3a05cc7d780ad05e607943bd890c856f315c05342098a3e057c62d41ed9daa07e20f5c24b1eb9070606d81c0837f06fc2bb415f9fd6342c68182c3056e1612071c31b1f4d036e06d8cf500422d4c5a8815f02e205a46878cf7078a038a0afc36119fa036c67a81eb1a060aa46828c5b02be0c1c8f1415f83da057c104851f18b6036c67a81eb055234141c382a7009a0bea1c3c25d04c6340467f8715040a3dc21b0c53503d908260f6852f23cd07b6010835b03d60a9c06d8cf50042007c052809903fe33f41548d051a060d745e791e318b507ae06d8cf502be031c010820907620f141df8d0f1a12342c0b8805b05ea3d5c20e835d04120f1468780db19ea0ec40b88d0b05ea031c0af83bf1a12016c7ab841f1a1a10740238faf1e16147c62d81191a0633e429a860b19fa11d42398e9303da07ac27183e719fe081467d841903b63402104cd0b00420d641048d0f08524792160cd0f085209861b48d0c84130bd4010835b0a3e0d641f6841d01b633d40af80c716a62d440b883b51eae015c0028cf719fa038429b416b86ca44ec68340e381c2038c74540db81b6029406f80dd00422d4c5a88e8a81b7036c67b802106c205ac0b68d0f08720d620b5c019009a0d84053820919f20acc0b58d1104c234042cb83b7070e02a41608cfd01b633dc02b8666841305ac68886e901b633dc0b08527070e00640268361014e02a41608cfd02be007c104452786c2008446042099ee208220b5c36102d6341406f80dd16a62d442938e1a86c30d841c3c2c119fa05ac6828c5b040a340c7f18d0086c31a6467f80db19ee037c1e283bf078e343c2478d091a2211ec2a888ec82d705ac06f80dd16a62d44293802102d60e1c06d8cf7058233f40248361018e007c11186c119fd14ee6258385092a12221b0c53b1a1e0ee46848ec306c114ee21c836082d705ac1c3c2f51a1508261118cfe82d7344406d8cf702d60b0467e8049003e088c67f81b30412015c0af80c70d223dac3348fc3026a0eec23c8e9d1a110b0616083868a6f14dc29d85d2870f007c0fb415f8dea090c00f81f70dea0e1c688825702bd0e1e37a8243003e0e1a37accfd049a33fc1218699803e088a296c1730a5a0af468241c1809a042a0dfc69916a62d440df81c11a56479234cc02306b916165a98b5106ca341c19083691a1a1bd429a8d2b06b912fe1db82571eb905be682817302ca343c67c80c31a0a05bc67a816b19ee036c0b28cf9009a0c2c08581a7097e3b9a2b9c2510d31013662d8d0b01460d9468384c90a5e013468844bb885e33d217ac0b718b505e61da8d0a82bf4764682404d809a34345e8812502ee33e2026c15f009a33e20afc0a3023233d4681860b085e3f9c1ac847508e60c9424c8418809b0bd4022817702ea)) (q (ReplayFast.packedGroup 6 0x3dc62b291029ed7103c8824f678be218327aec49909c93d4e2b685989e5f081c65b4f21807e429278ac2630b89218e1e583d1140d212e250841a9087212c42184b310c538462a88e109b43185c2724329877e0ca434d404d8716013268fc05900aa016c68f4d179c921062626cf95208924362b6890c8a0b31342828d1707263682788c4ed02f613920f3c1e700590ade36882b687430e8459a4c8f80720772126c40f01e908660d9824d043131f68c48c8f02c631f2785c17120293c0658f8b1a954f05fc8e34509950e0ccc55344f189e2073c2844b13a0ca2c4a739ca611ce53bf60aa815d092e25e277cc46312a13bae1d58f9d07491d2e278874a9dab46342e68b629d8b0504790802122393b0e1e7859c9cdb00448b34e6589ee076a72ac4c323a531a608d8c689c97017411c4e4381d620fa6e2c01901e103962e785cd020a03926d8c09d222e36c26dcc0410a321ec26d9c0b504e936c62fd8f1123a9366e1f08b9e9b3314a42644d19852208e22e2c5c50b7a172c2e89132830703740c145838b061232428c5d910a134461e883cd1529148e2f285228843110c210436189420d82687c5e720992d962ec91c487df007c1f745c189322d922dcc5b90b810bee24d82fa9a1b089c84641ef878a07ba685cf2d1e5d342602e8eea9a0f0a148a345398ac214e25a5c49316950e1e0a683869a0b0f848bb4d0380ba4672338c5610ce1276614d912684ff158413f43c9879227621f7c01307dd044e08b8112961b183c5864d0189f241f267fc29920cd33f618d8e6499f71a6c1d54cf9817e2cd267bc0bf1f2d33d601e8ec4993303c407a803f1721316e24d84ec83bf00f401280f1178e077c19e912e98af00ec18e839f06952f160bf8bc4986705cc30e8c328b8317042e785c706f530f607780ed09f92ffe13381fc96ab0cd422b8b5488fb11f41b991cc97fb40143024beda1a2390a5e8c46b0d2d1e062578780979f15844e8459f8ac20a142cf85388e3b15d438e4bc98abe3d025cac60b1b812dc60f981c696cb11bc20a4b5d893a3ada5a9c4f716c52d46140834a95b712748d24ab79fee0c52535c6d50d720daa4d1c45d1acd23b624c846f09c9230624d84e8837706ec2888b3090f337146ca811919ad148e27a85790a451c7638e85988f6f118c22e8451156d1dee24f84128ed7103c293463380b218ca3b4c03f23751c5627b9060834f030c0d346f5a3722732374c03f081e3a9407b42d585aa0b5c13381ec8d5b36ec6c0811919611a6628a85488d2f0f845b484130d2700fc348c31b069519a635282a48ccf0cb48b7465381d6254a322c44b1eed167e0ec81dd0ac23f52062c3c90ca6061c0ac86670c8a167c02f82890189167e2cf865302ba19a42eb85d90c2a149c1d746698b3e175c2ea85d90c2a194c0ae8159068e03545e38f548b3f194c0ac815d0116167c8b9466784d6061c18046578792386a329c497093a3f3a322c18704d6262402f830102b2304424b83768b0b14c48a1428b87820a2a2c1c13b02820604243404d87760132296ccdf071e3372282cc4d1b35136e26d850511a1149e01f90210699141e4e683588a0b0cbc5ff44db86662ffa269c159006e055a266c03d0072056a0d2c0930136069225fc0d9205112ee2b08f40870f02fc1bec03700fd0dee4e6835c86c321cc1b088790932127c4178863087e0f2c3e780510c0a1cec35c836e86c3127c417849310ae0dd424c8863087e11ac5ae8848863312b426d42ff87a20f2c54d42fb8b6a16fc73642f585ea0bec64c82031b710bee1038201192d0bd66d98c95040a36c2179c5611a310b9e1e7859885c71be434f8e4b0a0d0b0e19a850485830d047cc42b78b520fe2159c56704810a2e18e8c4a8503008400b80f084f703ac41d42659b1e356c08a8cd084c32b6c2578af684bf29ac12f8d310246321a12fc11d022e31ca129c5c30ba20b52112c17d1e010826142830e83d701541228ef883cf45cc17f41db8aca14720e0c4a1211d06fe2da8b9482f3061c266416b8ace30f20afc5cf0b820b4a09ac26b17d9036e07a8d78811f0e7c8374069817207aa000c3b501620e3c23d81350cda19a4046864506f6000403440878176268a026c31906f900261d385671d3a12541d7400795923572002c08719ea316c8f180050012030c68082491a0a091467f824b1a22091c8ee8cfc800b05ac003800519fa4764026400581b633ec0d68c5b011e001c0438cf5001202a404c81191a0633e415980c306ca3404683815f1fce132420e851f1dfa1edc00240db810e33d40048c5b01b6046467c82b306ca341c0bc8f0b037e016402d8cff234634220dfcc5b0012021c67a811919f20acc1b28d0717a202a474b87771a1d05e60478009010e33d462d811919f20acc1b28d07008205e40038d03060e2f4417181e682f3316c1b28d070012024c06d81ab02df0c6c012415f8012021c67a816319f20acc0b88d0f18b60d9468383690eee3432047c00718b608141018d0119f6340c1828d0b001202640498c5b01b62d4c5a883651a0e0da428c80411a1a1ec430584c91fce0c6c17391171ea50136026815f1a0d01360048c5b01b601341b282b305f5001e003808f19f9057e00480992275001e0438cf50012026462d811919f20acc0bc8c5b0012021c67a8bd11a0a02a406d804d083a) (q (ReplayFast.packedGroup 6 0x33223bac19b0c9205847cf857b21be1a2a0b0c16102c6084c3ba86509b7b130c26082889ad33cc41018dbc9a5714a46954d638bee3a62337c66f0e811b6e69b86db00492f766b48bdd1ac5486e382918a84db0d5c136521998da0804637426d84da029a90bc0a31de90dde0bd837691f323e41e583d111a923e647c88cf879a233a90acefd06252f366d18bcd1919484e3ae8664a4230974147520f80820d2a900c77b237e3922573c46715cd47866708c67072633aa79acdf9023a3602797cf2f196a0d9c6ff4f2f86d20d8c65949aba3c226aa6f7cb8317820c4a6eccdef1e6a32b41028dd89bdf37bc7978dd4a31f3d4410183651bc92e8e01f834c921324241028ba29213352c08a8d8291cf463c70c48dd91ea237447389089c2332dc70083651c05381e70382052401381e7038e111c25483604b80a10341482e050828ea41327347438506a1bf09ac86f4ce9997e33cc2a88ce899bb32f4672855119b942d61e890b4a40f0f147f34e099c12335c1b28e2495cf118c2288ae69c1338bc71385511c1146b6716836919a9226644c80ff11ad2ac61e58ab09eff02947bf4179830e05e40528302a16b42d42ce4fc783e6464a7c4cd951b1e165c6c44edb969a445c5fc4eb1868a03bc5bc4d179f1246fc19f849f0ac63b6c1d780391a2e46b403e809918963ac2754c6f90e1a36bc7548fc69a530f8c4c8831d09192ef65de84fd1bad0e361c683931a5148169029134a27f16b41fe42c3858644fa902c1d51a2d47ae030805d047d2f862798be123d6309a862c4f50af24312901c5651e81297e2b28a5ea403333c66b8551197547fe2b78c4ea3fb0cb48944069867e2de2007c00f00d147de1518c26a253158c7aa499187c644a47e542f188ce27cc4c882f10ffd47c60288c728c7713dc5b242f1923e47c4178856523ee178c2ff87350d3e279c2f185fd01d618ec815832d03923d528fdc3d11c5534d67bb8d351fe947e60288cd2a3ef247c8f882f113ea178c2ff873b0c7227e42b78599079a279419f87b4a3e347c43ff51f581d6200a8f9c0ef01da2d328f8c5fd00660bc281cc51920013fb63da843102d50a1e2b08097050e171411d42f185e2178c2ff87350df2206481c8c26917f19345e742f193de178c2ff87350df247c438684f3184e36bc0e4832d0ab6178c27982f11fda22fa8f8c93b10fe309a7bacf750b31250e1e889429ea70f447a951ef8ada0b9a8f6c3d1153d47ae0e4832d0ab5453e0878bb7228a453a8c3c325082545ce27b91728e8302ec8c343ef80420fba163c6130e81060e1638182a3d3053c20680f4a3cf1844357c2410d5e08fa0f5c0af03d5021e0b38086800305b4000518782ce461a290c5eb0a41156e7fa855b1611283622d8453141947962e19016a3c71a6c1d2514780f200fc1d751399c7a385c2cb8e40973344e41c280a31732451a1a7c03f069d478619989a6a3bf0ccc19889fa80e301c47cd4d0f8ade343a845c25d211540d6032839a852708c41494af5a06a2bd28bbc56122ee341a803c385091d098613084ad200d348e4258c011a4530ce1de8c32a3bb45dc11d51db8c364766172864ca3ab02fc11e51cd8ace29ea8e3ca6709d1465e1729196a09b176482650dfa1be0c0a3eac0330fa947161978aa8a30b300c8c240f3a20203ca8ddc039007a05728d2c3ed215d43ce19e90f28e27116c2328ac68c07180c39a86d10d3e1c4c15251a381420254147519d812e2cd28c2d18503f143ce27b834521e5465e3268a76a32b42bc07851899a1600b28c2c25b047542be2fd90aea2ef410c11e51758bf60f848934b5f868a2d32473cb5f11cd45ce27c8e72a2e31b9c1d351678922186a589c0130101094e12981ec95eb2c4c57a51479f960f0489c514383220c4289dd037005944e61f184930b06035424650b9812a42e2893c5d90ba6184c20a51258bb2183c1f185d29a173d7c6855113a14a0092879c5d91c92375a868cd8f02323342647c23b191e08f2853c10501e142968ba84149d5b18642764d9b8bba12b47564b8b9a0a11a41a58d9a95d3114c2328ae893b327645c550a385f2029a36dc3eb0db51db6137876ca11f01d41a5508d81ce45ba83ec4691b3536468ac8d90a0eb3da45b08bad030e1dca833c43f16b9419603d84a302b13f8e2b78fe2a0c307141105055939a3a2a826c3e10db5372e8b88c989aef05dc0874d258132028c0cf4d2389422e1420a83e71f45348689c8c651b6e04746bb4c65a2723252631cdc921e6372a1c8c39118c60e3c1c68d2098c738741c98d228a5b14b4632838d0726318a1c8cd251c4e0e4470f4fa39f46056a822c979062540a620c91131095405e2e88506a00b028480250158182020a622c473188940160518e78858716b41614ffb8ace242a7e7c45f1f9d3c3e0e78f0e9feb159c03d823e9fc718e48cb859a87e3007c1f84fcfa0aa405a741c3451d0610627e1c50f0ba53e9685382e69f4729940ae417582ea05140cf4f9d86721dea69ac0c31a693e5e069810a98c34494085452d8a5a318260acc152055148627a85209c0b1264239444b889646126a2cde919e2080c7024d3b9936335426b8cd098e3351463882031a752de62498b7897472e8c6aa4c81990608046404d2f824604746974c8585ea3214092811b227208046414f958aca27427bbc07b0565) (ReplayFast.packedGroup 6 0xf7625081db23e644d21edc5e30bfe1cec31c8931125e2484494909912690abe0c582f1001e0e5414b85e30bfa066c60882e506223da45ae82eb04ba10fc234864d0bfe3e5439990850d4e39e415784a71ede25a219bc3d11b35003e2f1818b0bae1d4c2b287bb0cea003c30087330d4e0ab4873869c801f1d4c1ca83f703b613dc50985e30bfe1cd414b875307ee076c2778b5909ee175c2b287bb0cea062c39986a7055a1f1c87383d90fbe003c54c9023152d003e1ee83db0bc60a5c2ff87330d4e452439e86f30e7618e439a86d10d8a1a7c2fe87d9066e0fd415281cb23823b0c173875f1682059c8a5800e8fbf2be48118af68fb30ffc15182e51bb50fde3e387bb03161d4c2b285d70cea178c2ff87330d4e0ab487383950bfe1cd4362856507ee2f545468a8507a22a0a3e8c5fd0a990fde19685ff0e6a1c34368856507ee12ac2d687d115322a745eb90410aad1f463f485fe8f8f062c3a985650bae1eec33a85e30bfe1ccc35382ad21ce0e542f185ff0e6a0a5c3e3832d03b613bc27b87d116b11f1e2f185ff0e6a1b443e387d68fa3178c2ff873b0e121f641ec8ad50fa22a223eccb0b160e431458147d79b9a2a6a3e3c5e30bfe1cd436887c71e6e1f465638ac10796366a156c02d05d60ab4326875d1f6a15ea3e3cb0b09562b523e0c56509f62d3403a90ec8f771d4c52f818a8ea71d4c1788935105e24ba3a9c39512611c3e4b5895088af15bc8094395831617f4019418b83161f941ca863d0e1e14f43ff87c3050a115a387c7e50fb20e563f28395031614f431e81fb0ffe17f43878285156e1eea387c3950fa1115e0fd85fd156d0e563f283950bc6062c29e863d03f61ffc22d85ff0e6a1b4422b87c1065e3cda22bc4570fbe21ac3eb4457850a23c473d8dd8872b116c3ff87e50316178c2ff87350da214f431e81fb0aba175c2fe8b05072a0a1455b87c1065e46721cac7dd065e1f5a0c5c18b0ff61f940c5883b03160e5414b85e30bae180439a87e70da21594582885307b22d6427781db065a116c1fb43958bc6062c437885f0f9a180422b873b0fce1c241ca886d218a21da1cac82b10be13dc0ed832d2461062e3f2818b0ea61fbc3fc87ed0fa2175c2b28b050fe60f641ba83950e1e1fda1cac4f703b60cb422d909d07291d4e0c587e50fde062c2fe87ed0fea115c1e786050fa23f6c39a856504de1b14915418b8fca062c2f187528317178c300873503161cec38486d10bae1f1c3e08829218e1f5c413856509ee2c140ed8823065a39d2417c5fd0ade0b9472747c78bc621cc3e9418b8bc6062c3f28753904221cc3ec418b8bc6180439d86390316209441490130ade20ba0c5c5e30c020a5c39986a722921cf4379873b0c7221743a987c708ae0b9c76191c10ebe0ef412580b903163bea42ec5e30fca17f442e832d10e61f7c564923090e718043f4c7350d8a1fa242ec5e30c021cec384885d09ee076c22d87df10d70cbc918485d9ba621744358457079e3b444394dd3a18e20324ebc3cd07351fa62b28bd48fbb1f6458284ab0fb91f962fe87ff0fd21f9468381bd0f7a0a1455b47e58fca275c6e984610fe9374e4eb87e51ba611844124dd393ae1fa43f284610bc6180439a86c50aca217c5eac3cd0bfa48ba4ebc9d70c0a1cec35c87e90aca17f47aa8345155606f419687bd17aa20ac1e883711fb6081c1028dd297ab275c3f2882493af181439a86c50fd215942fe8f55065a1ef43f28bd5246217f44eb83cd24592f562fe87e90aca3d5419687bd17aa48c6302873b0d72398a5eac7e50fd21594302873510be178c362923104de0f345ea52318bfa48ac1e6885ea45b48b47ed522f97aa48b6137922b84820194858839a956f0b9447847e98fca48ac55b922d0fae15741e58f410fba366c3f44ab78fca1ffc55b87e70bfa1f7c1e882e51c552ade91687e7087e181439e86f30e7618e42fe83d109ba06241728ab6a45b1f943ef4e83964e30fa3f2c4990bae1f4c2b28ba1160a19d42e485c7005a3a0c0ed8ee315562cd409f81bd01120902385c7e5061e1fa4175870a97330a045cc522b88c21f7a552c3cd154948a61e5882a9f7709547dd519d8f8a12ac3e1437d95560df404b8222a23343b48ce82228107020c88c9014a44f14747b6c55d0a9939d622d84aa838f071c2e94d1980c20174049809d1a312ce673a8b3918b5071e0e38e4884333db410c4a7d9d0a29f2912c1bd1b05488e7f58312a09728ec8118a3c852700e41494a139426285450b902313252d5645588b116aa22a268bc189156d20ce68b883107be20ca811d0232096431a68bc3d907ae2102034c0691a2d405680a85a4a443028c09d4ae388a62b8a7d2cfa5238147b61e691eca43f0f441e68824a3630e1c276516788ee2b241a444bf804a12fc069843c9b9b12ac5444dc9887601f2541ca851b362a0a282cbdd0a5a045428241ff814a07fa650cdc91b9a0d946504b738b261692568c10d04bd0986130921e955746c411d4a8b95162b44197833315552a2e198833315152c16307916695ff2dcc57f471d8bca1c72130c261160a12a4579521f84c22c624d6c3d1135947168e28ace95872b0c1978a9ea42f0cc41998a849c0f381c62a4f2f94c20d6c708d2170879331e7978e1091cf239c6638367243b0da470a4cc7998e0d8c66248e791ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc521fac2851f3e0bac7998f6e87b70a1482387108767411c7a3439988ee37621cac32f1cc50df649a837d10fa3ecc39a86f9039e309c497437d801e24aa1b7c575189d0cae23083cb06620daa161c33505850afe172830e8397485c56140b583fa099c187400f8bfa000c00780b5039613dc0ed853d1a320afc6b0833d222e17e427b82e90c9a3f1c87942bf816a13dc0e581db0aca425419586ae855b175c3078c1307c62e4467f90f28507041416a41cb801e247a05ac0b5039509f601b837c841b171c28e41cb801e1ffa095c0a51db103f62e691f322dd02461f0833d215e020e1a2833d1db5003e23380910106000c2fe8033050603f413e85651eaa0d1419e81cb0cea003c02e8227222e083400f8a6f08ea1534095863a841b1f0401281c30a99003e007854c839715947aa833d068a175c30783ef18260f8c3e08dd70a99063e250801301de3e8a0b2cb131d0103f60418091050612842eb80fd0aca186c52f8675025700b4182864c81fb02440cd8283094217f40198083210a13b43b984690256299c07e412b800602440418773050612840cd8b2104de0a9c2eb8eb11e0a2ecc0ac84851a3e382c0738773094e134443e89351d8e1d1c765873b0e7a1a1c35c865f00a204ac107820d06de05940e580bb031e19cc2bf42838bfa0244019808304de175c13e85651eaa0cb484a8ea5050643b40328f05055a294c50d8a371486427c50542ad9d8e1cd436286d107322f5c1fa42838aca175c24e819b21ce2c14163808f005a3c5c85e427d8bfa0244019808304de24c449a8bd7125d085e0cd849d1a2902460418003012213dc3e9828303b62cd410b800f8aca08fc03084f703b617e42eb8d61067a445c8768fbf224a19d47af800f0389085e3e98565012213dc0ed808305062cd411f827d212a088a07ed20b099d024604185fd0fa60a142a640838006175c04184f70bf20ab40488565047609040ed8c3b00ea424419e8fbf222e449483780fd042e19348c94217860e00b47ca40fd8942147c30d857b0cc604fc32486650d06016c0b083b31ec50246156800301060afc10b853d09ee175c2fe80fd072a3d54308830f01220c5417b82f90386065c3b780a707b60d5c23a43958006020c15f876f072903f6156800301060afc10b853d0bfa13dc2eb876f072a3d543088091038603f40cb83db08ea0f84565916f01de03921edcd2301de44ba07ec4a10bf213dc2eb8313056a0be415d80fc872b0d1419e85f909ee175c88b912520de2c9c87980910385085e25085f909ee175c7b4819b18223e7c15a82f90576078410b861101fb071c5dd80fd09a50afe15685fd0006020c15f853d1eaa0e5423b887d0a6a37621cac6190c2213dc2eb8f6903363e7c15a82f91776394485e8ee709062c342398ada857f0ab42eb8003010617e415f853d1d4a0cb430291050e6a1cf436886f3065648540c48931072a14547824395a0621c3a195c03b21210afe752849d1ed2066c7cf90bd056a441478b921500762722156c003010614f427b87d30aca08ec12081db18762cd401d8cf901320ab419e9081222e3e3404c809715fa0d645b2800b0af600b438c8bd318fa1a2a156d095223108765cc8b78842f175c30d8b050cea2c9a0e1c29916e103961aa8024812317e40f0821d0442087c83081c3014a466c21a9016810702d404180030bfa0244072854d0aca090415f8671002a446c03f40e58aca09042eb849917422c142e382ad03b62cd467c91c68123039410b80e50122157415f831481cb0e5407280918bfa02442a6427987c22da48528278812315741ca82bf01220c4a15fd20d1d222dca048c003072a15740418f4106560bac15f8809102a02443a342bf85f20af415f82eb0aba3d042eb85fd07c242fc1ed92270b8e186c896836087b7102c7414395810615741958b2714ed0cae2ae8ffd06550abe33a802c855b30dc68283e108d209e6140919483171cec31c82af1261020e04180b58bfa062a041c0b50bfa020c2a68565047618f43388245a41a088a10bc811101220543f183d11da1020e2fe8f6d0bfa15342fe80b508ee18f41108595010603d48e780051a82353c6aa81af048a02bc10b8278816b17f405a818b80661532072c70b0fcd02d62fe8f6d031617f428e84fb016a08ec8b685a50a9902d6156818b0006147427d822101ea0e5405a8ec501c90e560c580f50bfa153428e84f909f6020c021876f0049062e0c587d0855b175c58240b58bfa11cc05a418b8aba17f4019911b166a14e42fe80330aba175c19689351d8e1cd436887dc816b473c6aa8c791a82353c05a820704e9003e203861a8007062c2fe80030ea6159425085d723b5000e00780030bfa26d400783950ea615942fe90b10c0a1cd43688f371325000e0c582f10bae12741ca819b0f761d4c2b2861b0cea00b417590df0d022d74326813f0cc619247da873900b60eec0b0857b055a000a007c18b0bfa003c01983da87eb275c50243db9172178c300873b0c720f6a1cdc8f7079e234a1ccc7130fae0e641cd83f506ea0bfc57d43f587962c6a1edc8b7117a47fc45442af925224b449791ef12410ab628f8f62801f178c0c5800f055e1eec1ed83f50aca19d430087330d4e0ab21fac46112510f6e3dd82af0316003c1ca85e30bfe1ccc35383db0aca19d4156c2ad1f29) (ReplayFast.packedGroup 6 0x214426685030bfa06040c982e903ea007404e809f156d07d60778503080a176426681810bfa21440c982e90c9a33fc0ee80ed177a07d4143891e83eb03bc26681810bfa140c428840503260ba432680ed0bb233fc01281dd05e607d42bb42f38bb217f4174864d01de40dc1aa81c10b1e439c04085a3072223c44544193865641740ec41818bb2133407780ed080a214428185fd0b16162455882e90b12162c2028503156e060404a912303260d547cb41938a620b420c0c01d0b12162c2ec864d03020d540e04181814e064c87382f3030239e255bc40509422adc5c48b8b06b12ade07680ef0bb230f488b80251bae07cc87a8f8b20912ac61958c0703b21f343a9859f21ea01bc8514851979213344288e9d005a05ac3268b2705763d7a551cccf19aa11ec6484a8395062bd45764a9d88663a2a4a4c5d712912a6e4878bbe952f14bc5f34a85a2022f1a1f8c3f11d092a0e57a8afe8753048c1d4811d1a590d260508a8282270d245ef8a850226048463f4a8597be31a46354a83812a0a42533cc851bb1294e119828c94270f9c9044a05821a42dc00980210e0527666a78cbf022a361a4ebc0a5179516167f585850b4926d60d380a1136927260de8feb047126d6061829092ef18241bd49498ac6394a4a1c94307960f344bb494392862522396c72d06291fa62e187e8932709ec7218575106d264647b896a908327447a0884092d7159435749698612234a3b3c4ad0ecd0a0e2fd9117050600924a8c1050ff236c40fc43458aca07541a28f5491ef159427d81d30a3917362e68d611c9123561408ed691a747548ee48bd895a3b0475e488f8c1e12547fd4877970e3afc75e47f98bf61fe21eec33f07b921ce1e784d890df2e3c8a6835d064a121a435c5f51fe111f6196847c855b183c5c882ad0121214e1f1885290bb12b423190b490a7183c2ec905f20e5136625784d9174a404207ecb5f01f90d0e19d8343222d2106262868e905f1c7c68b84dc9053073c44742538bea175412982d090470a0467e47f9853642a23f9ce951ccd1fb617c91428fd317342e889d88fcf117479b474b86622fb43a543418d4e29bc1a080ef08351c0e4c1834b082d14867a987030a41142628183310a111f965518ab116391f8e0e28aaa8fc3169c5d347df80c2017411e418f80ea063a3eec07b03411f666db8de71bca37a426b92168faf15bc75447d18142028c2c947cb80c2392a266c0cb05e10f6e1a68ba321a9073625180771fdd06de78e831081970f6c2fe8503019613340e6854f00f60a1429c84bb198606dc0c781dc8f8f0b8c3e0c1cf116d073626683db01961f040e6855f10a239743e3864d060e0c2c0168ffd22fd1f1e2518f99029a43620e6c1cd125d1f0626680cb0bfa1f048ec88508f831f0449747818946159c03d8baf02b203543e544cd87b6032c251878100f61f1c3e883091f56330c7bb8e5b167606dc2668b2c8fa31e042fe850305ca08242a747cd8ea633d23e5c7af01ee005435747c787b6032c3c085fd0aae01ec2518159050a2d1c3e2cb3b19851e064978781039b073449a47818f021a74065855f07b61e0425185fd05ca11dc61790fa8f8324d44ac89308f77135c4ba478187b617f417290748ea7008c7ff45578a06153a065c0cb0a06456a1facfd30fc2055a10bc1812009059610b81651dcd032e1ed85fd0a060cac2ab8c07050a0afc1fa8f7f20ba04d4065455783b20caa1edc7ff102a203c3e98fb30e761d4c2b38fe310223ecc40787d30ea6159c1ed873a839b3ecc39a86f9184e13cc39d86390e1a24c42b790ad1fe6155c0e690d70b311dbe17282088ecf12bc4204765866639d23a9c8010e7207243f585e30c021cd437c863c84fb09f43574747866a0ff239cc32b0ffd1c6620a90a516a2104a389c33f24011c462498d288e1f124c4c8470b804246920e1c4ff03851a9e1f28f9c8ceb183c74e8e29005a0f147e68613030e3bfc267465f808e3c2a12bc2571865134e1429176890b179c3c044658926372c5c244538942274411a83f787ee0562203ce81046a439a1fbc15d01aa25e21fac19707ed0e6682e87d286eb0a5c44a432b801e0cac1ba8a4b117a073c5298a4309e611947a44375865622f41cc83750656073c52984f30b563d240738c3708a628a21ccc39906ea0cac5058a1b066a419c5fe4399865620521bac32b001e292a195c40706560df42b0828506ea2f3c25d912b005a0bac896437586ea0cac1be83f51f661cd437c85dd073219d45aa43999f661cd42ee82c316aa400c50a437586fa0cac0078375090a22ca1bac37d06560fd46838285001e17f48eb88b31f7e0e62195c375001e202c7d9873b0d722024195880086eb3ecc39a86f9001e0dd440584d30cbe19d60e78671984e281232fcfb30e66393439d86390bba235446987670eca2e5c85690e10ade3dd2269cfb30e7618e439a870d0bba134c32f90dd0f95197e37c81cf0c7b0cc428644d38bba1f34801886e85871be4161445f839e441a1bac37d0c7a0dd422f84d31151117e2ee89fb08be03ac30181cf11510dd631e837d050a158432f8a770976134c89588b7027e0dd43e2465f9f9e200a31ec00f101517fe59d8c0e8aff178c4df4485850a341c2428bce89a715841428d0714ee12167df92130af5120e2328ae2880f003c8ad43f785ca)) (q (ReplayFast.packedGroup 6 0x177c0c58600815315d42b7890480c705147e44001800237da030c477094240a202ac0f501e20364209400d8c4a00dc0a6838702620852000ccb100020d946f9400180020c346dd8bef17e200346a38115024636040b68df8801b18d41c3400197de2fc435f8df30002360400680a319623cd408a8d47081e0c6c5d18e8f06b613dc8808f6a801b00040068f351961003602a80011b02011c68e80b1061a36ec0548bef17e232c408a8d471e4e37c4030819f034e05d40a784e11b52186c6fd80cd001901861868dbb0d7e37cc02a80011b0232c408a8d471e4e103c01f806116c203e2030c055061a36ec0008d8117de02a435f8df3196204546a38f271be2011c68e80b117e206840a28bb11b5203343bb8dfb001b0ed43608deb04b208a410f4001861a36ec0068d1d0c4636a40bb810b018e1afc6f989850d3637ec0008df4801b0c346dd8177001a3bd4030400d801a01866a38cb1024610bc6fc400d861a36ec02a86bf1be6347418d80d100c2018c6f58df5196200a4006819481a300fc79380d080ab32c402a83691bf10a1e60387cc80ab1afc6f9830d1b762fbc5f880551b0205b60bb831b050e10bc1ae810f0fd23a2202ac16d0d7e37cc658830d1b7604546a381451b5205a42078d1d196201146f6805501c636e46fe88f122a906560718dfc82db1afc6f98cb102da37e479a812322f6351a0b6ccb100a20c346dd80a9032a37ec35f8df3196201146f68d1d00aa038c6fe915502da05c46d487ab1b010c366588189024a37e408f8d470d5a034c7b58df306ca37da143c0dd085e1eca0f5c42d084a4152054cdf7015237e41b48cb081530264054852f0d0102a604c8bef17e21de43d68df309920c6c7f38d990a3e34ac299842f084a36040548ded01861ab2054c0471bf637f46fb80a9012a025c049826f0b2e07ac68e803b017e445c181830d1be21ea412b41eb9bee37f42cb824b04de37ec0b88047076e02a404c8bef17e2015474b82570dd637c42c08f151bd631540f58b9b050e23c23d6c6bf1bed1de66fb87771be61afe1b28cb08d0332c46fb8365099237ca1a8c07b06a115f62eb90708aa73cac187433b8c161edc6ec42d9a12a23da128c5f10bee11ca068d11705b1023e0178948810b00b46858f250c9900be3098565010a00bc28c822b075d00be0428fbf07ba183c2e585c70b7e17241c58565102e0cec3bc86630cca012404782410c963d7c017901b0e2e1a0c2be816d1f75023e7df8665044e1a0c2bd8201011e3e9c2be408f8ad6165c2d288b8810b171c7ef860f07ba15943e4823f010a0dfc0478e29005a3d7c067813f0cc6034442082eb0f5a154c0d786bf0d0219442a88251008e18ca3e4c5650f9121060b086488f93183c30985191d3a0e921eec3dd0a321ed23a8c54300651d3680c8ee887bb1d34251807b07ba15942eb861b0b9216fc2e385cb23ce442c40b801f220a056a3a6c06302d51cde843861a8ddb142c36b913e8c8b066c24e85392376167a30fc7c911fe23cc472861f0dda393439b461f91fe23cc472861f0c8a1cde68788fc8c8b240447288f30e9a1cdc322461f91fe23cc47284af0c3e2344226875e8c3f23cc4728903095e187c46d85671081187e48184af084223f43a88d0f20ae23fc2a088fa8bcf179c2b7861e902f175c28e86110ba509ae13583028cb71b444de42c59c0638641028cea83af13ac82884e50c32127416287391f4e008c00b852f078e16840eb865b11a50b16272861309d636841628816907b14641a348179eba414443385031516205c0e484e5092212748cf90c1107a26f442a486789ca127443384e5093a3d7441e905109ca268424e832f1059268640b84e5093a3d7441e80f5233e14644d14817a0a23d7440b89a115160d1c272849d1eba03d48cf8a799aca359c1b48c749343368427584e50c260b1654b8fa7180a17cc01083eb087a05dc1628108902f14f440b84e50c32147427c8fa693130a9c07f860b12fb409c1ae8021021a2f32463c01522d103164c4805d0189224623c84c4800f11dc003487f832e029a428d1bb03ad04d6448897c809b008400e80230c1e002c428859510fe19940248a79005a04fc7af82fd1dc63dfc382897900b615ec0678cb9231606cc3a98637009a09ac4c4813513421a3c7a58f4507723ce2026c0cf0afa15cc28c85430d2a19fc019808d009a134a43fc611170607dc13485a490a31934428852f0b192146428860f10fe3a747af487f90a219942be82550092008c2bd8a79005a04fc17e8705060e0eec06786491e8a06cc2a881610c652146307802317822b5a3d7c49d0f5d163e30685f10a91162e2508bd08b130f8423585f32196298c19e8f2e8a630724195448387ca0f841ac83c511da3b320d2d08903490df675d84e485e700cc3e941d583aa074c01242878ba63a14070914083eb02fc82141f3848e08047c0419390fe24ea04ec4cd0bf202720c0c04100761aba04ec1810ac2027442884a10bb2064c30287350df207cc19690f9083107ce2868daf03920cac0e788c68327158425085d9087e298c4258b690b920cb48738ae922f2120a0c0c8510a0607641be409d813a140c42880ef0d21027642884cd0942140c2fe809d082617240c0832b179e07620c0c4a108260f941f085c901da03bc2ec82e90fd207cc7438358813b) (ReplayFast.packedGroup 6 0x1704852860d06fa46c474d802d23121a345b782671e3510b624e91b287d70f4426c43938b760e4a1e9c60f0e990f0e7ee89c8868312841a043bf8bc2418a058c0dd016105a60b4916087570c8c1df8e710ae10e7e0f1918e87331dd47b4439588c60e521c9c5c923c90db647b9204864f11bc27642f9893a11b475b42b18c1e0134693428b85ba1b320ebc519074214e2030c061034506564838195121904de0e7850d18720a92074c0e9142204dc0eb8a410d3a181439a86d1101224a41ee8a01065e1f9a0ebc1370a8624a409b853f13da28ec51f88b1051603a450881370bae014407581d70bea0b745218575056209bc1878cdb194a31cc2888a84856303a450880eb00a20a2c09b820f18e61a2407a872907ba0dbc500428b851620240e48929026e0f74007854314810a2e40481c9026e28fc1458a3b125214fc1ee800f14810a2e40480e9142204dc2eb89290aca0f74500832f1e0a28ac521836f0546196c38f41db9ab6182c6b540e981d22904158860510121cec31c80e9026e24a401983dd147e28041458a4281d303a42a1813681d304dc51f89ed01d23b240ed40e993da04dc17c8a2b0a7e22c4028846b143e03a416e8b8f148612cc66a42f988d6124c437853f026d0ac621f846714820ac476489ec8563119c52081370a8628fc0edc8b10a7e075c51d413782f229042338a39026e181439a86f90da2076c24f88b1039e14342d58809065a039c8144179826e28e44f68179147e24a451e8a4306a220220edca1106661f9a0bcca39116215040e78a3b00a205e437c82e309e224a4075832d03b628420bcca391162073c342820f04de28e40bc82dd1252157c1048f3f0aa60be405f87dc83b7039c7cc8e5f101104de45882b11486076c5208a3914020cc40e791070e3e0a2c09b8a3e8563076c5208a3914020cc445881cf0a1a1bfc35d89ed1d9210fc028836c851747fc51e41db940228e419884670c0a1cd437c828b0a19075e4cb851f03ae412c52041d783ae265c0f285ed0a3e43dc50f80ff05621aa486480e91421075e4cb892903ca17b487b805103ae2844075845d1eb607240ed832709ea28f20edc9290aca0cb419781db14023acc40443279e6e1b5c40485b314be0f6451541d78be611ac1f081d681d3265c50f80e908a226220bcc8b1099a290409bc1790a8228ea074c0e9026d0a2e0e788b0836f03ac60a8f368263127c0984179932e079487b81cf1e1e0f540288f5b0416039c0758685142220243339106826f04dc4f68311078a43f209bca1f132e03fc4048a43143e128409b8a2b0966453c6c941378d362d2a074d0f7132e287c07f879105d644dc60d86a92192284440481791b26290c7718f7f05fa12cc51583e31f96370c09b8bc5014e2eb40db8d311b0a099c6c4814701d2000435a8d1284d3079412fc001016b3fac05a41d7a31a28044cb88b10bb214fc2a18a3b147e07941e68683227a32d20d4c57520f504de09b8145036d067e1f18493091a0e7438841438dba3ad2079cb63001d012e6bb91370625006e00d80112379000e0a1804b0006367407a85430006012c27586cf085e03cc6ce839905d235e2079c1430a86012c00185d70b422a5c7d384e909d63674216842f002e0c9c1f586130ba603cc6bc819985ca0ad47e841438096000c8af40b185720432025c53d171e050c0258dbd0a7a000c2ae83130cae1692025c14301621304261855d0332012c0cec53d2235012e2a184c109860664019804b0aba029c89891dc8287006c0088019003a14f47694085893211a4276404b8a8600cc00188c1093615742eb804b0a7a2c1430d81bf0b92171c2e5802f102e0a2c1d5404b893615742eb80850c35000e2ae85d70006150c025849b0c3600cc042c02f0d01012e042854305d2012c24e849909c6157426f81d70b4a0214061819f01ea05dc12f40858096138c26f81d7093a0e62025c0030096066c0ce9043187e183c1e180848097000c29e85430aba012c2d280b103a645b488d803323b902c62a187d48097000c28c853d0aba16542688fbd0b421c8c1498c3f0c1e38a47938b6d0cfe1a0c0a180cf0c96199485983930972012c02c80b100920f4a098c02f2365000e2a181a91f8206a42eb80c3000600cc0cf81770aba193430d8a7709c603d412f40038006066c2ae85d70c9a186c4a48a7709c604c488f919f1aba356c1b48c72800706a418485d70aba2c14142819b018614f428e87230b8e13e42d0815f129229dc7308e67202a000c07a919f17ba355c55941a98aba175c37581a904d204c47bd41a98aba175c1838b050b4a1afc61f85c7005a1474837839f1ffa06a2134c55d0b4a12f413488f1117512f629e84bc8dd715742d2853d0aba00cc88d87d1033d1b3e2758e0509d11b0626f81d70b491afe27184df03ad1ab62eb87148d03157c28c853d21b200e46e44523a0ae1d3c29145858a82161231ac91b10f510ee449897e8757157c1d5843b1dd50b36353911283db0b340f643518946159c1a845df934e26ec4dc8873136116061e589ac86771b3c60c430d892a158c3078b7e843f15bc7c142159a8635341018c7a834f278c4ef856d13c1065605489068317335c1028e1282eb3e5c08580df082d05b601d87b08263126c24e873881f30cec47840d99afa329408c8db481a30c549088310818f))) (q (q (ReplayFast.packedGroup 6 0x32dc0f28581034e402c4ea44c19d92304456d84c11ee2130c89083988a473b2428f85490b1201442ef891503ca17fc77c8adb12b6129c29189548bff3b242a4858912ae1a342be893f079a33aa2efc0510a921174346857d16ba250c67543eb848217fc11c43038baa396c4478ad68103147c76485710102150c2c5804d07d629841ad85db15b6029405181d903fa0c0c158890b0b46161626f8dd887d7147c24e8619009a150c2c580b51d923e9c1ad85db0b0a169404c80a303b20c2c2ef84df07d5177e0558ef502122c4c0aa45db9f4e4172026c5f31d92175402686f48103176c00b8ec90a3e008c0fd801d0ae22e3c1af8be7204e2b6c04c912f20ba331c2a187b7010207640f2839f23c226a22edc51f06b9170605a8ec90c260ac4346914f060e2dba2b8c5d50abe43342518f050a1302d4764804d1d3a00b418383f51dc10fae6b48c65196e079448d42e181a639cc88042698026005c12fd11d0211067e2f985d50942432c1f08b69217e05140cf8f04822307ec0fe802305c102d61348111016a3b2445c825f03ca267a134c2690c1a170c7b38c050b820fac3db84171dba1126140835c87d70fac22481cf0a8609a4284860d0b7e170c5ae8b9f0ae203d40ec8d3c8b8309a4800458f9fd22f1a224c2690c1a170c602900108ba114423188d7173e238a1f5c5431ece301476483eb113e2394221c45101fe25f21f5c2690a1218342e183eb16ba2e7c07a900c87d7150c7b38c051d920fac4e289dd0bbe274a1f5c715016909a66028f67204d04466028f67204e04446028ec904d2271c2ca860d0b863d9c1f584490886276c5cf89be87d72f9c0d38e3284d30fac05a81110a1218342ed85c3180a3b2413489b1173e1dec2098b910942270c3a589a884d309a44d483cd05f70cbc70f4269922e0bec44789c313820f4413443eb822202d41f58ec90fd6160e5ae80e884d3115445e41119d923d9c05a859504d20442220c61f120507fe72d887c832b0d741af802303fd044605a8f67180a2f9c80081951c4a0d8c71740b59ece30147648583016a11042a1858f15c22e3c1ae835f17ce008480080a30c9604448d6841f1b29163e6028f670b0611042a185c10b1e2bc42efc4af08922e3c718458f980a3d9c2c78a208b832bcc58c8b250b1f11248fd444188823d9c45a44419ece3b244cd858301d211040e7850920561a8437e8c270b1e11347b38c0515dd163e6ef8fe90a12357401e80b50c1a170c7764441816a160c284860d1ece30145878aeb164612bc2c78e311cfa2e442208acc8b1f2bac2268b0e84c30a5c09b40b5816a3d9c49640b58c1a16fc2ea858f016a0984810834f1cb603d2130c0b50b1e301476482610c622b42130c5830a123d9c602888f0bbd02d62c78ec91ece02d419685830a1230142a185190b8218d4391888f098a098410a47239d4a2b4231ac635098a098432d463594be223c88f45c191ea22e41e888dc8b1f3d9c2c185090c1a16fc602858f0c6a46ca2c7c5c11ece163c2b08209050a41a232dc0011bc2080c66a4635892610442efc4c504c2357a2e0cf670b06152430685bf179e3a4479f45718baa3d942b08f3f050a15c22c1cb5d1ece20321c2c3850b0514262e086350c1a16fc7b385d5106e142472d892c8a13170431a8f670a1203ac54345098b8218d47b3883716ba1ca4602850901d62b4c50883cf089a38aa284c5430f6e0d1c0758acd0a1238822e0c60d01ce170c6028ec91306105c39180e70c1a170c31a8f670b8230145c282611306298c39485df10b6209c427886d079e0f7c32d47298c6a183407385c31ece30140758ab914c6211a31acc051ece039c30685c31d92177c07586350e52409c20b472984d2235a391c5430e5d18d67b38ec9016a1c8c31a80eb0bbe183407385c31ece3014764800103ca1f0c2e08b8522a61314884844d1c6118d607585df0c1a039c2e18f67180a3b245ae8a63142212bc05a800103ca226422686348e4703ac2ef860d01ce170c3918a630e2a237a391c5df1ece3b2413487ce8e2b079412fcf671d92097a31acd911c61177e07585df0e9a3b243f745df8e9e1d3439487230c1a16fc7b38c051d9217545ae80eb136226ec5088715089a26dc2ef8bab1cb618d23a7c74d1ece3b2407589b88e9b039c30685c31ece3b2453187f70c1a170c0738ec9170a260c2e08a630e521c8c2ed8c050fea1fec3a583eb13511d2e2ba83cf0ece3aba394c54301ce18342e18c051d921ca44c184170e5f455c56847298c1a16fc76480eb0e5243343f747298a863b2407589b71ece26e460289b1134e1d2c5088b5d0fdd1c8e76487fd0c1a039c76485c314c603ac4df47158a860fac4dd4485889a1212057cb2b18ce33c46798cc9015e1cba375c82306b11b762b78e248d9f15841428f3f0aa60e1c3268a7a8d8312a442b46b58d6a3c8c66446b59a5e24221d4c6bf07521ad408b8c808d7f31c490c8207040a34e235ac3a91e451aa60a280f48d3b377466846679942199c64f46819e9e2a6c5ba466786ce371a1f5c44907d5196e2268f028c972c7c58a45bb87a235d46b94055867e01a476a803d00aa106a2d5c2dd0c9915c627186c089eb1c1416d44df88c6117450844d981d61f0a25ece7706620ccc41044b9807e0a040788e8d0a1e44021bec46f093217242df860f173e) (ReplayFast.packedGroup 6 0x17b4332807f06260bac78482ab07da037435585d30e1213bc292407f817e0e247378013039601fc117901e834f07c407383a880fb02ac0f880e71d9201f46ec83a9034e048417a41a7a0a6004c1c4407d816a3b2418580c100fa09a4073811281571f4c05585390a9215940d390ed0a923b2400f88f71e3e04220d3c0b501ce069a055c0ab232214e42a440ab816a3b24110825f0156039c2f991cf00ef0fb4010801300ee2dd212fc0dd2372097a110c0e70be6473c1f08ee516e907c607380b51d92391c56e81fb1fba07f47f580150046025c05281cb078630748e74081804e3b240408e4703f63f740fe8feb002a025c0e583c30fa5072e03e837f00fd046e28b8b8d03b102ae1c48f090625020602685f3004e3b24040828101ea0d6c53083e11c210206013804d023617cc5ba8081086a10e40e58ec903e202ac373848f0c9e1754110801f004203742ed85d30a9214444b54221816a3b241c48f09168e15248d983a709d612920f8c64f0baa07c408480a30dea0d6a0f8c64f0baa007c010897301ba0d6c35f85d3210a150c28041cb9d9202d40e5843902362dd4275805109be31e20e5c64f061605dc1c480bf0d7e06840098fe912e601fc24d91b281030134013811b010202d4089830b0d6a08140cfcc7918ea0d8c63b411b8be602d476485d509920c6c04f80a3078a046c327819f021210f41f08db90d7e069e1858112833f0fb421e80dd1f863f9208dc8c7007e12fa040c04d0be6009c2ea8cc70cca0c6c04082e122b902066378d4b06d2352203bd1270a1e1c0a026c04d004e3b2402880770fe207947648195196e048408b8c971aee320a03bc04d004e02d47648077089201442ea8c790c9e118c30489c303ca31bc0fe9151241a044a03bc051009a009c76487f103ca0a5c7ad81c9039e21143ed856500ee03d476a837d14ed01de63c864f08ba29dc418404d908e009e04080270a82013408d85c100a2258c5e78076823715042b840f7839e0cd415286a10d461bf4376407795222ae4075845d065e31e48878ce0809b009c0408541009a176c4964027816a3b240d38459004e01dc183830501ee1f1483240f7816a0c1c29f84a3060a0fd40ec853514cd01de76480b5004e0c0c3ab811b061606440cb819b00ee007c110852f065101de2f9853f06aa128c2ea8109033e03dc00a829d06ae43d403b8f2114ca0fa474c407780ee0e9c6b183e9189503de01280f706ae076405381f10751046e29f8027060602d40ec8ec90eae0d5425185d50626468c842811b021243d40e5801504da432c07b8f9b1a1a3424779826084db0d5429f83db07c2413414a8261065a1ec47a780e7026e24aa130ceed0225072e842835521ea468c2ea84a302360d0485e829d1ac60fa4773411b80420fb477790f51d11009e130853f0b16009c0e5826d1fd20be408d828684db072c013853f0b16098417c811b07de14fc2c582f904d90fbe29f858b004e072c5e38112850f137c798411b8a7e0d1c0e791ed0cce14d466382031916046c67541cb804e02d42ea8529050e0c4c29a81ca850f0fd478486130bbd072e05a8ec9015614a401385f30a7e162c13085d5060a0ac417c85df133a10d40e5826d050e23340aa41cb868e073c8f68cc70cce080c6768cdf19d613540e5426d89be3eb2013c0b51d92175418382b1004e086e29485fe804f14a405a8ec9060e1d5c158819b032e064418585f30a7e175401390bf0ba63c141f783570a5e14d42b480a704da086c14e40278a5e02d476483070eae065c0c8830b004e0ca629a826c815f32bc65585971945009e0cd8ec9016a0c1c158830b0a7e162c0de8027121615a41168584804f02d4183819103363b243ab81bd08660fa41f6819706ae029c7738b2f061614fc2c5814f02a2009c0ec83a8804f3b240de83290ba20ac429f83470baa086c36d80270a0a331c02884df009202ba2ffc3890bbf037469b43a987523762130cb5d0a7e177c2ea805104c21a343068e5b12f5177e29f858b0bbe14fc2c584630c6a2b3c54483cb0bfd18d6231834721d6130c55445df9622284426f84c3839e395a22cc081034e3b2426185490b1211645698aad08ba0cbc34687e70daa1ae42ef83951ee22c5a22cc081034e3b242a4858909862d7431a83d10e2a11647224715950e0f2c02885088c6b2a841e6861f80a2137c67544c389861522306c68d1cb607644148cac8bff14fc1c583310b160d1c71e41a7834e2d742ff85670ac60764028892908c632b40e789608bff128c485868d04c3118c07441a796ba02040d3853f0b8209844e887b7068e01442ff81cb19c109867648619229e01442ff8ae515be2a3c19883cd19d6322c08b8261138517fe2318ceb0a470f441e58a92834f2bc45488ae100a20f3428440818a3e02042a480510a46069c040851f1d9217541ee85650b82274487387b705b207ec6758cb703ca16044e1452396ba17fc2e480810a3e15242be81a700a2148a2ffc1a71d9202d42ff8a630a3e175448b894d03ca1174075868d1a96182489e45ff834e3b24040805101ce245c14b81e51eb6073c4b085ff0afa4634346845d129917fe5ae852392ca25041e6895f0a13118c67541a78102069c29144c38afa128c307850889832ffc91141a79d92147c2a4858907ba0b640fd84c10b1a014426f8ceb19e6)) (q (ReplayFast.packedGroup 6 0x4e62b3888f00ce02040158027083a1314013841d1d9204e429f87b701f605460de8feb047503ee0148027083a02d47648dd90616044c07d897c827300a4013841d1d9204e40a881cf15061edc6b84151804e3504223844d142104e620e8e7700fa2f6c0e785ef052e13cc61386f7106618b2084c88f00ce02040158029004e10747648ffb098a00bc084864f0cc6073c73b4109883a3fa408680ab8d1e1a3420f865080cf020401580b5094602ac0338baf111e01ec1858fa31fd23dda033c029005602ac76480270102128c20e914f00ce04240ec80eb142211346bf80ff122904260e7865280cf076420e80670f6e3502040c02b01ea02ac04084a3004e1074764914500521edc293868d1ff604246568de506ca379a055c027083a1edc055408181ea2f1c4b983dd1fd100ae0158081118e04e4389803d1da904e60158081004e10747649145093e1a9c014872b017e1b847fd8d2102133ae448d40bf804e1074748835881671a6c1d34081893e105420d833f0b923fec0ec8027083a3b2485b80291d72114448d8d411afe0454656402b80563b2424f8027083a453c75c80288057009c76484510056244a033c1cf1255013607f8d69191900ae34691cc80531ef40138451004e107476480290a7e00ac250868d187e22e44be80ff1142228c290889d03360c9a015c8ab004e013476480290a7e019c1ba802a80cf17ac2f788a0805703ac60c86d90d4a0a9436b83d70a0616cc0d8819f01d6306436c86a5054a198436a86c70676049c09480b30056074433c86770ce6190c3a080671f250136014853f0102009c20e8ec90886225a014c081115200a476480270a82054420e8442805302fc0408027083a3b2445c8029216e2edc8a2810d021e453c8ac804b14c6055401081390142028c24e86311a1a0e0c2c88c63009a33ac674839a809b047c0264029839602fc05a8ec91af600a41828d8b017207840d38d7f03e2042411782751b0d069e76480b503960c146c5898f1b0632340848247046e069a0f8cd1b1b1607243a49225047107860e581e1117100a60e588b9005207860ec8d7f16ba368c1e789748053072c05f8b9d062607846bf80291af6365c64680b3021208d41148d1b1b0e019c12781af0c5d042605f811303962e7404089d120420d3c08441e19fd208cc08989d1178d00a6646802b005235fc1188d1a8397009c07f81519d92225205fc0b50102009c20e8ec90baa0c1c1858d77032e02fc0a8819f81fe22520a8cb9d1b2e362c12481511afe32340cf81a78e62346a0cfc2370f2d05461248b9d0e86346c0a68797045e32346d989d8817f10746bb81d9017e35fc6cb8d8b04921d0c68d8151029a300420d810989b6367a05fc0ff10f502be0f08b21062502ae346857c804f009c456807f804e1ef42c180271d9201fc05580af0a7e162445540af88c6162c1a384db11960f2c87740ab804e118c040c68d0baa07fa03fc02708c61a342ea81ff1152118c1e5832f14d63cda026cd6706ca35aa013c081009a009c03f85f10a7e0d542a085d5015e14a405583e1087a02fc395810900a2048401f80371a0a1dec5fa852d15522a7c8f685088243231c1ab83e101e2035c88083ab0cea486c87a41098c1e440464c40bf8a6a14fc05a868100ed02ae055853f01ea014463c845d106902be055853f016a3b242ea80af01ea193c05f810909363fec0ec8c5b0c9e0c2c2ff852b0d7d042676480b50be202ac05780f50c9e14fc2ea810906160e2490683ed1fd23a8c35f410981ea10e442c84df1e8502fe29f8541068e02fc53c91c523da014463b40bf8c9e175421c821b09d502be055853f1d9202d42a0917d0932124c05786471fa60c4c137885910d2219442e884c815f45f42498499093e3b245ba8681121e455c1c4899d1bde08544348859095a2132055c53f1d9217540738e771e9e2dd486783e1121e455c309829d1d1101fe02680810a7e009c02880ab015e0424013804d010202fc0cf853f06aa014405580af00fe416467081211939067e29f8ec9016a0d5402880ab015e01f403f90591fd2073c1838389033e441c66c8c890d0a0aa4105419f8a7e014405580af02130ccc401407f816a073c8e78cad02120c2c03f8347069a00ec1594109839e048464a40bf804e013404080510a7e02ac05780f506aa073c6369059033d02be0e780bf01ce1cac171852f0d0a083c13780ae817f0f841aa8b750e060cb4020850d19561c042978689195e165c10740ab80a2073c2f883550a7e15042ea80ab07c202fc0738f4f16ea2e1461b87030076010462e8cad19563a7c6548463071e209205fc1cf05c61a14105820f021202fc198882a82130f847a7849f0e564294294875d22c902fe34b8613017e1cac25c8ca6817f1a0463640ab839e413c41d4081804e201203fcca706c632aa03bc11306160ea2026c0271d92013404080e703e201dc055807f0a3201040ec859f0a9102ae03b80e7007202ac28c87531fc102ae0f880e71d9201fe5ba883700fa0794663407d81d61fba03bc0e71d9202ac03e807704de0304142807f106e09ec5ed856d0b361c8437d90c70fd501fe86783a116e901de05580e70be63b240d3807f219e2dd41d080950212037403b407f834e07c40558dd900fa3b2441b807f08ba1fba03fc0fb0be602d476485d503ca) (q (ReplayFast.packedGroup 6 0x74207815d053202bc058861a816b202c620880e81630a6461540af8d5e159c0574061803a0a6403c803f008200ec0c080670c3211ac0ae80ae803b02c414c801d00f2019c2358d050b9e35842b08181017e09fc01e8061050a02d205fc03700da01d4030920d0b8a134a058c299003a02c403cc3e10ace01e4160803d0d5d02c600e829900ce11ac2e78d610a9d019e1f090a50c3212840c08b750d8609f200ec29b053200740128067063641f2033c0670162068c2b285cb239a02fc2c582e8817f1b340588561003a15942a2829905360392058c0670b9627440d140678b96473414c80670162274490685c503ba2aaa058c56100ce02c205ac2990b9617ec1f085d913a2323c906913280cf00742e591cd0536173c2b28f95010614740fa80b50616483403340b58b9e159400e829b0b96020c28e91cd1f2a07d414c828b0aa60a14072854c803b172c04d801d016a15947ca8f190fbd02d600e81a5181602c6145854e803b00742e591cd186e41f424c91b31d1902be39c88128157009484480f0810b1ce440f4019849a02ac38585fb00420064009801f097e0f148d080b101ea02bc3828fe912e6146c19f82ad12d202147e640b187da0a6c01085fb21ea1ab48b140af81561c2c00991a1015e3fa429f82e8815700840098019003e17ec0558ba322ae1da425f83c50162184433a90f51ce21c146478b268163176424f827907da0a6c74440af87da0a6c3fc864d0a6d02ae2eb8013020a008400c801f0bf603d41268411097e09e48b981208103175c1a18513189901de1018de280cf171411e404d884e2dda015c3dd0ffd00a67db8314804f2dec5be861a8013020429a802b010200240338027083a012c3db853f0be23b242ea80291fd20764346810d009a08dc1498fc5191e0fc478281f502250136013841d1d92020429f80291fd20434015800900ce012c1a387b7015632348f08c7901fe03ac4d34029809a00ac013841d016a019c02587b7001200a476480f9061601dc85b8bb7021a043c8ac81550042028c6a2900701f501de05a8029005601da026c02b004e107405a80291d9201340868076809b02d4025802900ce009c20e808101f20c2c004853f068e1edc2ea8013235e2ecc78284c51a8a2a0c0e787d88057009c20e8067009602043db853f001200a476480f50d1a163c015814d02a642ec01b890b003e2ecc6f78dd88057013405a804b004e107403387b70d1a3b24015404d816a012c040853f0b1e009c20e8ec9228a002403383470f6e00a407c830b1ad201348f089ab19c102ae01480b502260c2c4844081816a1824013841d00ce012c3db868d1d92175437a835c8097009c20e80b50baa012c0558edd0b9217444bb80090a8202ac05a80af0096212c7648387061602c476e85c913a202042b48239037a02fa057c04b01563b742e48b9101023b2405a8027083a12848a78067005202bc20e84c51a42073c0158194815f020402580ab1dba212c0778745225e3b242608ef30b9227440578229045e0fac18940b18156012c76e8027083a0f9408440ab804e1074055853f204d02ae76480b1001202ac0de8081009639b448781fb178237bc2a082b113a215a411c8075029a392453140b1816a02040258ec9004e1074250914f001200a4058853f06363a3403b40818096128404081390a32104a09cc0810096172428b89d08103012c0ec80811dba212c2e481b513a208cc0258edd0b922f3c05fc00900ce012c7648027083a12848a7802908a23ae4162858101d102063a98009241d012e02580090102010428c8970810302d43048081004e107446a810881033b24013841d00ce012c2ea872b0836105c50286130ba2044c74885068097012c05a8029004e107476480810836105c30990b7005601da040c08108ca009c20e8ec9228a0a040338029017e34840e7813906ba065620e853f150611446a24139918e3b246f740bf8502019c05f40fb883a210c25786c08097012c058c027083a409a025cec9016a002402580ab060a00a4013841d0baa17c405882b1097201da055cfeb170614fc487404b816a0204013841d1d92012c07d80ab0057175429a802a81f7012c0338029004e03ec533404b804e1074764804a81f710747488fe6816342dc8a280b1140a143c893408180ce009c20e808109261312040c08107ca009c20e8986810301f400484130e22009c20e8067098901f635890a520661052033c06709321394013841d00fa14fc5c7407d80ce12640048b5d004e107438c83e5130d019e5ae8027083a3b240338d7722b213aa033c029004e3b2407a80671d7201f2033c05108a231e2015c1fd014a430a004c009093600ac4478ffb004e107405a84e509da3c442678307078200b2015c7d316ba00260048067010200ac0148027083a3b243db813901f6067c0d38d4100fa20dc0f281951ba9069e8e78d55040e31e20cfc53f0f72473c6a040fb81020024013841d016a3b2418580fb0a82468c087811281f702040048027083a00ac3db81391d923fac07d4139804e107431b81d9021314fc1ae4009810204e4033802b1d92042429f85191fba067c1188008833f009c20e87b700523b24025819f198e08144734109827204243098027083a223c2ea802b016a18241f8875320b2077401c80b2833f31e464680ff00f9) (ReplayFast.packedGroup 6 0x2d9414e81b9038a08fc2b280250111024600a8079028a020c18a808985e227da00ec01d0a99020e00a82e4803b01e40768015003a0b7c45f401d89760a1400e407987c245bc18d807907c245bc25090cf002a020c0448091069614642b291910476051c59d90e88123005403c808907c212848678075168a08e459d82be8113128486780150bb2009417280858c9a3cea041c0790942433c1ee802507c22d3c03d83dd0ace3f5c7bb4079802a0bc425090cf13ed012e8e691b317a100e66c78cd1023a38aa011cfd50481007653290448033448418a401580c2006400a81c900c2012c00e85fb07c217640118bf91d0a01e46828041007a2d1401c8b7522de1864041854f050a3cac6478245168d020e21f84ef103e3d2440c407987c2176401180610bf6259c00a406d968a0772011c00b0c26183c00a82a707c210741aa83571d3a43d4011907d0832104c7e6808b085e1df47a586510c4e1934347821305760ee406691890cca3d7c11588ef197215ec7a28f5680470f8400a8613168a01841a590f50c1e3a7400582a7083a008c7e6806d0ed610bc32886270c9e193434780c900b60aec0b883b9231219947af822b197215ec79e8f5680db0f842fd843d020a01e2011c3e1002a184c5a2861108d2395461b8b39014209741318cc2802b0054030804b054e0f840118613083244443088025047609047df8c570cca198c326857b005a07cc12383070eba3d1477b4067a11e45ba012c2850a9d008e011801d07c21764744402380c20066025854a802b00542b080610096153a00ac0150106008c0368019010a00745fc80610a020d5c1f085d923d6009407680d50bf6019c1f0849f0ef60e94214853a810b01b400e802317f2020c2ec84ff1e1a39ca041c01d004617ec2ec89cc804701b400c806100960a9c20e86630cfe194401a80470106008c18b86af1f221df41098ea1019a195431481ad035e0b2c33240838c9a183c04180851cfe00b415d86571ebe16942a740858ca219343078ecf0d1e3a740b8802d0d160aec7af857a81071944326860f054e107428f8e9d005a0aec04586651ebe084c0d6857b048e196200cd1eb00c200741f0840f23a20c6c25383c514c20d2c00c860f0cea43d438b823b04c63f340c38b3880330f842ec8bf9177a30f400c406da3d6018400e85fb07c21764082806d007e01e4190834b004a07147fa80a080f3183c74e807880cf019c13e40798c9a3c24016406d80da0f842178edc80db429c00ac015006e1aba030c01d00c22fe4042856523d60224082808309f23b6c68280fd00f23c2408384fb00961abc03681a105d22d1c7aa4089803a01845fc91730112102c8d94089803a0f8403086ad17f202142b2807909f6012c2fd82e9230a3d5427a8d06810b0074030851117f101e600e806117f213e427d83e10d5a012c2fd85d905aa041403c849f0942022414181d5068a02443678084812300740308bf907c21ab42ec85fb05aa04140448083085e2dd2044c0111a0101e68d980618c9a022403084690096007420e8091005a0aec15e802f054e04fc03c8651231219947af805b01160e1c2bd821310823d1412380cd1eae1a2c1d88e1a812300bc3078e9e81130184234802f0c1e012c00e841d0a3e3a7c32682a7005a04fc15e82bb01121944332857b048e01e45b3808b11ee084c38286590366033a03cc64d005a0aec332813f011215ec12382bd0ca2016c30782a70c9e0324174830710823d147ab868b07720f2434740618c26171c017860f003a0f848ba8413067a41bc01680610c9a0af41ab91d10cea3f348d88f2c80c30244326404b88d60184025833f067a01e430786cd0a7e41bc048c02d057a3b8203cc04b0aca0184235801d07c22fe4356851323d60242025c079219e11ac1f090a500c20284025860f0d2e01ec74e8b43058d012e03c90cf00c211ac1f090a5003a028402585fb0bb20c848db91631a3229bc0e28ff51d19028600c80f080f30184235801d0bf60f842ec86190c26127c250841117f20c8403c8cff03021c0a03cc50114fa019e00a87e280c311ac00e83e120f2432c3bd8b750c32184c5fc88c7037609f200ec5cf053601840338d61003a432c23580f116e900762e780670aca358414d85cb0142153400e91c3015d007603385cf014215346b0801d0536172c03c8745015f0d5476d407980ce01842e780a11ac201e483e801d05360f8410e80f116ea106421f80b1015e0d82058c199062902be13780af0c0a1cec31c880910223b0c40040af90ea20b443088710dca2152050c067003a028479f82b5168d02863a887fe80cf028403c806105360a641f0846b00ce3bb45ba40a180f202842e580b080f3018414d829900f1028614c80a103920774033843f016a007405782b505d22d1c2a740a180c20a641f080a108323d8413e40a180c2087439c801d0532186413e86af16ea028411380c1015e0ba4269854e815f207c79f854e81431864030907d003a0a642e585fb07c2176464791330e0a45b405080a506260d8426585a505d21f944884079893e159c1d680791f0e00940788323161101860308299053602bc02e816e81632f3c2a740af80c20a6414d816f017e0a6414d80af016239b205fc2990aca146435740b187c2127c2b382cd237e301c35740af8bb2172c205806108d6))))) (q (q (q (ReplayFast.packedGroup 6 0x175c2ea81358a5e152a013c14d004e175c2ea85d90a9e30940ec8b33026a113c2398b48829b009c30b85d70baa176430a854f184a07640a68cfb068e05545ad81350656064a0aac0270bae17542ec893f129625144a383bf128105362eb85d50a96009c30b85d90c2a05345f1869b0a6a47241d28bf71886080c26d414d86ca0da401385d50bb2472462240c394b229542b78a50804f0554217816f02d2009c2de80c30b6a05ac169830b02aa041c0a686170bae17542ec8357087200942a784e703b20a2456487611a060e7c5fd416f82d2009c2de80c30b6a05ac169830b02aa185c2ea85d902de10e42738ac9169105be217815482d705a41828b3d02d20c24182816b17860494616416b82d20c240aa842b23510556061802702d205342da85bd05ae0c148cd40c38a6a0532013c16b02de42148d181690baa0b940aa8b3d04b6312401380c31785009e30b8615023e04640138ef5172505be2ea82e50b4205a42eb8c2503b217542ec8bd9186a30a409a80cb12a6116c61681690bae30940ec85d517b204d4195843b085230c430e8c2106122f0c46084d701d105ae61291aa82d346ac61285d703b2064c81241558baa175c0ec82e5167a2f6400081350406032c444414d8bae17542a541318ed62eba084c3d9095a11f425540cf811e297c2168f9f0526033a07ec231065503ee065880a8117124c1f1863712e6022c910870e811b03ec4218767109101ce3ff802f800615942eb8c0b011a04242a18751029a00bc039804b0e6e12940eb80fd11aa176a039c565050a0672017c565050a1694046802f177201cc80d85390a320e9a017c5650bae00bc30d8109181604c40a682850b4a1d4404680030096075c1048b4711ee0ddc906867b1cf60de40d08f8f23a62a5a0a6c565050a0f1c2d241098aca0a142d2853d0fa2150c135876e811b05342eb860f14be12ec2a1808d000611dc07a8108829b297c0aa84bb00060c1c0a682dd057a03d48b3415594be2d1c2b2828500063a4490685a50a7a164a0a6c54305c90526123811c824308647494089817a0ed4090402b829a0bba00dc01b141a0554044853d0036016439a86d10e7a128c1ee85630bae17f40158923124a1114753893501ce0cb42109129029203a2044c01b00b21cd4368816913f602244fe416980b21cd434f800f0392006c368816f054a05ac29e816882d703ac02c873b0c7205aa0b7c0590e6a006c39d86390da216c429e816905420fe40b5ca1b23fe28520b4ca1720ee28920aac01b00b21cd43688a0d10062014044c3d720b5006e00d87d300360554044849f0932124c074853d10c62014225880682ab016439a862b237e1e2c3cd878f0f0a308c25987a4811313dc07981d3003607242fc80590e6a1a7c2e681550b96183c005805908ce1cec34387bd0416078c02c8733100a201c2118814803712842fe816900660f7427b80f303a6016439a869f03921cec31c801b0b9a05540e985cd0942193428c836d03820224174415589ee175c2fc90f302aa174a00dc78500361e7c1e68ff682d314f402c84f701e617e43998e4d10a6249c492892f1262179c49a41558ba20a546288418805700ac48f41518c1e25220a6c0ad024105260cd90e702ae442c428405780ae197a0a1c05704ad021e02b8086827f015c314413980ae1af2090c0571f5d047602b8f388227015c77d41099592001c669919f0e7220f45f5410590c603a207ec475002a11da07cc54b0006153207bc12b005903c67f380a3021503960f5835881bb0cd40e780f70b5e16c4285901d0e8d03567ee8150819f159401782ae819b07943058000817f11bc00440b58c160022058c05106e2117c35b40af81d6180a050c2b901ba0e22048c42f0d35023624a8640811718dc4b98384811302243da819b093a13a40018a5f236642cc04540898336127427684e9081e00fc044808d000646cc045c1e7005a022c2b583051fa63bc47b9408d83361274276840f007e02240b590210695022624e819b09d20f0418e8e7123661e041a54085833612740ac82171d01020e03d8e0a80cf0e8c607815d01aa3daa02dc2251f7e088c2e2801f12f20b6a02bc06700ae3ecc3d1405988ce181202bc05900ae1cd4041879480af175c39a862b00ae016c3ce87a30aba000c074847f0f1a3c143aa40838e1a2cfc3cc40598f321e8c033805b00b215647d940678f06019c3d0808500b60164041860f0efa033c09f902f07a5021603387a1010a002421f85d50d922c140758b570eb5021603387a1001211bc3ac40838d92440a033c0e900ce1e843c680830d920024042878908d61e1a042c00900b610740a184710efe1d542d589d08107016c02b84810dc61b4c60f40678f421d542ea86c91e09017e6a88d89022a3302008c0111b89012e17b90a2803b12842ec804b010a0074250805f02b601ec1f08cfd00cd012e025808280f343942b785a70aa9017e02f804b179e01e42b2854e80f3274402fc01d002a0f8402f840f00be19fc109860f085e10a474e86270ca21c6c0b4866d0d060234540405f8c1e16fc74e802d1f620bf47bf843d16ba3f32025c01507c210742ec846b00fe012c2e582fd075600b2025c4a10095007625080790292051400e90cb058e012a00ec079029203b4077805f002a0f842ec8083003a17dc27e80910c9a) (ReplayFast.packedGroup 6 0x1e2fe80b1019603f4008800705ca119c02980270c9a01440758cd318e614442a682511509014e2fe80110196001c094873b0d0e119c07e82e505e20724028820f19a609bc23b8f6901ea31cc029827a800f119c00880fd0392032c05885fd00d2001c0578922800f0f7404782e501ea136400340af815e17742f1891c80d322e40e486050e6a1a7c03481550bba02bc4654155935e40b454640698392181439a869f00d2229481688de80d3177445583cd065e3d6202ac0eb056e180a029c1c9041e15342978cd10b2e335a008c1550fa617f4172864d00a6055407e80cb01620d140e981690a32153400880550ba2105c23a8165085e099202ac0270a663a2431d8a128023009c0e980110d861734744405382aa03f406580b10bfa127c0348055118e1b0c20282e500a6193404784750d5a15320b5c0270c350596065921f2452217a0aac0fd016217f40aa801d02d2119c1728475207105560b281551226178c300873b0c7224d449091ff125d0596065893082ab009c058856301fa072406585fd02aa47648734155867e0f7449a8913125224c47d98461066e1cd404e869f16f2039c81540fd8162003c07e83dd019617f40aa91fd02c9059e49a89291262424c496416588ce181439d86b9125224c41e8836a82ab009c178800f0ac6439c2e485bf0b8e172c40b87730eee2d72094cfb30afe180207ec0b1001e03f45a985fd0196153207ec0b1001e04a422d80cb0bfa158c7aa832d01fa181439a86d1095602740aa88110c0a1cec31c8809202615bc40a415582a2003a094c467019620ec05880cb0bfa003c2b18f55065a03f441f800f043e0f44508808f124503f641c906d0c021cd436887e681f7125404e40cb8162032c06ac5fd05e5032e05885fd005e00cc3ff40b185e2032c058892a80cf009c873819b00cd02c607d80b1019617f406a82e508ce193407e801d179e110423a91f881fb17f41a384772001035601385fd05ca193472d40cd8ebe47040aa8167022502c607d80b1010612740cd80cd01ce2ca407e8f9f05d63e147b740cd81f602c47d987350d3e020c06589990a6240aa041c027093a066c2b380831cb601ec83291472216077435740b18196292a04ec09d13d502b602882df190d02760c3838b013a002421f80ad08d602c41e580cd0a060cc40b540cd819a22140c380d5065e02c404e8009087e3cdc36a86b907290356066809d001202b4235894e819b027400480ad08d6061c0b28129065e26cc55d85650a7e236406a80cd157904a6094809d001202b42358187071610fc0b2816f05b214fc0fd818d11b222e44758f370daa18e41b78a36831b02740b280090a7e04a40c689cf019a2c0a0c6c051030e02c41e5809d001210fc1b886bb0e4e0b9c51b857523fe2c020b7c187071602c41e5809d001202b4235843f02d70d1c8774129830e02c41e5809d001202b4235843f02ca16542a18129157605bc19781b71e6e072436a896d0a721b1c81a4129830e0cc404e8009015a11ac1c58543068e43c4058c12901d102b609480e9030e0f2c058818d030e027451b84af07961214175838b02ca0ac4056859502d502b6403809d001204a423884a1098a05948a78da519da02b40288f9508810636403809d001204a423884a115b21a0c8d9895c8163061c1e5809d001210fc19880b111c2061c1e5809d001210fc19880b1146e04a42628165095e226c0c383cb100e059404e8009025211c4250914f01fe3692094c09d100e12740b2800908da453c2378129136623640c68ab4825322bc0c3832f013a03ac004843f1e6e1b64330816500a204a40c980ff1329064e04e800908da28720c6c05101fe182c6434187813a0024403818713fe06340bc857c831b28b404e8009087e283c26188ae830f27fc04e8807094200244938ffb02f3182c3264165900e02744f585ab030e15f416e87ed02ca05e44ff41658afa3da47408f7102c905e6074809d030e140c0bc8a37031a1c9c1b7816a831b1bcc403809d13d616ac0c3857d0a860bfc004843f221a27ac04e82dd03120c4417581870a0605e438e816a830f027440389eb0b5605e428f8549145a061c5078bcf124d061e04e89eb115e002421f84c282f302740bc8541145d05e6519809d02f214fc5174179945a201c04e89eb124e061c16e8179033634446688051115d05e60138807013a27ac49385ab05ba1fb4188831504de114c2038178830f128c2d58ffa82cb03040b2418186ba409c8c341798a06027450785bb02f102b648c80ff12b9022617780ad011102764f58181013a147c281854a813b063451a818100b21cd437c8807030e0cac0e48c27160e2c0454c809d05862afa0c3c187146a060402c87350e1a1be451b85dd100e2f845184187946a061c0c0418d8b2a155c0c0418780b21cd437c90d3184e25ba0c0ca2d124e28d451b81810aca201c0c380270336439c4ac91b4830f28d451b8fb30e7618e40c0880707ba00bc0c38a9515320bfc84b4187946a28dc7d9873b0c7206040c391ff15f1061e51a8a371f661cec31c8181079e42640c388e908ce3aaa0c3c181146a28dc7d9873b0c72426440383dd001e07242ee801d157e2b140574181805e28ca0b7c9cb0a86273a0b5ca2d0a8628ca0b4c565232d055605e818d09b905360758a10804f46ac01386150b4a)) (q (ReplayFast.packedGroup 6 0x2240478fb30e6a06ec04e870d1022203c856856f12b209bc46982111cb22002044c7ff00570174001802b011200944fa802513e63ecc39d863923fe2792044c02b01623ecc3998e4d0e7618e42ee892f215a2e5c8ff876d126d00ae05c805d07ba022403d802b03362564497402b9f661ccc726802b20fe24f2015c0cd05e20a9c04e84b7096a24f4856877104e609c401540cd9f661ccc72685dd172e24f205cc05d00060f7449840b180ba000c498408982a20172008c011061a0172008c4930c1e01748d9805d001e3ecc39d86390bfa02240198853016200442fc81668163022402e800f0bfa183c058907d0022006c07c40b18a3605ba044c05d0116003a02ec08900ba202a044c05d148a02e404480b1019a017452381cd01d1033601280cc8113017453a85dd01720bc402c87331c9a1cec31c82a700ba01ec53887a714e642b484b8b9720fe09c40b98088817301744f7805d0172009449540b9819a02e402c87331c9a158402e8285034e03a404e83b31495033602e892a817301744f7407b80ba22cc3de80b900f617f423080590e761cf431c86f30ec622a401980cd117102e61ee887c80f7229c43e87bd004a03a202ec11d00b21cd437c807b00ba050439c405d80b21cd437c811d0c7a01ec0e4832b019e052405c84a1022629a420281c90f9609bc02e85d102ae15842e485c300f60f8c0e0846700b21cec31c87350df204744f98daf071a16744fa41138292033c0e480b902ae15841f184cd00b21cd4386809d023a140c2fe811313e613cc60b8211031e151c0e18e4882af05242e489d1019d05260ab8149039e229a0abc0590e6a1be4286832d019e309c0a482e3211a206a0a4c07b0656047402c87350df205060e4863c823b047402c87350df201ec19581c90ce1039e5bc809c819f039c7e780cf023b01ec4f2411380f60caa073c9e7019f016439a807b065607248ef910680f7016439a80b900f6033c0738a23003a1f0450a8333220d039e40780cf899a016439a870d09e602e437c8c27039236bc196855b1c1e01ec4018015100901ee02c87350e1a1be405c811300f613cc6d78c27065a07242ad881480f7016439a87c700b21cd43688ff900f6039c067411380b21cd43688ff900f61be408980e723ee033e50a87c1019e2de2089c0590e6a1b447fc85e100f6125438686f90172159c17187c117c21f5c40884bb100501ee26680590e6a01ec07382e3039e02e408e8015115a050403d80e700b21cd427982e3013a1ccc2f083df0225050602c873500f6039c3e3407b80b21cd437c807b039e050403d81cf023a3e6445b84f3039e133405c8015115a0f5402c87330bc2044e14f862c80f702e402c8735023a01ec37c811280f7127c2b3807b02923e8c1d7801f065a1abc0e49106829301ec24f86f90ace039c17183af065a36bc3e04141865a04ce6d788b6823b016439a86d1013a1d9438686f90172285450d85dd17c2200a089cc27101d033e1969106818b128c03d815b0ace05ac88591e6817324bc02c87350df2460461340858b920712041c487013901d67e5809c80cf002430c86110336019c0a0406fa10a3dfc187405b8ac6159c495402d8d362d2c54140298052184402d823b1f7e090403a8f770af619343328049048e1d74016884106263d143458133022500b6307830719ee00b41098a6d21663cf41c083b10225016e014806f0cd6016a037c07b0c9a0c1489d405b8c261844357910b02b100a6326860f15ae184c3078611060e0fdc1828f2507ea2104037807b045615ec13b8f7d0d163d14062868f0052165489585b7023900a61e3916a804b12740cd8c11004a46cc52f8085019e01bc3248161005208c47b4857b0d1603143b9404b82f20022014c49d004a46cc2e385650a3a0f74608802f14be021406781bf0336193418283f5073208ec37082f700b61ba40ab4025804a00240cd8083017e0d1c0a04025893a078c0f5806f1822066c17280251f3e00a41fa804b076202e40de854e8173153c32481610af6199413b8595017205220f5c49d1ed219340f3c23502d5078e32281e3017e153a0f1c08303360d1c0f181410011078e322854e83c3157c0b541cd80b21ccc726873b0c720a9c52587930ade177484b90ad1f52188425882490111008e03d8567004609040e68fe91fd906d62048ba28283182c0f084e90922126c3098d9d0c0e11b42378a970d3603d40a085430a7e0d7c0da80a5201a17145ed89931c11050654b869b0282078c1ae414181ea02740108141201a12f40f2ce231c3a11ec6d541e38a8203d48068e4317b612f436e827a83c311b40f08fd90042261a0f0c60b08da11bc4c390211af1077628a816a83af00243ff40fd81fa3a32072c597201d03363af82e71d860ef412580cc804f009c07241d5804e17fa026c0270099074e01386f483a3009c1d541cb804e07b20e3c0271539071601387e88383009c3f941bd804e3d920ddc027160906e601381c6836b009c1bd41b1804e3a220d3c0271e0906960138c608343009c167419f804e141a0cec02722c506660138e5a832b009c3cb4193804e2c320c6c027166d061e013910082df009c8734169804e33fa0b2c0271f71055601384368253009c44540fd804e0c82065c0271d0902be0138e6a80d3205482b880c80a73e5c08583e70831) (ReplayFast.packedGroup 6 0xc00a800d0892004600180090942182c32689d1001a00bc00a869b06be2e3c1ae801119fa010c18a85a3210a3e542a44043802a1a6c0a280f7005900be00184a1001200bc0bc890a80670f44467402f80061844004840f0806128405f80150c16003401791b720d6168c08d909b061e188c063826511e2221c1e58880805f000c00686988057061c882401d8a7e000a00dc0fb0211006600184a103ad000e0018060801f1a6c008400380ba055c00c80030aca0172001c01919ce00bc00d8073029201ec001800f002a03a401580890116030a00cc019005e003c02a801508ea2b9c0468cea8033003c00a849f00320cfc8f14019805e153a008c00702a1003e02c800f01d60042007c07301621654030805d004a0044074802b001e00cc0458ba8801f0174058802b0022006400e800301ba006c1a8800e803b018401280e9005202c41ee801b0086007403485750bca3abc17384a7095a1c7c07c80e50e1a020c1b98ccb001d007622a832f117a0ffc00e86d9052a19a200cc05d01620184012802b01d200440e4814907ba006c021805300d2399422a8ea50031014e2ba85e51d5e0b9c25384ad0e3e03e407286c501060dcc1cb870700ca0cb44c8404381d20f3c00d401987e6441423b80eb1ad50036004860b017e005400c804300fe1a6c0f7800d00a61284079872d23320552029c0150d36015c0c8805304ca00b6202814502aa0542006c043001201fc30581ef002a1a6c00c80bf005a0034202815100ae051407b4057802a024a016c4a101e61cb48cc80f6801b02fc2a0800d008614fc025800900fe182c0f785350002005434d8a9708320f9c00383930f6600b47488f0703b204a44e88391045a08cc02f824700ae381c0c58597155d015e45c80571f11003600a80090c16012c03f869b0a6a010c2a0849f1ff60e9c0068f9907260214037407f8086002405f8015081601fc049ce910dd501fe00484030816103c021853f009600544e8819100fe056c903869b03620544070811c805b0054783802d012a024c0e784b309522a9445c4095994a35f408a8d3c8127148c789407f874600ec34840438012010c20780190a7e012c305854101a247348ab801501e235e2021c0190096002430580150a8217c4294869b01a2473418a831104ba010c2068405030e03040d8809305022a9c4c3807e81271d14077815902fe029c08e83c506a63a1c0b98f7e80871504004860b00861284060815c8087002430585f10a82012c00c80150a6a14a40688311062a024c20c86eb121603042e8809f046608a402181b88127005420081b1030635e203fc18d00fd006629f804b0012182c00a85410126025c04a809902761034207869b0dd627440b3801901820e9c2b4413b8132005405f80090c163f9c09d40718132025c049816700e104ee04c8095002a1a6c1ac8325004233f48b790b9027603cc0c6c15501ef07941b28aa28097012c32686130b92005430584130d3603dc7f3407f8212428404e401d81ca1ab200ac01500b2005400e805c802b11ac03f801505be1b320b5c6110419005600a816b08d601fc48f41658672445c0b281d1164d05ce06a808302d21b9a0b5c01500b9059e0c8887e82c303e40b5415582aa389a0abc02500b10306326831502d6030411a80d082ab38b423d8dac82a303cc0414149839e000a0a0c00701e6105209ac17b098d04b623c84ce823b11e4773409d89120272089c48b01390426246809c81f3125c04e40f389260272072c3e901390356307809c819f05540e340c7818e2ffa066c31f036902c6058807a80ff107403f40c784ce072a061c3cf05ce3abc3f0871e8173150c058406d819601b2058c061005f00bc02e408f811e150402e408f811e1504017408f8a820182046c05100e500be142802f0ac204d42d2400380062922045c003018502260018dd080f7000c52a4073800622ea034c0031499018600189f680bb000c49940598006204a02ac0030fc900ce0018a268057000c52c401b80062822008c0031431003e0018a50800f0f8c04e400380ba003c29e80030056017400784f701e6001c00d80610bf2214c074809d126a118419b8930801f00ac02e800f240600ac00780111269003e02e800f0bfa00cc04e800700ba00ac007800300b203a43998e4d00d20f7402a8863089501a649a8f47130224ba02ac05500c2031c49640559442289451486df1445003e02a802b00ba480c02a805d00d20c34007406980560174186808a80ab1f4c00380590e663934015800300ba01840468069101d00ae00380030056205440480730056016439d86391022115c407402b80ba01ec001807308ce023c02c8735124601540e4800f0ac624d439d86390e1218ac3688929054604240448c59124a027427b802b0325015602c80550e69023e02c873b0c721cd41ee800f039203a402a8a17143627ec84c8a148027007c009802112a100ae24b8003025a01742fe856307ba0d0c7aa8fa100550226368892307f216b42d48935126224b40d485750b320394301407380e6017401780d480e702242fe805d0066022402e8073123d0226001805d123e27d43ff83dd00b21cec31c80e913ca27e484c89f2800702240018815000600944fc4089800624d2015c5110bfa15346068637031a006a001c02b0fa60174001802b0aca))) (q (q (ReplayFast.packedGroup 6 0x14d430c8ead00ee1394056812f19de32d401480f5204206c412a8125054e05144c382b91926107432c811e81cb1a0c0b780f480ef337c6ff8077040a039470a412f878a1744219819e825714640ce41298abe158c2a4412781ea009426d83330f6a0182092c1ab035a2cc4655411f99160d9c6d1411d804a0ccc02d40ad86ce3d42039c073004901de66f80771bfd01ce199832f00e5012e0c38bc68007012c0014009801202b208dc0090255044e0048c088157002405540fb801227c207cc0030012120a079c0091a65039e00489b481cb002452940e38012275a070c0091271037e004834881bb21ac00140d584a6000a069c009201103460048d34818f00244f240c38012247a060c009118502fe004873e816b23b400140b180121efa054c0091d99029e0048300813b311c0014097980a000a049c609000502363038002811717d400140898be2000a043c00914e1020e00488c480ff00244f4407b8012296a039c00914b901c60048a7280df0024148406b8012068a034c0091349019e004828c80cb182c0014061801224ea02ec46f0005016e00489ee80b3054c0f340578012229a002c003000a00b4305804303b600ee22e8024800b000c004805718ee00b430585410a6a35240028015003205047f3920713ae35b42728d53040a014c25984ad11c5001600185351a9214fc28f805718ee038c6b7831b069a41641a3803b1a7e0e2c002820303d219f47bc806a80af000c0ed8d6506ce31da00fc00300120a6c00f85f503f20b5c7c590fe80ab0d7c1ad8015204100b602c869b005900e67b5876b0006181c2878186805b000c02a8dc100ae099401c91e9005a11bc27086a902aa044a016c00900b201546e0805704ca00e48f4847103463b34202802d028a04d4084405980aa370402b8265007247a46688051002a1aa402c8429084a38b404e84ad00a50166004800300aa370402b8265188e0054766902100b214fc1ad4059800600546238a1100ae099401c8cd100a21dac70f833311e5015e0018057002a311c02c84df1c55016621780578012000c02a8dc102ee33443118f290216356c06f81231c56015c23781a30942420a02bc0551b8211c427084e3013a1a6c0aa405599a2049408f90d11c56356c0698fd9085e1a6c3118f9702aa028c03a902106b1003e00a9207001d014e00488c88087006400a818080670024692817b025900be00487fe8053002416f402780122072012c00913cd00460e78333036d002600180b5001100368138be88013003400480f523ea47c43de400980b2003401282a70012285c49880eb00a600a2004c0030022066c0748189001210fc0068027005e286c4fd8fa50ade2852017c027004a0a9c0758029800600440cd80e9001a062402c8009087e11c4082841d09ba076c37881450cba36b40978126804f000c008819b01d200340c48009087e014c49a892301d621dc06a81610086016a012c0250ad6009c02a8003001a00440cd818900b2002421f80e9005e267c50b8931140e17a4014831902c215941a3810505f500be017803280ab0094008819700b2014c86f898c8067000c008819b01d200340c48009087e24844fd802901d621dc0b085650086280a017c0030022066c0748189001210fc7d24027800600942b580110336062402c8009087e295c49a80e900a63e945054025804e009400680110336016452b80e90086286a013c003004a0034008819b00b2002421f89351436292c1ee8029236603ac082814f03b5009600180110c9a009c0cd802f00a2334401284a300a6242c0ec8ca512ea073c1e886ca805f00440cd8059117200bc01983d100a624a2017c059117238bc2b788b6804f000c008819b00b214fc326857d004a014445c8033015238ba012c011033601640828cd08023004418a80550526009400687ae804b015402c8025117200cc6688dc10232363c001800d001210bc2384025804a0144668402580aa016408240118006009c012800d001211c418a805900aa0c4412e8429085e015c810802f1f4e15dc02e88b90066004202ec0010092196c34e887900a2095464d80870cdd015e001800d0012017c23840278006003402a8027062a016484283112116002402b847106b240845944057800600341a3800908da10a402b84db00a2017469d8974804f000c02c8311062a0154845800d0012009c75286e91df9009e001816b0a7e0c5402c90850622422c00680270a3a18640ae902106b5009e0018009062a016484285cf09f2009a02fc42f1af10156001800d00aa0024238805306220c5412e8059051e1934038857d0ed603a421784291a76472c1b2801080b3000c02c864d219901660018543001a016402e81d90ea6176a02ec3471bb6017465240598006150c00685410012072402c843b00c22ed402f84ad0ee625d2030c061062a19342d1816080c3000c2a181c900b210ec00685410012066c0f7847112ea017c25680e501f21b9c041405f868e388c66a805d80a2136a02cc56100523cfc0ca853880af07646ed8dbf1c3e1eec711405580061934033901e80a700a40cc404380060f44004843f06662e04377882e805f0034855401180062e5430590d0801b004400a9027001a000a008c003005e039c00680090c16004405f801511221a6c1af835d0146008409e818c805f) (ReplayFast.packedGroup 6 0xa413d8359056a127406784e4800b00341b4812300090036000802300ca007400183470a6a023c2978ce11c02009c00682051c2d009e000808f000600741a3852f0046019472085351c02095471e8ce1016e01141db851f04de39a408980e317e62f9471b81b3206e38ec2b985510d2a048431986b305da161a011c01d000601ca010c68d0d060d8c33f4003800200740328003004217242e5868d0d060d8c29a81d10cfe05b48c4402180c600ba00dc00100ca261c1ac84e50151000e0008065002a002401080130c4a006c0a280ed01de02cc000800314f60074047806700ca1a9c00c801501120e7406681690212059474380ab013604b405a401b8002000c53d806500320054044806b016a00cc056807d000e0e7400d40218006473200fc05118f211740704013803203e420a400d868e22e426d913880170194000400980520006000809d0012023c00f400980020024005800d0a92193404e808b0a6a14a401083590ea623c406f80bf00250086004808b00020274051811b00270694168400d80121934000809d01160074006835f01460694010400d803a02742dc400b8012000406e800b0a92193400684d9085a03ac441400d8012000404e800b01ba0034810835c801b0274006400b803a020c00480dd004a002c1eb8037066610fc07583fb0daa1bf4099400b813a22b2000c02f001600040098009006e00b40118107020605f40c2847100ea024407880f6804700243268023059214ac004808b006e01340d240238012022c01b815f085e0692009c0010016002429a82d08017000400585350025002e00580f3006e017c005811b006e11c47f3916e8017000429a801301e6002a009c009006e1094042400b811e00742948535005a0024326808b033a0684005819911f20164478400b80ce23c40158068800300d4005801f002a004c63980270016002400f80370002193400980d3011610940658039199a0a9c20e8c73085e321c064842919aa05c408086551ef22dac3738ccf006a00b454080311546317c2c68147004500e600a831b0082262c04090588027007c0048001002a004c5e3402780f2009a000c00b003e00dc214842f083a329432680210992000201ac00b006e007c20e80b9007210bc214803d194a0004326802080030024153805506b60c5c6668c8719aa31cc01a804702e203240808655027e06b40d78001180632ea01ec7530c9a00841ad4039803e002400980b9001600dc00a8f6b234e32948c1803718e6005405c8347234e0534062806b01b610ac69d400b803e00dc217802d06ca002c6c68f4d022a02a402a8d58801700dc00f842f099202a40058037007235e2011cd3b007e335a010c009014a046c06a401f803e02941af401f8c9a002400f80d502360d7a00fc009003e042c051835e802302a41af4009801200dc2178009021a008408780a306b100260048011018200f400e8009007a023c02580370046019c073805902621ed202cc08f00ce039c326802d006e01446bc8c8719361ba402381630176333429a852f000221e41db8255027218fc018805918bd008e0168009002200f4047804b00e2008c03d83cd147d01c60ec897521b501a60ec897501b1004601e8011011e01dc03440118022009400a807f00e203fc6294071807a023c04640638332030a008c03d011e00dc21f8077117200740088070807b0024031802d007a03a2031c00900c6025404980c080c7012c2518062812b0234049c04b0222128c326819900ce23c42a481290a32052a046c0771171012e049804b002a1124046409380960024035808f012600746bc872b012a038c47880b0812b005414083588127012c0468037002a231c20681f7014a1baa046c00900d635e201fc03f1485012e004804a80f301dc0a6404b80d6036a004c03700ba002407a804b18e6014402b404b806e017400491f4801b0034639400980ae00dc02e809d009601e46dc808d003a0d1c03f80c50012025407f891a811b02748134079806e193402e809d011a074c1ae801d023a0144666404b806e193402e809d20420d741ac8089011e14d4052809900de14a402588f0807f192c2ba8f00806f00dc0168097007d01de1e8802c80c719340f0403fa04e00fc1b18369199900fe710836519a500f61e580c6806f007404780ae80570f4445c4005806e01dc00286830056007401e8693239a030a01ec015005a14d400c841307260294051802902ea029c7c74037805a01940158005003a149c03c803f0c3d00ae01f802d0126001403b802b008600f405c8055204242ac04f83c506ba12fc01b91710c3e136c0318024807b00b402180930a92015481090ab013e0f14071835d097e00f401b9191018500ae016809300ee0014341802b01a203942a440d18032077203bc065005900fe0168065000a035c047801d00ee00fc2938079804a049c031c45d1c7900fe016800501ae023c03b802900a600740498683002a006405a84ed1e2202b42048169025600fc07e806300f2034443e40798812129c00c8015011e22e401991cd02120dcc03c888c81af010c06b40e5803206f406140d781ea408424e8ede8057149c287802a80ef1a0c0448077002a02d490380ac807f00fc06b83c5086229fc87140ad803204bc20940778112007428f802d0d06163c29380e50a5e)) (q (ReplayFast.packedGroup 4 0x73c81d86ff0e021b5c35282a50b620ccc1fe4009803a03ea003c0010075001600080eb124500060028001000e01740214005800a001e074800b08c6002400c808b001a00543468011014a0264051811b000e010c047801d00de14d42948dd9034a3e3c03640078032014c003868d09a2005444884ad19e2373c0218529023206946d34007800e003c209401180321a340458015033e0d647f383930536005c7768cfc801b134400a80010021001624c805d09d9000e00585790a3e22dc00180430172021c012833308ba40f427840038aea15e45274001803a000c0068693000201940098004801b000403280050032005420983e5003500160008003003a023c032851f068e14bc29a85290042008c0068027000a00a4734811301c62fcc12c80df048640dc0158cd9197a337409082a7055232240ea810e805701241b48e3f1c6a383471c81b30ae615441dd86950e4a0484359804f0b0e0bb43194029a43a3312013cdff06d232ca002c023003a000c1a3808f0a5e001466f8ce5017a165c45c8201194e00a463a802b19b2046c013402b800200740018347004614bc6728049001a019401080890a3e050c671812f0362028408b8c88804f000400e8003068e008c0148c75001a0194010808f004d00a600e858e804f137c00080650ea6) (q (ReplayFast.packedGroup 2 0x40fc09b4005800203ac0124003801a016c00080b900ae002c001802f07ba001c346842d020a187a001c93510fa00440078003000a000405c800b00ce147c00981c908ba014400f8cf31bb242ac88a40138002002c22e8051003e32b48558973181a077a008c00d00c1003e0008922801b000401280eb00ae) (ReplayFast.packedGroup 0 0xc004800100b600941998057039e143437f86d7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32139 : (runProg 6 (evenMask 217) (s32139,get4 s32139 0) p32139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s32139 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R (R Z5535 u29 29) u93 93),Z971,Z971⟩,⟨Z2163,Z6448,Z2163,Z2163⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7608,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R Z5062 u22 22) u84 84),Z296,Z296⟩,⟨Z1217,(R (R Z5651 u32 32) u127 127),Z1217,Z1217⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6750 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩,⟨⟨Z519,(R Z5181 u84 84),Z519,Z519⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5828 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6890,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3783⟩,⟨⟨(R u71 Z746 71),(R Z5304 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩,(R Z4319 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5002 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5554 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2210 u35 35),(R Z6534 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7744 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5097 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5733,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u126 Z2393 126),(R Z6789 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3568⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5224 u22 22) u29 29) u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1695 65),(R Z5852 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6993 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3828⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1968,Z6232,Z1968,Z1968⟩,⟨(R u116 Z2911 116),(R Z7278 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5021 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R (R Z5570 u29 29) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,⟨Z3373,Z7814,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5119 u32 32) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5765,Z1375,Z1375⟩,⟨Z2432,(R (R Z6829 u28 28) u68 68),Z2432,Z2432⟩,Z3666⟩,⟨⟨(R Z650 u93 93),(R Z5259 u22 22),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1756,(R Z5996 u68 68),Z1756,Z1756⟩,⟨(R u116 Z2697 116),Z7091,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3866⟩,⟨⟨(R u65 Z853 65),Z5473,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z6308,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4910 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5040 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5609 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2259 36),(R Z6723 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3439⟩,⟨⟨(R u65 Z430 65),(R Z5157 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5797,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,(R Z6859 u68 68),Z2487,Z2487⟩,Z3735⟩,⟨⟨(R u7 Z707 7),(R Z5279 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6060,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2813 126),(R Z7136 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5505 u117 117) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),Z6380,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),(R Z7528 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4931 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5540 u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2171,Z6472,Z2171,Z2171⟩,⟨(R u116 Z3106 116),(R (R Z7647 u28 28) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5067 u22 22) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1228,Z5714,Z1228,Z1228⟩,⟨Z2344,(R Z6756 u68 68),Z2344,Z2344⟩,Z3515⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5186 u84 84) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1640,(R (R Z5834 u117 117) u127 127),Z1640,Z1640⟩,⟨(R (R Z2584 u52 52) u58 58),Z6895,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3789⟩,⟨⟨Z758,(R (R (R Z5309 u22 22) u117 117) u127 127),Z758,Z758⟩,⟨(R Z1923 u117 117),Z6176,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2857,(R Z7238 u28 28),Z2857,Z2857⟩,(R (R Z4387 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5008 u14 14) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1106,Z1106⟩,⟨(R u99 Z2220 99),(R (R Z6550 u28 28) u104 104),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3319,(R Z7755 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z334,(R (R (R Z5104 u29 29) u84 84) u93 93),Z334,Z334⟩,⟨Z1358,Z5740,Z1358,Z1358⟩,⟨Z2402,(R Z6800 u68 68),Z2402,Z2402⟩,Z3574⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5228 u22 22) u29 29) u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1703 65),(R Z5956 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z7023,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3832⟩,⟨⟨(R Z810 u76 76),Z5455,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1973 u104 104),Z6248,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4467 u32 32) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5028 u14 14) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5575 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2247 36),(R Z6656 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5126 u32 32) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5772,Z1381,Z1381⟩,⟨(R Z2450 u127 127),(R Z6835 u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3677⟩,⟨⟨Z683,(R Z5265 u22 22),Z683,Z683⟩,⟨(R Z1760 u100 100),(R Z6014 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7102 u104 104),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3881⟩,⟨⟨Z864,Z5481,Z864,Z864⟩,⟨(R u71 Z2023 71),Z6328,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),Z7464,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4915 u14 14) u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5046 u14 14) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1174 71),(R (R Z5628 u32 32) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R Z6731 u68 68),Z2269,Z2269⟩,Z3446⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z5165 u84 84),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5801 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6870 u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R (R Z5284 u22 22) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1836 36),(R Z6084 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2821 u117 117),(R Z7158 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4172 u84 84)⟩,⟨⟨Z940,(R (R (R Z5512 u29 29) u32 32) u93 93),Z940,Z940⟩,⟨(R u121 Z2121 121),Z6400,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z7561,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4936 u14 14) u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5544 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2180,Z6492,Z2180,Z2180⟩,⟨(R u126 Z3197 126),(R Z7691 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5071 u22 22) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1233 u84 84),Z5720,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2377 126),(R (R Z6769 u28 28) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3522⟩,⟨⟨(R Z545 u67 67),(R (R Z5192 u84 84) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5840,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),Z6900,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3806⟩,⟨⟨Z787,(R (R (R Z5418 u29 29) u32 32) u93 93),Z787,Z787⟩,⟨Z1931,Z6192,Z1931,Z1931⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7253 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5012 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1114,Z1114⟩,⟨Z2225,(R Z6558 u28 28),Z2225,Z2225⟩,⟨Z3324,(R Z7763 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5750,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,(R (R Z6808 u28 28) u68 68),Z2411,Z2411⟩,Z3611⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5232 u22 22) u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u36 Z1724 36),(R Z5972 u68 68),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2646 116),(R Z7043 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨(R u1 Z821 1),Z5464,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7398,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z5032 u14 14) u117 117),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u7 Z1145 7),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z6676 u104 104),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3388⟩,⟨⟨(R u1 Z405 1),(R Z5142 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,Z5777,Z1388,Z1388⟩,⟨Z2454,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2454,Z2454⟩,Z3708⟩,⟨⟨Z693,(R Z5270 u22 22),Z693,Z693⟩,⟨(R Z1764 u100 100),Z6030,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,(R Z7118 u28 28),Z2735,Z2735⟩,Z3885⟩,⟨⟨(R Z887 u22 22),(R Z5487 u127 127),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z2047 36),Z6348,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4922 u14 14) u22 22)⟩⟩,⟨⟨⟨Z288,(R (R Z5052 u14 14) u117 117),Z288,Z288⟩,⟨Z1189,(R (R Z5639 u32 32) u117 117),Z1189,Z1189⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6737 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3470⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5171 u84 84) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5808,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u57 Z2509 57),(R Z6878 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨(R u7 Z723 7),(R Z5289 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6112,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2828,Z7167,Z2828,Z2828⟩,(R (R Z4201 u22 22) u32 32)⟩,⟨⟨Z956,(R (R (R Z5516 u29 29) u32 32) u93 93),Z956,Z956⟩,⟨Z2131,(R Z6412 u28 28),Z2131,Z2131⟩,⟨(R u121 Z3046 121),(R Z7588 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4957 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4985 u14 14) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u29 29),(R (R Z5549 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2187,(R Z6516 u104 104),Z2187,Z2187⟩,⟨(R u126 Z3207 126),(R Z7723 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5092 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5728 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z6782 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩,⟨⟨(R u12 Z551 12),(R Z5214 u22 22),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),(R Z5846 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),(R Z6912 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3824⟩,⟨⟨Z799,(R (R Z5425 u29 29) u93 93),Z799,Z799⟩,⟨(R (R Z1949 u46 46) u54 54),Z6212,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7262,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5017 u14 14) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5566 u29 29) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 Z2233 99),Z6580,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3335,(R Z7803 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,Z5756,Z1370,Z1370⟩,⟨Z2425,(R Z6818 u68 68),Z2425,Z2425⟩,Z3656⟩,⟨⟨Z632,(R (R Z5237 u22 22) u32 32),Z632,Z632⟩,⟨Z1743,(R Z5984 u68 68),Z1743,Z1743⟩,⟨(R u99 Z2658 99),Z7082,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3861⟩,⟨⟨(R u65 Z845 65),Z5468,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z6292,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z7412,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5036 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2255 12),Z6708,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3427⟩,⟨⟨(R u65 Z422 65),(R Z5149 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z5790,Z1392,Z1392⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6848 u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R Z702 u94 94),(R Z5275 u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z6044,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4083 u14 14)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5492,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z6362 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4927 u14 14) u22 22)⟩⟩,⟨⟨⟨Z292,(R (R Z5056 u14 14) u127 127),Z292,Z292⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5644 u32 32),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2295,(R Z6744 u68 68),Z2295,Z2295⟩,Z3493⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5175 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1585,(R Z5819 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩,⟨⟨(R u71 Z739 71),(R Z5296 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1888,Z6128,Z1888,Z1888⟩,⟨Z2836,(R Z7192 u28 28),Z2836,Z2836⟩,(R (R Z4239 u22 22) u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z5520 u29 29) u32 32) u93 93) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6432 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4962 u14 14) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,(R (R Z5536 u29 29) u93 93),Z973,Z973⟩,⟨Z2164,Z6452,Z2164,Z2164⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7623 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z297,(R (R Z5063 u22 22) u84 84),Z297,Z297⟩,⟨Z1222,Z5709,Z1222,Z1222⟩,⟨Z2334,(R Z6751 u68 68),Z2334,Z2334⟩,Z3505⟩,⟨⟨Z531,(R (R Z5182 u84 84) u127 127),Z531,Z531⟩,⟨(R (R Z1605 u93 93) u127 127),Z5829,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩,Z3784⟩,⟨⟨(R u71 Z748 71),(R Z5305 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1919,Z6160,Z1919,Z1919⟩,⟨Z2849,Z7223,Z2849,Z2849⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5004 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5555 u29 29) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2212,(R Z6536 u28 28),Z2212,Z2212⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7745 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5098 u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5736,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2394 126),(R Z6795 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5225 u22 22) u29 29) u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5856 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2635 u52 52),(R Z6995 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3829⟩,⟨⟨(R Z807 u76 76),(R Z5432 u32 32),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1969,Z6236,Z1969,Z1969⟩,⟨(R u116 Z2917 116),(R Z7283 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5022 u14 14),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1129,Z1129⟩,⟨(R u36 Z2244 36),(R Z6610 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3375⟩,⟨⟨(R u71 Z368 71),(R (R Z5120 u32 32) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,Z5768,Z1376,Z1376⟩,⟨Z2434,(R Z6830 u68 68),Z2434,Z2434⟩,Z3670⟩,⟨⟨(R Z651 u93 93),(R Z5261 u22 22),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1757,(R Z6000 u68 68),Z1757,Z1757⟩,⟨(R u116 Z2703 116),Z7092,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3868⟩,⟨⟨(R u65 Z854 65),Z5474,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),(R Z6310 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7449 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4911 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5041 u14 14) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5610 u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z6725 u68 68),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3441⟩,⟨⟨(R u65 Z431 65),(R Z5158 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5798 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2493,(R Z6860 u68 68),Z2493,Z2493⟩,Z3737⟩,⟨⟨(R u7 Z710 7),(R Z5280 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1829 36),(R Z6064 u28 28),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2815 126),Z7146,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4133 u29 29) u84 84) u93 93)⟩,⟨⟨Z917,(R Z5507 u127 127),Z917,Z917⟩,⟨(R u121 Z2115 121),(R Z6382 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z7541 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4932 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5541 u29 29) u93 93) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2173,(R Z6476 u104 104),Z2173,Z2173⟩,⟨(R u116 Z3117 116),(R Z7648 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z5068 u22 22) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1229 u84 84),Z5715,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2345,(R (R Z6759 u68 68) u104 104),Z2345,Z2345⟩,Z3517⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5187 u84 84) u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1649,(R Z5836 u127 127),Z1649,Z1649⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6896 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u12 Z765 12),(R Z5310 u22 22),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨Z2858,Z7244,Z2858,Z2858⟩,(R (R Z4388 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5009 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5559 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2222,(R (R Z6552 u28 28) u104 104),Z2222,Z2222⟩,⟨Z3320,(R (R Z7759 u28 28) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),Z5741,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2403,(R (R Z6801 u68 68) u104 104),Z2403,Z2403⟩,Z3577⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5229 u22 22) u29 29) u93 93),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1704 65),(R Z5960 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z7038,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩,⟨⟨Z811,Z5458,Z811,Z811⟩,⟨(R Z1974 u104 104),Z6252,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7354 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4531⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5029 u14 14),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1139 7),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,Z6660,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u1 Z392 1),(R Z5138 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5773 u127 127),Z1384,Z1384⟩,⟨(R Z2451 u127 127),(R Z6838 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3689⟩,⟨⟨Z687,(R Z5266 u22 22),Z687,Z687⟩,⟨(R Z1761 u100 100),(R Z6016 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7103,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3882⟩,⟨⟨(R u26 Z866 26),Z5482,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u36 Z2041 36),(R Z6332 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2960 121),Z7475,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4917 u14 14) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5047 u14 14) u117 117),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1175 71),(R Z5630 u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2271,(R Z6733 u68 68),Z2271,Z2271⟩,Z3447⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5167 u84 84),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6874 u68 68) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z5285 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u36 (R Z1839 u35 35) 36) u52 52),Z6092,(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R u36 (R Z1839 u35 35) 36) u52 52)⟩,⟨Z2825,(R Z7163 u104 104),Z2825,Z2825⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z941,(R (R (R Z5513 u29 29) u32 32) u93 93),Z941,Z941⟩,⟨(R u121 Z2123 121),Z6404,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4952 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5546 u29 29) u93 93),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2183,(R Z6496 u28 28),Z2183,Z2183⟩,⟨(R u126 Z3198 126),(R Z7696 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1234 u84 84),Z5722,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2380 126),(R (R Z6774 u68 68) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3524⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5208 u22 22) u29 29) u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5842 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2596,(R Z6907 u28 28),Z2596,Z2596⟩,Z3808⟩,⟨⟨Z788,(R (R Z5421 u29 29) u93 93),Z788,Z788⟩,⟨Z1937,(R Z6194 u28 28),Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7254 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4397 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5013 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,(R (R Z5563 u29 29) u93 93),Z1115,Z1115⟩,⟨(R u99 Z2226 99),(R Z6560 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3326,(R Z7765 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),(R Z5752 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,(R Z6810 u68 68),Z2413,Z2413⟩,Z3613⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z5233 u22 22) u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u36 Z1726 36),(R Z5974 u68 68),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7049,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),Z5465,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z6276 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7400,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4683⟩⟩,⟨⟨⟨Z194,(R Z5033 u14 14),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2252 12),(R Z6680 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R (R Z5144 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5780,Z1389,Z1389⟩,⟨Z2459,(R (R Z6844 u28 28) u68 68),Z2459,Z2459⟩,Z3710⟩,⟨⟨Z696,(R Z5271 u22 22),Z696,Z696⟩,⟨(R u99 Z1803 99),Z6032,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2738,(R Z7123 u104 104),Z2738,Z2738⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨Z897,Z5488,Z897,Z897⟩,⟨Z2054,Z6352,Z2054,Z2054⟩,⟨(R u121 Z2964 121),(R Z7496 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5053 u14 14) u117 117) u127 127),Z289,Z289⟩,⟨Z1201,(R Z5640 u32 32),Z1201,Z1201⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6738 u28 28) u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3472⟩,⟨⟨(R Z488 u76 76),(R Z5172 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1578 u32 32),(R Z5810 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2512 57),(R Z6880 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨(R u7 Z725 7),(R Z5290 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6116,Z1871,Z1871⟩,⟨Z2829,Z7179,Z2829,Z2829⟩,(R Z4211 u22 22)⟩,⟨⟨Z958,(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),Z958,Z958⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R u121 Z3047 121),(R Z7589 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4958 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1050,Z1050⟩,⟨Z2188,Z6520,Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7736 u28 28) u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5094 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5729,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨(R u12 Z553 12),(R Z5216 u22 22),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5847 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2605,Z6913,Z2605,Z2605⟩,Z3825⟩,⟨⟨Z800,(R (R Z5426 u29 29) u93 93),Z800,Z800⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6216 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7266,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5018 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R (R Z5567 u29 29) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 Z2235 99),(R Z6584 u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,Z5762,Z1372,Z1372⟩,⟨Z2426,(R (R Z6819 u28 28) u68 68),Z2426,Z2426⟩,Z3658⟩,⟨⟨(R Z646 u93 93),(R (R Z5241 u22 22) u32 32),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,(R Z5988 u68 68),Z1744,Z1744⟩,⟨(R u99 Z2659 99),Z7084,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3862⟩,⟨⟨(R u65 Z847 65),Z5470,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z6296,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4906 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5037 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5601 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2256 36),(R Z6713 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3428⟩,⟨⟨(R u65 Z424 65),(R Z5151 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5791,Z1393,Z1393⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6855 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R Z703 u94 94),(R (R Z5276 u22 22) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6046,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7132 u28 28) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4091 u14 14)⟩,⟨⟨(R Z913 u84 84),(R Z5493 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2091 57),(R Z6364 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R Z7523 u28 28),Z3018,Z3018⟩,(R (R Z4928 u14 14) u22 22)⟩⟩,⟨⟨⟨Z293,(R (R Z5058 u22 22) u84 84),Z293,Z293⟩,⟨(R Z1207 u32 32),(R (R Z5647 u32 32) u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2310,(R Z6745 u68 68),Z2310,Z2310⟩,Z3498⟩,⟨⟨Z493,(R Z5178 u84 84),Z493,Z493⟩,⟨(R Z1600 u93 93),Z5820,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩,⟨⟨(R u71 Z740 71),(R Z5300 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,(R Z6130 u28 28),Z1893,Z1893⟩,⟨Z2837,Z7198,Z2837,Z2837⟩,(R (R Z4240 u22 22) u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5532 u29 29) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2160 u58 58),Z6434,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3060 121),(R Z7594 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4963 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R (R (R Z5538 u29 29) u93 93) u117 117),Z976,Z976⟩,⟨Z2166,(R Z6456 u28 28),Z2166,Z2166⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7627,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R (R Z5065 u22 22) u84 84),Z298,Z298⟩,⟨Z1223,Z5710,Z1223,Z1223⟩,⟨Z2336,(R Z6753 u68 68),Z2336,Z2336⟩,Z3509⟩,⟨⟨Z535,(R (R Z5183 u84 84) u117 117),Z535,Z535⟩,⟨Z1637,(R Z5831 u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6892,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u71 Z749 71),(R (R Z5307 u22 22) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u117 117),Z6168,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2850,(R Z7228 u28 28),Z2850,Z2850⟩,(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5005 u14 14),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,(R (R Z5556 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u99 Z2217 99),(R Z6538 u28 28),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7747 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5101 u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5737 u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2396,(R (R Z6796 u28 28) u68 68),Z2396,Z2396⟩,Z3570⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5867 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R Z6996 u28 28) u104 104),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3830⟩,⟨⟨Z808,(R Z5440 u32 32),Z808,Z808⟩,⟨(R Z1971 u104 104),Z6240,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7284 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R (R Z4420 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5023 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6614,Z2245,Z2245⟩,Z3376⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z5121 u32 32) u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1377,(R Z5770 u117 117),Z1377,Z1377⟩,⟨(R Z2448 u127 127),(R Z6831 u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3672⟩,⟨⟨Z679,(R Z5262 u22 22),Z679,Z679⟩,⟨Z1758,(R Z6008 u68 68),Z1758,Z1758⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7096,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3875⟩,⟨⟨(R u65 Z856 65),Z5475,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6312 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2957 121),(R Z7452 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4913 u14 14) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5044 u14 14),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5615 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2261 12),(R (R Z6726 u68 68) u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3443⟩,⟨⟨Z436,(R Z5159 u84 84),Z436,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5799,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6862 u68 68),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3738⟩,⟨⟨(R u7 Z713 7),(R Z5282 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1831 36),Z6068,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2816 126),(R Z7147 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4145 u84 84)⟩,⟨⟨Z926,(R (R (R Z5510 u29 29) u32 32) u93 93),Z926,Z926⟩,⟨(R u121 Z2117 121),(R Z6384 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z7542,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4933 u14 14) u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5542 u29 29) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2175,Z6480,Z2175,Z2175⟩,⟨(R Z3120 u128 128),(R Z7662 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1230 u84 84),(R Z5716 u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2346,(R Z6760 u68 68),Z2346,Z2346⟩,Z3519⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1653 u94 94),(R Z5837 u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u12 Z776 12),(R (R Z5311 u22 22) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1925,Z6184,Z1925,Z1925⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7249 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5010 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,(R (R Z5560 u29 29) u93 93),Z1109,Z1109⟩,⟨(R u99 Z2223 99),(R Z6554 u28 28),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3321,(R (R Z7760 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5106 u29 29) u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5744,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z6802 u68 68),Z2404,Z2404⟩,Z3609⟩,⟨⟨Z599,(R (R (R Z5230 u22 22) u29 29) u93 93),Z599,Z599⟩,⟨Z1712,(R Z5964 u68 68),Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z7040,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3835⟩,⟨⟨(R u1 Z814 1),Z5461,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,(R Z6256 u28 28),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z5030 u14 14),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u7 Z1141 7),(R (R Z5579 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2249 12),Z6664,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R Z5140 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,Z5774,Z1385,Z1385⟩,⟨(R Z2452 u127 127),(R (R Z6840 u28 28) u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3696⟩,⟨⟨Z689,(R Z5268 u22 22),Z689,Z689⟩,⟨(R Z1762 u100 100),(R Z6020 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7104,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3883⟩,⟨⟨(R u26 Z873 26),(R Z5484 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u36 Z2042 36),Z6336,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2961 121),(R Z7479 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4918 u14 14) u84 84)⟩⟩,⟨⟨⟨Z285,(R Z5048 u14 14),Z285,Z285⟩,⟨Z1177,(R (R Z5631 u32 32) u127 127),Z1177,Z1177⟩,⟨Z2274,(R Z6734 u68 68),Z2274,Z2274⟩,Z3449⟩,⟨⟨Z473,(R (R Z5168 u84 84) u117 117),Z473,Z473⟩,⟨Z1572,(R Z5806 u127 127),Z1572,Z1572⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6875 u68 68) u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3758⟩,⟨⟨(R u7 Z720 7),(R Z5286 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 (R Z1842 u35 35) 36) u52 52),Z6104,(R (R u36 (R Z1842 u35 35) 36) u52 52),(R (R u36 (R Z1842 u35 35) 36) u52 52)⟩,⟨Z2826,(R Z7164 u104 104),Z2826,Z2826⟩,(R (R (R Z4199 u22 22) u29 29) u93 93)⟩,⟨⟨Z942,(R (R (R Z5514 u29 29) u32 32) u93 93),Z942,Z942⟩,⟨(R u121 Z2125 121),Z6408,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4955 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2185,Z6500,Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R Z7707 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5725,Z1235,Z1235⟩,⟨(R u126 Z2382 126),(R Z6779 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3525⟩,⟨⟨(R u12 Z548 12),(R Z5212 u22 22),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5843 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2598 116),Z6909,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3822⟩,⟨⟨Z794,(R (R Z5423 u29 29) u93 93),Z794,Z794⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6196 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,(R Z7256 u28 28),Z2878,Z2878⟩,(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5015 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R Z5564 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u99 Z2230 99),(R Z6566 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3328,(R Z7771 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,Z5753,Z1368,Z1368⟩,⟨Z2415,(R (R Z6813 u68 68) u104 104),Z2415,Z2415⟩,Z3620⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1729,(R Z5976 u68 68),Z1729,Z1729⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7072 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3859⟩,⟨⟨(R u65 Z840 65),Z5466,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6280,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7401 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5034 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5584 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2253 36),(R Z6688 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3424⟩,⟨⟨(R u65 Z418 65),(R Z5145 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z5787 u127 127),Z1390,Z1390⟩,⟨Z2461,(R (R Z6845 u28 28) u68 68),Z2461,Z2461⟩,Z3712⟩,⟨⟨(R Z699 u94 94),(R (R Z5273 u22 22) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u99 Z1805 99),Z6036,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7124,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4067 u14 14) u29 29) u93 93)⟩,⟨⟨Z909,(R Z5490 u117 117),Z909,Z909⟩,⟨Z2083,Z6356,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7497,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4924 u14 14) u22 22) u32 32)⟩⟩,⟨⟨⟨Z290,(R Z5054 u14 14),Z290,Z290⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5642 u32 32) u127 127),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6740 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3473⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5173 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),Z5817,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R u71 Z733 71),(R Z5292 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨Z2830,Z7185,Z2830,Z2830⟩,(R Z4221 u22 22)⟩,⟨⟨Z961,(R (R (R Z5518 u29 29) u32 32) u93 93),Z961,Z961⟩,⟨Z2145,Z6428,Z2145,Z2145⟩,⟨(R u121 Z3048 121),(R Z7591 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4959 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4988 u14 14) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R (R Z5551 u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3231,(R Z7742 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R Z5095 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5731 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2390 126),(R Z6785 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨(R u12 Z555 12),(R (R Z5221 u22 22) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1692 65),Z5850,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6961 u28 28),Z2611,Z2611⟩,Z3826⟩,⟨⟨Z804,(R (R (R Z5427 u29 29) u93 93) u117 117),Z804,Z804⟩,⟨Z1956,Z6220,Z1956,Z1956⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7267 u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4411 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5019 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,Z6588,Z2238,Z2238⟩,⟨Z3341,(R Z7808 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5763,Z1373,Z1373⟩,⟨Z2427,(R Z6821 u68 68),Z2427,Z2427⟩,Z3661⟩,⟨⟨Z647,(R (R (R Z5243 u22 22) u32 32) u117 117),Z647,Z647⟩,⟨Z1746,(R (R Z5990 u28 28) u68 68),Z1746,Z1746⟩,⟨(R u116 Z2693 116),(R Z7085 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3863⟩,⟨⟨(R u65 Z849 65),Z5471,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),Z6300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7419,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5038 u14 14) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5602 u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z6717 u68 68),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3434⟩,⟨⟨(R u65 Z427 65),(R Z5152 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5792 u117 117),Z1427,Z1427⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6857 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z704 u94 94),(R Z5277 u22 22),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6048,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u126 Z2809 126),(R Z7133 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5498 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),Z6368,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3019 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4929 u14 14) u22 22)⟩⟩,⟨⟨⟨Z294,(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),Z294,Z294⟩,⟨Z1210,(R (R Z5648 u32 32) u117 117),Z1210,Z1210⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6748 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u12 Z499 12),(R (R Z5179 u84 84) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5822 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u71 Z742 71),(R Z5301 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,(R Z6132 u28 28),Z1894,Z1894⟩,⟨Z2839,(R Z7205 u28 28),Z2839,Z2839⟩,(R Z4243 u22 22)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5533 u29 29) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6436,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,(R Z7596 u28 28),Z3071,Z3071⟩,(R (R Z4965 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4971 u14 14) u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R (R Z5539 u29 29) u93 93),Z982,Z982⟩,⟨Z2167,Z6460,Z2167,Z2167⟩,⟨(R u116 Z3105 116),(R Z7633 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5066 u22 22) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,Z5712,Z1224,Z1224⟩,⟨Z2342,(R (R Z6754 u28 28) u68 68),Z2342,Z2342⟩,Z3512⟩,⟨⟨Z538,(R Z5184 u84 84),Z538,Z538⟩,⟨Z1638,(R Z5832 u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6893,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u71 Z751 71),(R (R Z5308 u22 22) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1921 u117 117),Z6172,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2851,Z7234,Z2851,Z2851⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5007 u14 14),Z35,Z35⟩,⟨Z1105,(R (R Z5557 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2219,(R Z6548 u28 28),Z2219,Z2219⟩,⟨Z3318,(R (R Z7754 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2401,(R Z6798 u68 68),Z2401,Z2401⟩,Z3572⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5227 u22 22) u29 29) u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5871 u117 117) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2640 116),(R Z6997 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3831⟩,⟨⟨(R Z809 u76 76),Z5454,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1972 u104 104),Z6244,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),Z7287,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4445 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5024 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5574 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2246 12),Z6628,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3378⟩,⟨⟨Z387,(R (R (R Z5123 u32 32) u84 84) u117 117),Z387,Z387⟩,⟨Z1379,Z5771,Z1379,Z1379⟩,⟨Z2449,(R (R Z6834 u68 68) u104 104),Z2449,Z2449⟩,Z3675⟩,⟨⟨Z680,(R (R Z5264 u22 22) u117 117),Z680,Z680⟩,⟨(R Z1759 u100 100),(R (R Z6012 u68 68) u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7097 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3880⟩,⟨⟨Z859,(R Z5480 u127 127),Z859,Z859⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6316,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2958 121),(R Z7463 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4914 u14 14) u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5045 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1172 71),(R Z5625 u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 (R u12 Z2262 12) 36),(R Z6727 u68 68),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3445⟩,⟨⟨Z440,(R Z5160 u84 84),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),Z5800,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2503 u128 128),(R (R Z6869 u68 68) u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3739⟩,⟨⟨(R u7 Z714 7),(R Z5283 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1833 36),Z6080,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2818 126),Z7148,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4147 u84 84)⟩,⟨⟨Z938,(R (R (R Z5511 u29 29) u32 32) u93 93),Z938,Z938⟩,⟨(R u121 Z2119 121),Z6392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z7557 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4934 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5543 u29 29) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2177,Z6484,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7663,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5070 u22 22) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1231 u84 84),Z5718,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2347,(R Z6764 u68 68),Z2347,Z2347⟩,Z3521⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5191 u84 84) u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5838,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2589 116),Z6898,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3805⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5312 u22 22) u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1928,Z6188,Z1928,Z1928⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7252 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5011 u14 14) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z5561 u29 29) u93 93),Z1112,Z1112⟩,⟨(R u99 Z2224 99),(R Z6556 u28 28),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3322,(R (R Z7762 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5747 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z6805 u68 68),Z2407,Z2407⟩,Z3610⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u36 Z1723 36),(R Z5968 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7042,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3840⟩,⟨⟨(R u1 Z817 1),(R Z5463 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u104 104),Z6260,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2946 57),Z7367,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4624⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5031 u14 14),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1143 7),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2250 36),Z6672,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3386⟩,⟨⟨(R u1 Z404 1),(R Z5141 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1386,Z5776,Z1386,Z1386⟩,⟨(R Z2453 u127 127),(R (R Z6842 u28 28) u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3707⟩,⟨⟨Z691,(R Z5269 u22 22),Z691,Z691⟩,⟨Z1763,(R Z6028 u68 68),Z1763,Z1763⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7114,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3884⟩,⟨⟨(R u26 Z879 26),Z5485,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2044,Z6340,Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z7483,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4920 u14 14) u84 84) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5051 u14 14) u117 117),Z287,Z287⟩,⟨Z1182,(R Z5636 u32 32),Z1182,Z1182⟩,⟨Z2280,(R Z6735 u68 68),Z2280,Z2280⟩,Z3469⟩,⟨⟨Z484,(R Z5169 u84 84),Z484,Z484⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5807 u117 117),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2507,(R (R Z6877 u68 68) u104 104),Z2507,Z2507⟩,Z3759⟩,⟨⟨(R u7 Z722 7),(R (R Z5288 u22 22) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u36 (R Z1843 u35 35) 36) u52 52),Z6108,(R (R u36 (R Z1843 u35 35) 36) u52 52),(R (R u36 (R Z1843 u35 35) 36) u52 52)⟩,⟨Z2827,(R Z7166 u104 104),Z2827,Z2827⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩,⟨⟨Z943,(R (R (R Z5515 u29 29) u32 32) u93 93),Z943,Z943⟩,⟨(R u121 Z2128 121),(R Z6410 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7584,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4956 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4983 u14 14) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5548 u29 29) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2186,Z6512,Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z7708,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5091 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5727,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2384 126),(R Z6780 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨(R u12 Z550 12),(R Z5213 u22 22),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1659,Z5844,Z1659,Z1659⟩,⟨(R u116 Z2599 116),Z6911,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3823⟩,⟨⟨Z798,(R (R Z5424 u29 29) u93 93),Z798,Z798⟩,⟨(R (R Z1948 u46 46) u54 54),Z6200,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z7261,Z2888,Z2888⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5016 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1121,Z1121⟩,⟨(R u99 Z2232 99),(R Z6568 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3333,Z7772,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,Z5754,Z1369,Z1369⟩,⟨Z2417,(R Z6814 u68 68),Z2417,Z2417⟩,Z3653⟩,⟨⟨Z629,(R (R Z5236 u22 22) u32 32),Z629,Z629⟩,⟨Z1730,(R Z5980 u68 68),Z1730,Z1730⟩,⟨(R u99 Z2655 99),Z7078,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5467,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6284,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z7407,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5035 u14 14) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z6700,Z2254,Z2254⟩,Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5148 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5788 u127 127),Z1391,Z1391⟩,⟨Z2463,(R (R Z6847 u28 28) u68 68),Z2463,Z2463⟩,Z3713⟩,⟨⟨(R Z701 u94 94),(R Z5274 u22 22),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u99 Z1808 99),Z6040,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7128 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4068 u14 14) u29 29) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5491,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z6360,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4926 u14 14) u22 22)⟩⟩,⟨⟨⟨Z291,(R (R Z5055 u14 14) u127 127),Z291,Z291⟩,⟨(R Z1205 u22 22),(R (R Z5643 u32 32) u117 117),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6743 u68 68) u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3491⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,Z5818,Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z6885,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩,⟨⟨(R u71 Z736 71),(R Z5295 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1885,Z6124,Z1885,Z1885⟩,⟨Z2833,Z7188,Z2833,Z2833⟩,(R Z4231 u22 22)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5519 u29 29) u32 32) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6430 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4989 u14 14) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5552 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2196,Z6532,Z2196,Z2196⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7743 u28 28) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5096 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5732,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 Z2391 126),(R (R Z6788 u68 68) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨(R u12 Z557 12),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1694 65),(R Z5851 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3827⟩,⟨⟨(R Z805 u76 76),(R (R Z5428 u29 29) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨(R u116 Z2905 116),Z7268,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4412 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5020 u14 14) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R (R Z5569 u29 29) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3372,(R Z7811 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5116 u32 32) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,(R Z5764 u117 117),Z1374,Z1374⟩,⟨Z2428,(R Z6825 u68 68),Z2428,Z2428⟩,Z3663⟩,⟨⟨(R Z649 u93 93),(R Z5258 u22 22),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1755,(R (R Z5992 u28 28) u68 68),Z1755,Z1755⟩,⟨(R u116 Z2694 116),(R Z7090 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3864⟩,⟨⟨(R u65 Z851 65),(R Z5472 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6304,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2954 121),(R Z7445 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4908 u14 14) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5039 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5606 u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2258 12),(R (R Z6721 u28 28) u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3437⟩,⟨⟨(R u65 Z428 65),(R (R Z5156 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5796,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2484,(R (R Z6858 u68 68) u104 104),Z2484,Z2484⟩,Z3722⟩,⟨⟨Z705,(R Z5278 u22 22),Z705,Z705⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z6056,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u126 Z2812 126),(R Z7134 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5502 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2095 57),Z6370,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7527 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4930 u14 14) u22 22)⟩⟩,⟨⟨⟨Z295,(R (R (R Z5060 u22 22) u32 32) u84 84),Z295,Z295⟩,⟨Z1212,(R (R (R Z5649 u32 32) u117 117) u127 127),Z1212,Z1212⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6749 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u12 Z503 12),(R Z5180 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5827 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨(R u71 Z745 71),(R (R Z5302 u22 22) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,Z6136,Z1895,Z1895⟩,⟨Z2842,Z7211,Z2842,Z2842⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R Z969 u67 67),(R (R Z5534 u29 29) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6440,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7607 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32139 ok32139)
