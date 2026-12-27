import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s17666 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138004682096744) (lf 155653) (lf 155653)) (lf 1396180759832092722) (lf 57731273252903) (lf 1736788)) (node (node (lf 1187977) (lf 7969741118750436147220) (lf 1187977) (lf 1187977)) (lf 1613893) (lf 1728691) (lf 9150666041026793046100)) (node (node (lf 990879889489084556) (lf 972881985465417790) (lf 990879889489084556) (lf 990879889489084556)) (lf 1695943) (lf 3375445) (lf 1103472078591655956)) (node (lf 3288653861) (lf 8120967257) (lf 117658213859356) (lf 1103492970520854566))) (node (node (node (lf 1409392645) (lf 7969732104954111623176) (lf 1409392645) (lf 1409392645)) (lf 34638576050203) (lf 8121032807) (lf 136354877866086)) (node (node (lf 117108525670547) (lf 747685506053357600) (lf 117108525670547) (lf 117108525670547)) (lf 125907840311429) (lf 2039929) (lf 8855473108646722584676)) (node (lf 14966579355) (lf 1679505) (lf 3391845) (lf 1130507970409906202)) (node (lf 12483649698) (lf 15101304989) (lf 7084387488397454164012) (lf 134702523875376))) (node (node (node (lf 1122313) (lf 101164197412872) (lf 1122313) (lf 1122313)) (lf 11732412989545260630046) (lf 7584211047) (lf 125356808634426)) (node (node (lf 2214764553) (lf 101166076461092) (lf 2214764553) (lf 2214764553)) (lf 1777863) (lf 3195139) (lf 1130496974085505032)) (node (lf 1008911880453079196) (lf 1531272257522516036) (lf 3424633) (lf 1130512368859136032)) (node (lf 1062946280693858444) (lf 193520556818520) (lf 117659958689846) (lf 138002266783818))) (node (node (node (lf 1695889) (lf 7969714092754625363980) (lf 1695889) (lf 1695889)) (lf 106115288670369) (lf 974947) (lf 117661435084876)) (node (node (lf 1286173) (lf 8191246172719034187814) (lf 1286173) (lf 1286173)) (lf 42336231399437) (lf 3195163) (lf 1130484879725854732)) (node (lf 1351717) (lf 14967054551) (lf 112160655638556) (lf 1130514568150859812)) (node (lf 132504104607917) (lf 15504007363) (lf 126456722931776) (lf 1130514570432561222)))) (node (node (node (node (lf 1161964990027153412) (lf 5682263782215928414216) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12416639143) (lf 127008828350631) (lf 131955757547606)) (node (node (lf 1204243) (lf 855785094202769428) (lf 1204243) (lf 1204243)) (lf 14295802051) (lf 2007253) (lf 9150593984532266614870)) (node (node (lf 2214846491) (lf 107764488405060) (lf 2214846491) (lf 2214846491)) (lf 14966972619) (lf 3539285) (lf 134702523645972)) (node (lf 7046832167) (lf 15101272279) (lf 100067101294636) (lf 134701315325990))) (node (node (node (lf 4630814725) (lf 828753600028393480) (lf 4630814725) (lf 4630814725)) (lf 1126004372998013082) (lf 7449698347) (lf 2031736)) (node (node (lf 116558702747794) (lf 999887085186564128) (lf 116558702747794) (lf 116558702747794)) (lf 1468220762757849154) (lf 206716307046488) (lf 9150666050922397696102)) (node (lf 1318945) (lf 1974417) (lf 3457383) (lf 1130525562596212762)) (node (lf 26941055082509) (lf 1008927826794610844) (lf 112161729380396) (lf 1103490772168654896))) (node (node (node (lf 9887797112474236461060) (lf 1071931485487693832) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 105015911309471) (lf 131957436235982) (lf 9150539929242110165056)) (node (node (lf 153937533730836) (lf 828759099599880230) (lf 153937533730836) (lf 153937533730836)) (lf 1777801) (lf 3514795) (lf 138001058430984)) (node (lf 2885984291) (lf 117112149942421) (lf 3187075) (lf 134700912672800)) (node (lf 3154468903) (lf 15101321433) (lf 117660227125306) (lf 138003608961118))) (node (node (node (lf 1140957193) (lf 6125012668180596998164) (lf 1140957193) (lf 1140957193)) (lf 106115221553312) (lf 2007267) (lf 8412679184486756958292)) (node (node (lf 1946378261) (lf 1071947978162110502) (lf 1946378261) (lf 1946378261)) (lf 13758931085) (lf 3309867) (lf 1130493675819008012)) (node (lf 94569074278532) (lf 14967038151) (lf 125354795368476) (lf 137999715991588)) (node (lf 131954281685164) (lf 57731139018789) (lf 116561923440716) (lf 1130534361642156102)))) (node (node (node (node (lf 1335443) (lf 8191020976244990836744) (lf 1335443) (lf 1335443)) (lf 136902151184567) (lf 1108016365720846502) (lf 126458870415456)) (node (node (lf 12013707411) (lf 999880488116797460) (lf 12013707411) (lf 12013707411)) (lf 125908377182403) (lf 7986798647) (lf 136353804124246)) (node (node (lf 6375596059) (lf 999917876880851032) (lf 6375596059) (lf 6375596059)) (lf 16040845519) (lf 3391835) (lf 1130534358286712852)) (node (lf 7046733833) (lf 16711950553) (lf 117659287601196) (lf 1103478677137915946))) (node (node (node (lf 13221568645) (lf 8781397851398063046664) (lf 13221568645) (lf 13221568645)) (lf 483357) (lf 16175177957) (lf 125356540198966)) (node (node (lf 14429708435) (lf 747687705076613156) (lf 14429708435) (lf 14429708435)) (lf 15503843527) (lf 136905573990584) (lf 1130480481410842632)) (node (lf 87046201075363972919820304) (lf 712787) (lf 3285391) (lf 1130494776672829472)) (node (lf 95119232770189) (lf 123710025162911) (lf 8265105209906579554348) (lf 1103503966308384816))) (node (node (node (lf 95118293049477) (lf 7969660049559096819724) (lf 95118293049477) (lf 95118293049477)) (lf 105015844192414) (lf 1974385) (lf 8486529200181396406336)) (node (node (lf 10404224882845128286226) (lf 855785095410728998) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 630859) (lf 3326221) (lf 1130512367248523272)) (node (lf 12013838499) (lf 9002984002601856041108) (lf 94568469331996) (lf 1130494776941264932)) (node (lf 7449468967) (lf 1013431976714764448) (lf 131953878499386) (lf 1130512370872401982))) (node (node (node (lf 3288473609) (lf 6125039689778361270292) (lf 3288473609) (lf 3288473609)) (lf 13624713411) (lf 2023651) (lf 8855446078252865290324)) (node (node (lf 88521223397517) (lf 855785096081817648) (lf 88521223397517) (lf 88521223397517)) (lf 1695823) (lf 3506497) (lf 1130512367516958732)) (node (lf 125355869642884) (lf 66526426882133) (lf 1277980) (lf 1130496976098770982)) (node (lf 3959873587) (lf 1099008066820260036) (lf 131955086458956) (lf 138002266128458)))) (node (node (node (node (lf 1089541) (lf 8191075019440519381000) (lf 1089541) (lf 1089541)) (lf 16644513974) (lf 9076870067985174806694) (lf 126459138850916)) (node (node (lf 1728659) (lf 7969714100451206758426) (lf 1728659) (lf 1728659)) (lf 14295801989) (lf 16712130743) (lf 126458870415456)) (node (node (lf 12819112095) (lf 8781650087062056714310) (lf 12819112095) (lf 12819112095)) (lf 1974479) (lf 3408225) (lf 1130494776270176282)) (node (lf 102815948431523) (lf 190221820510234) (lf 131952938975276) (lf 1130512369530224682))) (node (node (node (lf 11074183301) (lf 792708308187611144) (lf 11074183301) (lf 11074183301)) (lf 1564735) (lf 15906676909) (lf 9150449853951027707962)) (node (node (lf 14362591378) (lf 792723701350400036) (lf 14362591378) (lf 14362591378)) (lf 1035945575865442498) (lf 2007277) (lf 1130491476527284232)) (node (lf 123708011454621) (lf 14430134467) (lf 3482023) (lf 1130500274231050272)) (node (lf 792728653582860428) (lf 1008928926440472734) (lf 9150666019036560490540) (lf 1130534360165761072))) (node (node (node (lf 918820095555379332) (lf 7969687071156861091852) (lf 918820095555379332) (lf 918820095555379332)) (lf 1441187619047604256) (lf 202317723664432) (lf 136352327729216)) (node (node (lf 837756402579759250) (lf 972878685722574886) (lf 837756402579759250) (lf 837756402579759250)) (lf 13826097355) (lf 3260687) (lf 1130525561388253192)) (node (lf 15235080355) (lf 52232775721031) (lf 94568469331996) (lf 134702523777060)) (node (lf 7583703085) (lf 843875) (lf 116561118134336) (lf 134702925938750))) (node (node (node (lf 11879456909) (lf 720657311219318804) (lf 11879456909) (lf 11879456909)) (lf 14161600707) (lf 2056403) (lf 9150611997831264501844)) (node (node (lf 121506840682637) (lf 1071957878195994672) (lf 121506840682637) (lf 121506840682637)) (lf 6375989319) (lf 3211591) (lf 1130534357749841932)) (node (lf 12215181474) (lf 8120901719) (lf 8265006121918684200988) (lf 138001058676774)) (node (lf 12550824099) (lf 1099008066820014244) (lf 125358553464916) (lf 134705073422430))))) (node (node (node (node (node (lf 286739) (lf 5460866824533992112136) (lf 286739) (lf 286739)) (lf 12416639155) (lf 61029808136231) (lf 123159664394326)) (node (node (lf 11879587985) (lf 8191102047635353419796) (lf 11879587985) (lf 11879587985)) (lf 55531042086981) (lf 9224480056518695862450) (lf 131955623329876)) (node (node (lf 990878240020267148) (lf 999903583229689918) (lf 990878240020267148) (lf 990878240020267148)) (lf 1827023) (lf 3391829) (lf 1130493676355878932)) (node (lf 2617548809) (lf 123709622509781) (lf 8486511165991677591580) (lf 1130514568285077542))) (node (node (node (lf 2483134469) (lf 738665112659066888) (lf 2483134469) (lf 2483134469)) (lf 105015911211163) (lf 7584161893) (lf 1884262)) (node (node (lf 117108525670533) (lf 972878685319921696) (lf 117108525670533) (lf 117108525670533)) (lf 125908377182341) (lf 1693419988264484952) (lf 9150621013826612281444)) (node (lf 1564831) (lf 16174915729) (lf 3457381) (lf 1130511268944838682)) (node (lf 1417261) (lf 14832804045) (lf 102266124582956) (lf 1103486374122078256))) (node (node (node (lf 9664798852) (lf 1071957875511640072) (lf 9664798852) (lf 9664798852)) (lf 106115691405495) (lf 13503521126143398363182) (lf 126456320278586)) (node (node (lf 5972959253) (lf 8191327236412815376420) (lf 5972959253) (lf 5972959253)) (lf 1630345) (lf 3326211) (lf 1103478674856214536)) (node (lf 1008911880453079184) (lf 1531272257522515988) (lf 3449251) (lf 1103492970118201376)) (node (lf 3288719403) (lf 1585320401457315872) (lf 126456051843126) (lf 134704671424600))) (node (node (node (lf 1695903) (lf 828753600296828940) (lf 1695903) (lf 1695903)) (lf 106115624272048) (lf 974931) (lf 9150593979034708475980)) (node (node (lf 18143888236565) (lf 8191327237512327004198) (lf 18143888236565) (lf 18143888236565)) (lf 182524098199620) (lf 3178785) (lf 1130488178260787212)) (node (lf 6778363941) (lf 14564384967) (lf 116558702215196) (lf 1103500666968145956)) (node (lf 132503030833297) (lf 15504007331) (lf 131954281152576) (lf 1130525565549002822)))) (node (node (node (node (lf 1204357) (lf 5903624711100845686792) (lf 1204357) (lf 1204357)) (lf 12819292339) (lf 135805726941351) (lf 136353804124246)) (node (node (lf 1812111379) (lf 972878684514615316) (lf 1812111379) (lf 1812111379)) (lf 15369543875) (lf 8121147495) (lf 125358687682646)) (node (node (lf 4228128799) (lf 108864000032838) (lf 4228128799) (lf 4228128799)) (lf 16040714443) (lf 3359063) (lf 138001058529300)) (node (lf 7046750217) (lf 16711885015) (lf 102266124582956) (lf 137999850209318))) (node (node (node (lf 9463472261) (lf 7969741112153366380552) (lf 9463472261) (lf 9463472261)) (lf 1126002723126591642) (lf 199018987405386) (lf 116560447045686)) (node (node (lf 116558232961156) (lf 6494001601647080685604) (lf 116558232961156) (lf 116558232961156)) (lf 1468229558850871362) (lf 136905708437720) (lf 136354877866086)) (node (lf 4362346525) (lf 1080987069697327248) (lf 3391851) (lf 137999044902938)) (node (lf 97318390292645) (lf 1826911) (lf 7896161321232462676012) (lf 1130512369932877872))) (node (node (node (lf 9887797121270329483268) (lf 6051198665889813790732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105565935583414) (lf 16108085454) (lf 8265105220901695832128)) (node (node (lf 1269787) (lf 7969786164642314584102) (lf 1269787) (lf 1269787)) (lf 118760544960648) (lf 3178765) (lf 1103486371437723656)) (node (lf 2886000675) (lf 119311307415701) (lf 3219847) (lf 1103512761327796256)) (node (lf 4228243499) (lf 15101321377) (lf 123157785346106) (lf 16443179112))) (node (node (node (lf 2214731789) (lf 7305604288900155785236) (lf 2214731789) (lf 2214731789)) (lf 1597507) (lf 2007251) (lf 9150548947436481200212)) (node (node (lf 18143888187405) (lf 828759099868315690) (lf 18143888187405) (lf 18143888187405)) (lf 14832738445) (lf 3359031) (lf 1130494775330652172)) (node (lf 125355869642914) (lf 9076798002144061571270) (lf 126454307012636) (lf 1103512761596231716)) (node (lf 131953275011216) (lf 1603338648727339076) (lf 117661435084876) (lf 1130522267282505802)))) (node (node (node (node (lf 1597587) (lf 666607518621007880) (lf 1597587) (lf 1597587)) (lf 12886417590) (lf 1071983720075411622) (lf 131956428636256)) (node (node (lf 14161191059) (lf 6051252716781923729434) (lf 14161191059) (lf 14161191059)) (lf 14295867589) (lf 7986667575) (lf 8486529217773582450784)) (node (node (lf 6375858207) (lf 118759604682840) (lf 6375858207) (lf 6375858207)) (lf 1695949) (lf 3440987) (lf 1130491477735243802)) (node (lf 7046832137) (lf 1117015867454570708) (lf 123156845821996) (lf 1130500274902138922))) (node (node (node (lf 10000375941) (lf 828759097586614280) (lf 10000375941) (lf 10000375941)) (lf 532525) (lf 16175177933) (lf 126456051843126)) (node (node (lf 14429905043) (lf 8781397866791225835556) (lf 14429905043) (lf 14429905043)) (lf 15503909063) (lf 2056379) (lf 1103463281693196296)) (node (lf 106113677910173) (lf 14430150867) (lf 3309935) (lf 1103475377931894816)) (node (lf 97318390243469) (lf 123160269340878) (lf 9150548925446248644652) (lf 1130525564072607792))) (node (node (node (lf 112711552835717) (lf 6051225687487578062860) (lf 112711552835717) (lf 112711552835717)) (lf 1581121) (lf 62129856913457) (lf 125357211287616)) (node (node (lf 102815008792731) (lf 882806693175001126) (lf 102815008792731) (lf 102815008792731)) (lf 647243) (lf 3162383) (lf 1130514566271811592)) (node (lf 15235063971) (lf 9003002017000365523092) (lf 6862963500321660567580) (lf 1103475378200330276)) (node (lf 7449600047) (lf 1859683) (lf 136351925076026) (lf 1130514569895690302))) (node (node (node (lf 3288604689) (lf 828750302298767380) (lf 3288604689) (lf 3288604689)) (lf 14161584323) (lf 2023635) (lf 9150593983432754987092)) (node (node (lf 121506840682651) (lf 909828291610361904) (lf 121506840682651) (lf 121506840682651)) (lf 5302214727) (lf 3547567) (lf 1130514566540247052)) (node (lf 1368103) (lf 5973401685) (lf 8264961085922410414108) (lf 1103478676869480486)) (node (lf 12550856883) (lf 1099008066820260004) (lf 1671244) (lf 1130534361910591562)))) (node (node (node (node (lf 872488965) (lf 6125057697579801018376) (lf 872488965) (lf 872488965)) (lf 136352328261814) (lf 7047274597) (lf 131956697071716)) (node (node (lf 14161240211) (lf 828753601236353050) (lf 14161240211) (lf 14161240211)) (lf 15369543813) (lf 16577781975) (lf 9150666047623862812768)) (node (node (lf 14966595743) (lf 1071978764487688286) (lf 14966595743) (lf 14966595743)) (lf 16175079631) (lf 3440993) (lf 1130496975293464602)) (node (lf 11544125602) (lf 190221015138330) (lf 136350985551916) (lf 1130514568553513002))) (node (node (node (lf 13221666949) (lf 8781442887394336833544) (lf 13221666949) (lf 13221666949)) (lf 35738356244535) (lf 15906480301) (lf 105565599039546)) (node (node (lf 14362787986) (lf 8781442902787499622436) (lf 14362787986) (lf 14362787986)) (lf 1630405) (lf 2007261) (lf 1103472077786349576)) (node (lf 123708011454609) (lf 14430134419) (lf 3252619) (lf 134702523744288)) (node (lf 1062946280693907620) (lf 122609909481630) (lf 131952938975276) (lf 134702926594110))) (node (node (node (lf 918828891648401540) (lf 6051252709085342334988) (lf 918828891648401540) (lf 918828891648401540)) (lf 106115691389105) (lf 16175194289) (lf 8265096220299510841420)) (node (node (lf 86871888846994) (lf 999900283486847014) (lf 86871888846994) (lf 86871888846994)) (lf 13691871426) (lf 3293455) (lf 134699302060040)) (node (lf 12013887651) (lf 12618104422856315822162) (lf 100066027552796) (lf 1103486373316771876)) (node (lf 62126769446957) (lf 15504023779) (lf 117660629778496) (lf 138001460822078))) (node (node (node (lf 1187981) (lf 8191093040436098662420) (lf 1187981) (lf 1187981)) (lf 15235342531) (lf 2056371) (lf 8855473099850629562452)) (node (node (lf 121506572181645) (lf 1071953475720249392) (lf 121506572181645) (lf 121506572181645)) (lf 7449731143) (lf 3227975) (lf 1130488178797658132)) (node (lf 15436406946) (lf 66526963769429) (lf 8412580074508629049372) (lf 1130507971215212582)) (node (lf 12550824083) (lf 1892455) (lf 126458065109076) (lf 138003608305758))))) (node (node (node (node (node (lf 548883) (lf 5682227753418909384712) (lf 548883) (lf 548883)) (lf 105015777091751) (lf 108203214782563847118798886) (lf 125358687682646)) (node (node (lf 1319057) (lf 747678908983590932) (lf 1319057) (lf 1319057)) (lf 11953868503918561476612) (lf 2040053) (lf 136353669906516)) (node (node (lf 990879889489035404) (lf 104465953521726) (lf 990879889489035404) (lf 990879889489035404)) (lf 1958095) (lf 3473749) (lf 1103473178103300116)) (node (lf 7046750245) (lf 14564384981) (lf 123155772080156) (lf 1103500667102363686))) (node (node (node (lf 4630618117) (lf 8781388844198808289288) (lf 4630618117) (lf 4630618117)) (lf 1126004372998078634) (lf 8121032805) (lf 136355548954736)) (node (node (lf 85771907383428) (lf 999900283084193824) (lf 85771907383428) (lf 85771907383428)) (lf 8412670172895966150788) (lf 206716307161192) (lf 126459138850916)) (node (lf 1826975) (lf 1974497) (lf 3506533) (lf 1130512368456482842)) (node (lf 26941055131661) (lf 14832803997) (lf 8265006130714777223212) (lf 1130507971886301232))) (node (node (node (lf 1155085) (lf 8191327221019652587528) (lf 1155085) (lf 1155085)) (lf 106115691405471) (lf 132507192058063) (lf 136351925076026)) (node (node (lf 5972860937) (lf 1071946878650482724) (lf 5972860937) (lf 5972860937)) (lf 1777861) (lf 3350935) (lf 1130500272620437512)) (node (lf 1008911880453062800) (lf 1531272257522401300) (lf 3473785) (lf 1130514567882424352)) (node (lf 4228259887) (lf 193520556769312) (lf 1490998) (lf 138003206307928))) (node (node (node (lf 13825720464) (lf 101164465848332) (lf 13825720464) (lf 13825720464)) (lf 106115624272032) (lf 811091) (lf 136353133035596)) (node (node (lf 18143888236557) (lf 999890383721447462) (lf 18143888236557) (lf 18143888236557)) (lf 13758980293) (lf 3277089) (lf 1103469879031496716)) (node (lf 125905692565667) (lf 16577667287) (lf 117658213859356) (lf 1130525563267301412)) (node (lf 132504104607889) (lf 1035953273856082082) (lf 136352327729216) (lf 134703462809670)))) (node (node (node (node (lf 1335429) (lf 6124985639985762959368) (lf 1335429) (lf 1335429)) (lf 12819292327) (lf 131407143297191) (lf 1753174)) (node (node (lf 1220755) (lf 101165002719252) (lf 1220755) (lf 1220755)) (lf 117111747289283) (lf 8121147479) (lf 126458199326806)) (node (node (lf 6375612447) (lf 1071965575314260038) (lf 6375612447) (lf 6375612447)) (lf 14966972615) (lf 3424599) (lf 134700107366420)) (node (lf 3288637449) (lf 15101272277) (lf 105564659515436) (lf 1103512761730449446))) (node (node (node (lf 10000343173) (lf 8191102041038283653128) (lf 10000343173) (lf 10000343173)) (lf 532539) (lf 199018987405354) (lf 117659958689846)) (node (node (lf 116558702747780) (lf 828753601907441700) (lf 116558702747780) (lf 116558702747780)) (lf 1468229559387799623) (lf 136905708437688) (lf 136355548954736)) (node (lf 6509830173) (lf 5839167571) (lf 3441003) (lf 1130534358689366042)) (node (lf 97318390292621) (lf 6510338135) (lf 8265096202707324796972) (lf 1130514568956166192))) (node (node (node (lf 95117487743109) (lf 6124985642184786214924) (lf 95117487743109) (lf 95117487743109)) (lf 105565935583390) (lf 131957436235982) (lf 9150548936441364922432)) (node (node (lf 1946378259) (lf 8191147093527231856678) (lf 1946378259) (lf 1946378259)) (lf 1663051) (lf 3195149) (lf 1103489669972656136)) (node (lf 11208532131) (lf 9003002018649834406084) (lf 3416479) (lf 1130534359092019232)) (node (lf 7449468971) (lf 15101304993) (lf 125356808634426) (lf 16845832296))) (node (node (node (lf 3288473613) (lf 7969687075554907602964) (lf 3288473613) (lf 3288473613)) (lf 4765294659) (lf 2007219) (lf 8412724220483030745172)) (node (node (lf 2214830101) (lf 855785095679164458) (lf 2214830101) (lf 2214830101)) (lf 15906480269) (lf 3277119) (lf 1130496974353940492)) (node (lf 1026915284114751620) (lf 1777753) (lf 131951865233436) (lf 1130534359360454692)) (node (lf 131954281685136) (lf 1603338648727339044) (lf 123158993305676) (lf 1130525565817438282)))) (node (node (node (node (lf 1597603) (lf 5903651732698609958920) (lf 1597603) (lf 1597603)) (lf 136352328261814) (lf 1108012517094375590) (lf 136354475212896)) (node (node (lf 1269907) (lf 6125039693076896153626) (lf 1269907) (lf 1269907)) (lf 15369609413) (lf 16712130791) (lf 125359358771296)) (node (node (lf 10805829787) (lf 130854232637544) (lf 10805829787) (lf 10805829787)) (lf 15101190349) (lf 3318163) (lf 1103472078994309146)) (node (lf 1400875) (lf 6375956507) (lf 125355869110316) (lf 134702523826218))) (node (node (node (lf 11074117765) (lf 7969786148149640167432) (lf 11074117765) (lf 11074117765)) (lf 532509) (lf 16175177901) (lf 136351656640566)) (node (node (lf 14429905055) (lf 828759099465662500) (lf 14429905055) (lf 14429905055)) (lf 127008023044291) (lf 2056429) (lf 1130488177992351752)) (node (lf 123708011454623) (lf 14295916739) (lf 3408241) (lf 1130496975696117792)) (node (lf 130304007577765) (lf 123160269340830) (lf 9150593961442522431532) (lf 134701986414640))) (node (node (node (lf 112711552966797) (lf 6125012663782550487052) (lf 112711552966797) (lf 112711552966797)) (lf 4362592289) (lf 202317723713640) (lf 126456722931776)) (node (node (lf 102814874558611) (lf 891813892429758502) (lf 102814874558611) (lf 102814874558611)) (lf 113263389532354) (lf 3211535) (lf 1103500665089097736)) (node (lf 11476983971) (lf 9003002018649834291348) (lf 7084324429206577840156) (lf 1103478676735262756)) (node (lf 1450033) (lf 6913040483) (lf 1523770) (lf 1130522266477199422))) (node (node (node (lf 9731940489) (lf 7305631310497920057364) (lf 9731940489) (lf 9731940489)) (lf 15235326147) (lf 2023603) (lf 8486529211176512684116)) (node (node (lf 86322065875085) (lf 972878686393663536) (lf 86322065875085) (lf 86322065875085)) (lf 6375989323) (lf 3195205) (lf 1130525561656688652)) (node (lf 6912663591) (lf 66526963769431) (lf 7084387479601361141788) (lf 1130500274633703462)) (node (lf 12282388643) (lf 1099004218327990436) (lf 117661971955796) (lf 1130525566756962392)))) (node (node (node (node (lf 2483101701) (lf 6493992579054663139336) (lf 2483101701) (lf 2483101701)) (lf 16644571321) (lf 66528037642343) (lf 136354743648356)) (node (node (lf 1220629) (lf 828753601639006240) (lf 1220629) (lf 1220629)) (lf 125908377247941) (lf 16577781943) (lf 131956428636256)) (node (lf 1302683) (lf 1843405) (lf 3490145) (lf 1130500273828397082)) (node (lf 12483657899) (lf 15101305045) (lf 1409068) (lf 1130525563669954602))) (node (node (node (lf 13221798021) (lf 855785093397463048) (lf 13221798021) (lf 13221798021)) (lf 96111964126363120197550110) (lf 1080994217999302828) (lf 8486421110491804434490)) (node (node (lf 14362787998) (lf 855785095276511268) (lf 14362787998) (lf 14362787998)) (lf 14564253893) (lf 1941725) (lf 1130493675550572552)) (node (lf 864779649745649808) (lf 1744981) (lf 3375481) (lf 1130507970812559392)) (node (lf 1062946280693907596) (lf 1843297) (lf 112162400469046) (lf 134703463465030))) (node (node (node (lf 1216014783430770704) (lf 6125039685380314759180) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106115691389089) (lf 16175177905) (lf 9150539935839179931724)) (node (node (lf 102265185861787) (lf 101166210678822) (lf 102265185861787) (lf 102265185861787)) (lf 13826089154) (lf 3326223) (lf 137997836943368)) (node (lf 15235113123) (lf 12618104419557713788998) (lf 102265050841116) (lf 1130512369127571492)) (node (lf 7583834161) (lf 15369789635) (lf 123158187999296) (lf 1130534361105285182))) (node (node (node (lf 10805715081) (lf 6494001592850987663380) (lf 10805715081) (lf 10805715081)) (lf 14161633475) (lf 1859795) (lf 9150621005030519259220)) (node (node (lf 720662262378037388) (lf 891817192172601406) (lf 720662262378037388) (lf 720662262378037388)) (lf 7449862223) (lf 3342663) (lf 1103469879568367636)) (node (lf 126456052375714) (lf 6510288981) (lf 105563585773596) (lf 1130511269750145062)) (node (lf 1499191) (lf 61029942616135) (lf 131955623329876) (lf 1130534363252768862))))) (node (node (node (node (node (lf 548899) (lf 5903588682303826657288) (lf 548899) (lf 548899)) (lf 12819308727) (lf 131407143526567) (lf 126458199326806)) (node (node (lf 1450129) (lf 792714905257377812) (lf 1450129) (lf 1450129)) (lf 11953940565910645915652) (lf 2007269) (lf 8412724221582542372950)) (node (node (lf 1302559) (lf 1071961177267748926) (lf 1302559) (lf 1302559)) (lf 13893198023) (lf 3490133) (lf 1103478675661520916)) (node (lf 3288653833) (lf 136903762043093) (lf 126454307012636) (lf 1130525563401519142))) (node (node (node (lf 2483200005) (lf 6494001586253917896712) (lf 2483200005) (lf 2483200005)) (lf 1126004372998078618) (lf 8121098345) (lf 1966192)) (node (node (lf 954848892909928580) (lf 101165808025632) (lf 954848892909928580) (lf 954848892909928580)) (lf 1630279) (lf 206716307161176) (lf 9150666049822886068324)) (node (lf 14966841503) (lf 1843345) (lf 3359079) (lf 1130514567479771162)) (node (lf 24741897609229) (lf 14832738461) (lf 9150449846254446313516) (lf 1103489672657010736))) (node (node (node (lf 9887652997286160605188) (lf 999873891047030792) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 106115691372703) (lf 16108085478) (lf 7896161332227578953792)) (node (node (lf 5972959241) (lf 828755801064947750) (lf 5972959241) (lf 5972959241)) (lf 1613961) (lf 3482023) (lf 134702523547656)) (node (lf 1335331) (lf 119311307530437) (lf 3506553) (lf 1130525562998865952)) (node (lf 7449485359) (lf 15101321437) (lf 105565599039546) (lf 134705074077790))) (node (node (node (lf 1187857) (lf 6051225691885624573972) (lf 1187857) (lf 1187857)) (lf 106115624206496) (lf 2023669) (lf 8265105231896812109908)) (node (node (lf 15944730714125) (lf 8781650069469870669862) (lf 15944730714125) (lf 15944730714125)) (lf 13758980237) (lf 3195179) (lf 1130491476795719692)) (node (lf 125905692565637) (lf 14430134471) (lf 123155772080156) (lf 134701181108260)) (node (lf 105564995944592) (lf 1876069) (lf 1572928) (lf 138001997692998)))) (node (node (node (node (lf 1597573) (lf 6493920521460625080328) (lf 1597573) (lf 1597573)) (lf 9076653869361651925158) (lf 1108016365720846534) (lf 125359358771296)) (node (node (lf 10403094675) (lf 8191327227616722354196) (lf 10403094675) (lf 10403094675)) (lf 125907840311491) (lf 8121147447) (lf 131955757547606)) (node (node (lf 4228112411) (lf 111063023288394) (lf 4228112411) (lf 4228112411)) (lf 16040714439) (lf 3359067) (lf 137998642249748)) (node (lf 7046832165) (lf 16711885013) (lf 116559775957036) (lf 1130534359494672422))) (node (node (node (lf 11074084997) (lf 747672311913824264) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 199018181902378) (lf 123157516910646)) (node (node (lf 12282224787) (lf 7969741127546529169444) (lf 12282224787) (lf 12282224787)) (lf 12027736550504854511682) (lf 1121531563521802424) (lf 1103458883646619656)) (node (lf 6510092321) (lf 696403) (lf 3457387) (lf 1103472079396962336)) (node (lf 130304007577771) (lf 6376054863) (lf 9150539918246993887276) (lf 1103500667773452336))) (node (node (node (lf 95118293082253) (lf 7305577262904345001996) (lf 95118293082253) (lf 95118293082253)) (lf 105565935550622) (lf 16040902862) (lf 123158187999296)) (node (node (lf 3959660571) (lf 792724800862027814) (lf 3959660571) (lf 3959660571)) (lf 5167996995) (lf 3293453) (lf 1103490769484300296)) (node (lf 11476967587) (lf 9003002018649834406036) (lf 3383707) (lf 1103473179177041956)) (node (lf 4228243495) (lf 15101272225) (lf 126456320278586) (lf 138004682702958))) (node (node (node (lf 2214731785) (lf 6051252713483388846100) (lf 2214731785) (lf 2214731785)) (lf 5033746499) (lf 2056439) (lf 8486511196778003169364)) (node (node (lf 88521223397525) (lf 101166479114282) (lf 88521223397525) (lf 88521223397525)) (lf 8707854107422429315212) (lf 3350935) (lf 1130500272888872972)) (node (lf 125355399856260) (lf 53332287348821) (lf 136349911810076) (lf 1103475378334548006)) (node (lf 1466419) (lf 130307497435301) (lf 126457528238156) (lf 134703731245130)))) (node (node (node (node (lf 106663500726404) (lf 6125039683181291503624) (lf 106663500726404) (lf 106663500726404)) (lf 136352328261814) (lf 1108016365720617126) (lf 1835104)) (node (node (lf 1466515) (lf 7305631313796454940698) (lf 1466515) (lf 1466515)) (lf 15369674949) (lf 16712130775) (lf 8855473106447699329120)) (node (node (lf 1319071) (lf 999907975907491910) (lf 1319071) (lf 1319071)) (lf 1843407) (lf 3375457) (lf 1130493676758532122)) (node (lf 10994520702001000833058) (lf 190221820510282) (lf 126455380754476) (lf 1130507971483648042))) (node (node (node (lf 13221601413) (lf 8191147077034557440008) (lf 13221601413) (lf 13221601413)) (lf 368669) (lf 15906676941) (lf 7527136375461634375738)) (node (node (lf 12215107730) (lf 7969786163542802956324) (lf 12215107730) (lf 12215107730)) (lf 127008023109831) (lf 2056413) (lf 1103469878763061256)) (node (lf 106113677893777) (lf 14295916691) (lf 3457393) (lf 1103478676466827296)) (node (lf 130304007577741) (lf 123160269275294) (lf 126455380754476) (lf 138000521297968))) (node (node (node (lf 774704907479523460) (lf 7305604284502109274124) (lf 774704907479523460) (lf 774704907479523460)) (lf 35738356162593) (lf 1657386792662138928) (lf 9150666030031676768320)) (node (node (lf 102815008776339) (lf 909828290939273254) (lf 102815008776339) (lf 102815008776339)) (lf 113263389532354) (lf 3244303) (lf 1103503963624030216)) (node (lf 12013854883) (lf 1761367) (lf 8264916049926136627228) (lf 1130500274499485732)) (node (lf 4362477613) (lf 827491) (lf 112163071557696) (lf 1130525565012131902))) (node (node (node (lf 10805715085) (lf 7969714097152671875092) (lf 10805715085) (lf 10805715085)) (lf 13624729795) (lf 2056419) (lf 8855464092651374805076)) (node (node (lf 88521223348365) (lf 101166881767472) (lf 88521223348365) (lf 88521223348365)) (lf 7449731147) (lf 3342661) (lf 134699570495500)) (node (lf 127005875298467) (lf 6510288983) (lf 7527109337371195686940) (lf 134702523793446)) (node (lf 12282388627) (lf 9003074083391570215076) (lf 123159530176596) (lf 134704670769240)))) (node (node (node (node (lf 4630585349) (lf 828752500516749320) (lf 4630585349) (lf 4630585349)) (lf 4228341803) (lf 7584161895) (lf 1867876)) (node (node (lf 5704491029) (lf 8191102054232423186464) (lf 5704491029) (lf 5704491029)) (lf 117111747289221) (lf 16577650871) (lf 136354475212896)) (node (lf 12819095707) (lf 1974477) (lf 3514795) (lf 134702523695130)) (node (lf 102266125508770) (lf 15101305037) (lf 100067101294636) (lf 1130534359763107882))) (node (node (node (lf 7231862348606289805445) (lf 972878683709308936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11732417495893935505438) (lf 1957999) (lf 8486529196882861523002)) (node (node (lf 117659959279762) (lf 972878685588357156) (lf 117659959279762) (lf 117659959279762)) (lf 13356277897) (lf 137455329968348) (lf 1130494775062216712)) (node (lf 1008894837821505680) (lf 48933972254741) (lf 3408249) (lf 1103489671583268896)) (node (lf 1062944631225090188) (lf 53332690018337) (lf 116560447045686) (lf 138001998348358))) (node (node (node (lf 1302673) (lf 7305631306099873546252) (lf 1302673) (lf 1302673)) (lf 106115691323553) (lf 132507124990128) (lf 116561923440716)) (node (node (lf 102265185853586) (lf 1071957877524906022) (lf 102265185853586) (lf 102265185853586)) (lf 1679437) (lf 3522841) (lf 1130534357481406472)) (node (lf 8338730055520019054755) (lf 14564384979) (lf 105563585773596) (lf 1103492970386636836)) (node (lf 106114751766673) (lf 15369789603) (lf 125357211287616) (lf 134703328591940))) (node (node (node (lf 11879456905) (lf 828753600833699860) (lf 11879456905) (lf 11879456905)) (lf 15235375299) (lf 1859763) (lf 126458065109076)) (node (node (lf 990879889489084564) (lf 909831590682116158) (lf 990879889489084564) (lf 990879889489084564)) (lf 1695947) (lf 3391821) (lf 1130491477332590612)) (node (lf 15436529831) (lf 8120901717) (lf 112160655638556) (lf 1130512369261789222)) (node (lf 11437512784544503578662) (lf 61029942616103) (lf 136353669906516) (lf 134706147213416))))))
set_option maxRecDepth 524288 in
private def p17666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61c0c58a270f6d0006091800104aa07440e9877a84ab1e3c0e787dc800328ac08b8123024a12cc12a878f0e9a1f743fe80010f3e06840a781830ed900064b9872d020e0bd402e84d50a96139c270806300be08840a5819703461c440688001072a1fcc16c82df136e25dc37c42559456049412a87870eae0bdc17d89a10fd91d5e3ab879d020e018c02e84d70a7613ec21487ed128e0b743f1826b134d1d5e25981a105fb053c0c1876484ab28ac08382fd13760954511805d09ae14ec27d877d145e061c0c18756944725cc4f54255937625cc12a89eb8e32061c38e49bb85fa28ac4b9810700c6288c38c8a330e36274c02e8429128e0b7426b89bb13d61c92519c973146327f40c1871694470bf45158117020e017426b853b09f609543be8a23072a1d12511c2fd1456041c02e84d70a7613ec12a877d144628be1ca878294470bf4083805d09a6152426584b3138a067450289fd0346060c51186e8938b0e543cd477d80c612cc16682dd002a09ac0d08771134e271a12ac2fd1456041c02e84d90a6213b426b853b09f6134c2a484cb022e048c0318255128e0b6416e82df04d609c44bb8a2f0efa269c37880e513891df63be86eb003e03940244a2f8e62269c3a04255820e28a412a8a2d872a1f4a12ac22104aa08fa515c11700de01c4034874d0e721b9c50289770e6a28a6214874493d709ac29d89ea930f261c02e4a2780c6277a512c18703161eda511c01b01ca011a510c79f13fa1db250fc44f0f71287618f82d88387072c0e187a49437018c17982f70fc61ff450cc40d089d285e21487ec942b074c3cf4769831a064c3b44a1387f60aaa508c3fb02f5283e17e82f4930f136429884ec89d3136c0cb851509d11d5e2598757130e1e4a4edc20713b527f60a789fc941b13ec1544a0b85ba1eb2504c16f140f053c0de44fd89de13f2502c4b3035a0672501c0f7128926d64da805c9403053c0b44985844201744c280d093ff098410e49fd896606ac0cf49fb840a099a4ccc14d133127e60468123016d27de110819687330cc41d683988d2b0eb434a49f5865e0d024f2c9e500b92646222899093e7037c08a810493e306840df49ef805a05124f6c02d129527ae27d82aa899f13a428a84ce93d301e40d981e680af01e40d9805693cf063c39549e58a6213624f1c26f0551278618289df88b6112a264c4c90a0d277628d83c293b712cc12d824a8a23153428845418a8615024ecc9730e41262e4c0898a8a07153428149d788221054187844a93ab04e41334973823a25ca4e9c71b08521c9a4b2c05f00fa25924e8c02f13850ed61da86b4939f0c1422749cd860a01923c5c1930f151bfe01689c28df7023c4b146e18dfe1bec37080e30dc51bee07580e50df51bfe37f871301ce1b9a0b8c12302e1260e02e898309cd272e0c487f093930bfc16e42e785f60bc417382c31361271e3cd89470f31271616c82e705be006c02446bd8302061c35e49c38102010a4e0c2f705f61e0c4a3877e937f02141e7814285cf251c16c82e70de126f63c184030fc113362a584cc93771c643938403128e1c9202bc03500ad26e609c8268934b0c344d249b78212039402e8049136b134c2a484ca936712dc015802d020525de17f897693630bdc17d87e0898b13f402e84c509b926be26b805c935b017415584d7135714ec27d49a9880609bc15749a788060aaa4d2c3690775268e17b82fb0f5a251c3d549a1928e1f8a4b6c96d09662684134820d04952686259811913251c0e021802d005e1c0a4cfc02d0085267617f806492db12cc102896c9337266c364499188ee11bc4c8499b83261f324ccc20502f1265e259815503412656259825b040a092a4c9c20d04a12646158840e931f152c270498d824609324c5c4b5096606f44c4c1c1130f053c0d0498589c2260e2a584d493030464259825f04992596259896481bb12cc06e497f80be079a4bec1230966081c128497b80ea010a4b1c11f12c525e604680b692ef0b9c16c49758056010a295c54d0a5505c610380b682d705ac006817092e712cc4b8c09501bd1c4607080e301ca1c4437c803300ad0bd617c82f512df1fa44a387f28f9f1f3c259896d824609424b5c4b312d3017c1284967829a05e229bc14d02f5131e263853692cb01fc134824c92c712cc06f47cf840e1f3a4b0c0630499257e244829307460d324aec15702b2120a255c485071e12aa264c4c90a8d256e24c8485042212ba4acc153002d13ae2a784ea92af0cbc1a1450f892e12141c584aa8a0314042a7850e92ab1214255450b8a9e142a0f2c1e500c9254e008801307c90d6e249837706b5146e2a085430a35254624383f1097a0d324a7c32d068105460a8814f04552536115814f0335252e03f80429293024405242d584ee0b524a3c30704ee0b724a2c08d014908ae259822a82a705440a9848292870c2416e4941892e0eca49fc07d022e04f249ec07d1277045c09f414580fa010a0a0c14500be0502258c48509610b5618382d492730f3425f43b58da60e5436c43b3876a018c1d9493782360f2c49ac303076d24ce2478381094d24c61d384be925f12941f6892d8a7e14862a6852092570e7c25f492985a20e6a493c317064e0192492c09b01b5248e23e847302f21052490c48f094d247e19a8337002d24761d68331072d) (ReplayFast.packedGroup 6 0x74c2148251934a1f820e9c007047a074c17e825114320bd43d581930fcd0bf6000823e85eb075417a4251847a0c8c51281d30002277c11fc9a50fd1074e18683110fd1001e00181cb021e017426b853b09f613542a58221047a00040a383bb06ae0aa427384e1000a001c0688237032d051e181823c800708f4001801d861200041db831d05b1000e11e800100060bf411f81d3021e08f4000805d09ae14ec27d801d132e1e6c3a0826f060603360008250803b08fc0e9810f047a14cc00e80cd047a051c191c001134a1dfa0a3c00106460c343db40cd83a6043c0668783030e1eb2066c0cd028e1dd2128c3bb06ae0aa20a3c4b30342053c0c68750819b09bc02e84d70a7613ec00084da803b017411e8001096627f4502819d0342068c0a380cd04a200743f04251861a110a00ec4d50a961304269854909961d74378801d04a1033602e84d50a961304269854909961ba400e81830f061bac13780cc8dd313542a584c109a6152426587610dd209bc00d80cd819a011a299c1d3021e017426b853b09f600043cd87710a661d064d287988a67000413784db88060abc1ab8303077508fe11e8003047d0bf64d28764847f1e7c4cb878f047e061c3dc423f8f3e265c3c781831441000e0878311047e265c50c844b0f320b3c17e84fb0a76135c02e81c5000508fe000823f09da136c4d282cf859e1da43cc42cf854e0bcc16744ed838a073c3ba44db800208fc087805d09ae14ec27d82fd134a1dfc191c1870f550bf6000831107760d5c4f182a7059f1da43cd423f8622277a11ec323047e14cc17e823d0fae1d5c3a082ce847b08f408784da847b01a411e44db8ffa07344a387e305f6017426985490996136c3d9897705fe13b437a42fd847e0bf43ce4533864608fc3fe87ed05fa14ca3abc7870eda25b23a0c00109661d5c126453388521e72167c1870f6509461288047059e03360668008847f14cc11f44ed834a13b2299c00105fe0b6428ac32100c913b64cd825089b70004228c2ff0887021c03242538f9e1f72128c01b009508fe19183950fe6283c088800109661d043cd81cd047e094c3e982510886017426a84d90a9614c427384ed041a1fea221c06f00e2271c3a2425380ca021c4d8423f86460e543f987410f360734507811100c208fc02e806f00e21d143d689810fa6088412981ed04c21f02129c3010fc212cc4c887f107fa190a11fc323072a1d043cd8001096608fc3e98251049a1f241068782847f136c28a853309b214c4276830100c21fcc0e68a0f022211bc23c8221048208fc0fe825308861eb412b8745017a050c1e7836a88870c043f080610fe607b4228844307fa1fc24b7c7f308ee11bc259896e8e830e543a0496f883226f432147fb800212cc3c187fb0fa61f2412647fb8f06052c0e681110442065c119823e8e8312cc4cb81a10f06053c3a047c9830e1f0412d87ac86170c2c4b74323860a0c8c225845b0f66064c3fd475784b61f2217ec4b3132e068417e878686470e5400083050896116c19187570f59271e4c087ac93770004182844b08b61edc03289b18f5a1e6c11c84b50966021403d874504ce269e37981bd0b4306942d047b7896a12cc0ce81a100ca053c3db499585520d5c05c432386460b624b7c2d908960c8e19180648f6f01ec0e0478b810a27323b4c30508ee11bc4cb874d882a113a3a0c1830ec10bd62258a1908b61eaa000c117000108f64bb86f48007116c3c94001800601bc03486e712ee00044cb8735047a28a43a6423d800601bc03182f50895000e000897300c608f40018725128e28644d344dd89ba0172001c117000509563fe839512dd000e092800104aa08f43b489970f6e041c09189950442072c02e874109aa152c27084e701a2000c0cb81a3020e017426c853109da095402f89b1047d1da603189df141e1f8c50d87688e8300044cb823d0f6e048c4ca81cb020e017426c853109da1e2c3a087e30ffa251c50b4741932a072c110839512de08fc0958741128e28a24cac7d10fae251c51647b79342271a11ec23d0f1600044cb81230f2e1f743db84290fa51ede00089970f6e041c11e878b0fba1e5c0e6805d00c6265416e499b85be0b6211ec001132e1e2c4cd89a7047a1e6c09289a1872a1e7211ec78b1336269c00089970f6e041c4d0805d09aa152c27382211376065c0d1823c93771e2c00082a7028e11dc237840f02f508f63c5899b134e088400089970f6e041c4d0805d09b214c427682a704aa017c23b846f081e05fc0f381fd04a608f24d8c25303cd269e000899712e6268e4e9872c9343072c50a499b8f6e1e2c0008997020e018c16e89a10f3e074c4cd49a18f6e000408381cb133701744cac4d70a7613ec135801514220aaa3dbc78b05f60be409287fc8f17289c12a476d932a1f2212ac2550eda048c3d2476d80020954031876d13461ee42258a190f560bcc50e87ac8edb00044cb82550f26018c3b687ab128e1eb450c877d88521ee23b6c001132e09543c981cb020e017426b853b09f6018c3db876d055609ac1378a0a8edb018c1fd83fd143d1da64a387ec8ecb26c43f482f30fe51d5e0c987f08e2304943eb45a184ae08842d046f9838607143cb4255800201043b4899b0412259a000c25500021e2c3ba400180c6277c00042f580e2116c39c42558002)) (q (ReplayFast.packedGroup 6 0x1f6a00ec01d126e00740018001008a1b4c3c187ad000e06043b04045800600740228021028a0372022c06d061610a40a3401d80da000c2768267003a01143d6874504ae01cc06781250fd9011600e8125034a0f2200ec00304ce01b4276810f0002007436987ad0fe61d1412b807305a6033c3f68021008a0c0c1db832309ca14c426c82e700b9033e00086d30e8a043c2598a0f00ba18ec26980cf0a92138c09883bf05921faa00ec00300da00740ce81a5004208fc00081110d7108fe276810f0002095c039823f0f1e1afc4e08303076e0c8c4f284e4847f01cc12b810f047e0bdc02e84d30a92138c1da830306460eda1dac10f00e60bdc02e84d70a7613ec000830307760d5c4d289a90da108fe0398257021e000436f8303076e0c8c272853109b20174179823e86470ef403a802b0262038418e8058834b000c010811101b9067620c8021896a12cc4c4819c803b01b41e482fd004201d400e4021800601b41338323096e12d425981bd02020ed40d283c90006099c2768303076e0ef401043b5896a06f425987350dda095c0728555045e15d217ec0010dbe10a4360406d800601b425981a1029e11dc23783b500c6113c22882fd08851146000847708de0bf436243b5896a12cc0ce81a1029e070400683b512f6110e00086bd0d7d0ed600086c500ea2732036c00300da1e0c4e587ac80db01b408b806d024a0f2217ec2c30829069639885a10dd501b6001800100da1b4c3cd822105a605143cd87ad096a12cc0de86f3034a168a169c79b04421eb4133874504ae12cc31d41978f361eb425a84b3134d01b60018197126e110c1da806d028a052e49b80dc80db088400184ed021e0bf40d2806d072a0b4c3c3805d029613a21dac9370769110e49b89a0832f0c1400184b304ce065c3b887750e62088412b82d1072a18dc3c3831d076d065e0018267060a13b41e483b7077a00840cb82210886044400084b30d72095c168831d0c6d110e00183c909da099c18283b7077a008420cc00102221b120cbc00102221b02010c10f096e12d40de8101083208840a5802108861b9c0d2806d032e0b4c4c144438886088425b84b50966095c1688637058e0bba221c00109661ae42d086b08043088400084b30d8a1ce4377808100d603942a981a705a20b4c4db80210e05106608787930dda1cd4072806d04ae04c427282d313c90f26001826701ba044425a84b3037a26841da83950e8e168437a43b5872a1eca0a2c02b02890bf61ca86f4800f00bc0a240038966000c08380070e421c9c38c81cf13c2268c39689fd140a067417b87170dc6068c01182fd009601ac08b871285fb000435a82e1058e1c8a157c02f12950956015894a800f001c00181250586037211ec9a108520952003c003000e1f4c1ca8710800f000c11e8063000e1fcc4de846f08ee106425b811712de0884067879b0b0e2814080423d8006018c00384b3024a03741578147047a0682001c00304a3021c00e40038966000c0d080dd047b01fc06640dd80020ed2066c00d0085012e4da804a8007037400189a3021e1f4c1298796800703343908003047903360668003934a000a06ec0dd13c2268c17e83c9058609420e9c1d3127d0f261e487d304a710a412943c9844225bc11082af076e10a42378477083212cc3c787e910021004168831d0c790c2e1ca87fc85fb03744f0830306020abc3e9822112dd0abe1ca84290ff9094600086d308521b7a0e9c9b30289037606e8937028e1c6a06ec79b13c21e7c17b80010d8201fc38d80dd0e6a074c128805d00d625d437642518f3e0bdc26b853b09f626844d283bb0f320d5c13782fd055d074e1818147938a1e72088c02b12f5037606e81cb03921dea06ec2510f2d000e18880068003000c00084b31326074a001c00301ba2762085c2f105e628643e840dd8222000c00080dd03a6265c0e1830b028e042c11e8309076e25cc1e58712828f251c001800109660f240a387248793000c00089730e3a1cb403882fb00ba135c29d84fb05fe0b74009826b1329051e06f80131391037606e81d3132e25cc0a343238f5a1df43c941d3822225cc00189ea81bb0c1400084b70966074c06e80df011e0194042807b0209074e08880030e3a064c39541c383861be43c941118222074a0a3c003134504460008323132e0f240888146879327844cb83c90966000406f801102f611dc23782a7081d0f2600180010e5a11444e94111822210a422883010fc10c8e000845113c225cc001872d0e3228c44e942fd8f3e100c3b84251839e1dc211ec11312e61ca20e3c3050895051e18283010fd104461808798819b043c08887d680cf078c0324003800208f40018067003b0c0c0324003803a08f40008003134a25f43df4003803a08f40008003134a1f4200ec23d0002051c1db800304a200744b683c9018e0bf200ec251028e000c11e832304a60bec06681c709f614ec26b805d0212007449b81870e610f261e487d486470a9c0a3800685fb24dc39e42f58a762832128c14703a7000422140cd85f60a9c00083bb06ae0334135826f05ba26f415640cd85f603320e3c1c703a21dd2001c00300ce00040a38064803b24dc39c400788ee11bc3a640038006007411e4003847a0004001800704a20b4c0014007854e0bcc4dd87648007000c11e8001000e) (ReplayFast.packedGroup 6 0x11642a784a88f4b049c1db479f921e245421488ee86bb0dc4196835c8f0708dc2cd46c18f061b0444c479d873a08a23cdc49d07b6103a261c07509851e661f180168f2f05540cd47938aa2058c2b4413d810604f40a181e703da1db61d0876c8f1f003c13887288ce70dcc1bb83790ce51e1e1d1814a8f0703ac071885889e30c2c27843f3873e0fca3bfc2250efb11f40a5477b87460ccc0a547758a8a12a20e8c1d100951dc624684a68edb10d425f474587b608f220bc745105d104e20b847108251da63b4889701ce217a3b4c0eb01c6215a3b2c7651016200c07288088ecb1d9440380e710291d9607580e310091d8621882248ebb078413444d789ae01223abc4990422051a3a8c181030620d23a6c18b11211d1e3a388e511c20ff447347478e8e245c1ff89188e8f1004201891a8e8b060441c47418a2e0d6a39ec89f1032062c4544739910e203c0c5887c8e6b061c0c188b48e6310e40e9472d87b6105228bc50b0a2d1cae021800d02f11ca605580a50e4f0e940cb472580c601840a1472380c2113a390c95d02f11c7613f84828e37003405247198ad2027c2fc4717896612fa389c333093e120a180c30105951c461c7895e8e070f5c1f546f9888e1f3a37ac4bd020203fc019805a8de70f6c11246f1893e0daa215c44107b210aa377c43b00aa06f2376c28b0536005a06ec00b01b91bae0ba88dc8da7027c36946e9892a051a373c2fd06811b8e168891c8dc30e340cb46df873a0e0c27b46dd90de039442546d987ae0fb2249c42709490e5e16883968403124c10046d3865a0dcc1a146d185a210ba364c4bd02011b1626a81be8d83039c43046bf898a0aa235ec15502f51ae601b805a8d6b056c0ae84828d6324741ba863d875a14662888519078518ee043832a8c6f064c46e4625839e044c4d745a180f206b402d4577823201922bac14f033d15661eb892e8aab24b4252455388ae153e26385448a9b00e4055454b807a005a2a4c3e10a87127424142ab85f60ff415540bf823a025405f453b80f2016a29cc24303e6042a299c3a700aa0412298c531084e108c30e45318c4a109430d452f87e209a2294c39d032d02b624c8146815302b400580a88a4f11bc25f452388fa089228fc477097d01ee03d805a8a3b2554238823c88cb140c29083eb08ca0d02286c487097d141e14b84ff8666067227dc297034913de199822889eb0a740e144f382720992277c519078113b614b895089d30f7c00b44e7825e0f12272c3df07ba005a271c1e104cd13862a0852c89bf0f5c217439b865e0e6a26dc00b02d1136601b805889af133427c44d5890e05ba269c3a10209132e1cf80db00160162261c02b00b1112622d83050891130621d82ee895f047405b44ad811e045407780d888bb0f9424144518746110e24484be88670e9425f427b822203f213cc27b04f2120a20cc1cb13090bae17580f900b10fe6091806487ef00e44a243f588ba12fa1f9c433097d0346110810f01a10916122806487e3049c12843c9870a0ccc4af43bd84da0aa21dac123139903ee03d80fb05d601621d7c485097d085e242821686ab00bc021430186020ae213ac085027d09ce13a827309050d4e05c8351893e083a1a7c5430a190d362a684fe864713cc26f430b8a3e147217ec51f0a0d0b9e29c852e85a714e429442cf8a72148a137c54f0a4d094e27784f68483152c27a40098986002211fc039129108f624383f2844f12cc113422989120d3a112c48707e1074e24383f88393121c1fa41c3890e0fda0d2c48906a906762448350832f12241a6414b89120d4a0a3c4850959051624284ae826312cc114410b8966089200cc2cd0031042624a89548003000436f40cd80021b62035c0010db9017608b8978808b0ebc4c38240803325cc084807f0032033402e401982120444001812304a20114001898100321cd421489e10f9d00660018109024601fc03282f1072a0b443c3879d0dea072403589b70032010a084c01d13b6000a06ec0130549017625981a0803b0004364400392e6007400180010d6a274438e89e70e2d000e00e8003132e01164f089a2803b011406e81d301ba000c022807d003a098c021800d00b903760a5804480bb08240bc401d808a000c4cb84b50106052c003801d010607ac02e800d02f62644067c11700c901b600a82a480bb020c02140458006265c067806d0fa61e5c12987a50e7a01cc08489970386011408587d104de017426b853b09f60c14509844e80db033c1338003132e000403686d30e8a04440cb406d8006033c13380dd02620514133899703861e7c4cb87930e6a095c1ca879d060601cc17b810f00ba134c2a484e3028e0c8c03641478f261cd412b84b702021bb4072857c8263000c067826701ba043c4cb81c3008a0c1422783fb0262051611089c3096e12d4259802d005626cc01886e105de0b442bb41318f261cd4167879900e604c206ec997000212cc36086c50d72037411082fd04ae0c4422582d1063e18da067c0cf024a0942098c26f1359033e0678003132e1e6c3a280010da612dc25a8255055e1bcc08081bf0ec203940d38558819f000c4f080dd00fe265c23b846f047a0a9c20780cd02f501161878a18803b25d40df40038006007438c871d03121caa00ec01d000601143bd406d824a0eda022c7a50312))) (q (q (ReplayFast.packedGroup 6 0x20de0fa88369067285c419483783ee005a416c837119a064c41648378312062c41b4a17831a06044144a158962191e24c82128b67191c2d94a13908223dc0c388dc8677127c19d81f7090528461d2891f002e02841144a0f8de2127c240820e9067232439a8832941b00ec05540918122024c241464d8c9a23240c5883289830e9c2604a0b843a083a502c08f020127f60278100937b270c252464d8312064c4144649874212fa2d9c5b30c91191e1bf83790c8d16ce1b9864c8b570dfc1bc85aa887b16bc1b985b285cf10f41738489137927de0ca82cd085d27ae02f824e887b0c9409842e782620c94259813107420b9c23684bf087a0b7c4f542e78c0204c417389eb863a17ca4f3c00d0156134a4efc49d082126f609883a1096626f44ef49e58426051a4efc43d097d24fe24c893e938b125449f49bd863a04c2167c3a5045104c616781310c3d26861ba866887db16742e2848f07d9264e14480168f33126c24183e187c21e62167c2cf0c2d2476146814a859f24741c0859d07ae24740b18425059d24860b1899287db0f5c49042cf859e0fb2497c37506f616aa27bc38509ed2486212892e923b247431447759242151c18584e6859f0b3c3ba4993884a24b6251892d0db125460f989930f7d2476287897712a202fc05d801103f6264228cc1630b3914561bb8519123914162208622880b0f64248844102ea10121a0c3130a290b8e16882e286470c8c2ef42e785a20a0c4fa83410a0a032c17384df0455253613c82b88f6f03fc080852d806602aa215c48b0a5a10aa3a0c42703ba153a1a7c09901750cbe3a083c08263185c4d0813112ee1edc4a8850f10be180419785f30c1a1714168834e86130c2416c493383b21162473c3390905227e21381d90a9d15060658928869f0d3c48e4513939200dc081435b86620eb41ad4205840a042a284c2d108551386127822687370a6c0e441ef86120b5a098c1310c5105ce1ed89de8263268430b8977129a0dec28485f305a2189c277860d09c2188c159849b02620f6c20a85130f2e150429c889e82630dec270862309360acc1cd80cb138a24642e2848f082a05cc3cb889f045604c429e81ef11cd142621889bd0b8a1424065839b0a261504499494d8f6e1802284c431129a14240fc81fb0dd9274e24d89d2937b26f429c49e187b607224efc2b310ad276e218874493b310c40e949d3856610521cdc39b13970b442f949c981fe040c03b805a92530cbc494494d938a253411e4543890e0f6c2a14947928e0daa4e3c1f90215271623f83df1321270e24586229383163c11985d8937b05740cd49bb9362042a4dbc48f091618ca3dbc2970f6d10b61ec844108592006247848d0b811ede40083a50f6d217e1d6860c90030e944d3885f134218a43018627084e2002301c38106f2180a400c6290c2e200429f85110be61b8e371860c936b01e40f549b3844e26c60fc81fb002d018603081ea935b03fc0818077028526a616884ee85df272417747b986660e943dc47b7871e1eda277c3ad09de24724d3c3330f71269609b8266868f11cc1a3895491530e9423e83df07ba22a40a54509844a14240e9485f874a10c442f4839886e20e24d1c437053a08924d0c487096610dc498434f8a260d3c1ad499b893a0f8c24149978b3a08dc2b84995870a18324c9c797021526460cd822a931310d438b47838f0615ba4a2c92d09451b9e21886f28aab155438145258dce149248bc9171289261e2598930930b0654115498385061192497c163125d25ee18f85f292ef167411985e692eb119c234840e92e70c7c4b7c2ff05b125b62c782370ac51cae03f872a89bf065426f42fd85fa14924a8c1f30a72090c24c82110f2e083a4a4c2370ab5184620983e302f109be137853c89d30dec30842a183a608f415084e88a1311fc4a64497892e2552191c2330b2903262848323019125162a882330abd24fe1c889548e3b09f438e468786e20dec343491b810e079a48bc235122d24660f98243044d245e11b858c868b00d402c42fd85fa0d12473c23909d607fa472c6ed04492386141894e85cb0e8c17282ff032e0cd416e48a98142005a44fc9330b892266031824e912f023c0524891845a173a296c52d0a82124a443c21d0eb12186009800f0155217e259850c90b30bf4292427f85ba09fc138822482bb05740a7823c89c3122c270842a90af126c207484b88fa11c41b54839852a1bca277c51109dd20d608e809501b520be14086f28bcb15bc11a85e4903314fc2544815810e07b2407c01703f6140619d848286830cbc1cd85010681202e01e816e9013003c0b7480783be070228dc3c50a3612a2402c22d0ba9200e220867e9003128c246860c8ffb15c411a85e68ff70a843f9c16703851fc608a80648fdb159c11a85dc8fd714fc25147e98bbe08d42b447e78ac608d42ec47e38582104a3f0c5d1046215b23eec48f0b891f6e09f8266883310643ebc235045a15723eac2150f8510662af82310b8d043e08784188d8b12e436246eb88421baa3e9c47f044d0d76246835c8e27122438944cb8742132a3e8c1cb13ed1b861ce86e08f9f045c05c47c980fe07aa257c095095d0bae03b82ea81f700cc07d47bf83e6083a3dcc385032d1ede0cb87b388e625523d6c011001605ba3d5c14d02f9138627084a68a9f) (ReplayFast.packedGroup 6 0x11fc238820e80af01e401a805b1262015a319c08f148509ce0a68272806300c40214631844e0682205c407081518560a781ab0335171e0d581ea8b5f021c4e640cf8106033a2d5c0971431163e35a81a08a97072c4d7427384e6152a1b7c125017104f608c813c85ef08bc11985c685571954321823b0c6507463188653047619020e6c5ab0b5d041e2a8809f0b1d01b613682aa803f01b400f81e10592209a036c61503c201b4244802d090a087433787c3064a0dba036c01f03c2209a00fc851003d012e01e82a4803f078430a801f00961214244821d0a9a19bc06288410f85007e0f0801f00de01a439789e90dc9012e0f08485110d007e0f0806d03a21cbc39f89e90356007c362873308b61d2c0e686e50e7e116c3a581a3063e0c6416d80670e86041c17b82e10095074622d846908ce07840e88411081e0b0437b814d09aa00e4060866e8def031c3b141d183a214dc0bd86bd002a1d4c22d876b063e0b6c214875e83a3116c036874f035607844f486c503460c7c18c82d700ce041c3b787df0ffe1bdc3f78789003e0b8417b81d08edf1dbc0c5878c8edf062c3b784290f0101b622d848708d2119c18f82bb081e01b40bd880b0e9f1d9c0c5874e80db121c244800d00d921460f08485043a06443e54841822e26fa3eac4850fa919be242821d0e11185630a84870f5a12140f0821d0f9606443ac436f86de182a30ac00b03c60784420436f890a122430a836f06ea17fa30ac4850c2a19ba420c043104d18561b88614904f121410e86c68d8b005400786c4903f061446088dd030621020c2c8270316061440f4827915a0644414481d8456047c085464d8c9a284a40dc09f0ae1204e0c2818b10491ce639c881b1026061c442481b90de06244064417882e209c42e881b082e209c42e881c904f105c0c78191030a209a40dc189103502ae01d808d01550d0e15d8224865b0cb41b883428d831b044284523852e148c370487d852e269a27dc39d071a13ea437c18b032621f2433c43b1261216e23a847f081d1b7636e886681cf216c44980e710dd21760c58193032222aa426c0e710b91da63b4884c854310dc1504a51886e0892527c435075d25164a287028a1b10e428647f388720a8c3f94a4d837e233e03c80588cfb121c33ac4390e2d0c3e18780ce8c3b08d42b2460b8c16030c3a4860b0c3a0dfc1c0866f022e249a337c4890bed187606280c3090a122430e86750cde17fa33ac09d0cf9187633a861c8cfb121433e821d0f9519f609c84d302221ada33bc13907a119d6242837f013e15ba337c48506fa1852334c3810cdd187624284890bfd182e30e860b090a1224334866a8c1712141bf860a8c3b0db424384850c3a106c21286750a62119c23482b3081e11ac5264675890a188230ec487090a18741b6837f090e11a42338485091211ac33e86790842109c33a88cf149e19da33ec46908ce1214244846b08361094211867d0d020acc527c40f149b0dac0928311144b0ca403248cf890e122415986748cd3121c24484250cd110ce244843288cb11943f548b9887208f2458c07d027d111622280169047048451241ff82ea07fa20bc8b1082e208a458c8b1030e060c45c48b1916206344674943874a250a03ac02b00e923f636f839d070622d601d8196872f0cc41cb4877891e124a43ac43703a521b61d2814a90ab03ac071885490d723f420088d0830321a446088f703022372434c869031e06144644869916a0624456484f87460692426c869109d1a9e353884c90a3214443680e510ed21a643a80e510d51a9e43480e510e11a8e35386a28d53058c30e46a78842109421386a08d471aa4353841f0d451aa620d84230d51292e1ce84429493049405e44d184a61342523c02f02de05a449ac4390449050e03e81170285160e09289348ae715cc0ba8582944705540bc49ad935a03fe08b80fe8c9f0254511402d805a02aa2bec12b0c9e04b42be412b825e04ac2c241ef84e207ba522c4350375251e04680ba8b6b048c05e43c3875a0f0a264c94f09921dc22d7c5af06fa16d22d5c38106fe16b221ec5ab0879250e48f81969217250c4a3440388060ffc4854a4381ea036a520c95d02f9278e17c83bc85e70bcc4f14a3f852e10e437941ff83e207fa51ec2970ec128ee21a81e108bd1df621c877d038528e62188a37852e1bca260c05509811fee21d87fa89eb10dc27a4a2f887228ba3e7c08d0f9d1e3e13e878e804f009c13683e9067e0a1a51aca29026123360ef8064900f0e341e8404f809e201a42bc0630895111641b88cc856f0adc222885680eb01d402d429187ba0a441124a339302000a205c40b0905134e09c84d29463127420a4a2f87be059411e415d82ba068232cc1050202023c2a646358c6a196216cc2d9000528b61ef8a269457005c06a89b291cf127c473465b8702196a477c22d0b1521964608865034e23ba514c4b30c91140624d8500944f10c411e4a25824e089a1dcc3030771288e08e80b892c700f411244db8022136a37dc101020a258c04786fb0076000c138801694430b6c1ee82710385287e117859c943b07840e04963802a004406f896300c6286e16e8002900b083c09180b88c8b20142f346358c8a08ec31a4833893a20dc24147359066207c39a88ac943302642414a1780be0932466c49f0a01)) (q (ReplayFast.packedGroup 6 0x24c50643118e8a12f44f083d105760c423ccc17713911b76121821c8d2f07240e9847d0f3119ee21384210d2e0dec33d465b8872196a360ca510d821b723aec05f03d51b0604680b902461b02151c3a90e2d015e19280568297002c151875d0522121c112847d08ee11c40a547f18c9e27323e0c6ed09ca08923b7c2490d0d1c6e06a868080af015c21086228d830f7c2e4c17b0c810d9e2ed822d0b91006600c87c080af289421886f3093a276c15f83db0e36121c25086c100ae087400e854306ce201404c827280af10c4379828b05360c644ed8a39090e0ca403282470266286c13384e300ae136c500854d0a72254a360ca2508621bcc24e89db057e28e438d84a10d82087400e83670726199c3b746c1944a10c4379829b0632276c24e8a3909420c7c38d832900ca136412387f102d21b04075874f0ccd1fc62188a3b03c228bc3f8863103791b0621886f30652136451c80a90536276c24e816901d61cb415982bd0c9e24ec3608570857f0afc203872c94ab0d140de4a53893e0ccc50e475d83a608f415184e48e7f20fc44580c1114502163ae8a3b010a1cfa1b3c3db093a121c2a1833b04e60d9a523c38511451a4e1448a10839f109421081ce8af715ec21283810d2515ee253854706161094349857b078905b600a800f02d91fc6182845b06521fc413345b78b6e08bc3214619884a108430c469388421a4a522c0b50d0d290e09889e8944b109430f4a1d8912120c25b822893430c941d9468786322892336c687084a26843364687884a1a1a50cc24900c9284e02982ee837f04440df499b8376266c0de497f803e25fa4fec0b3014922d645a822893e712f422f436788fa0d9c518414b88ca052a4f4c8351231278e327822693bf05dc51849dd814218e24e6c08d0d81272624e8411146222c6158844a900b22c440249bf848e01923ccc4bd032d0ce619c87988dbf0e7436f4813850214a61c185288dbf1b7c1c188128a5f086429749b580aa0e9c080452f827214bc33b423b847604c2497c3750a49238e1998798904f06840de4819822e02f2405c9f3020501e60dd81bf00f207b23f5c15310151dc625789ac8a4b0eb43b84463840e16d21d7c43b075d0fae141843308c2118c29283ea8fa3260c3f5428d86fe0a32267c43b00aa06fa146c9831031069e14688268047008c0d38149008e133c3e8413d84be04f2461c17713bd221e04680b88b5716ac05c4845918621140c188e28cd7016444342fd86fe027c17e441d883a122c278c4410aa5132602a866a84b313c412c437186e21322429c39311451dfe1a58a0c8e4306344154137826e27f223dc47f08ea11ec240872108291b7621b829d07461dfa2d8c09b139116b61d281a489db11c4239838f09d90cb604f832c81d70f7c0a6823c81cf24bc2d883710b59038e36e80e701d6038c42945b990be185a142c4270509075e0eb81dd0b7118e648f814a888b239c2224409844218e2203c537058e05342048407148d10262048967005e26d429b44098a6e0b1c0a68409148d26d60a6879b02dd266e01a816e8adf08c42b74995922a100c46e49878c1a0dc43004971849626c427049598246045c132897e92a722cc07e468188721a0451786ec85fb0a0c17e875e91cb11d423f8410909f015421d82ee90370cdc05246fb86f6255a340c68104491a6e40d86008d0313940b381d28cb728bc4724529866614a22ffc56f013e17fa328c37f0cb518fe34d837d0d0115ee097812d0af5073e31f822d0ca1072e0e781cb118d0216042884e89df0e9427743e789661bea173c3e705cd18de0c38636926306b44da491d87462472480c1e1148923f61ac89e28a0f0e1428348e9886a2872470c33311f922ce08e8970916307dc50c48ab83ea266a03bc07709b1119601c895888670a0c1bd8464847710d421941f1847607c2248c43b130d07fe24881fe912705ec29b83df04791dc64ee8770910f10d40f087ef143921d624a872d12ce1d12188c3db0622103a100c17702bd07c60f882008a5f14bc279486f906a089a42ec43b0865154e2a984a490b30acc24d833306d519de1d086768c8f12c4323895490a310ec38b484f860a15da356c28311c221641f546ab8d561104356435386a602da420c325072520c614a8760904f0e8c0cb481380ba0f42202c41f080913461258900850b077447b4025804a0a1426880488fdf05ac0b78435140d0c46188844a8f1b0c44227478186c2292238dc47f03ee07d437687608d6319a41f289530e35169614a88748b0308dc11a85a48aff15ac04f85fa8a2b023c06d44ef8afe13bc28a83850d21145627783870c1913be1d185f3073a15fc27782d1071e1a7c1d6812d0a2915fe2c082d10afd16061ce861709de265409686b08aff0e8c2f944ef873a0e8c2bf82d10b0a0db41c284ef0b011dbe2be814111450bee03682fb09891dae3b588e9118a060c424476b902620c40c888b28ebf0a0c1f5429f853e1e1a1cdc3db07351d3e159872c8cd710ec0e046698026003c05246678ce619ac1bf83810ccd13a627486688d130eb428a466b8ce61a24339837d0cd51d2e09f808304c51a3e1d6868e8e870454458473f83c2098a399c293109d1bde21c81c28dcb035411581b101f91b1611985b08cdf0dc4470452788ce149a32ac22f0b95194e25984328c83) (q (ReplayFast.packedGroup 6 0x128c29f852102c610d42e681410abe17740968a46865b006424784a30a7e178c2ed85030afa157c19685d88afb006424784a30a7e1484381828102c610d42f585e30bb615f449785dc8bc7006424784a30a7e14840b184a10436178c2ef848f094614fc29081630a560f5c36c870302c20a0421084330baf0e242c6c7d50f8a1db2219c7030502123c3dc85dd0bae10cc2ec41638bbe1b640b1858c8bc7123c2f185df086a0064251853f0a56140c29087030af60a042f585db0bae19bc2ec45eb949611e437045e38032128410d83450ba30e9423d45cd94960e0c3e245b1891e128c29f8521074a269c2ccc2810e06187a2c0c0bb017e16d404b80110c6115ee49683d7128a0584140842086cf14ac00c892d07ae25144c18161050217ac21082e706cd03fe05e80bf128e03fa2bcc0bd128e045c39f455d874a19f22a8c8ef122d0fae1bd83ea854314bc1504349816a1b7a049c349012514ee1f188c287cf12dc1f3452f87ba2892292c335123913be259880e89a3004c3c744cf83f61b9223dc9470ee1110e191842f85ce0bda210c4cf13ee1302209c5810af1102e007805300760bba1a2c3931225006600c84270c4d0cde09c83a1140a134a048c4bd096a120c04885b085230e342974287871a052a129c1310b31092e4c2842e8477184c304812f0a49073e2f1822d0ba105be0d9853a829702ec4a383370f3903f61c2885881cf29742a8822f0ab900260048253050d02c60e3817280b32154209824f1446042a01fc3790c11006601f80e7063200642278a3a803300fc07e801911520c940e784b3047500660738057094229642508057042a0c6418f803f01fa122407380590f56052c0b7806712de00641fa81cf0d020abc05880fd052e039c21a8291007e13bc180416f8296015c250821500b200fc3d5816e8297016418c803f01ce052c26886810c31055e1c284fe8297039c18f832900ae00fc18c80fd086a2954227819913e6055c14b814b10fa251c31c4157807e186202cc0fd00b2054614b89d880b3015c01f89b7064a15ea01fc31f01ce03f402b84a1007e01641d2815112de086400180850495054621a844280b300fc194831f01fa039c21a8a3700b207840a8800d0cd5016601f831f01fa039c21a8a3700ae128410a8a5f0496016422d890702ae234420982c3031620f20abca2302f223b400a82db085223fa02cc05701ce03f421a8a370942085418f832902ae01620d2c299007206920abc345086a29543f78a23005e193202cc057007e039c12580fd086a28dc52f84a1042a23c40c788bc807f0c9407e84b30476039c18c80fd00ae016422d85cd00ce21540ab82c105760b0c472881d14d206b40cc803f123e251c0ce403f928e00fa02cc435146e1a1c42d80590f5a02ea02cc43506520c7c0e08059001602ea0c4c0a5002e0a2431c416f80ae092c21082ab11a2062447841198026002c51589eb0231055e511817902ae207207ec0e700ae128452c80e701fa015c2508215081605bc18c844e82df039c18c80fd0d0205bc02b84a1042a102c517817d08f61914268c1fb14d111ee4ec82c7103d0466009800b14ca03540fd8971045604640d88100881727d45178487086a015c1ed86e713b60d0c163847b1246134422d840b0c99134602b8a5681fb039c02b84a114b203f430c416f81ce10d422f40fd8942015c10a8319064a039c07e806708b61734336816f12ce1f8c4728a6909a1173624d82b30b9905be2508057042a191442a82c1058620fc0c888be81fb0ca418c80e7109a019443480fd0c8905460d0899a81fb10d40698151133605bc0d88039022e03f2434c4a100ae0854073843510d1216e159885a90d306ec5118868911722442f0484d86520c64073884d14c61ff2426c84d14ce0c9402b84a1043619b41c98425111529a603381ab1039222e05487191115299e02b80e709422962532c013001626cc06b806494c71a04009800b145e10d40f0831f00b206f40d08065048a035c4d9484d81ce213402b84a104321a040058a1f008628bc0be80b100ce193250fca2f112b05e43a7484d81ce186402b84a1043202141598065109a216e42d888988da11ea42dc123095e089a42ac85b0826288c40e484d80ae128410c80a914be092c44484250e31134602b8a5f09a11a9e3538855109a2252454c431074a28f414b814b1151039e19280e68cff0dfc33f49f588ee0074163876081cf039c21089cc81cf0c9407348ef82620bda2caca1f0ba9039e4cb813101ce28e42ca40e7864a039a315c62f06f618aa073c9970262015c47784310dce276c140829b02d203ac3a789f501ce298611785d493eb2004253853f0a0627d430048ef932e04c42ca461192ce104a2e6c45b0c22103a2cac4250b9a08bc2ca42f785ee23bc2c64a5f80ae10940e84a5d846e08c42c5474f89361d3a52aca550375114621d845093470f6c4d145998b32296e11785d08dbf0ec436f48e38912238a2b6c599046e15b252bc96714ad296610c808494af0aec2094a51827204c21b7c08d06dd28961478a50814f02440534a01806a00e408248e7802e139447349cd8b2e08bc11b85cf026215aa338c37f070219c24e4c327133d015e21380570c4d1e663cc816891631274396c72d11621042402c09910651e661ed87988623278416283108127) (ReplayFast.packedGroup 6 0x28d42ca43d38862121c3248477144d0dc632a859284970ca426c89d88277016409d832913b2136447489968277189c09d855b0b7a126c16884a70856170a09dc13b091e0dc4137824b13c215aa125c019094a14fc2958511046208dc4f085ef0b9e165c37b83d308fe24a416880cb0495129e21c874486e304ec137857105020dc411b86230e8a10e40588590827704ec4b6826f08721d142fd449b846e162209dc2970e6204ec14b8151094e278424d44a79292162224dc56d04de27321ddc127077504ee14b838d0d2d01de21c84870e2e01dc09a813b04ba1bdc26587d28907120c2b3437f86fe25b2241c2370b2511ee090806488bb126c27740798d7a01e2221c49f0906081c001443d83420d9a21ac26f0b3d081635e820485fb0bf41bf84610fa110ce08882af037907660d789d483af075c32b81d703b1054e0a9845c82df00d40b744058cc60df432e41d983b2169a137c87704de1012217c5b5017a045c271441383b2154a200c31d05b50ff61d3884e87e7066c40e43e1894e19ec25243c582162074127405b9016016c02f80de86f7200c34142e785ce1a621b3ca4d037500fe21e803f0b650ce61d9833886bb1aac37c435b88821a9219cc2d312210b9e1d6868c85a71a7c1d68690856b0ad444440e381c61d92143c5010672005a071c0e303061a9a142c28507fe1004486428591aa0ff446f427b84b6066c085427584ea1d444108187116d09d64658721115d08d649c827484671a3c34e41f98882161a0f8c51706b5076e48688df080224520e7c54907c220ca0a5c48b09d104ae1bd83c481d303a4494411983f20664115881d0a29016602c85c4807f076c01f405980b20dfc0958119138104ae08c805906f20e040e7812b03e20e7443e814a83e31b1414b87b9046a08cc2ab412b839e01641c0837902320a1409583a50825073e2478019094a14fc29081cf03e2052e02c836d0296073e2a88119839e01641bf87e704f601641bc81cf02320a1c153c4390a450a1e2478019094a14fc290861d0a520a0438187e8823309ec02c837902320a161ce887d0bb5046613d805906f20064247811884f701641c087ed039f01640e7822d86fe18020e7c05906da0e940e7821b052e13ec37080a308fa250c0b286f6843721f430141cf803201641d281cf091e129429f852106da052c0f8c5990a51073e1c0848f094a14fc290836d0c060ccc0cb82810e06183a095c87d0c9504662ef85db1026155202cc5c500b2245c2f3822d00b204ac00c8439091e128c2a284c705a6128410d81dd080a08d422b843f0ad61bcc3a28913057a184202cc1190942086c2f3822d00b207a414240598bce08b40e7812b0032123c2518545098e0b4c0ee840508ae10fc00c848f094614f428584eb0c46287c300860d03e217541ae82a7111201620e7c1190942086c2f381cf045a077413d81e9071a23d213dc019091e128c095822d0a8a0b4c202823b947e188a116c1190c4d073e2f38741025604642a884390ca6073a095c7fd0c3e006424784a30a7e14ac095842f0af6006424786010fa217ca095c019091e128c095853f0a421c0c0b1c2810a520a1a095c4a10032086c0b18141025615e405481410bba157c09685d9013e21ca095c1630476128410d81410256291c116423b8282128410d855f0bba04b411888a3070a0d9c2ed416382c6046400c855104761d0400c848f094614fc29585fd0c361f442bd85f0847716c43a0823a82c700641738019091e128c29f852102c614ac13d85df0af610ca173c4a104360e94489838508f50466192811900320b9c48b84a1043605044538913086a110c09583f2888728e450f839287e7128410d83f282330b9c21884870942086c00c811914520bdc24387cd0ed90cb605180a109c904662a8801905ce128410d8119065a110c21a84a112260e4c50f87ab0dd62242221c4a105ce0cb400c821b086a006417384a10436244c1c98a1f07e71eac37585e0865b0e940a88681052e28bc0b389dc8233006424784a30a7e140c17384a1043615742218119074e0cb41f9809d12ad110e250801904360b9c21ac913058a2762196c5e905a20cb21f9c16702ca1a0400984cf14561c941948576865b25cc487411982ca1a0406a81fb0232018c27042e78c3e0cb400c84a104360b9c21a84430942123c2be82350fae1f9c25987d10ac20e243ea83f28afb086c0a085798256229a221c019091e128c29f85210e060a0429481410256291a21ac443065a10d417384a10436175c00c848f094614fc295857b0eea17dc3e885ec886b0b9c00c848f094614fc290870305021ee2173c019091e128c29f85210db20cb41738579086a08d43c944358032123c251853f0a421b640b084a1043615f400c82350fae1f9c21a84b30fa20fcc2b0457d828204ac4294579891208b41ce87d71312245a116c4a104360504116812b0c3a0d9e05d80bf0b6a292404b8227114a0eb42e542e7865a006424784a30a7a13ac29f857d06ce09ec2bc82e70b1515e6250821b1082163221ac435003e16040dd427b89420e4c13d436786ce17d213dc4a1043615e405f8947028609ea2bec019091e128c29f85210e060a042e8857d085d162e0f889210b1515f621a85ea865b0064250821b0bc6177c196857d0152157c2ec85cd813e22322bec019091e))))) (q (q (q (ReplayFast.packedGroup 6 0x299211bc08700ca0c6c0f5421b83e6073a102c05109f50806031844e83f3090c3df41a78d26250a0b1c95f10361cca095c05901db00640b1831d02c607e414980ed040204cc0b181a7025614fc29584c1059a0bfc46684df0ddd08060b180ed03f2069c02a820107ce2172100c0ed03f2058c0d384c105ca0b24035885c83f303b40b181f902660d02095c4a9094a123c09541f981da058c0d3853300aa0e9c080808f0876218450682ee83b3215c2d741a7834e133c07641a7863a058e0b1804c832b0054404412b8c5e18ac1ba83c90c5903b600c819501da0e8c244899710a201da076c1a70c2e18042b887dd094a14fc2a3850306161bec076812a834f065403b839f096612844cb843b097e02a434d81a680ef01dc2b841a784321c220cac0190296058e0b087dd0ab1024e04989f0829701343fe413d930204f209dc3e3040104d619a81a6822b13b4255410787660c744b78003062e0eea073c29d0d81013601f861f0be6109402680e70c2e0fac3008381095214fc2a3852106160f0438182810f7216e2073c04d007e187c21285f3074204e41928627051a1804073848d0c1a0d2449340e7884a155424982810a7e14a4288860d100e0eac1cb40918ca6090c0ec8538809b00fc30f84250ae2013430b8381025a146a026c5f30ae200fc02680770c3e10942b882fd0c020e742448717012214e40d7838d0269024621287dd02c6155203bc2310ba901362ce804d0b2a08dc0988570809b01dc2ce804d00ae01e42908535064a24cc31340798a32015c36c4077807e0fb430f405b8e2e1752026c61f007f016c253805b09c2016c3a2839b13c2013425089db027600640f4821d11ee01dc058803e80ef128410e849d07b6244c15e8a3102ee024448b405b80ee01e402d82970475016e03c805b0276128434080e70166199a073c05b00f21a04026813b0032128410e80b3068901e602d804d0aa1016e026813b0942045407380790dee0f7c10e805a80f3039c08a804d0942041c09d829b1172139445c8439043a01e432080af0499039e073811580ee0e8402684870cea25da083c3d300ed039e02682f68157197c4a78660812700cc21e4077809a1ff202dc17b131a1902026c13b009a01dc1ed89e107361d1445c80ab0262016a048c28b090e20dc04886ec80b712f425a828b093a0f6c2438833106e024c048805b0a2502ae24e89db02720c4203bc077052e01340e4847d065a21b203bc04d003202ac129807703aa136408380ab04a601dc0ea801909521514263814a80ef02ac09d80e7048601da073c04d015610e408a80e703c2075400c810701ce02ac00c81e10952151426381d5029711643134115890e10ac32440e7809a02ac21c81bb0382014425089d50d7a044409d80e70726199c13a40e781ce10e411e80b30435039e0cc8a2b05220f7437b40ab827602ac123804d124e133a055c0e7009a04ec0558515099d02ae24384310652276428b8a350d7209840558952820f052c27484f10ce1039e02689d5099d013609d804d0486041c1ed88b901cd041e08382970e621402083c04d022a075409d82430032041c20e81f8820f013408a825b0276090c00c8431049607840ae8106822b04ec026824301ce01de21c850a809b013414b813b00ee1cc427780e680ef013414b8731009a054403b813b0eba039c0f9891904f6004406d4077827627a40268297090e039c21c81bb0dee11f423b84710b1d013603b84a1009a04544ed80b10ccd0456026811500ee0dfc0ca81d5040a10720cac14b07c214fc29584390ce213a40dd819508590456026824b11d20dfa026c13b09960454151804c8987127c4f142a383aa006403b84a90a8a131c09d84c30872121c1518522840b10e424382a2809b098c00c813b00ee04542618439038212841028393117202cc05a84e5009a1f6a261c4a90a7e14ac07385390ada065421689cc840b081421c81c10376130c35e8274840b01dc09d80e703e6246410282750e86099a08ac13b090e10c4513824b145a145c23f88e901ce09ec08a452388b21f8228bca27145a172203bc13b0a2e01da265c3db1172132a20ec7e1083a19fa083c0a910ca041a28bc247124d07e64e184a30a8a1f842638457088215040fc40778a2e10e403b874503c2075429187e1083a154e2c385418462190a291c13b0a3f07cc437451780ee0c9428ac75d124d01de09d8501087201dc285c15d0375041e083888c8a03132c09d4135873a090c48c8267026a24943ce88b5112d01de21c81c10486098c03b826689f70e9400580a3101513be25981f30486254427784710e2513be0f9824313c5132e4f480e6840307d41004235890e147c11e41158966090c48c8267022a08d2215ca21000504ee09d85c485230a6c1458a2a84a7276c24d423b874a1bdc196877c843710e41ef84e500a227c209dc42b099604ec313826f047504ee265813b0522094c1d2821a89c30a5c4f04253827610ac265829104a609bc14b89e1113e165a148c13b00b2128414844cb8856132c21c87450c4e09bc31144d98872121c32484771171132e09d84cb099f04c42ca44cb8276016400c84cb00b204e424784a50a7e14442f98601064e150437a44cb8272121c32484771442070c00183e712d61ae2215c9db00b210ac24dc9cf147510ae09d8431090e) (ReplayFast.packedGroup 6 0x9601289d1010200c439881eb030100964e8850f090e276451389db053611f423b847109ca02cc5208219008601fc0c0400980b208540044023821608ba004c6210c6a002200dc40303b500264358904800b001444e80231052002446c80c510fe01740468117046a009418b801b004e03bc50c80d8804f001444e80231052002401283cb11b62364062887f11360e5446b84d10801006e002889d004a0f2c46d831d00350096002889d004620a400488d9018a21fc11a8117027e03bc44d899d11ae24dc1ca88da8037008c414800911b2031443f87cf00ba023408b8353141e0a5416a889b072a235a004c005113a08d41e7893b00460b0416280250012116c3264009863e234c46a88dd01c2002443180231052006c03488df00da13e42668049008e0b840d1818511ae0f4c0b682da804b0b1446982c111aa2374002889d079e00244318023105201a411a87770c6e23240c28367027a171c09988d1039616bc46f82fb022600a2011c2c9000a227401183cb11b6236416388d30586237446a88fd09f209044f7800710fe009c4564023800a227401189ef10fd008e16388d3000a227411a809d022e24f42d68023074e03cc44d80a711b2002443182e10ca20e5420288db12820512011c09d000a227449e81430012040c04a84af03f2202a004c00905da001444e802501f20a3a004c009004605bc40f40238c9a00260198005113a0094078889b01ee21fc04580f9046a00ac163807505920b0c46985ad11b2237446a833f04da00244d688c9010a0cac011830508a6237a019c005113a009407b887f079e23640628032804b001444e8235022220a4020813f079e2364062802510fd01060028117113900ce08888288053236c1b083b2804b00cc50140238ce212c431f4009855e168445688c700520fa40a48008800b0014414802310fe030c16488d8804700144148235133d001606388d90582008c0208129018e23640ec88db018221fc046806f11aa011444d810f000a02a419e834b11a609b405286690066218c0728395004a235c16f82da800b048c07080631136236c086808d00de001405d820f0932051c4308393063a0e5416b88d6828f236c1c685b8800b234444d83350eee1de41ab835f06ca001435a8630821f01140208129018e23640ec889b11b608d41ca80a7933a235a022c0c711b2030443f806f023a18cc431804501c220d2022c64f06ae2354046801b008a235c3bf88d305e60b8426b4045823a08d44ce4023808204a406388d903b2236c060887f011a01bc2408475014e218c0a381fd041607cc0fa88d10046235419a80451166226a022c8db021a01bc07280cb11a2236c08781a1118e072c0224023811a1ddc3bc83630c9e226c072839511ae09dc23288ad0342008c4634147814e218c0208129018e23640ec88db021a030443f808d00de27e425789470732226c1ab88d5066a0394087c27d1136234400d88db046a0e541de88d709f226ac26689af008e07140d188c912e607aa053c47f08ea010409480c711b2076446d810d018221fc046806f0eee1de401981470246047444d81b1128e0e640878385014d043e19a88d506ae234401980e1000a056c00b826b055226ac4d781c5119206b40cd400591aa231c087854b000a0bd20d8c11d1136048c468803311b604340fe81f303ea20dc13581b1118e072c022839511ae09dc46a83350d7d011611080448363067c0d681b10e69051e019847f08ea07643bb8779028e16ac10581f303ea01ac1ab836311a209ac46a8335055226ac2a581a1118d0a5646c80c5095e21fc0f984ac851f1ddc3bc84be83b322740ec882884fb1dfc4694235810220a4043863711910766060836106de21fa0a3c89d105203044bc887e811f1c3c38684be80d720dc1a84021868a003e23b8439052a0892000c439090e0154000886708ee0f9c112400180aa0e9c21c848700020084009800f051e130449c83cf04fa12cc394880a8043000402a8439090e0c5449c898b143500060008725087a14bc16e4001874e10e411a852f05420004299808f136900061d38487087204cc00380210dde078425f8261119a0764237847700d600045198147060e103c213402180aa0e9c21c81ab004110f614a84c08043121c01084be85b30b6425f422986ee08a2216c719025617fa0e8c63502560742213c0190d551096500816883f3090c0f984c303f11076354859a882728f41c942b5856a0a1a203c48711cd0fce15e887487db109c20943eb947a199a1f0c16702ca005a1e9c76107ba0b6a1ddc1050202023c016439986c602ea1cbc03d006e27c210dc4b304350dfe16980ed0d2a1a2a1a2c48706890dd605d80bd0016017c02141ed80be07b20dac1b503d10d9e04181ec86931ecc0ce40db87e6036c4c84345886e24aa19ac8d505f2236a196c043080e2594107431b8d4601aa188c64f0f9e1b2209dc19902750bfe05986ec85fb0e3c4ad42ef8e960992172c3dd05c90a86517801702ce0a82172c0b3002d070e21c83df02ca070a166c47d0fe6247a0b9c43f02e50a8e0988996853b089411e803d088908a631e8398834f12040fa81f7116a08a40d380a4851b19a429242758e3a0b6a12dc385034e028e051829910d9094e2b785d2845f166c11785d2849719941418684848f1ad41b3423b9432)) (q (ReplayFast.packedGroup 6 0x12e1e4800d0f7207bc19980a30512013c0508017004a0e1401d8037093e122405a804b0d6a127c505824d045603d412881b8809712cc0498003142e267a019c00d0f720a2419980a3009e02840258016801b013c1c28333001a22d44fe400d809e0e141e48015006e127c1998489097a12dc1ce8713001a046402983e50b0600ca029c58301f9013e1c283c9002a00dc24f8333091213dc040815714a60b3c25e84b7053202cc4718052804b0e141e48015006e127c1998489017e013c389802509ee020416784bd00a50096244804f093e00dc19980bf002a1c4c35880db0d6a240429c8159074a00ec4598137133e0f240268024809f0e1401b849f066612d423b84b7143a065c45a89fd0142013c4cf8092817f0e141e48037093e0ccc24480fd0166030c23b8a1d0612110c00180bf12ca267a061c385066602cc1e48037093e12242a488ab0186036c0e78835116a246425e800c8187055c14c8016812702fc138890a801b003404940bf803a05c400140a58746102a00ac507052e1ee41fb82970f72141c1e48015006e029438983df087200ec04986dd0a3d029625b887c80a70f940a9800d801a091a01dc387093e255201bc03b006e07dc0fa81f3070a055c3dc80df014900ee01b80bf03ee07d40f980530ef6029406e89b4806f00dc0fa81f7132500de05f81f503e6014c01d803d006e0e5c06f84bd070e04140614053866610ec029829f007227c206fc333116a12f41d2839709fe08fc04940bf817e0e0c1ce81a6817f07d405f80db028102fe05f81f501b503760fb81f3016a037a061c14b04a502fe05a820b04060bba040c28902ad012e15980f6808f27ec13440438e121c2c25f40318212050c4ad835706ea00c4025804702860d5c4ad80bd0102018c31d403589b602ea018c95b028600c4218851d06ae02ec21784da806300c4023814306ae256c06e8180806300c40cd8034806302fc01a83a512b625541a3847508e2125429382cf116a030c088803113da27bc14489a50d9205fc50880430446057a061c95b017e255424a8289028e00d41d28347116a2554293847108ea11bc05f804b008e256c242810f010e0fd41958061142206bc0af4035806a02fe08a8184806b050c01a83490cd21bfc1ab8109060100d6163895b0962011c0ad810f04c20a644678143029204240258357017e251c0718035075a161201ac357108a00d41bb80c50ae6030a0adc15b12b6043a0adc2c7082d05260a183570766012e4ad814306ae0dd402581a1073a12f44e2831702860d5c4ad814902da0ae20a4c95b008e050c1ab851d0596037606e80ba809706841e68143008e06841e3895b0346099c1ab816f073a0e8425e89c5064a0c5c226804b138a1eac054835712aa11c41a180bf017606c40d5856b0d3602a40ad8148836302a43a3857f10221d3444141ab86ae1fc41ac8768834712c40a1835708c506864ad814306ae0682023c31d02860d5c1d98046821f04240bf404782860d5c4ad83750286185c1bb804706ae256c05d801109b616e40bc8844808f068c1d383a3063a011c4a08954808f050c4ad80a90c2e0ddc1ab85b9111e011c198810e8347050c18e861706ee0d5c1d785b907661fd20d0c81914920f420cfc37306ee17da0cec0a9022227bc1dd419b8f661c9a0c5c325075106163d6850f12b602ea0c0c50f12b60c040b6c013017505260a4880c82b705d42e241499102031c4384047808e156a061c82b0186206440b414782fe105a025c19500960c020a2c11106aa07020a1c4970c1904fe3d6854c827b0de43064129942a12aa087c377065d043600c86d8808725a402140f980ae129207bc3e313bd039e4d180e68123090c48c809113aa034c11b40f389660f6c2438439145e01b422e828703e60ad2078c1ab139e117a042c085093503be005830503c2138c53282eb104d021604284390dce086415d887481cb120c098837081b70ccc12d40d98a5e0a82058c10908620fcc37340a78a0a115a04ac1f10785022e27a803e810320642da826680eb091450c805880db258c11e406b893e282a00dc215003501a6142899480bb146430f4051883a1d6200dc01b000901264a3834f0f0d011e04f85be808b0a0438140418032155201ac87b1106060c408403384f20daa015c051037900a644380b901320672011c531004605ac10e88c080471464191401b8036188200ac01500520014287874f00ae18841ff80230c9a062c2248842802b02d4343802900461934015800d002a28bc0358061010e0fe2015c0b3004e00ac0b382e50cb500ae014874f05fe242400280230c9a009c0b481e900c200d401c844d0a0e223448a869b06f6134c19f891306c6006c4e64029890e00a41ed8027029a2254011801d06761bb437380b0805314dc013c02713b20b1401389d9064a289c15d85831095009e05885a5007e143c3558023004e111c01440278b4a00fc2878027004607a4030844d0ed61e5c0bf8539045d00a6014802b10920634462402b8326063c412402991f620ec0c888ba804f143c2d28023145e22e41ed817b007e009635584470ed5008e16380250a1e08744e881d3097a169439880750a1e00fc0e483df08fe00940408043133e00a412e80230016009c0cf4029820a1e0a013ca5101b500964e88025058e07244f083df02f5) (ReplayFast.packedGroup 6 0x226043868703d5020e24287670eb201fe02b821880570994093802b0f8d0146243846d090a1eec3e3882303a100ae243848506fd00160158097000900ae015820900a1018624284870a6101460158487090a1f2c02b8043003e14c2021c487090a05ac028402b805601fc030875d090a08643e486c700ca010c041873a80570014234802b0e56274a015c09905e2018c00282b300560fec1ab848504321ef436382ad09f2263c021873b04be1eec03380e1097612bc05b89790e3e022408180d1035a1e52021c4bb097203044bc8042813300ac0ef8485119a0864033813307f20992033c4bb090e121424484b90152019a04bc46913a501fe243801f02d6121403f87cb0eb2006420e407f890a0862025c97f03d900ae0258814800b001424384850d4600ac0028075890a111c35587fe80d71214351402b800a006422387ff03aa00ac243806b06b61a82035c019025600ec2a284c7014e189a015c4410c4d0016002807f133e0b24035800500560d5c233846d090a11ac161836b06060fc40f28a0b042a028a036c41d0e0101ae00f8485016a08644ac4067885a010a025c01f1235001600f802b148a1214243816b04321b1c3ac8183000900ae29b817f0096015c015404b803e121c242841d04121d62015c2090f95009e0ba888480131eb402640038a1e0c941d983190012000c01887570a1e02c4160817f064a113c2dc87471399002600184310012224c07586f313b60a6c0b440098862002437983db01ad002600184310012079c39180e2801300240188646801310c422f8305058a1b9c22740038012143c42f804b08ee009c286801b086202fc033845b037a03ec01582eb000611c44aa82c9145e0f6c0bd882d0e7a1ce4060884680cf012c1ed847112aa000c042801b064a143c1608a2f02f616e43a3888a8097021449a804b04260b14258404b926a1264162895480130c9430b4003803628bc0428439090e012c0048063024e268413f80030a1e019c02c8635042a05e4002890500d60f6c036828680d7080431083ff120d019e243829d00d60f6c0bd4027810a006c20c4009864a0ecc192800907b60adc1db4009804e0c94042801b0096019c1db8961061a14dc035800880cf0d8424b404b812e1a0200dc04b0036208c03a843901e60c0c033844f08bd01d6192801b0096208c1dc401b896628bc21c8487003601d40f9829d07ba026405983e08133009c00d40758036009c00d80f3087203c404283c5009707ec340401b8872006c0368935047a12cc517828b009601d44d989bb0d0226c404d86bd0a86288a03ac17b12ce266404c404b8096006c1928a3d1062121c1d489888097006c49a804b00ea035e24a8109057a105203ac935010a28bc1488319064a035c02f824900ea08541f584130671035e04280e5049d012e00d8935051610e4036823d00961a044d880d501e208aa025c01b126a0a2c51e8831145e021419280d701de226415c824f01b6012a077c01b0ede035e49a828b087201b44d9868101ae1a1a00dc43908fe0f6c00d810b01e2006c07780f5010a05442d280db0bc903d6042851f00b103be23f801b0e36089a00dc01b00c61a1a00dc47f07b611c42598487129a006a025c44f00be092403a817d0095006e1ed844f08e2021421c845f03c6224c50c807513ca006a042c0850872121c5178a3b060a1a04194831f137e03bc16c40db8966062c52740a5814a0f6c0f984b3090e022c06d844481c7246c22f40a582ca04ea045c3db014a28f451f808b146e12f409e803b0a8e0c2c3cc81a5071a037630b885f0781029605280dd0872037e151859481bb00ec29f850301bd029619280a507b6127406e40a5907200fc071899712ee02942ca40e5843a0262071c03b0a7e140c21c80df8c1a261c300882f129d030e0ee85e6807700ec07c848b0c46030c06f88e1001a0ccc05984890436165206fc0c3001a039402b83810951036e0b387fb007d030e02b822d095100ee02b803a8147028c3e1409981b60f6c04c893501be15d411286e90ec2030c02b883901c603dc15882d5081a03d4106826304ca1d74041806481ef0f6c3b081c70f3503d60eb81b511d623cc21488f881c70f6c04c87611161037e1ed80990ec224d424e895101bb0834396409985160a6c41b849d01ba03dc06d82bf003a150c1f780990f810376158849d090e036c15f801d05160a6c41b854301321bb429d8273041e048c03283290895036e1ed8487093a289c4f0874507360a2c25a883301321bb40bb89d68187037406d830501860a6c14583db01ee1f3424388050dd9030e1ed87610185037606d840d07b60b0c15d89350ec219343ae85ae81b720e41ed849d08221e6c16a82bb126a1e5c3cf40c3893a112c207400f8872003c21540bf88620572052c9d502720e8430a89c70849028e30587088127099c10b40818f6e02a2029c1170f15013e181847a80970b4c3a38620807704f425440398a42043201bc391006100ce50484c8804b10ec0524017940e0702006c333006e00341e48385002e0a2401282db000600f424f80b30126081c1964025801a122400a8017093e0ccc3f5401782ae1ee401c89fc801b00cc00687b905120ccc051804f0142009401d849f0912005c02586bd12ba087425a81bf0039012e199800d0f720e1402582bb0de1))) (q (q (ReplayFast.packedGroup 6 0x1ec0808121124d003e22083ec801b01ec2a684d2800b187c095803b0a7e1484086800d0902058423c8473000a007c0958057005e128401582d1043a243a006c12b007614fc2908057005a0014014814b001a0114393400d805a003c00680050052052c01980a10efe00ec29f8511005e1b843718616806700b40028029029600ec29f852100ae0114436402f800a17ca016c12b000a18042f9803b0a7e148402b82830ebe1184020402b800a0132014c161007600e429f4005825600ec29f8521021a0584295800f07ae015c3818281084210ec2b88029073e08c400240298076003c02b853f0a421c0c140810d02c214ac1eb84210c2e005c300803b0a7e140c34d86fa801f25dc076803b0a7e148403c4009801200041d0850d010a10e401b80290e8a00fc1ae800e8053002415383a10a1a04e432c81b30051002600481111392134a004c009006e27544dc8327062e26fc10c4029937225f44ea4009806e0784004846f08ee0c6c01482c1038e103a014c677124e0ec4083400983be04e41d08009036e0404014804f0ced00a61d08009036e134c1c48310804b027c36983730191008e1c58030800b001402d401f800a09d200ec0050921005e00b82930792012200bc01f002e045410e801c802f0f2400b831f003e0a4c0118711071e120432780290246089c17b401f802e0c745218594803b0f240734017800a005c00f82c9071e087400e8867074610ec0058418803f0a4c399801f004a058a00fc13507f9005e1d182930056007c00b819680570e8c149843b06260c8448c823b0a7206641a080d3051a284c0c4401f85920db400f843b05fa0c7c18e83c900560154102802d05a608cc02b854f03aa00ca016c3b3019a1142015c321062626fc1468a1b08a1007e18e82fd05260c8418983c903860004166895f06da036411d82530076151c18580dc802f11e4228400b800a1c5a004c005097d001e121813109e6275452881f30a72246413d893101aa02444f34005802e121c25c8005005e05ac26a814f0865001600b82c9001200143058357013a001c0058485091217fc3338017090a0444269821c800b001c00b8005090e121425c8763083a04440e04009802e12ec244819d0972001400f81c1000e121c242806c800f005c004807d000e005c00284870972051402e80828013122401580090d3500ae00584bb09720024032808f090a01fa004c489002e12ec004401f8222005a005c01700160b243e18017090a1224333835701460234016400b864a002a00bc04308d2119c00b8415007a1e3403a4017803e005c192803d06060eac00287a5076e046c133809300a1007e00b8325065200f4181846d0f4a00ac01e8303002e0c9419487a5000a121c23684850972007c08581bb0096015c49b804f083a011c39787150eaa1d4c3ad82570811012e3b3848700b9010e01e8369024a005c19283b8807b01840258017000a010c03980050972117c16282c106521214244884106ae0ed403387a70f521e8c13682f9055226ac01e806f00a61cda01ec113000a152c01e87910412288a033c07100ce0be40c987df0fb20ef408981c50989019e0c987e48087005c235846700ce0dac021804b000a01aa03ac005002e12e422f4067800a012c03380738f62064c3fc4067802e012c1928067002e001425c845f065201cc187874880e7012c00b80050972117c1948193061e1cda033c00500ce01ae3d781930fed019e1df861680cb12240544061809600143d081930f95012e36b80050d86005c24284890972012c36a884106ae0d8c36782f906520b1422f86cd077a0ed427e86cb038a044c26e807300a61ada025c0050d86005c24284890972010c1ab860b0d660234296854d0d5e070435d81a9064a0732021c48509120c94333403d800a044c31289af038a1dca00fc005090e12e40a68042802f00f400b801f000a064c0c88754807b007c00286c3002e063c35d402b82aa013c318401f802e1d9c36d8005031a1ed200bc017001611a4233801f0056012c20a402b807a121c035401f803e002c16086d5000a1ebc02581870f09007e01e800b090e1214244836d059600ac366801f0d660cfc305867306f20c7412586788057121c244813f018e031437e806100562062030c487090a0acc351403d80161b6c01e804b800a121c25c814d0412288c021c99b02d500f600287b5030e1e22015c0050e0e08240c38704803f121c244813e802f00f40028487091212e40b5819509aa0a941748016801701843e5400982220eea002c485000a27fc004801e800b007c002800980321f2a002c009003e121410c80570e92001425d84b90172221c005808f1296030436d40098912007c2428005097612e402580430012086402b802b01521a6c047402b89761224015811d0f6d00ae24280af0431002624484bb090e1f2c1328057023e019c01587b7063a0022021c063019d007e0328063019e019424284bb090e122403a801f02d6010c20e80810d7609540ce83bb0bfe1c02040c72f090a086425d848901821c0408e80af010101d60328061090a12ec24484b90f96086408e80af0f6e02a42ff808e80cb121404384870112107400f8065012e1a8c03a409785620c144ba40898112007c0438005090e019404b87ad0171025e24384850ece1a8c15885af12e9) (ReplayFast.packedGroup 5 0x3c0118019004a001c00882e70022008c00c80bb017a018c02f85b50f02001c4818a650009004601180190176004400380bd02fa018c00982b9089e01a2001c227019608a2000c0030001001600282aa805300143224027938a0002012c3910001008e258800080432554000401f8932000200dc0050bcd00661c58000802f143c0004015927e0002007c0ad0001003600287fc80170004002838f025100261098005801200142f940098002002401b861700620db44d44009801a1832002c001000a0e9c004400580020034002800b0152005400780030eae16943d580170bea159430486070b82027c20f8026802f000401b8617001a001400b85630bf617f42df812d083e05d440c88a0802f15c400080370c2e00c41b68016801f000401b8617001a00140074015800200dc30b800b001a001441c800f8c0a17e400a856880170c7c31380050152003c00584230b9a15c200bc09f025a03243694015825a0092005c001006e185c2b8809f0015003e0028600801b008c000400b800200140548211084604b443c8023103100263ab802301fd00160028000800f1ba40004005871e00c2000c629000e000400280090016022c00a80de801300140008009115200a2004c077001627a4004400b80120014005800d010a00a2005c0050002005c01f800b147e00d2000c005003e000400684390032287c41c86f3027a0a04254853f069a140c17180aa801722540a6874e8003002c00785b7001e006c00580050002154a007c01b0016007c0048005001e021400080210fc1003e4db831f0056003c2dd402b936e003c52d401b8016007c0048005005202142db8a610032168c2d483d9137a14f4275853f0a561b4410f81ff0b3d002e002800b003600a600f86270c46008613785c48017007c0038131001626dc4e6856d001f003c21a400b800e04c40028431063e0ea4005401f800a007c01d8545003200840458627098e05cc22a40218076151426380190c4e141422a401f80120014042800d800e037a004c009000e00142a8801b0c89002600280090c4e016401d8545098e006432280a50186029a004c551000f0024003839f000a10dc00585948013001c0108004800f00141928007001a0164004801f0c4e1714137862301e601da00fc2a70be6006409e8801094614fc288850300b200242b8860101d2255a006c005064a00ec29f852b001a022c2f986270a12188a006c005007e001c0b38165001a1ff44f48076801b00140048645096607cc0598406800f0c944cb800d12ee001c2ca400d932e001401f8059074204e4500801f071a01ec19b800c803f0e8409c8a010cee)) (q (ReplayFast.packedGroup 2 0xe00b801b000a001c30b800f0c1a08e4097802903e6000a007c00f0b8a183400d80130c2d00160028010801f002c007819f0be9004e09780948023189c00580130c2e180400d837d03ba0042009c0150b89001e00a8006802304bc12c84e6801f0df430b4009803e001a002c00503fa0022003c009000b) (q (ReplayFast.packedGroup 1 0x430f40038006002c004802106da005c00286010c1a188c1ea841b0d5a25ea002c01b002e009c30b812f01be18340068029003a272c34440018002) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17666 : (runProg 6 (evenMask 217) (s17666,get4 s17666 0) p17666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h75 h76 h84 h87 h90 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u12 := (R (R (R (R (R Z4798 u26 26) u63 63) u76 76) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u45 := (R (R (R (R (R Z5396 u26 26) u63 63) u90 90) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5414 u26 26) u63 63) u90 90) u117 117) u127 127)
  have good : Claims4 f s17666 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6712 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1364 u11 11) u28 28),Z2623,(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z7103,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1712,(R u121 Z2963 121),Z5786⟩,⟨⟨(R Z702 u94 94),(R Z7737 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u104 (R u71 Z2010 71) 104),Z3707,Z6114⟩,⟨(R u20 Z971 20),(R u12 Z2261 12),(R (R Z5028 u63 63) u127 127),Z6426⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6802,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1461,(R u20 Z2675 20),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨Z473,(R Z7421 u116 116),Z473,Z473⟩,Z1757,Z3071,Z5854⟩,⟨(R u71 Z746 71),(R u104 (R u100 Z2069 100) 104),Z3776,Z6260⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u126 Z2390 126),Z5222,(R Z6494 u28 28)⟩⟩,⟨⟨⟨Z141,(R (R Z6846 u28 28) u116 116),Z141,Z141⟩,(R Z1579 u63 63),(R u53 Z2826 53),(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R u12 Z557 12),(R (R Z7529 u28 28) u116 116),(R u12 Z557 12),(R u12 Z557 12)⟩,(R u104 (R u100 Z1849 100) 104),Z3319,Z5984⟩,⟨(R Z807 u76 76),(R (R Z2157 u46 46) u58 58),Z3860,Z6324⟩,⟨(R Z1128 u94 94),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5318 u26 26) u90 90),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6942,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1649,(R u57 Z2939 57),(R (R Z5724 u63 63) u127 127)⟩,⟨⟨Z652,Z7615,Z652,Z652⟩,Z1931,Z3443,Z6032⟩,⟨Z864,(R u75 Z2222 75),(R (R Z4941 u26 26) u90 90),Z6380⟩,⟨Z1223,(R u121 Z2547 121),(R (R Z5347 u26 26) u90 90),Z6632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6732,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u75 Z1375 75),Z2655,(R (R Z5387 u26 26) u90 90)⟩,⟨⟨Z387,(R Z7128 u28 28),Z387,Z387⟩,(R u100 Z1740 100),(R u126 (R u121 Z2997 121) 126),Z5800⟩,⟨⟨(R u7 Z707 7),(R (R Z7746 u28 28) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2018 71),Z3715,(R Z6130 u28 28)⟩,⟨(R u20 Z977 20),(R u100 Z2273 100),(R (R Z5193 u26 26) u90 90),(R Z6442 u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6808 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1497 u94 94),(R u53 Z2735 53),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7486 u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R Z1787 u3 3) u36 36),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5866⟩,⟨Z758,(R u104 (R u100 Z2075 100) 104),Z3789,Z6284⟩,⟨Z1088,(R Z2396 u109 109),(R (R Z5267 u63 63) u127 127),Z6506⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6883 u116 116),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1591,(R (R Z2874 u87 87) u117 117),Z5615⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z7578 u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,(R u104 (R u100 Z1862 100) 104),Z3337,(R Z5992 u28 28)⟩,⟨(R u1 Z817 1),Z2171,Z3866,(R Z6342 u116 116)⟩,⟨(R u7 Z1141 7),(R u104 Z2485 104),(R (R Z5331 u26 26) u90 90),(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7055,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2951 121),Z5755⟩,⟨⟨(R u30 Z658 30),(R Z7632 u116 116),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u104 Z1963 104),Z3524,Z6048⟩,⟨(R (R Z911 u84 84) u90 90),(R u75 Z2233 75),(R (R Z4946 u26 26) u90 90),(R Z6396 u116 116)⟩,⟨(R (R Z1230 u84 84) u87 87),Z2576,(R (R Z5363 u26 26) u90 90),Z6652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6745,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1427,(R Z2661 u116 116),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z7170 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1746,(R u57 Z3033 57),(R (R Z5816 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7763 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2023 71),Z3735,Z6168⟩,⟨(R u20 Z986 20),(R u100 Z2285 100),(R (R Z5199 u26 26) u90 90),Z6450⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6817,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u62 (R u30 Z1510 30) 62),(R u126 Z2809 126),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u75 Z532 75),(R Z7499 u116 116),(R u75 Z532 75),(R u75 Z532 75)⟩,(R u100 Z1797 100),(R (R Z3123 u116 116) u128 128),Z5956⟩,⟨Z782,(R u57 (R u45 Z2095 45) 57),Z3823,Z6300⟩,⟨Z1108,Z2434,Z5278,Z6522⟩⟩,⟨⟨⟨Z290,Z6897,Z290,Z290⟩,(R (R Z1605 u87 87) u127 127),Z2878,Z5638⟩,⟨⟨(R Z620 u5 5),(R Z7588 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u53 (R u45 Z1879 45) 53),Z3380,Z6004⟩,⟨(R u65 Z845 65),Z2186,(R (R Z4921 u26 26) u90 90),Z6352⟩,⟨(R u7 Z1148 7),(R Z2503 u128 128),(R (R Z5337 u26 26) u90 90),Z6576⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7069,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1692 65),(R u121 Z2955 121),Z5771⟩,⟨⟨Z680,(R Z7688 u28 28),Z680,Z680⟩,Z1977,Z3618,Z6076⟩,⟨(R (R Z916 u84 84) u90 90),Z2245,(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127),Z6404⟩,⟨(R u57 Z1248 57),(R Z2607 u116 116),(R (R Z5370 u26 26) u90 90),(R Z6668 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6790,Z35,Z35⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2665,(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z7303,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,(R u100 Z1753 100),(R u121 Z3048 121),(R (R Z5846 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),Z7831,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u104 (R u100 Z2062 100) 104),Z3759,Z6244⟩,⟨Z1054,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R Z5205 u26 26) u90 90),Z6468⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6837 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1553,(R u126 Z2816 126),Z5519⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z7520 u116 116),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,(R Z1817 u67 67),(R u126 Z3204 126),Z5972⟩,⟨Z800,(R u121 Z2123 121),Z3830,Z6308⟩,⟨(R Z1123 u94 94),(R Z2452 u127 127),Z5310,Z6532⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6928,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1631 u28 28) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R Z646 u69 69),(R Z7593 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),Z3386,Z6020⟩,⟨(R u65 Z853 65),Z2194,(R (R Z4936 u63 63) u127 127),(R Z6362 u28 28)⟩,⟨(R u20 Z1195 20),(R u57 (R u53 Z2518 53) 57),(R (R Z5342 u26 26) u90 90),(R Z6594 u116 116)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7080 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1700 65),(R u121 Z2959 121),Z5777⟩,⟨⟨Z693,(R Z7696 u28 28),Z693,Z693⟩,(R u7 Z1995 7),Z3644,Z6100⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u12 Z2252 12),Z4984,(R Z6412 u28 28)⟩,⟨(R u121 Z1279 121),(R Z2612 u116 116),(R (R Z5376 u26 26) u90 90),(R Z6702 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6713,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u75 Z1370 75),Z2632,(R (R Z5383 u26 26) u90 90)⟩,⟨⟨(R u71 Z368 71),Z7104,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1729,(R u121 Z2964 121),(R (R Z5787 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z7738 u28 28),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u104 (R u71 Z2012 71) 104),Z3708,Z6116⟩,⟨(R u20 Z973 20),Z2269,Z5037,Z6428⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6804 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1487,(R u20 Z2679 20),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z484,(R Z7449 u28 28),Z484,Z484⟩,Z1758,(R (R Z3092 u58 58) u64 64),Z5855⟩,⟨(R u75 (R u71 Z748 71) 75),(R u104 Z2072 104),Z3780,Z6264⟩,⟨Z1076,(R u126 Z2391 126),(R (R Z5234 u63 63) u127 127),Z6498⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6847 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1580,(R Z2850 u63 63),(R (R Z5580 u63 63) u127 127)⟩,⟨⟨(R u12 Z559 12),Z7561,(R u12 Z559 12),(R u12 Z559 12)⟩,(R u104 (R u100 Z1851 100) 104),Z3327,Z5986⟩,⟨(R Z809 u76 76),(R (R Z2159 u46 46) u58 58),Z3861,Z6326⟩,⟨(R u7 Z1132 7),(R (R Z2477 u46 46) u64 64),(R (R Z5322 u26 26) u90 90),(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6961 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z2940 57),Z5736⟩,⟨⟨Z653,Z7627,Z653,Z653⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3469,Z6040⟩,⟨(R u20 Z877 20),(R u75 Z2224 75),(R (R Z4942 u26 26) u90 90),Z6386⟩,⟨Z1224,(R u121 Z2548 121),(R (R Z5349 u26 26) u90 90),Z6644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6733,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u75 Z1379 75),Z2657,(R (R Z5388 u26 26) u90 90)⟩,⟨⟨(R u1 Z392 1),(R Z7133 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1741 100),(R u57 Z3020 57),(R (R Z5806 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z7752 u28 28) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2019 71),Z3716,(R Z6132 u28 28)⟩,⟨(R u20 Z980 20),(R u100 Z2276 100),(R (R Z5194 u26 26) u90 90),(R Z6444 u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6814,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1498 u94 94),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7490,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R Z1788 u3 3) u36 36),(R (R Z3118 u116 116) u128 128),(R (R Z5868 u63 63) u127 127)⟩,⟨(R u12 Z770 12),(R u104 Z2080 104),Z3803,(R Z6288 u116 116)⟩,⟨Z1103,Z2401,Z5268,Z6508⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6887,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1601 u87 87) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127),Z5618⟩,⟨⟨Z599,Z7584,Z599,Z599⟩,(R (R u100 Z1868 100) u116 116),Z3372,Z5994⟩,⟨(R u1 Z823 1),Z2177,Z3868,Z6346⟩,⟨(R u7 Z1143 7),(R u104 Z2489 104),(R (R Z5333 u26 26) u90 90),(R (R Z6562 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7061,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1659,(R u121 Z2952 121),Z5759⟩,⟨⟨Z663,(R Z7633 u28 28),Z663,Z663⟩,(R u104 Z1965 104),Z3572,Z6052⟩,⟨(R (R Z912 u84 84) u90 90),Z2236,(R (R Z4947 u26 26) u90 90),Z6398⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z2581 u54 54) u58 58),(R (R Z5364 u26 26) u90 90),Z6660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6746 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z2662 u116 116),(R (R Z5400 u26 26) u90 90)⟩,⟨⟨(R u65 Z422 65),Z7293,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u100 Z1749 100),(R u57 Z3034 57),Z5838⟩,⟨⟨(R u7 Z725 7),(R (R Z7764 u28 28) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u104 (R u100 Z2057 100) 104),Z3737,Z6236⟩,⟨(R u20 Z989 20),(R Z2291 u76 76),(R (R Z5201 u26 26) u90 90),Z6452⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6829 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u62 (R u30 Z1515 30) 62),(R u126 Z2812 126),(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u75 Z535 75),Z7500,(R u75 Z535 75),(R u75 Z535 75)⟩,(R u100 Z1799 100),(R u126 (R u121 Z3157 121) 126),Z5958⟩,⟨Z787,(R u121 Z2112 121),Z3824,Z6302⟩,⟨Z1114,(R (R Z2448 u109 109) u127 127),Z5283,Z6524⟩⟩,⟨⟨⟨Z292,Z6918,Z292,Z292⟩,Z1606,Z2885,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨Z628,(R Z7589 u28 28),Z628,Z628⟩,(R u53 (R u45 Z1885 45) 53),Z3382,Z6008⟩,⟨(R u65 Z847 65),Z2187,Z4923,Z6354⟩,⟨(R u7 Z1149 7),Z2507,(R (R Z5338 u26 26) u90 90),Z6580⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7072 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1694 65),(R u121 Z2956 121),Z5772⟩,⟨⟨Z682,(R Z7691 u28 28),Z682,Z682⟩,(R u7 Z1990 7),Z3620,Z6080⟩,⟨Z917,(R u12 Z2246 12),Z4959,Z6406⟩,⟨(R u121 Z1274 121),(R Z2608 u116 116),(R (R (R (R Z5372 u26 26) u63 63) u90 90) u127 127),Z6672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6793,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1445 u76 76) u84 84),(R u20 Z2670 20),(R (R Z5405 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z7322 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u100 Z1754 100),(R u121 Z3058 121),Z5850⟩,⟨⟨(R u71 Z740 71),(R Z7852 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u104 Z2064 104),Z3760,Z6248⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z5206 u26 26) u90 90),Z6472⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6838,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1554,(R u126 Z2818 126),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),Z7521,(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,(R u104 (R u100 Z1845 100) 104),(R u126 Z3205 126),Z5974⟩,⟨Z804,(R u121 Z2125 121),Z3854,(R Z6310 u28 28)⟩,⟨(R Z1124 u94 94),(R (R Z2453 u109 109) u127 127),(R (R Z5311 u63 63) u127 127),(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6932,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1637,(R u104 Z2914 104),Z5710⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z7594 u28 28),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),Z3388,(R Z6022 u116 116)⟩,⟨(R u65 Z854 65),(R Z2212 u11 11),(R (R Z4937 u26 26) u90 90),Z6366⟩,⟨Z1197,(R u121 Z2535 121),(R (R Z5343 u26 26) u90 90),(R Z6596 u116 116)⟩⟩,⟨⟨⟨(R u104 (R u71 Z364 71) 104),Z7092,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R u65 Z1701 65),(R u121 Z2960 121),Z5780⟩,⟨⟨Z696,(R Z7732 u116 116),Z696,Z696⟩,(R u7 Z1996 7),Z3645,Z6108⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2254,Z4985,Z6416⟩,⟨(R u121 Z1280 121),Z2613,(R (R Z5377 u26 26) u90 90),(R Z6704 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6715,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1372,Z2635,(R (R Z5384 u26 26) u90 90)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z7105 u116 116),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,(R Z1734 u36 36),(R u126 (R u121 Z2992 121) 126),(R (R Z5788 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),(R (R Z7739 u28 28) u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u104 (R u71 Z2013 71) 104),Z3712,Z6118⟩,⟨(R u20 Z974 20),(R u100 Z2270 100),(R (R Z5041 u63 63) u127 127),Z6434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6805,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1495 u94 94),(R u20 Z2681 20),(R (R Z5415 u26 26) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7450 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1763,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5856 u63 63) u127 127)⟩,⟨(R u75 (R u71 Z749 71) 75),(R u104 (R u100 Z2073 100) 104),Z3782,Z6268⟩,⟨Z1079,(R u126 Z2393 126),Z5240,Z6500⟩⟩,⟨⟨⟨Z247,Z6878,Z247,Z247⟩,Z1582,Z2857,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u12 Z561 12),(R Z7566 u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,(R u104 (R u100 Z1855 100) 104),Z3328,Z5988⟩,⟨(R Z810 u76 76),(R (R Z2162 u46 46) u58 58),Z3862,Z6328⟩,⟨(R u7 Z1137 7),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127),(R Z6556 u28 28)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z6999 u28 28) u116 116),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z2945 57),(R (R Z5752 u63 63) u127 127)⟩,⟨⟨Z654,(R Z7630 u116 116),Z654,Z654⟩,(R u104 Z1951 104),Z3472,Z6042⟩,⟨Z897,(R u75 Z2225 75),(R (R Z4943 u26 26) u90 90),Z6392⟩,⟨Z1228,(R Z2556 u117 117),(R (R Z5350 u26 26) u90 90),(R Z6646 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6735,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u75 Z1384 75),Z2658,(R (R (R (R Z5389 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z7135 u28 28) u116 116),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,Z1743,(R u57 Z3021 57),(R (R Z5810 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z7753 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2021 71),Z3719,(R Z6162 u116 116)⟩,⟨(R u20 Z982 20),(R u100 Z2279 100),(R (R Z5195 u26 26) u90 90),Z6446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6815,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u62 (R u30 Z1504 30) 62),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5480 u63 63) u127 127)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7491 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R (R Z1790 u3 3) u36 36),(R (R Z3119 u116 116) u128 128),(R (R Z5872 u63 63) u127 127)⟩,⟨(R u12 Z771 12),(R u57 Z2086 57),Z3805,Z6292⟩,⟨Z1105,(R u45 Z2402 45),Z5270,Z6512⟩⟩,⟨⟨⟨Z285,Z6888,Z285,Z285⟩,(R (R Z1603 u87 87) u127 127),(R (R Z2876 u87 87) u127 127),Z5623⟩,⟨⟨(R u45 Z606 45),Z7585,(R u45 Z606 45),(R u45 Z606 45)⟩,Z1871,Z3373,Z5998⟩,⟨(R u65 Z840 65),Z2183,Z3875,Z6348⟩,⟨(R u7 Z1145 7),(R u104 Z2495 104),(R (R Z5334 u26 26) u90 90),(R (R Z6564 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7064,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1663 1),(R u121 Z2953 121),Z5768⟩,⟨⟨(R u30 Z664 30),(R Z7643 u28 28),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u104 Z1966 104),Z3610,Z6056⟩,⟨(R Z913 u84 84),Z2242,(R (R Z4949 u26 26) u90 90),Z6400⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z2582 u54 54) u58 58),(R (R Z5366 u26 26) u90 90),Z6664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6764,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1442 u84 84) u90 90),(R Z2663 u116 116),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z7294,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R u100 Z1750 100),(R u121 Z3046 121),(R (R Z5842 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R Z7768 u28 28) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u104 Z2058 104),Z3756,Z6238⟩,⟨Z1023,(R u45 Z2310 45),(R (R Z5202 u26 26) u90 90),(R Z6454 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6835,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u62 (R u30 Z1516 30) 62),(R u126 Z2813 126),(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R u75 Z538 75),(R Z7512 u28 28),(R u75 Z538 75),(R u75 Z538 75)⟩,Z1805,(R u126 Z3197 126),Z5968⟩,⟨Z794,(R u121 Z2117 121),Z3827,Z6304⟩,⟨Z1115,(R (R Z2450 u109 109) u127 127),Z5296,(R Z6526 u116 116)⟩⟩,⟨⟨⟨Z293,Z6919,Z293,Z293⟩,(R u30 Z1609 30),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z5646 u63 63) u127 127)⟩,⟨⟨Z631,(R Z7590 u28 28),Z631,Z631⟩,(R (R Z1919 u69 69) u109 109),Z3384,Z6014⟩,⟨(R u65 Z849 65),Z2188,Z4924,Z6358⟩,⟨Z1182,(R u57 Z2509 57),(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127),Z6588⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7075,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1695 65),(R u121 Z2957 121),Z5774⟩,⟨⟨Z683,(R Z7693 u28 28),Z683,Z683⟩,(R u7 Z1992 7),Z3633,Z6092⟩,⟨(R u20 Z926 20),Z2248,Z4966,Z6408⟩,⟨(R u121 Z1276 121),(R Z2610 u116 116),(R (R Z5373 u26 26) u90 90),Z6692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6795,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2671,(R (R Z5406 u26 26) u90 90)⟩,⟨⟨Z440,(R Z7413 u28 28),Z440,Z440⟩,Z1755,(R u121 Z3059 121),(R (R Z5851 u63 63) u127 127)⟩,⟨(R u75 (R u71 Z742 71) 75),(R u104 (R u100 Z2067 100) 104),Z3762,Z6252⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R u126 Z2386 126),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127),Z6484⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6839 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1574,(R Z2821 u117 117),Z5537⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R Z7522 u28 28),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,(R u100 Z1846 100),(R u126 Z3207 126),Z5976⟩,⟨(R Z805 u76 76),Z2136,Z3858,Z6316⟩,⟨(R Z1126 u94 94),Z2454,(R (R Z5316 u26 26) u90 90),(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6933,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1638,(R u104 Z2920 104),Z5715⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z7595 u28 28) u116 116),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),Z3390,(R Z6024 u116 116)⟩,⟨(R u65 Z856 65),(R Z2213 u11 11),(R (R Z4938 u26 26) u90 90),Z6376⟩,⟨(R u20 Z1200 20),(R u121 Z2541 121),(R (R Z5345 u26 26) u90 90),Z6600⟩⟩,⟨⟨⟨(R u71 Z365 71),Z7096,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1703 65),(R u121 Z2961 121),Z5781⟩,⟨⟨(R Z699 u94 94),(R Z7734 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u7 Z1997 7),Z3651,Z6110⟩,⟨(R (R Z967 u67 67) u84 84),(R u12 Z2255 12),(R (R Z4990 u63 63) u127 127),Z6420⟩,⟨Z1341,Z2619,(R (R Z5379 u26 26) u90 90),Z6708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6716,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u75 Z1373 75),Z2652,(R (R Z5385 u26 26) u90 90)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z7126 u116 116),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R Z1736 u36 36),(R u126 (R u121 Z2996 121) 126),Z5796⟩,⟨⟨Z705,(R Z7740 u28 28),Z705,Z705⟩,(R u71 Z2016 71),Z3713,Z6126⟩,⟨(R u20 Z976 20),Z2271,(R (R Z5050 u63 63) u127 127),Z6440⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6807,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1496 u94 94),(R u20 Z2684 20),(R (R (R (R Z5416 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R Z488 u76 76),(R (R Z7451 u28 28) u116 116),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1765,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5860⟩,⟨(R u71 Z751 71),(R u104 (R u100 Z2074 100) 104),Z3784,Z6272⟩,⟨Z1082,(R u126 Z2394 126),Z5245,Z6502⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6881 u116 116),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1585,(R (R (R Z2873 u87 87) u117 117) u127 127),Z5608⟩,⟨⟨(R u12 Z564 12),(R Z7568 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u104 (R u100 Z1857 100) 104),Z3335,(R Z5990 u28 28)⟩,⟨Z811,Z2164,Z3863,Z6340⟩,⟨(R u7 Z1139 7),(R u104 Z2482 104),(R (R Z5327 u26 26) u90 90),(R Z6558 u28 28)⟩⟩,⟨⟨⟨Z334,Z7054,Z334,Z334⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2949 121),Z5754⟩,⟨⟨Z657,Z7631,Z657,Z657⟩,(R u104 Z1954 104),Z3519,Z6044⟩,⟨Z909,(R u75 Z2230 75),(R (R Z4945 u26 26) u90 90),(R Z6394 u116 116)⟩,⟨(R (R Z1229 u84 84) u87 87),Z2560,(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),(R Z6648 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6737,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1389,(R Z2660 u116 116),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u65 Z418 65),Z7167,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1744,(R u57 Z3022 57),(R (R Z5815 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z7757 u28 28) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2022 71),Z3733,(R Z6164 u116 116)⟩,⟨(R u20 Z983 20),(R u100 Z2282 100),(R (R Z5198 u26 26) u90 90),Z6448⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6816 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u62 (R u30 Z1509 30) 62),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u75 Z531 75),Z7497,(R u75 Z531 75),(R u75 Z531 75)⟩,(R Z1791 u3 3),(R Z3120 u128 128),Z5954⟩,⟨(R u12 Z777 12),(R u57 (R u45 Z2089 45) 57),Z3806,Z6294⟩,⟨Z1106,(R u45 Z2412 45),Z5275,Z6518⟩⟩,⟨⟨⟨Z287,Z6894,Z287,Z287⟩,(R (R Z1604 u87 87) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u45 Z609 45),(R Z7586 u116 116),(R u45 Z609 45),(R u45 Z609 45)⟩,(R u45 Z1876 45),Z3378,Z6002⟩,⟨(R u65 Z843 65),Z2185,Z3881,Z6350⟩,⟨(R u7 Z1146 7),(R u104 Z2498 104),(R (R Z5335 u26 26) u90 90),(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7068,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1672 1),(R u121 Z2954 121),Z5769⟩,⟨⟨Z679,(R (R Z7650 u28 28) u116 116),Z679,Z679⟩,Z1975,Z3613,Z6060⟩,⟨(R (R Z914 u84 84) u90 90),Z2243,(R (R Z4950 u26 26) u90 90),Z6402⟩,⟨Z1235,Z2605,(R (R Z5368 u26 26) u90 90),(R Z6666 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6780,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1443 u76 76) u90 90),(R Z2664 u116 116),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z7300,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,(R u100 Z1752 100),(R u121 Z3047 121),Z5844⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z7830 u116 116),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,(R u104 (R u100 Z2061 100) 104),Z3758,Z6240⟩,⟨(R Z1044 u5 5),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R Z5203 u26 26) u90 90),Z6460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6836,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u62 (R u30 Z1520 30) 62),(R u126 Z2815 126),Z5510⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),Z7518,(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,Z1808,(R u126 Z3198 126),Z5970⟩,⟨Z798,(R u121 Z2119 121),Z3829,Z6306⟩,⟨Z1118,(R (R Z2451 u109 109) u127 127),(R (R Z5306 u63 63) u127 127),(R Z6528 u116 116)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6925,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1614,(R (R Z2900 u54 54) u64 64),Z5650⟩,⟨⟨Z637,(R Z7591 u28 28),Z637,Z637⟩,(R (R Z1920 u69 69) u117 117),Z3385,Z6018⟩,⟨(R u65 Z851 65),Z2189,Z4930,Z6360⟩,⟨(R u20 Z1193 20),(R u57 (R u53 Z2512 53) 57),(R (R Z5341 u26 26) u90 90),Z6592⟩⟩,⟨⟨⟨(R u71 Z362 71),Z7078,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1698 65),(R u121 Z2958 121),Z5776⟩,⟨⟨Z689,(R (R Z7695 u28 28) u116 116),Z689,Z689⟩,(R u7 Z1993 7),Z3641,(R Z6094 u116 116)⟩,⟨Z958,(R u12 Z2249 12),Z4968,(R Z6410 u28 28)⟩,⟨(R u121 Z1277 121),Z2611,(R (R Z5375 u26 26) u90 90),(R Z6694 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6796 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1449 30),(R u20 Z2673 20),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u12 Z453 12),Z7420,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1756,(R u121 Z3060 121),(R (R Z5852 u63 63) u127 127)⟩,⟨(R u71 Z745 71),(R u104 (R u100 Z2068 100) 104),Z3763,(R Z6254 u28 28)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u126 Z2388 126),(R (R Z5221 u63 63) u127 127),Z6492⟩⟩,⟨⟨⟨Z87,(R Z6844 u28 28),Z87,Z87⟩,(R Z1577 u63 63),Z2825,Z5572⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z7527 u28 28),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,(R u100 Z1848 100),(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5980⟩,⟨(R Z806 u76 76),Z2151,Z3859,Z6318⟩,⟨(R Z1127 u94 94),Z2461,(R (R Z5317 u26 26) u90 90),(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6939,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1640,(R (R Z2926 u116 116) u128 128),(R (R Z5716 u63 63) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7596 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1924,Z3439,Z6028⟩,⟨Z859,(R u75 Z2219 75),(R (R Z4939 u26 26) u90 90),Z6378⟩,⟨Z1222,(R u121 Z2542 121),(R (R Z5346 u26 26) u90 90),(R Z6622 u116 116)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z7097 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1704 65),(R u121 Z2962 121),(R (R Z5782 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),(R Z7735 u28 28),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u104 (R u71 Z2007 71) 104),Z3672,Z6112⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u12 Z2258 12),(R (R Z5011 u63 63) u127 127),Z6424⟩,⟨(R Z1363 u28 28),Z2620,(R (R Z5380 u26 26) u90 90),(R Z6710 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17666 ok17666)
