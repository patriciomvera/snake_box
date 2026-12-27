import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s21793 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828887084204072) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 112158239801420) (lf 11611234467) (lf 11611234467)) (node (lf 69825364451415) (lf 936839987327189024) (lf 69825364451415) (lf 69825364451415)) (lf 3260753)) (node (node (lf 80999653353768227677749252) (lf 139646433230888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 128650914381924) (lf 1466531) (lf 1466531)) (lf 58830516477995) (lf 9060679691)) (node (node (lf 46732801122309) (lf 981879284820557868) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042021381) (lf 134702523695130) (lf 55531042021381) (lf 55531042021381)) (lf 2007219) (lf 100061329932299)) (node (node (lf 10671579287) (lf 126450683117620) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 6124985639985762959368) (lf 5302214727) (lf 5302214727)) (lf 3293455) (lf 7084324429206577840156))) (node (node (node (lf 1335431) (lf 6711312424) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 126450683084884) (lf 95119232770189) (lf 95119232770189)) (node (lf 6778806307) (lf 8191246172719034187814) (lf 6778806307) (lf 6778806307)) (lf 3162463)) (node (node (lf 647185) (lf 94563637559340) (lf 647185) (lf 647185)) (node (lf 9076626847213796245654) (lf 1103475376321282056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16175177933) (lf 1144000076319801372)) (node (node (lf 819742003734659206) (lf 100061329932340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14027382921) (lf 134702523777060) (lf 14027382921) (lf 14027382921)) (lf 7986798679) (lf 1080969472745799744)) (node (node (lf 11476967587) (lf 100062269702198) (lf 11476967587) (lf 11476967587)) (node (lf 16174948497) (lf 828753600028393480) (lf 16174948497) (lf 16174948497)) (lf 3178785) (lf 1035913683047710748))) (node (node (node (lf 4630814725) (lf 105559827677224) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 119854821228630) (lf 7449468971) (lf 7449468971)) (lf 61029808365639) (lf 3457387)) (node (node (lf 5435957261) (lf 819749698234925100) (lf 5435957261) (lf 5435957261)) (node (lf 35738356211759) (lf 1103478675124649996) (lf 35738356211759) (lf 35738356211759)) (lf 132507192090799) (lf 94561490010123)) (node (node (lf 120407194837147) (lf 112155823800372) (lf 120407194837147) (lf 120407194837147)) (node (lf 129207314768067) (lf 1103489672657010736) (lf 129207314768067) (lf 129207314768067)) (lf 1720444884563509310) (lf 126452897726550)) (node (node (lf 11544076450) (lf 918839882737614912) (lf 11544076450) (lf 11544076450)) (node (lf 52232641372183) (lf 828743704692031500) (lf 52232641372183) (lf 52232641372183)) (lf 3178801) (lf 9371810766343270563868))) (node (node (node (lf 1237127) (lf 6443155496) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 1144034160576069722) (lf 106114751783085) (lf 106114751783085)) (lf 7584145509) (lf 3449251)) (node (node (lf 1812111379) (lf 94564443127852) (lf 1812111379) (lf 1812111379)) (node (lf 5570601027) (lf 1103489670777962516) (lf 5570601027) (lf 5570601027)) (lf 1657386792661942320) (lf 119852807651335)) (node (node (lf 121506572181645) (lf 128649974693940) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912724082829) (lf 134705073340478) (lf 114912724082829) (lf 114912724082829)) (lf 3383707) (lf 126451891093515)) (node (node (lf 8486322024707295297670) (lf 8855419045659984740416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410684874907) (lf 8191102047635353419796) (lf 120410684874907) (lf 120410684874907)) (lf 3162439) (lf 85769960816668)))) (node (node (node (node (lf 155659) (lf 94564442800168) (lf 155659) (lf 155659)) (node (lf 15771984035) (lf 112158239916108) (lf 15771984035) (lf 15771984035)) (node (lf 14967062686) (lf 828753601907441700) (lf 14967062686) (lf 14967062686)) (lf 3424597)) (node (node (lf 112710479126669) (lf 139646433263656) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680279) (lf 1080990362460094566) (lf 34638307680279) (lf 34638307680279)) (lf 1630361895557480490) (lf 819740903148535836)) (node (node (lf 85771907383428) (lf 94566053838892) (lf 85771907383428) (lf 85771907383428)) (node (lf 112163408068740) (lf 134701985955872) (lf 112163408068740) (lf 112163408068740)) (lf 1859795) (lf 100064618807350)) (node (node (lf 53330676293661) (lf 139646433263668) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (lf 3277077) (lf 8486276978811053899804))) (node (node (node (lf 1597603) (lf 8053489704) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 131948912345172) (lf 130304007577741) (lf 130304007577741)) (lf 15504007363) (lf 3408225)) (node (node (lf 81605370723245044590002182) (lf 94564711301164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886417590) (lf 1103489669972656136) (lf 12886417590) (lf 12886417590)) (lf 62129856929895) (lf 100059182333963)) (node (node (lf 1515671) (lf 100063611633716) (lf 1515671) (lf 1515671)) (node (lf 1613961) (lf 1103492970386636836) (lf 1613961) (lf 1613961)) (lf 17114783927) (lf 1144019866924613643)) (node (node (lf 12013854883) (lf 1144014369366655030) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (lf 3326241) (lf 1144000075715215388))) (node (node (node (lf 11074117765) (lf 1144019866924613672) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 126450683117654) (lf 11879702699) (lf 11879702699)) (lf 131407143526567) (lf 3309935)) (node (node (lf 3288604689) (lf 8043645201829859950636) (lf 3288604689) (lf 3288604689)) (node (lf 11732696719620923834398) (lf 1103490769752735756) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 140203773485287) (lf 94564711235595)) (node (node (lf 14698111123) (lf 1144026463994478644) (lf 14698111123) (lf 14698111123)) (node (lf 128657491845314) (lf 1103503966308384816) (lf 128657491845314) (lf 128657491845314)) (lf 17114775774) (lf 1035947770123173978)) (node (node (lf 30239724216359) (lf 918839883811356736) (lf 30239724216359) (lf 30239724216359)) (node (lf 12618104419007622332438) (lf 7453151215494289850380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3359031) (lf 1053928081825890332))) (node (node (node (lf 9740061023700435124228) (lf 8053768232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132504104607917) (lf 126450683117664) (lf 132504104607917) (lf 132504104607917)) (lf 7584145449) (lf 3219847)) (node (node (lf 10403094675) (lf 1080958476085788716) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1103503964429336596) (lf 13356277955) (lf 13356277955)) (lf 132507124990160) (lf 9060515892)) (node (node (lf 990878240020267148) (lf 119853210615860) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121510062301325) (lf 1103496271203270726) (lf 121510062301325) (lf 121510062301325)) (lf 3260681) (lf 139646433427467)) (node (node (lf 26940786663433) (lf 1035933474257403968) (lf 26940786663433) (lf 26940786663433)) (node (lf 990912328639266970) (lf 999881586956828694) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342663) (lf 85769960849436)))) (node (node (node (node (lf 548883) (lf 1080958476085461032) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 119852807929940) (lf 3020251173) (lf 3020251173)) (node (lf 53332689952801) (lf 828759099599880230) (lf 53332689952801) (lf 53332689952801)) (lf 3408215)) (node (node (lf 112711552835717) (lf 1144040757645852712) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 9372026982006338224234) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1071986469458690250) (lf 85770967351324)) (node (node (lf 10256632915856606773254) (lf 94566053871660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12027736546106338197510) (lf 134703462531104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 105562176651328)) (node (node (lf 10625756967207516225552) (lf 128650914381876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 62128917192781) (lf 738665108095631368) (lf 62128917192781) (lf 62128917192781)) (lf 3277079) (lf 9371720694350722990108))) (node (node (node (lf 1409359877) (lf 100061329932328) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 1144040757645852756) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6778806341) (lf 3391845)) (node (node (lf 1302663) (lf 1144008871808237612) (lf 1302663) (lf 1302663)) (node (lf 1392794) (lf 1103512759717183496) (lf 1392794) (lf 1392794)) (lf 69826572574767) (lf 119855827861544)) (node (node (lf 101165137297544) (lf 981890277923356724) (lf 101165137297544) (lf 101165137297544)) (node (lf 58829979623499) (lf 1103478676869480486) (lf 58829979623499) (lf 58829979623499)) (lf 2007277) (lf 119855827861588)) (node (node (lf 1351717) (lf 1080963973644058678) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 8781650052977196253192) (lf 14698569875) (lf 14698569875)) (lf 3211559) (lf 864776895999770652))) (node (node (node (lf 13221798021) (lf 112158239719464) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 126451891093590) (lf 16040452267) (lf 16040452267)) (lf 131407143297191) (lf 3359091)) (node (node (lf 11879456909) (lf 8855301941074556616748) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 1103512759985618956) (lf 35738356162593) (lf 35738356162593)) (lf 1144046262788374702) (lf 1080958476085461003)) (node (node (lf 18143888236557) (lf 6711574580) (lf 18143888236557) (lf 18143888236557)) (node (lf 42336231399437) (lf 134703463465030) (lf 42336231399437) (lf 42336231399437)) (lf 3195139) (lf 9060679776)) (node (node (lf 88859811120685952419553286) (lf 105559827841088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1558297154224275482) (lf 6272586616372495335436) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162431) (lf 85768350122012))) (node (node (node (lf 1188972292932182022) (lf 1035947767908483112) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1080961229026328720) (lf 126451891093600) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8120999977) (lf 3408255)) (node (node (lf 12013723795) (lf 94564443144236) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 1103478675795738646) (lf 13624729795) (lf 13624729795)) (lf 132506990543024) (lf 8053489671)) (node (node (lf 2214846487) (lf 119854821228596) (lf 2214846487) (lf 2214846487)) (node (lf 8707800064226900869260) (lf 1103503968455868496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195149) (lf 864776894657396764)) (node (node (lf 3288670245) (lf 1035933475465379904) (lf 3288670245) (lf 3288670245)) (node (lf 14832738461) (lf 999900282413105174) (lf 14832738461) (lf 14832738461)) (lf 3342667) (lf 8855491083462813499420)))) (node (node (node (node (lf 1204357) (lf 105557411659816) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 131948912230484) (lf 3020201997) (lf 3020201997)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 918828891648401540) (lf 1144046255204073512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617327796375) (lf 1103464381204840456) (lf 100617327796375) (lf 100617327796375)) (lf 1071985919098699946) (lf 85770967482396)) (node (node (lf 10671546515) (lf 9371999926323713490988) (lf 10671546515) (lf 10671546515)) (node (lf 14027382981) (lf 134706147213344) (lf 14027382981) (lf 14027382981)) (lf 8121147447) (lf 105562176782400)) (node (node (lf 2886000675) (lf 139646433427508) (lf 2886000675) (lf 2886000675)) (node (lf 12396716473473078771728) (lf 6493992579054663139336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3195163) (lf 85767544537116))) (node (node (node (lf 2483134469) (lf 100063611633704) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 139646433427540) (lf 4228259887) (lf 4228259887)) (lf 6913024071) (lf 3342697)) (node (node (lf 1187857) (lf 8043600165833586163756) (lf 1187857) (lf 1187857)) (node (lf 532509) (lf 134699569905676) (lf 532509) (lf 532509)) (lf 110620845065368920025317422) (lf 126450682626059)) (node (node (lf 10404368998033204142090) (lf 1053947873035026484) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 99740291233317385788735498) (lf 1103478677137915946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2089087) (lf 8053751819)) (node (node (lf 55528894341157) (lf 1053942376416755766) (lf 55528894341157) (lf 55528894341157)) (node (lf 186922681647124) (lf 6051198665889813790732) (lf 186922681647124) (lf 186922681647124)) (lf 3162411) (lf 8486367050803601473564))) (node (node (node (lf 188423) (lf 131948912214056) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 119854821277786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1071983720075411622) (lf 3252619)) (node (node (lf 14027202705) (lf 918828890037256236) (lf 14027202705) (lf 14027202705)) (node (lf 1581232) (lf 1103473178103300116) (lf 1581232) (lf 1581232)) (lf 7584211025) (lf 112155286732811)) (node (node (lf 2214830101) (lf 139646433132596) (lf 2214830101) (lf 2214830101)) (node (lf 1495237412451287052) (lf 134706147819630) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3318163) (lf 131948912345095)) (node (node (lf 819750800901554310) (lf 981890277923536960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510733373595) (lf 8191264172823892541452) (lf 121510733373595) (lf 121510733373595)) (lf 3350935) (lf 981870488727535644))) (node (node (node (lf 221195) (lf 6711672872) (lf 221195) (lf 221195)) (node (lf 3691405347) (lf 1080990361923141732) (lf 3691405347) (lf 3691405347)) (lf 1621361844068057128) (lf 9060122635)) (node (node (lf 7748434236364146507923) (lf 981879283209945132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 1103503964563554326) (lf 15235375299) (lf 15235375299)) (lf 1666396739890462770) (lf 864791193073483830)) (node (node (lf 4228112411) (lf 128649974775860) (lf 4228112411) (lf 4228112411)) (node (lf 5436465227) (lf 6124949611188743929864) (lf 5436465227) (lf 5436465227)) (lf 3162383) (lf 85769960357916)) (node (node (lf 10994466657705893576714) (lf 1035940071327039564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 69825498701915) (lf 8191102050933888303130) (lf 69825498701915) (lf 69825498701915)) (lf 3490125) (lf 1144000075715772444))))) (node (node (node (node (node (lf 155653) (lf 94563637493800) (lf 155653) (lf 155653)) (node (lf 129204227498147) (lf 9371927886321861476428) (lf 129204227498147) (lf 129204227498147)) (node (lf 105785658228184424664121374) (lf 999890383049900064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342673)) (node (node (lf 81000833945388945089052676) (lf 126450683117608) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 131949449314404) (lf 1466515) (lf 1466515)) (lf 1630363545429098570) (lf 85770966990876)) (node (node (lf 10182836931262867980292) (lf 9371927868729675431980) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11953940561512599404548) (lf 1103489671180615706) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2023651) (lf 981884783385329718)) (node (node (lf 14966579355) (lf 128649974808628) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 666607515802435592) (lf 6375989323) (lf 6375989323)) (lf 3326223) (lf 7527046286976412385308))) (node (node (node (lf 1597575) (lf 126450682724392) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 131948912312404) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181492323) (lf 999907981276201030) (lf 7181492323) (lf 7181492323)) (lf 3244383)) (node (node (lf 385055) (lf 94563771777068) (lf 385055) (lf 385055)) (node (lf 1107986675685179542) (lf 1103478674856214536) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16175177901) (lf 3489988615)) (node (node (lf 1237141) (lf 981884780365135924) (lf 1237141) (lf 1237141)) (node (lf 1630345) (lf 134701180764196) (lf 1630345) (lf 1630345)) (lf 7986798647) (lf 105562176946240)) (node (node (lf 12013838499) (lf 100062269718582) (lf 12013838499) (lf 12013838499)) (node (lf 131955422757008) (lf 7305658325498614562824) (lf 131955422757008) (lf 131955422757008)) (lf 3211553) (lf 1053928081825628188))) (node (node (node (lf 9463472261) (lf 1035933474257109032) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 6711672918) (lf 4228243495) (lf 4228243495)) (lf 56631493189671) (lf 3506539)) (node (node (lf 2214731785) (lf 7527136367765052981292) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 134702523580428) (lf 69823350956087) (lf 69823350956087)) (lf 140203907735783) (lf 918828887084204043)) (node (node (lf 14698127515) (lf 981896874993221684) (lf 14698127515) (lf 14698127515)) (node (lf 119860459299010) (lf 1103490772168654896) (lf 119860459299010) (lf 119860459299010)) (lf 140204310388959) (lf 9060679766)) (node (node (lf 11074289796) (lf 918839882871832640) (lf 11074289796) (lf 11074289796)) (node (lf 65426780905495) (lf 666609714825691148) (lf 65426780905495) (lf 65426780905495)) (lf 3244337) (lf 85767679016988))) (node (node (node (lf 1368199) (lf 6711590952) (lf 1368199) (lf 1368199)) (node (lf 132503030849709) (lf 8855491117547673960538) (lf 132503030849709) (lf 132503030849709)) (lf 8121016421) (lf 3506553)) (node (node (lf 3422724115) (lf 94564711563308) (lf 3422724115) (lf 3422724115)) (node (lf 6644342851) (lf 1103490770289606676) (lf 6644342851) (lf 6644342851)) (lf 132507192107185) (lf 119855827861556)) (node (node (lf 86321998758028) (lf 131948912230452) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713566560397) (lf 1103496271069052996) (lf 112713566560397) (lf 112713566560397)) (lf 3178761) (lf 128650914381835)) (node (node (lf 26940786663461) (lf 981890279936835648) (lf 26940786663461) (lf 26940786663461)) (node (lf 999920078253867210) (lf 8781397857995132813332) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227975) (lf 1035913683048103964)))) (node (node (node (node (lf 286731) (lf 94564711235624) (lf 286731) (lf 286731)) (node (lf 1053937981860438178) (lf 1035940072535146572) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 139652943790238) (lf 828759099465662500) (lf 139652943790238) (lf 139652943790238)) (lf 3473749)) (node (node (lf 112711552868493) (lf 1053968763756265512) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 9372026979807314968678) (lf 34638307581975) (lf 34638307581975)) (lf 131407411962059) (lf 864776899422322716)) (node (node (lf 1237015) (lf 1035922479141126188) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 16443179040) (lf 1630279) (lf 1630279)) (lf 1859763) (lf 1144014369970962486)) (node (node (lf 10625612834976808796176) (lf 1080990361923141684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449862223) (lf 675614715057192968) (lf 7449862223) (lf 7449862223)) (lf 3162391) (lf 8633850931400998748188))) (node (node (node (lf 873787397950718084) (lf 139646432870440) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1062946280693907620) (lf 139646433263700) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 15504007331) (lf 3440993)) (node (node (lf 1187975) (lf 1053936877918650412) (lf 1187975) (lf 1187975)) (node (lf 12013887643) (lf 1103490769484300296) (lf 12013887643) (lf 12013887643)) (lf 69826572574827) (lf 105562176487464)) (node (node (lf 1220745) (lf 918839882200645684) (lf 1220745) (lf 1220745)) (node (lf 1712265) (lf 1103496268921569316) (lf 1712265) (lf 1712265)) (lf 16577781943) (lf 981896874993221643)) (node (node (lf 15235080355) (lf 981884781036519478) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 882780298319216648) (lf 6107619411) (lf 6107619411)) (lf 3195173) (lf 7084369465202851627036))) (node (node (node (lf 13221601413) (lf 112155958018088) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 131948912345174) (lf 11879702695) (lf 11879702695)) (lf 127008828350631) (lf 3342703)) (node (node (lf 5436088337) (lf 864785692898099244) (lf 5436088337) (lf 5436088337)) (node (lf 96114251527134608588390430) (lf 1103492968776024076) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 131407411994799) (lf 1053936877918584839)) (node (node (lf 981871590655615122) (lf 5772050484) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1679437) (lf 1103512762401538096) (lf 1679437) (lf 1679437)) (lf 17114710238) (lf 119854821228555)) (node (node (lf 56628540153895) (lf 918839885153534016) (lf 56628540153895) (lf 56628540153895)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (lf 3408183) (lf 1080949679992766492))) (node (node (node (lf 1188959098322862084) (lf 139646433148968) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030833297) (lf 131948912345184) (lf 132503030833297) (lf 132503030833297)) (lf 8121016361) (lf 3416479)) (node (node (lf 12013707411) (lf 94566053740588) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1103512760522489876) (lf 13624713411) (lf 13624713411)) (lf 132507124990128) (lf 6711312395)) (node (node (lf 120956816359564) (lf 119853479051316) (lf 120956816359564) (lf 120956816359564)) (node (lf 130306155323533) (lf 1103503967784779846) (lf 130306155323533) (lf 130306155323533)) (lf 3293449) (lf 774704900767809564)) (node (node (lf 3288670247) (lf 1080969471202197568) (lf 3288670247) (lf 3288670247)) (node (lf 999919527894007962) (lf 828753600967917590) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162443) (lf 1144000075715608604)))) (node (node (node (node (lf 548899) (lf 94566053412904) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 6443155540) (lf 24741897609229) (lf 24741897609229)) (node (lf 193520556818512) (lf 101166210334758) (lf 193520556818512) (lf 193520556818512)) (lf 3424599)) (node (node (lf 112711552966797) (lf 1080992560946429992) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 1144046255204139120) (lf 101717107957927) (lf 101717107957927)) (lf 1071986469458690218) (lf 85767544340491)) (node (node (lf 10256777031044682629126) (lf 1144008871808630828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98531217821735768159698950) (lf 134703730999328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523817079) (lf 105562176667712)) (node (node (lf 1335331) (lf 1144042956669141044) (lf 1335331) (lf 1335331)) (node (lf 53331750395921) (lf 747672307484590088) (lf 53331750395921) (lf 53331750395921)) (lf 3293463) (lf 819740897712701468))) (node (node (node (lf 2483101701) (lf 100062269456424) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1080992560946430036) (lf 1433647) (lf 1433647)) (lf 6778560549) (lf 3424613)) (node (node (lf 1433735) (lf 7084369473998944649260) (lf 1433735) (lf 1433735)) (node (lf 11946770586) (lf 1103463281961631756) (lf 11946770586) (lf 11946770586)) (lf 69826438324327) (lf 9060483112)) (node (node (lf 1269787) (lf 105559559241780) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 134702523793446) (lf 58829979639883) (lf 58829979639883)) (lf 2007261) (lf 9060515924)) (node (node (lf 29140078370853) (lf 100063612010550) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860928987282) (lf 5534689831825006821388) (lf 119860928987282) (lf 119860928987282)) (lf 3227943) (lf 8043645193033766928412))) (node (node (node (lf 7231862348606289805445) (lf 6443139112) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 131949449314390) (lf 16040452263) (lf 16040452263)) (lf 135805189808295) (lf 3391859)) (node (node (lf 14026940557) (lf 864785694508711980) (lf 14026940557) (lf 14026940557)) (node (lf 12953518256) (lf 1103466581033435156) (lf 12953518256) (lf 12953518256)) (lf 1144046262788341934) (lf 94566053412875)) (node (node (lf 15944730714125) (lf 128649974677556) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388872717) (lf 134703731900490) (lf 44535388872717) (lf 44535388872717)) (lf 3252619) (lf 8053850123)) (node (node (lf 88859811120685952352403462) (lf 1053947873035190336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1558297154224209946) (lf 8781343810401557757964) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244351) (lf 85768618557468))) (node (node (node (lf 1122437) (lf 1080983764853276712) (lf 1122437) (lf 1122437)) (node (lf 1080969475564880016) (lf 128650914381920) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 8121098281) (lf 3441023)) (node (node (lf 14161207443) (lf 94564711579692) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 134702523662358) (lf 14161600707) (lf 14161600707)) (lf 974947) (lf 9060679732)) (node (node (lf 4228128799) (lf 1144034160575987764) (lf 4228128799) (lf 4228128799)) (node (lf 8707854109071898132620) (lf 1103512764549021776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3244301) (lf 85768618180636)) (node (node (lf 2751766537) (lf 1053947873974894656) (lf 2751766537) (lf 2751766537)) (node (lf 121510666272924) (lf 8191246163922941165590) (lf 121510666272924) (lf 121510666272924)) (lf 3375437) (lf 1053928082765594652)))) (node (node (node (node (lf 1335429) (lf 5637570600) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 8053768276) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913040483) (lf 936849888703545382) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 918828892453732493) (lf 819749693805723692) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 828762948696850582) (lf 134699301470216) (lf 828762948696850582) (lf 828762948696850582)) (lf 16175177963) (lf 1035913685262712860)) (node (node (lf 12282159251) (lf 1080958476622889004) (lf 12282159251) (lf 12282159251)) (node (lf 1630405) (lf 1103473179177041956) (lf 1630405) (lf 1630405)) (lf 8523800679) (lf 105559827677195)) (node (node (lf 3422871587) (lf 864791189785149494) (lf 3422871587) (lf 3422871587)) (node (lf 16174948557) (lf 828752500516749320) (lf 16174948557) (lf 16174948557)) (lf 3244315) (lf 981870486713958428))) (node (node (node (lf 4630618117) (lf 105558753935400) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 119853210615894) (lf 7449485359) (lf 7449485359)) (lf 7449927751) (lf 3359083)) (node (node (lf 1140957193) (lf 819749696624312364) (lf 1140957193) (lf 1140957193)) (node (lf 434221) (lf 1103472078054785036) (lf 434221) (lf 434221)) (lf 110621361578709332299202606) (lf 9060679720)) (node (node (lf 10404368998033136959498) (lf 1080969471201902644) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 120410282221763) (lf 134702523826218) (lf 120410282221763) (lf 120410282221763)) (lf 69826438225983) (lf 139647037456468)) (node (node (lf 88253503491431971867082756) (lf 9371999931821271629878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 186922681532436) (lf 6124985642184786214924) (lf 186922681532436) (lf 186922681532436)) (lf 3195179) (lf 8633941003393546321948))) (node (node (node (lf 319495) (lf 8053751848) (lf 319495) (lf 319495)) (node (lf 91882494582086001678942224) (lf 1035947767908565082) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1108012517094375590) (lf 3375481)) (node (node (lf 936845489248239752) (lf 9371864818334892130348) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1597507) (lf 1103478675661520916) (lf 1597507) (lf 1597507)) (lf 7584210993) (lf 9060384820)) (node (node (lf 2214830093) (lf 119852807929908) (lf 2214830093) (lf 2214830093)) (node (lf 114912724082885) (lf 134703328297022) (lf 114912724082885) (lf 114912724082885)) (lf 3326211) (lf 131948912345099)) (node (node (lf 1035923583015338118) (lf 105559827857472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610245066955) (lf 999880487445200916) (lf 122610245066955) (lf 122610245066955)) (lf 3178821) (lf 85768618639388))) (node (node (node (lf 352267) (lf 126450683084840) (lf 352267) (lf 352267)) (node (lf 1499315) (lf 126451891093604) (lf 1499315) (lf 1499315)) (lf 1925227) (lf 100064618266635)) (node (node (lf 1220629) (lf 981879283478380588) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1103512760656707606) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 918834388602028086)) (node (node (lf 4228112407) (lf 131948912312372) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 630578718783406088) (lf 5436465223) (lf 5436465223)) (lf 3211535) (lf 1144000075715117084)) (node (node (lf 90068884478223274941366282) (lf 1080976068271833164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332690001999) (lf 747687700647411744) (lf 53332690001999) (lf 53332690001999)) (lf 3178833) (lf 94561490010152))))) (node (node (node (node (node (lf 286725) (lf 94563771711528) (lf 286725) (lf 286725)) (node (lf 15772000427) (lf 112158239883340) (lf 15772000427) (lf 15772000427)) (node (lf 140202699612319) (lf 999907975236206624) (lf 140202699612319) (lf 140202699612319)) (lf 3375445)) (node (node (lf 81000834017446539126980612) (lf 131948912345128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557072917) (lf 1144046255204073572) (lf 3557072917) (lf 3557072917)) (lf 1630363545429098538) (lf 774704900767711243)) (node (node (lf 10537312403) (lf 94564711661612) (lf 10537312403) (lf 10537312403)) (node (lf 13758931139) (lf 1103496268250480666) (lf 13758931139) (lf 13758931139)) (lf 2023635) (lf 1035927978913873974)) (node (node (lf 14966579351) (lf 131948912345140) (lf 14966579351) (lf 14966579351)) (node (lf 7449731147) (lf 7674512142180183867400) (lf 7449731147) (lf 7449731147)) (lf 3195157) (lf 774704903452196892))) (node (node (node (lf 1335443) (lf 128649974415400) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 8053850196) (lf 97318390243469) (lf 97318390243469)) (node (lf 6913024035) (lf 1071965575314260038) (lf 6913024035) (lf 6913024035)) (lf 3318163)) (node (node (lf 647199) (lf 981879282806980652) (lf 647199) (lf 647199)) (node (lf 1107986125593821334) (lf 134702523547656) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15906480301) (lf 9060122664)) (node (node (lf 12416376969) (lf 100062001020980) (lf 12416376969) (lf 12416376969)) (node (lf 1712325) (lf 1103489671851704356) (lf 1712325) (lf 1712325)) (lf 7986667575) (lf 105561169854475)) (node (node (lf 15235063971) (lf 1035927976699150390) (lf 15235063971) (lf 15235063971)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (lf 3244321) (lf 1080949679992504348))) (node (node (node (lf 11074084997) (lf 1080969471201902632) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 128649974775894) (lf 7449468967) (lf 7449468967)) (lf 61029808136231) (lf 3162479)) (node (node (lf 3288473609) (lf 864785692092792876) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672815) (lf 134699570151436) (lf 69823216672815) (lf 69823216672815)) (lf 132507192058031) (lf 94563637493771)) (node (node (lf 10671579283) (lf 112156629106740) (lf 10671579283) (lf 10671579283)) (node (lf 128656552321218) (lf 1103492971191943216) (lf 128656552321218) (lf 128656552321218)) (lf 140204243271902) (lf 8053768203)) (node (node (lf 11544076420) (lf 8043699256020504772672) (lf 11544076420) (lf 11544076420)) (node (lf 12618104422856248672326) (lf 7231790286609372577804) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309873) (lf 981870486714220572))) (node (node (node (lf 1630343) (lf 126450683002920) (lf 1630343) (lf 1630343)) (node (lf 132504104607919) (lf 1080983765390327898) (lf 132504104607919) (lf 132504104607919)) (lf 6913040425) (lf 3539321)) (node (node (lf 1812127763) (lf 1035922479140995116) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 1103492969312894996) (lf 5033746499) (lf 5033746499)) (lf 132507191877809) (lf 119852807651339)) (node (node (lf 120956816408724) (lf 8053768244) (lf 120956816408724) (lf 120956816408724)) (node (lf 121509793849485) (lf 1103503967650562116) (lf 121509793849485) (lf 121509793849485)) (lf 3211529) (lf 131949449314315)) (node (node (lf 22542605918217) (lf 105559827939392) (lf 22542605918217) (lf 22542605918217)) (node (lf 999920078253867162) (lf 8191237155624174780436) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260743) (lf 1053928081826021404)))) (node (node (node (node (lf 548875) (lf 1035922479140667432) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 1080976068808933452) (lf 1417261) (lf 1417261)) (node (lf 17047478430) (lf 909828290805055524) (lf 17047478430) (lf 17047478430)) (lf 3490133)) (node (node (lf 95118293049477) (lf 1080990361923141672) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578662) (lf 1144040757646000230) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407411765419) (lf 918820094950866972)) (node (node (lf 47832446984211) (lf 1053936877919043628) (lf 47832446984211) (lf 47832446984211)) (node (lf 56630687883331) (lf 16442179616) (lf 56630687883331) (lf 56630687883331)) (lf 1728691) (lf 918839882200645639)) (node (node (lf 10625756950164884652048) (lf 126451891093556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (lf 3211543) (lf 8855211860285916020764))) (node (node (node (lf 1089541) (lf 918834384642424872) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 1053968763756265556) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15772442819) (lf 3490145)) (node (node (lf 1302673) (lf 1080958476085526572) (lf 1302673) (lf 1302673)) (node (lf 1458346) (lf 1103496267042521096) (lf 1458346) (lf 1458346)) (lf 69826572574823) (lf 9060384808)) (node (node (lf 1515669) (lf 105558753935412) (lf 1515669) (lf 1515669)) (node (lf 114362498449544) (lf 1103503965503078436) (lf 114362498449544) (lf 114362498449544)) (lf 139654554501302) (lf 112158239719435)) (node (node (lf 12013887651) (lf 100062269800502) (lf 12013887651) (lf 12013887651)) (node (lf 5839151123) (lf 936823494652968968) (lf 5839151123) (lf 5839151123)) (lf 3309861) (lf 819740900799725596))) (node (node (node (lf 11074183301) (lf 112156897542184) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 8053882966) (lf 16040468655) (lf 16040468655)) (lf 135805726941383) (lf 3408241)) (node (node (lf 5436219409) (lf 864785693166534700) (lf 5436219409) (lf 5436219409)) (node (lf 11732696719070564040734) (lf 1103496267310956556) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140203773485231) (lf 1053936879865249836)) (node (node (lf 1286173) (lf 119852807913524) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 16443179070) (lf 44535388921925) (lf 44535388921925)) (lf 3162371) (lf 1144034161180262490)) (node (node (lf 88858040197222780681601030) (lf 105558888316992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (lf 3424567) (lf 1144000075715477532))) (node (node (node (lf 9740061023700435124228) (lf 119853210615848) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132504104607889) (lf 8053882976) (lf 132504104607889) (lf 132504104607889)) (lf 8121098341) (lf 3359103)) (node (node (lf 14161191059) (lf 1144008871808499756) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 134700240994326) (lf 14161584323) (lf 14161584323)) (lf 1085498367919390896) (lf 126452897726516)) (node (node (lf 1302559) (lf 1053962166686400564) (lf 1302559) (lf 1302559)) (node (lf 8707854109071898132676) (lf 1103496271471706186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326217) (lf 85765396955164)) (node (node (lf 2751782921) (lf 105561170149440) (lf 2751782921) (lf 2751782921)) (node (lf 14832853197) (lf 7305658333195195957270) (lf 14832853197) (lf 14832853197)) (lf 3195211) (lf 8855473069064303984668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808172072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251149) (lf 6711590996) (lf 3020251149) (lf 3020251149)) (node (lf 193520556818464) (lf 882806693175001126) (lf 193520556818464) (lf 193520556818464)) (lf 3490135)) (node (node (lf 774704907479523460) (lf 128650914381864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107859607) (lf 1103458883646619656) (lf 101717107859607) (lf 101717107859607)) (lf 1071986469458493610) (lf 85770967367708)) (node (node (lf 10256777044239291965446) (lf 1035922480349102124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15503777987) (lf 134704133701664) (lf 15503777987) (lf 15503777987)) (lf 8121147495) (lf 981890280943468608)) (node (node (lf 2617548835) (lf 131949449314356) (lf 2617548835) (lf 2617548835)) (node (lf 12396644407632502292496) (lf 999873890375434248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3326231) (lf 864776894657495068))) (node (node (node (lf 4630585349) (lf 1035927976698888232) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 1144042956669141076) (lf 3288719403) (lf 3288719403)) (lf 1603336999258325028) (lf 3506533)) (node (node (lf 1433759) (lf 819749695819005996) (lf 1433759) (lf 1433759)) (node (lf 532533) (lf 1103464381473275916) (lf 532533) (lf 532533)) (lf 69826438324303) (lf 6711214087)) (node (node (lf 10404098780955983101962) (lf 105559827677236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 99739700883462732043010058) (lf 1103489671985922086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941725) (lf 126452897726548)) (node (node (lf 55528357437477) (lf 1035927977907241014) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734814781461) (lf 5682263784414951669772) (lf 46734814781461) (lf 46734814781461)) (lf 3260711) (lf 864776896805077020))) (node (node (node (lf 1105927) (lf 6711574568) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 139646433427542) (lf 1450033) (lf 1450033)) (lf 1108016365720846534) (lf 3424627)) (node (node (lf 11879456905) (lf 9371810775139363586092) (lf 11879456905) (lf 11879456905)) (node (lf 12953518256) (lf 134700106776596) (lf 12953518256) (lf 12953518256)) (lf 1144045712696983726) (lf 100064618266676)) (node (node (lf 1946378261) (lf 131948912214068) (lf 1946378261) (lf 1946378261)) (node (lf 1495239061920104516) (lf 134704134553680) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3260675) (lf 139647037456480)) (node (node (lf 127005875298467) (lf 105561170018368) (lf 127005875298467) (lf 127005875298467)) (node (lf 1558295504352788506) (lf 828753600296828940) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277119) (lf 981870487385358364))) (node (node (node (lf 1187977) (lf 119854821228584) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 131949449314400) (lf 1466419) (lf 1466419)) (lf 1621357445350457384) (lf 3506559)) (node (node (lf 12013756563) (lf 1053936877918928940) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 134700241240086) (lf 15235342531) (lf 15235342531)) (lf 974931) (lf 8053489675)) (node (node (lf 6375612447) (lf 6711672884) (lf 6375612447) (lf 6375612447)) (node (lf 8707854107422429315212) (lf 5460866824533992112136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260685) (lf 1035913683047612444)) (node (node (lf 3288670217) (lf 1080969471739166784) (lf 3288670217) (lf 3288670217)) (node (lf 1826911) (lf 828752501724708890) (lf 1826911) (lf 1826911)) (lf 3391821) (lf 1080949680529866780)))) (node (node (node (node (lf 1597573) (lf 119852807651368) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 119853210615892) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181475939) (lf 999900283486847014) (lf 7181475939) (lf 7181475939)) (lf 3473755)) (node (node (lf 253969) (lf 864785690750517292) (lf 253969) (lf 253969)) (node (lf 1107986675685277862) (lf 1103472077786349576) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15906726093) (lf 85770967646236)) (node (node (lf 12282224791) (lf 1144008871808794668) (lf 12282224791) (lf 12282224791)) (node (lf 13356277897) (lf 1103475378200330276) (lf 13356277897) (lf 13356277897)) (lf 8523800663) (lf 1035933476472012864)) (node (node (lf 6644097059) (lf 864791192066850870) (lf 6644097059) (lf 6644097059)) (node (lf 14027432081) (lf 738665109840494600) (lf 14027432081) (lf 14027432081)) (lf 3277083) (lf 85768349843484))) (node (node (node (lf 2483200005) (lf 105558888153128) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 119853479051350) (lf 3154468903) (lf 3154468903)) (lf 7449927719) (lf 3391851)) (node (node (lf 2214731789) (lf 819749696892747820) (lf 2214731789) (lf 2214731789)) (node (lf 434205) (lf 1103473177566429196) (lf 434205) (lf 434205)) (lf 132507192090855) (lf 139647037456424)) (node (node (lf 87421711769747) (lf 105561169854516) (lf 87421711769747) (lf 87421711769747)) (node (lf 129206375243971) (lf 1103503965905731626) (lf 129206375243971) (lf 129206375243971)) (lf 1720444884563640414) (lf 119855827861590)) (node (node (lf 88255274378863047984037892) (lf 1080963974181027894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 52232641470535) (lf 6272559594774731063308) (lf 52232641470535) (lf 52232641470535)) (lf 3244331) (lf 8855301932278463594524))) (node (node (node (lf 581639) (lf 139646433132584) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191824) (lf 1080983764853358682) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1108016365720617126) (lf 3408249)) (node (node (lf 1204243) (lf 94563772039212) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 134702523645972) (lf 4765294659) (lf 4765294659)) (lf 62129856716849) (lf 5637570571)) (node (node (lf 1946329101) (lf 6443155508) (lf 1946329101) (lf 1946329101)) (node (lf 121510062301387) (lf 134703462531134) (lf 121510062301387) (lf 121510062301387)) (lf 3514795) (lf 139646433263627)) (node (node (lf 1035927981061849222) (lf 981890278326222912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122610245066907) (lf 828753600833699860) (lf 122610245066907) (lf 122610245066907)) (lf 3195205) (lf 1053928081825988636))) (node (node (node (lf 614411) (lf 131948912312360) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1144040757645852772) (lf 12282388643) (lf 12282388643)) (lf 61030076801099) (lf 105562176487435)) (node (node (lf 46732801122323) (lf 8634058105779951190060) (lf 46732801122323) (lf 46732801122323)) (node (lf 55531042021443) (lf 134700509429786) (lf 55531042021443) (lf 55531042021443)) (lf 2007267) (lf 100064618512438)) (node (node (lf 6375596055) (lf 8053850164) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 7674476113383164837896) (lf 6376005711) (lf 6376005711)) (lf 3244303) (lf 774704901304713244)) (node (node (lf 10994736874783047434250) (lf 112158239785036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 69825498701911) (lf 101166210138144) (lf 69825498701911) (lf 69825498701911)) (lf 3211601) (lf 819749693805658152))))) (node (node (node (node (node (lf 548869) (lf 981879282806915112) (lf 548869) (lf 548869)) (node (lf 15772016811) (lf 1080976068271964236) (lf 15772016811) (lf 15772016811)) (node (lf 17047478490) (lf 6494001601647080685604) (lf 17047478490) (lf 17047478490)) (lf 3391829)) (node (node (lf 95118293082253) (lf 8053882920) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 139646433427556) (lf 1499191) (lf 1499191)) (lf 1630363545428901930) (lf 85770967089180)) (node (node (lf 10537312389) (lf 1053936877919010860) (lf 10537312389) (lf 10537312389)) (node (lf 13758931077) (lf 134701180551200) (lf 13758931077) (lf 13758931077)) (lf 2023603) (lf 1080963975187660854)) (node (node (lf 122056462254230) (lf 8053882932) (lf 122056462254230) (lf 122056462254230)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (lf 3227925) (lf 774704904525938716))) (node (node (node (lf 1597587) (lf 131948911951912) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 126450683117652) (lf 130304007577765) (lf 130304007577765)) (lf 15772475619) (lf 3375457)) (node (node (lf 647215) (lf 94564442865708) (lf 647215) (lf 647215)) (node (lf 12953526455) (lf 134699301715976) (lf 12953526455) (lf 12953526455)) (lf 1957999) (lf 3489988619)) (node (node (lf 1237129) (lf 100062269456436) (lf 1237129) (lf 1237129)) (node (lf 14027366537) (lf 1103490771363348516) (lf 14027366537) (lf 14027366537)) (lf 17114783975) (lf 1144019867529101376)) (node (node (lf 11476983971) (lf 100063611895862) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 8191102041038283653128) (lf 5839167571) (lf 5839167571)) (lf 3277089) (lf 85769960456220))) (node (node (node (lf 10000375941) (lf 105561169854504) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 8053850198) (lf 7449600047) (lf 7449600047)) (lf 131407143526599) (lf 3285391)) (node (node (lf 5435957257) (lf 864785692227010604) (lf 5435957257) (lf 5435957257)) (node (lf 11732417495893667069982) (lf 1103489670241091596) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 140203907735727) (lf 981879282806915083)) (node (node (lf 14698143899) (lf 112158239719476) (lf 14698143899) (lf 14698143899)) (node (lf 128657491853515) (lf 1103496269726875696) (lf 128657491853515) (lf 128657491853515)) (lf 17114775790) (lf 139647037456470)) (node (node (lf 30239321546787) (lf 918839883542921280) (lf 30239321546787) (lf 30239321546787)) (node (lf 12618104422856248672278) (lf 7305577262904345001996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326257) (lf 85768350105628))) (node (node (node (lf 1122313) (lf 131948912230440) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 1144034160576233562) (lf 106114751766673) (lf 106114751766673)) (lf 8121098343) (lf 3187075)) (node (node (lf 10134659219) (lf 1053936877918912556) (lf 10134659219) (lf 10134659219)) (node (lf 6644359235) (lf 1103496267847827476) (lf 6644359235) (lf 6644359235)) (lf 132507057660081) (lf 9060483124)) (node (node (lf 120956816408716) (lf 139646433148980) (lf 120956816408716) (lf 120956816408716)) (node (lf 130305886871693) (lf 1103512763743715396) (lf 130305886871693) (lf 130305886871693)) (lf 3227913) (lf 139647037456504)) (node (node (lf 2751782949) (lf 105561170116672) (lf 2751782949) (lf 2751782949)) (node (lf 999920078253801626) (lf 8191246162823429537812) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293511) (lf 1080949679992897564)))) (node (node (node (node (lf 286739) (lf 1053936877918584872) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1144026463994839116) (lf 26941055131685) (lf 26941055131685)) (node (lf 139652943790238) (lf 828755801064947750) (lf 139652943790238) (lf 139652943790238)) (lf 3359063)) (node (node (lf 112710479093893) (lf 126451891093544) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578646) (lf 1080992561483350122) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 129207851638955) (lf 918820090991050763)) (node (node (lf 47832447049751) (lf 1080958476085919788) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027664488512300269574) (lf 134703328296992) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1108019663920054450) (lf 918839886160166976)) (node (node (lf 87046201075363972919820304) (lf 1080992560946430004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 53331750412365) (lf 8191029983444245594120) (lf 53331750412365) (lf 53331750412365)) (lf 3227927) (lf 774704905868115996))) (node (node (node (lf 872488965) (lf 100061195714600) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 1080990361923141716) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15772442787) (lf 3514795)) (node (node (lf 1433745) (lf 94566053478444) (lf 1433745) (lf 1433745)) (node (lf 1458330) (lf 1103503963624030216) (lf 1458330) (lf 1458330)) (lf 62129856897071) (lf 9060401192)) (node (node (lf 1515657) (lf 105558888153140) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 1103512761596231716) (lf 1663051) (lf 1663051)) (lf 25233924214) (lf 9060401236)) (node (node (lf 15235113123) (lf 100063611977782) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (lf 3162407) (lf 7527136358968959959068))) (node (node (node (lf 13221666949) (lf 1035940071326973992) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 139646433263702) (lf 11745452199) (lf 11745452199)) (lf 135805726941351) (lf 3482023)) (node (node (lf 9731940489) (lf 8633941012189639344172) (lf 9731940489) (lf 9731940489)) (node (lf 1581121) (lf 1103503963892465676) (lf 1581121) (lf 1581121)) (lf 1080995317913796782) (lf 1053936877918584843)) (node (node (lf 18143888236565) (lf 6443139124) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921869) (lf 134703329247300) (lf 44535388921869) (lf 44535388921869)) (lf 3187075) (lf 9060515936)) (node (node (lf 88859811084653856798556166) (lf 981890277923520576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1558297154224275530) (lf 8781316788803793485836) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522871) (lf 981870486714236956))) (node (node (node (lf 1188972292462395396) (lf 119853479051304) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 864788446912544912) (lf 139646433263712) (lf 864788446912544912) (lf 864788446912544912)) (lf 7584129065) (lf 3383707)) (node (node (lf 10403111059) (lf 981879282807259180) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 1103472078725873686) (lf 15235326147) (lf 15235326147)) (lf 132507124760752) (lf 128651921014836)) (node (node (lf 2214846491) (lf 1080983764853276724) (lf 2214846491) (lf 2214846491)) (node (lf 8117504253868195217548) (lf 1103503968053215306) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178765) (lf 819740897712603164)) (node (node (lf 26940786647049) (lf 1144019866924908608) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832853149) (lf 8191102048734865047574) (lf 14832853149) (lf 14832853149)) (lf 3244363) (lf 1035913684256079900)))) (node (node (node (node (lf 1106053) (lf 100059182432296) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 126450683002964) (lf 26941055082509) (lf 26941055082509)) (node (lf 193520556703776) (lf 891813892429758502) (lf 193520556703776) (lf 193520556703776)) (lf 3359067)) (node (node (lf 918820095555379332) (lf 131949449314344) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669479) (lf 1103463281693196296) (lf 135802102669479) (lf 135802102669479)) (lf 1062978719843958954) (lf 85770967449628)) (node (node (lf 84023517546408279781031942) (lf 1053936878858616876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 126457193447558) (lf 134705073340448) (lf 126457193447558) (lf 126457193447558)) (lf 8121147479) (lf 105559559241739)) (node (node (lf 2885984291) (lf 1144046255204073524) (lf 2885984291) (lf 2885984291)) (node (lf 12396716465226540220432) (lf 6125057697579801018376) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162395) (lf 918820090991247388))) (node (node (node (lf 1409392645) (lf 1080963973643681832) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1144046255204073556) (lf 3288719399) (lf 3288719399)) (lf 1892455) (lf 3309929)) (node (node (lf 95668115996806) (lf 819749695953223724) (lf 95668115996806) (lf 95668115996806)) (node (lf 532525) (lf 1103466580496564236) (lf 532525) (lf 532525)) (lf 69826438291535) (lf 6711214091)) (node (node (lf 85232590831888008332066826) (lf 1035933474257109044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99740291179273090748661770) (lf 1103496269055787046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16376496348) (lf 9060679764)) (node (node (lf 55528894308389) (lf 9371981917422762115126) (lf 55528894308389) (lf 55528894308389)) (node (lf 186922681647172) (lf 666609712812425228) (lf 186922681647172) (lf 186922681647172)) (lf 3309863) (lf 864776897073512476))) (node (node (node (lf 73735) (lf 126450682986536) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 119853479100506) (lf 35737416605737) (lf 35737416605737)) (lf 1108016365720846502) (lf 3506547)) (node (node (lf 14026940553) (lf 918828888695078956) (lf 14026940553) (lf 14026940553)) (node (lf 1581240) (lf 1103472078591655956) (lf 1581240) (lf 1581240)) (lf 1974385) (lf 105562176487476)) (node (node (lf 18143888187405) (lf 8053751860) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495239061920104460) (lf 134705074077790) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3285391) (lf 126450683117579)) (node (node (lf 127005875364007) (lf 1144019866924777536) (lf 127005875364007) (lf 127005875364007)) (node (lf 122610379350171) (lf 7674638245168773726220) (lf 122610379350171) (lf 122610379350171)) (lf 3309887) (lf 8855419025868775440412))) (node (node (node (lf 106507) (lf 1144034160575987752) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 139646433427552) (lf 3691421747) (lf 3691421747)) (lf 1621361844068073512) (lf 85770966892555)) (node (node (lf 14161240211) (lf 94566053756972) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1103496267982045206) (lf 14161633475) (lf 14161633475)) (lf 811091) (lf 139647037456436)) (node (node (lf 2080595991) (lf 126450683084852) (lf 2080595991) (lf 2080595991)) (node (lf 8707854109071898083468) (lf 5534653800828964536328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326221) (lf 1080949679992406044)) (node (node (lf 1400875) (lf 1144019866925072448) (lf 1400875) (lf 1400875)) (node (lf 53332690034775) (lf 828753601236353050) (lf 53332690034775) (lf 53332690034775)) (lf 3457357) (lf 9372026939125384740892)))) (node (node (node (node (lf 1204359) (lf 6442876968) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 119854821228628) (lf 130304007577771) (lf 130304007577771)) (node (lf 6778806339) (lf 1071957877524906022) (lf 6778806339) (lf 6778806339)) (lf 3490139)) (node (node (lf 385041) (lf 918828887084269612) (lf 385041) (lf 385041)) (node (lf 1107986675685277846) (lf 1103473177297993736) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15906726061) (lf 85769960259595)) (node (node (lf 100615985488019) (lf 100061195714612) (lf 100615985488019) (lf 100615985488019)) (node (lf 1712327) (lf 1103478676735262756) (lf 1712327) (lf 1712327)) (lf 8523800631) (lf 1053947874981527616)) (node (node (lf 11208532131) (lf 918834387595395126) (lf 11208532131) (lf 11208532131)) (node (lf 132505178579089) (lf 6494001586253917896712) (lf 132505178579089) (lf 132505178579089)) (lf 3293467) (lf 85768618278940))) (node (node (node (lf 4630683653) (lf 105559559241768) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 1035947767908483158) (lf 4228243499) (lf 4228243499)) (lf 6912794663) (lf 3441003)) (node (node (lf 3288473613) (lf 8633895976193365557292) (lf 3288473613) (lf 3288473613)) (node (lf 368669) (lf 1103475376589717516) (lf 368669) (lf 368669)) (lf 140203907735787) (lf 139646432772107)) (node (node (lf 10671595675) (lf 1144019866924613684) (lf 10671595675) (lf 10671595675)) (node (lf 129207314784459) (lf 134702523875376) (lf 129207314784459) (lf 129207314784459)) (lf 1720444884563640382) (lf 9060515926)) (node (node (lf 94569074278532) (lf 1144014369366933558) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834326425623) (lf 6493920523659648335884) (lf 47834326425623) (lf 47834326425623)) (lf 3309867) (lf 864776898415689756))) (node (node (node (lf 1122439) (lf 119852807929896) (lf 1122439) (lf 1122439)) (node (lf 91882494649641645491159056) (lf 119854821310554) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 9076870067985174806694) (lf 3424633)) (node (node (lf 1543675923) (lf 981879282807242796) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 134700107022356) (lf 5033730115) (lf 5033730115)) (lf 7583965233) (lf 9060401204)) (node (node (lf 86322065875085) (lf 6711590964) (lf 86322065875085) (lf 86322065875085)) (node (lf 130306155323595) (lf 134704133701694) (lf 130306155323595) (lf 130306155323595)) (lf 3547567) (lf 126452897874022)) (node (node (lf 1035927981531652230) (lf 981890278594658368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122610245001371) (lf 7305658332095684329492) (lf 122610245001371) (lf 122610245001371)) (lf 3227973) (lf 1080949679992864796))) (node (node (node (lf 1155085) (lf 8053850152) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1080992560946430052) (lf 12282388627) (lf 12282388627)) (lf 61030076604459) (lf 9060401163)) (node (node (lf 46732801187861) (lf 8855419034664868462636) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 1103472078994309146) (lf 55531042086981) (lf 55531042086981)) (lf 2007251) (lf 100064618528822)) (node (node (lf 6375858207) (lf 139646433230900) (lf 6375858207) (lf 6375858207)) (node (lf 7449747535) (lf 5534689829625983565832) (lf 7449747535) (lf 7449747535)) (lf 3260687) (lf 6715389547731715719196)) (node (node (lf 11745468587) (lf 112156629188684) (lf 11745468587) (lf 11745468587)) (node (lf 53332690001951) (lf 891803990382395424) (lf 53332690001951) (lf 53332690001951)) (lf 3244369) (lf 864785690750451752))))))
set_option maxRecDepth 524288 in
private def p21793 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33467f454f80ba153a64dc171193519be06383948cd70df466a46698472335a19cc07d0671199e02e8cb28cc301dc664465982e2342a32bc0650b1d19560b88ce68ca305c466d464f86f633aa325c07719dd01a602b806880df015c037406b80ae01aa038c05700e104d603c8134839b016c0e6408580ee02120fdc07b03f504de03c8136827701e409d431180ba0c42040c07701010cde03e8336861f0174187431380ba0c4a09cc0790271074e02d81d2839f016c0e741d180b6074208bc059022d044e02c8112822b016408a411180b2044219ac07d0669020e03b80828c930e441aa41fd80f607f2323c6610ca9184e33086128b9b19842e646338cc218ca2fac66b0be9161e32c85868c8b199c670454d8cce1532317c6670c8917ae33385ea8c5b18bc316461f8c5e187a30ac62f0c291836317860c8bf318bc2fc46418c9e19022fbc64f0bed156e337855a8c7719bc31d45d98bb2192a31cc5d90c71180e2ec86028c4b189432446378c4a18da2d6c6250b59169e32385a68aa319a42a845dd8cd217722d5c6690b5513e632b84f88ab7194427c40158ab600522aac555002915462a880148a9b153400a4d1b82f208fc1634c9981ca016464c4d1782de345a65dc063197530ce0318c3283b3018c0ec41e180c607820eec06303b9076e03181da83bf018c0ef412180c20482614c063185134662d2818a9a2f01e4070814f0269345611c80c905a20962662c17900b60a2c662431780ca0c5a689cca30ba5344624f822c9a1f12fc2a54d0d994a175e31285d68be317642f845978cce165a685c0df0221342601383089a0f060c2c74d0582b20632681c029061134060cf81c28aff094426a40a98afe02a2672c1250549163e06c80b68ab3156404245898c8e16222bec0570152015c2be86590b1e33940884cff89ba0e5a67ec2d1031533ee05b80d102d533e62f0856286730b9419c45ed8cd217b22bcc249016d01b602b80a90af2199c2b1806d000a071267bc26b016d33d602b8cf4994302a465081128bc702a42bc857d0cce19642b185e319eb01ac003830e99e7018c12580b699e30a2c2db4cef805e0212676c37900ae0b941884ceb80ae0c42674c5fb072d160e2c180a899cf015c089433988fe0ce2672c28703b130fe2088c3e99c7159c2ff455380ae154a670c579015107160e281ce8ca719ac32984f899bf015c0f2803300d133762b385c299b7030c0f482370b6d336602b803500d5335e168825e99ab10441cc4c8d82da02b405a853b09760b2c26b82cf04e516de02b8ca50c4a16dc0e6800f000a3232652c0570ad6164c65245d58c8e1752649c0150152324c2a845bf8c4a16fa669c24d09a9177e32c85de99a3068411645e98bb217a22acc5590151333e0248221034206fa2bdc57b015132560548c95026930fe0548399187e15e2666c24d09d1332e658818a9993015c05d808100d6331e2b38572998b03940884cc387560fdc1e84cc187ee29ba63dc06318f532fe1d483b683f301ec0fc4cbd8c0617642bb426f81a208941374cad81a208946564cbb849607622aec55d0c1931ee1258c7a997319c430cc66b0c3118ae20a862b0a5d197e330865e8b0316040544cb78c2a18bc33a46078cd6181a65ac51d07fa1502336c66f0cda31ca2ddc1fb0152324c2dd45b98cce16e2659c199088a074a2d9c6590b6532c62d285678cb2159a657c0590152328408b45718cd215c2640cc8104b532b60248094994f19a42dd4c9d80b6329a2d7c16f02a202a404185598af2199c2b7454f8b5e16dc2a785590ac6179c64e4cab8afa02a22a9c0a90af215f42a785530ac6178c64ecc9d00d932a632c85e2994f06640e74ca580d2000c0884c9f993e02a22abc5570151328e32c858e9943163c32c857c8aaf155c2bf4c9f8b0209742e2c5590b89327600383108b17199c2c54c9b80b200cc0618c7f80d202a463f85628b3b191c2ce45918bc216822abc5570b220442644cc890b5d32660bb8110992f199c2d745998cd216622f0c6670bc132562cc8c938cd215ea648c0ad04dd323e2c886470b69323608880691917162c644c6670ac516163348584990f15642db4c858ce218f6335863c9907032c0c541c58b6e02a42ac85808383070400d81c4990302a42e08c7f8cce15e263ec047012931ee0cf81d898f30e341b645cf8986151a2afc55f0b9d06a60d481ab0a1d31de306852f0abb157433145618ac219b263ac08906ed31ce28985408ac3158432d852e98e3144c29741a5834a00aa637c609077131b628f85408b9319bc2e44c6b8826181c335862898d32334633c2b5115131961c684e898c70af43c34c6187520ee232ac65509f1182633086088c2f1814337861698bf13e430d86610ca9183e337860e98bb0abc15882810415316e16c8c5984da099405b4c57849e082a62ac4130c57197c330862a98a7147c161828c98a30e9c1db41a3834606841594c4f85e20d0a626c2f10691174633385d098971794624c6470b2106960d181a50a1d311e27484f1188b093405b46218cce1882621c4a50a6d31061ca85e1187f199c2fd4c3d849a134a61dc2eb06b60d0a61cc4a509fe30de1f885368c6319ac3184c3586620f52619c451185130c629f865b185f19bc3364c2d81ee052a615c5190a5d30a60d3824f03c1309e1fb83ab079d) (ReplayFast.packedGroup 6 0xf9428682b29d0f02bc105802906893a1612880b69d070e442094e8187ca39fe28682ae9cfb141c1564e7b833e0762368c2bb0da139e613d829c9cef359c6134e758496077a6a9c0250032070a2f1c5e3000200346a144998932124a645cc8b00d5026e069809a9a2b083c68a44cf84a21234267454f9aa6153a705c1991c1539ce02681089b970bfc6e54e71857a0afc4574e6f81fe366a6a0c0cf1a8110ae215802a9cdb0b7c1a6833498af069c62b4e6b808210cc181440b87be102a734ce691cd61df40db87869cd706cc0da879e9cd31dac3b981b90ed9399e102822a9ccb092c0ed409580960252731c07901ca05dc64945618ac214f2730c3cb0811397e1ef814a9cbb00dc2d1c157017a168a352c0b3015609c2341c6ad0d0603fc3524e5b82fa0f040894e598572096272bc3ed06e539560ab80bd010519461458650810b085c0424e538a2e14ba728c55d076d393e15e8694993b08f464e4cdf83ca337a726c4a30a6d392e26485468dcf050c70d46978d2e0af4373419b833a066c2ad4e4983961aea2d7c0790b5d391e2f685b09c8b090c678445d8de60af434e445988ba140c22c4e438b160442720c5130a7938fe19f84909c7b129404983768987149c2614e37804638da71dc2e5066938e661b814a9c6f128424d83449aa7004c0028d529c6b38a42044e3386960c22718ce310d59351616e8d448df30ad437c4e318e6a072c37e4e2f8e260ad436f4e2b9c561502716c53d1c570a8c33a4e2987de050c0b244c380ca018c261845c9c4f1aac712c2b50d49388e20485489c4307a40f28c0a9c3f005c01081c299eb15a42f28cf49c3b12342478454858f05cc163454f8a9e073a70dc27b055d38660ca8245039d332666485fe9c2f177c2f74e1586c6384e17583429c2314a42a34e0f8352076208bc17701ca045a706c3df189d382e11e81d29c13013c1844e07849608740d3820a9c0b190430e4e03854e0b5a700c4c30a4e15126ffc5290a9137ee1fc8dfb09ee13d46fec483190a14f26fdc3f91b5237d21dac4f7076a10d26fcc16702ca011c04c4df78bf218d26fac3f9079d37ce25280930459342600c8d089a6f34dc0344df18c1e0f1a2e7c5270b9d37be17f8ded89f218341db4deb87e20dca6f4c331079d379e19884889aab14d40b34665838608ba2afc3811aa90a3e28c828f0a5e157c3324de587f20f42325c02f00d6331c3254de38c8e19ca6f0c24f034e076a6efccd91bbb322c0884ddb849637526ecc04b013106be0d681af0a1d375e03d82350b0137560cf81da9ba7090c0bf8caa9ba3011c6e7c0d1043a0262336c66d0cb537361d483d09b97107421a4d439a860c3a6e4ccb907a1126624c849d0685371e017834f010537162ce85750105370e0bb80e50269370666380809b7f3134627849d092530ee61d8bc89b7b037c0728bb486d70dac04c84a3074536ee2a88564994301646504db980a200aa6dbc4290a56143a6dac267094a022c1164db3846a065c10781fa9b630e2421d831084bf137412f4daf830203bc0904dad890a36ae0fb82ac9b53187c33a861d0c8212ac24184f389e614f26d3c22901a202626d2c27b0559364e1f88d929b47367c6d0cda1105211bc4c34da188e611b44104d9f932a209c23889849b3b0e9c1dc4d9b874e32d41dc86090ce5366624d85368ec3127c29b46b98d721d823abc3f908291ae635c87569b2f0bfc1ac4d95874e181c1db4d93812605aa2f9c4a70a79121e2f984869b2318241db4d8f8c82122235cc4710d71363610282b2890f12ac2434d8b855e362628085368c770fb419f83e28be718ec2f94d878c52104a1e9c3f907a531be637861a9b0b19742974d8387de36060a183e49aff0ee407d816a99ef098c67b4d7d89f614da6bdc4c7016d35e628285489aef09a416c4d75840a124a6b9c3f50a9135c613484f09adf08141564d6d8342082a1abc39106ad35ae0a182ae9ad3330c6b3c61b0cbe14ba6b2c41d0911358e1d483d49ac3016c2f38ca9190e32ac00581ce9abf01f41c28644837f00640df4d5d87da0fa22d1c18b0b4602026adc04b012d356602681c297af031c05d80c517ad355e0fa8d5585ca354e1888cf900d1354601b8059017a353c32c858b0add353e0ab8080858f08e416882c69a9b00d406281f500d1352e21384909a9308e41688d478b02175c1634d45806a0c446a1ccf900d5350602180969a7f093427284ce86eb12941ba4d3d89b210ec25c4d3b82f60a2c0884d39818200ec1a98084888f009c07580ed062e0bd6223844d0a1d0bce17a82f30a1d325603d823f192934de64481ce998b0a2c6628c8f039934d6323861b079d337e0ca8cdf19120732699c2bb020534c60a8818a9a5f0df43224d2d805e0d4c0358d2b998e020a694c49d092d349e1a983969a4b126c25f84949a470dfc6744d2189ce14da68fc3cb027534762d385549a170b7418745a38ae2168a67fc353010533be0898c8f03a50da6624855482c3034c0b08369012d33ae1e0811699d3191467445898b121552673c2e9062d338621b831683770a140dd4cdb887e335e16e83108c2b0e6c27842ef878a185427c42ed85de0bb42874cd580d2322c64c4cc98ace01a2151c62d08250a6e14d8507054515f6031857c991b0e2c646455980ee15620e2c05b038916be05e85ae9967)) (q (ReplayFast.packedGroup 6 0x19dc3d8815d03ee041433b832f0dae0ad415e87b70f5e359431f86331b9606dc3b844f785fe31420aec32f020a19dc0fb87b109ee24ac49a879512720bfc6b2863f0c8618242fc83bb02ba0d6227bc7d70dae3aa415c85130f2e1e7c17f84f6946309ec6db4825930611c441247c785e20d1233bc3ef0ab3050c7574105820a19dc2ac8365045e0ab41408eb88f3b39f42a44559820a15623cdc3a9074e28f233bc1050ced1ca6048822c8cef0fb42acc5370547140415641058ab20414151455994620a8e33b8559054601e40fb879a8cef156419781f71aee133c3e345599d6205241f6833b04020a8c03b855906c214dc27d8acf158a152433b868b00563a8474e80d91d362ae45608ad105a214ec39446778cee3a8406c82d88ab33ac40a483ed067608041518d7d0d1600ac048853700ee15643ce4d7d9d6205241f6833b04020a8c33b802b1d4202441338d7c8cef19e415e867698df10041e747d98fb21f5a548c3fd14791eae30c8d8685471eac151810494c70ad423689de93e70ad44ef49e1856a27824cbc2b513dd263e15a89ec8ff329942378874820b08040ff87f901260fc46c98167020e041409f802b05d638f41cec39d016d24de15a89f2903b0ad44e847f980460d223fbc51f058614fa3f9c9871332363c4be47f188e220723f2c13f02cd1f861d483f11d8a186c3048d7e8fbf187c33a853c8fbb149c22f47db8a26359c76247d58f420ae449b4155875218fc32186090c3e05523d5c7ab05460cbc26787d48fb30af415a87be8faf1e9c15c893c8f7b1ef449d47d583ee1f1a3e6c2bd0fe51f2e5198d628f9311b44b547c78fe21f243e682bd0f961f1a3e6c7cd057a1f843ed846d0fbd1f363e682bd0fae1f546fd846d0fd51f5623687d48faf1f646fd87f88f9b0af43fb87d70fcd1f263e487dd0f9a0af43f9846d0fc91f365488a630f9a3b141d48c6e8fe3263c4cb894d0fe225624cbc99712ea25f4236897a932f265c763846d12d637ec4c441559ac605541dc4ec792e237ec4cc499792de265c4c28d8f9b1e3b124c7c991130611b44c747c18f823aa2519c133055d28b613a82ae895b146c256853c8fe325546fd894e8faf107424482bd0c863b1c3eb47bb8fe228ca36bc7bb0dad1ef615e82b50f791fc62568a2c8f9b1fc407f8a328f830af415a87c08f971f143e68dfb0f9528be25584b3145d28461fc83fd14213b1e30f8ec5875237d230bc3a90c2e358a759cc2f1969185e30b83b68f6701440e147ab854635dc1a480231d8a1ecc67b8eb3065e0abc70d85070a921eec15a87aa9d670abc70d82750a0e15240c3810b1d8d317e15e87b68f6708041518349003a070c3d947b58a0e0aba3d9cec51d6608c23d5c7b304ee0af43d547b38f6a1ec415e87b30f7e1f043db83a90a26107462f8df49d8f3a6475482b90f4e3b1c3c94e999d3224d2763c2c3051d3b161518d7703ee04cc3cdc79b056a0af43df8ec38f6e11c43b8479b865e1e6a760c7a71d7f1e7c75ec4710ed93aee412898308e2264275cceb506913ade15481309d6b00740e1479b8dae1ec475b82b90f363ad43cf4eb7926224d475acd631b1f10746c7861c9d670d946c542a394620a8a61ccc77077528c61f6814318720f92254c4a9146119b6336852e85470a8c758c3ed1d5f0f94756c4ff0a6d24ee3d282b912753aae236893a9d531ea415c893e9d4f191c31f4e9d873e09ac6bec37700a208c23cec79d0f6b0af415a87b48f3b1e7415c89328d2f35f42a442a385463a7434b839d1d413a76100814905463a741f6833b06ee1a5c183802a9d4b0a9c14d47c9857a1f2227bcd850c0e18f41db84f709113a8e19481309b2324d4571c2b90f3d1ec657182bd056a1ec2571c799057224b236bc7a3057224e2345c68b0dad2b6612884ea899f152c2a48527099d2b263068d9c8ddf0c7c22c42a39d3a0fb419d81f7041a052415582010a6e13ec2a482a31d4200ac1ce830706ed15665668acf08222ae2151c4fb065e0d2c00b806100c604241528ac9071a0d6c15185590d230af4348455980ca018c02f80550dde156407f8ea28ab32ba456f8ae115b22b8c54b817f0076090c1c380bb0ab11bbe0318061158a2acc55a8abd01fe0a2c34442a38dd21bdc37786df083a12241fe82a30c852b26032806300c2017c1bb82fb1b222b2415e8ea380c6018402f86610d122a9c54f828b15312b265628a9515662b245668acf156a2af40bf80c7070e037c1e082431941364636d86e90dde1b7c20e8489074e364431f4e9d86c60d840458e9c8fbb0af43ee4ea183fe051c05b4e9f8d220af436d468b857a0ad434547bb856a0af43dd4e9d83fe051c05b805f00ca0cb274dc25109a13a6649e8e6788e2206236bc68705721b5a6abc3811aad32560bc8c948ccb14c43324cf5818e33d212fc0cd04bd374e02d8dd29a7b0e2469e4cc584863312042c49f1ccd00e601c80849bf712ac6fd436b81a60daa67fc0c119fd353e01b8d4e9d2f128430a4d2d818234b20fcc23f03f119ae065866a8cd30324334433987020ce2333c2410ccd198601786609cdb0de4736440b8306102a74ac1831cbd395601b8e549c7b0fc471e4e93858631b232cc0590cb1058602381609d1b3a1c7464d81868e0d1417b8d809d2311142a74e8f999219aa746c0991d1700741a24e898286) (q (ReplayFast.packedGroup 6 0xd746c48c7492b302d412882ad0562140471c44d5894213541058da509e232ec63a850708b523960ae84a11aee0554626895906ba0d2429b82f90a0213ec1568c5711c931d610582ac92b3128427448e588be2392319c63509421dfc0aa815d065e25344ab895912a210744a783f90c66334a632c2bb11d5239615d88e308c6239240ec15518ca207415a8c7513a9334e2418c851c8131d60aa883b88e220ea40ec155103a31960aa895712a20554238881a9157319464285f28efb1df44554c6384ee37ba3bfc15d0efd1e061d38a40886b1e0421a4677837206dc3ff44358cee10d23bfc635020a1dfa3c0c2b5057a1e02539c2bd1b6d1dfe2a5879d098e1dfc1a4415582ba055431a8105069200a453984c704161e72562c3f118e929ce2a58154820b1284082493385fe185a485c4a309d105560aa815d09420d1a464c2b51191240e15d890a91a7141c36bc1d908bd05560aa815d0dae0cbc499894911a62b144818a72958b264c2898ec507f2187c30c86750c52277629e8ac50825234e469894893270aec483494991fa0aec4b6493393260aec48c49038fb6236e15d891691a726443ed89788f7f0ad4469463582ba0d1a318c7bf126517ce259851b0a7905560aa815d065e1b5c31885f30c6a1ea43f983a911b60aec32148db883a187430f86411aca0aec0fb8da5118209dc28f84f88fe70aec48047a98576244231ac32f0c6a1ea23f0c2770f97194c6c24635865e0d1c20e85130a5e197431e86348f531e3c3ed82bb12091e3e15d88fa8be718c419785f3130e25c44be87f3083a0ea476281f70c363694494851f0f1e191a2f9c32f068e17cc3f887830f230ea420e85131d8a186c30e86470c8209d46d58d648be7144c197879f12d625d476283f90fc2187c1b086750be613a2318c7a912060ea419786311292107415d879107e214dc28089dd0f9518c61978949057618c446d49498576244a481c2bb120524fe23888768f530cbc3d4898912e610741d4863112920fc429b8501127e277630e86410c6924fe4b9832f0f9518c617f86310c160eda469c2bb11a5235615a82bb119121b615b88ae8f7f0adc45347a392620adc45247998f320ad415d88d48f3322c415b893e8f2f11c4436478f84ea0ab23c2c2b513b91e0e238881e82ab1b5c0aa8d908eff00a410546d782ba04141a34155857a055234bc1330561190e4808ec5121106be27d84fd08a905560ae832f068e04140d7841d02aa18d62418633894e37da0aac2bf02aa22920d7c15d068e041415f88a882bb18cc0ae84a119a606bc31a84a30f0918d615e863382ba128c2508cd3035e228415f8798835f05740d785350d2e128471b84a30a961e742638e87016d0ed60fb8d64835f057425084a319a606bc3d184a31b2106be3cb82bb0f2e057425184a119a618cc3df878318c61e440ae84a30f1e057425185311c6e128429a86d7035e1dfc28f82ff076a190c31a860d0775190e0ae84a30c850ed617f82850769318e15e87968f07057425184a119a61e0c3cb47bf82ba128c2508cd318c61e5a319c4a3065e1efc6c082bd0f1218cc3c84d87836e20526c0c4a109461e0e15e87828f7f128c631479782ba1284669832f1b0233343cb82ff0432359410a82110f7d086617f82188c67319431f86330c851e5e25082bf0f2d28c615b892a835f14ac70d8da507c23a2c0d78a31005536060ae84a3115e05742518d869af30ff429e4cd38a6a3602666c2bf0f3d1a5e0a38d7907c9057634b815c8c2b333427845f999a613c22acc3e10a1d057630a8d8f0bf205741f685591cd13ac646982bb12793abe15d89909cfb0ad44c3478b856a1e7a30acd8f0bf2057430a8e7d07da15643c54e7d8c2a363c2fc83ed02ba15641f6832f0a6e14046d58e7c9d130aec466477d856e24e230acd8f0bf21df41f6855907da1a1c3ca853709fe0f940a38c590c291df66c7815d0efa0adc458889b1d12229c161865b1d66228a3bec2b704f635ac3be4ea9933212cc4c64e899856226a6fbc39b09d1372e4bf84b312ed1e0615d8780886b1df415b879486b30d646fb84348bf31a5c2fc4631883a17dc3208355158a120a2fcc5f91b9605743188d8f0f0a1e62318c5f91b9605746c78ec10f1605742fc8dcb1b1e3b043188e699d821e1e15d878e8c630aec6e587830f0e1e442898d850c62190a6e5c3ef1d11364615e8d9098cb108c25984828cef0ae463245f982ba17e46e586771cd13a8615d88e68cef19dc3c2c2bb0f093a7615a82bb118939a63cc83ef1b01372e15e815d0bf20afc45045f982ba07dc1978d8f0cee1e8c33b85f91b6e359431f82bb0c661e0c321ce691b9517e63cb877d0f3e0bfc6b282198c7e190c31985f91b9608641ac47a38f461e2e15d878a9cfb36dc6b282bb0c7e1e4432f8c709b6f0aec3c34d8f82ba39c415e8d8e9b230afc4554d8f857e361e45484710ff535fe15d88ce9afb0adc4554c65857e2272568c049012d05760ae81050cee2b44134822b045a012404b80d309e12b4633b87d90cee1f5e56887d71d7d2b4615c82bd1cce24d2562c4a718c91f5e15a8ec28f7f372c6fb83588ee30ad43dc46d7876205241f243b58a5e19743188607076a0eda34bc6970a920f643da415d9aee19dc0ae8e010dae0ad415e87b70f72118c3df46d78fae364423187d482bb) (ReplayFast.packedGroup 6 0x122624489008b13084400a84f588e220ac15d881488bf39e43e3877e84231b843098c65002a2394108891d115e245c20e85890a1a1404283850b04f6230422f89010752121430d863f0ce6190c27a8331123639e446c445f922e107448e814307de360c1f483f5065e22ac48a8c5d056209440fb8c570de2117c48d8e790f8d162648b891d1ad624041d482af0266379430d861d0c821a5c48a84851b6e2302242c2770a3e191a108cc65002a121413d850104ea14343f082bb132224a420e851f042225c41d483f90c8e186c31f8673079e13d419889951cf2251a108c991083a050c1f78d8307d20fd419785890422251a2c4ce79132a35fc378448591ca319400a8d6b1d5e1f8420e85891b4a315c15d8e1b026636940fb89711bca187432084851d5214ac6c845898576053415781330b1120be2508df68fc30aec4cc477d87f2379465c8c6c8de312ac7658c850909005600a89790de200543da813302861df43f088fb117a14646b488f28efb3a743be47e18fc226ac76789a28fc314643c78d690f7f0aec4af47ab91c60aec4a8477d802a31a400a82b7057624d2378c0150dc3244415d89868cbf32f41ca463187520bf2244c2bb12e10d666b38dcc843311bc423421185fe0864244821106b1185e238882e866b118c238887a802b0054318877d1d3a005419a8613074e185c32f82bb1175197e17e841d1325185e00a87830c27242415d897c866b005447080e38576253a00ac77d1d3a1ed40a1865f0c2600540718335057623d219ac41d12b20ea417e82bb116d0bf628c87e081c71ed40a181330a2e35a44a483a70a2e10743f082bb1171005674e87b5028604cc490801512c2256c20e83a91b0a186431e865307a209d41fa82ad0a9607dc2538484802b35a44b68923083a0e9c37086e518561974303863d0ca636741db827504f2038c17f82fd06020ab400a81f70be2121424483850669184e32f877d1d3a1ed40a18133029a162430982bb11ed184e1d38613083a236a309c2bb1d821eac460458992ca25c437a86f1132224a41d383f71986107429286170c26186c17e8301021a182432385891b39197e3be8e9d0f6a050c0998c650cbe3b54750841d0576237c45a83ab19861eae6c3861a8cbf25344a583ab07ee145c66186130c36042c32f8e87123d1df619d87ab056a22843d587bf0efa3b0c6be89210efa0adc452889b114630ac73b88ef0cba0cc407d8619113e330c1f88e8a8efb0ad43be81431c36248420e82b71136228c61583a70cb6156c13a8d6a8f7f1eac3df886c8f57233c4508eb111a23b0c3d58a91083a0aec46388b30a2e0e9c13b8653125f19744cd47ab9272248449789311cee0cbc198892b07e239e4250850114660fdc3d58c790c2d233e0a18e1b11423ac44688ed71cce0aec46388cf1166230c28b83a7083a318a468ceab057611b44684ed79cf214046b54ed585762372728c2ff1ca13b4e1988e769cf3128461b48ef8a5e19743038d9d07720ea447746138c260f424bcc905120f0aec4ba48f1920e0aec4bc4359842a0d62465c2bb12f51e1e13d87871cf118c647882bb12b90cee4658630811f0fbc0a1833b011d361e13b85250c8d1e3e3c7896a9163244c15d898882bb22c415d815c9163361c4584ed192b6253427b89429d4f3a9c74444f389e61212766c133145913d61fc841d095613d429e4da987f236a2744c41d0909023e1418107011e05a26c0c1431b02360a309c613078d319e702848291ab019405b46179d9a37321aac33106a9182e6338e8912690ed619882ff197e185c30581330c820ed415947a391aa1e8a633c2b718cd227e15a889e85e70bcc18b4e0f84a6383a6c0cd81081930c6618852e9d9f145c6b44c7985f631e24eec6290ce22772477c9d9056e23ba766c61b0c1232fa4eec51d07fa2772765c4ab0a3e14f2764c3f508253a2e09981648b1309e42c481028f6b1ed4745491f9856247a763c5f70c15155628c8c77197d04d609a859d0aa9315662a852e9d3b369462b85291b2137961d48de491cb1efc47248a19d3a2282632cc6512ad24b614082ac851b09dc28c828c9143228415b892c94630a0c15649b78a26146428a89b68f57330c1fb87aa913f28c444f49218a32145c490497391460adc49749679d8e25cc1fb89669d8f0ff41fc895a99a70cc46694ec580be019405583a306593b0e29485491d7e386a760c901198623da141c281050600aa4cdc52f0a32145c4cd4ebf827e102275cc7b50a913ace124820a9d17317415882510a8d3a1e13d85290f0e0a92738c183081139a61988dfa9c730aec4844dad87ee1eac6134697884612cc6d644f589ea12141e881f70d2d36de6d2852b18ae36426d4c3fd13b136461538e789b1f10047204d81816a31726bfc1f70561334e1d584011b520f3a465c2bb056a232a1eac13307a931be1d58c6e98eb0ff420946138c26186a267c4cf0f3926ee289851913752a4615a8d7e92b30aec477495387f22a4249ec2c319692396436893c903b06e40db88128f4f10041fc8a468f0f315c156477f855e141c22f8c5705611dee2008a428c6b142c15646339ce21e9a26ac2bd0f0d05760da882a82ab11c43bd410582aa05744a98ea1020a18d20aec81d02aa18d43198d7718ca05742508d770efe313447283490052009c17c895909aa)))) (q (q (ReplayFast.packedGroup 6 0x129c2b046138cda0a2c3098e528c0b01841458bf0861b1bcc0588743122e248c18684090a86191c293875f0a521c2413b873705ae144427d80b30156018c00b812d0c0a03fc34e83ef05b205ac29b8da7045212841384605874e36743028be30882156a491c9170a521c24293875f0e861cdc167806500c601847248bed021e247460b492180c2017c48fc0fb02612476032805f00c62e8c0968bdf17fe246607f81010b97030c0c58cb100d50c363a1830d122e14a438485270ebe1cdc28883c10c8e10e413b83a70ca6172c14846478a4e1d7c2948e490e110c363a186b3122e14a43848737074e1444293875f061a18441e3810f078a18a413b8413082a032c48c8605123a191c0318be1025a0b5a48ec2cf00c6017c07f81010316169435d8567039601ac5d3491981960e9c167806300be0edc6ce80ff0316169435d85670396109666c8ba6861b09dc1d38681059e0194031806100be01543038d9d01fe040407e86bb039630845d38bef18060c3408786530186062c2128d1c922f1d0c39b83a70d661d9c47e88d0921b091c209841506fe032c0b980a90c8a169c2b1818b029a03fc0848b8719b22f92468c06500be240433886750c0e18b41db88d108252406288806500c6018429e84a708b23a94296435f9c6e019402f832d06be3b123aac6b30eaa0ff41fc873c91fb1d9c1fe87428dd31bb423186e891f311ac356475180ca018c60b83c118391d3e6dd80688d671acc3a7875091eb09ec6b748f3894609a427548f198e2365432e48ef91be239e102863491bf127c6ba48db8ace01aa468c2fb119f0e34196474f88e21d3a465c451100d097e11d825e90f7126c43d479181261e4222fc3ef08bd00e605f8038918302f46a748bf848e32322abc0590aad0dc60b98d4886df0dc429a836e8cab33d462486550022000c6a148bb84ce098405b47b585b2099c3da48b983fe0ac245bc189082917e62fc84e8916702bc26848a78a0a141c07c4099819e0262452c5990ac9228e227850e8fff1e9c3ff8a58913f0ad44ab4881891a13a243dc4bd0925014e083805290db0924126849290b302d46484847807633fa0dfc025037d2116175802a90570024322482581be044a40dc2f70685203e40782a8902b02b42074811853a203e09482a48f030a94154413d827a059209ac1350f02287a404c14107c91eae09f87aa84fb14ac13e850e8fe300c403547bf8f7e2e6c7108c0884fb09f440447bf8fe21efa404c27f0055201e12981da9007144c61845618a2615823ffc3fd14811f2e50887ca8fe307bc0f18ba08eab1d543a683f70e8d1f8615a88468fb7024c6f547cb9426100450e47bf982238845d445e380ba178a3d5c11d030d0f4628983d08d471a8c60881ed17511e461f883748d571aac235871c8f070ad439346cf8396314a366c87f039629c2365c08702cd1a9e15a88448d4707ac0fa8ba08c8f110c2ad464385861df231ec13f056118c60438267045918361d7834489f3092413844c788da131a279c47110b1131e238881089030d7c29b447d88c611b44c5445f82860fa2210c4711089107e1d483a713b10ed628e83b50a790f4628e851f134d0cce15d88108603147420083ab1b9214f2162c13f055d0846263854682f30e9c6f7413587520eac50d408f9c0a30d200ac08f12f2023c00a890d0576260a00ac08f002a14341e882110a0e191c45889530f1e09d43d58135074e144c29787db0cba196c31e8653185e120423e84f2826b1efc47940159ad60054108808f11621e3c1fc85130fc21eaa047c08f11e2084404782c504f604d40bc841d0576238445d863111f105e609a8211011e0b1413d850d02860fbc1f4832f057613e445d41358422107404782c504f6140413a88a7124a253c28c813512d20ea42368ded11960bfc73c8944826b084404782c504f6249428c801512fe107428585010a1a050c1f78d8307d20fd4197846d1bfa25ec253845f1b95023e162827b04220ccc00a89bb029a183404782bb11fa246436786cb11ce22fc1d483f905fa14bc20f84210cba196c3038619185e32fc1dc8de518e60c0407e8134811f0b14199860d0a1a050c1f783e905761b341588167011e3a3209ac179026918361998825042113e628c852f0cba18f46bf8d6486670ccc1628211083a09ec15d84710ffa2014321880286670b1428683d1042209ec280827512421074306846d09f20fc473c833289f3248420e87f107521f2a199c921066625544b181330752059427c80fb1591183620e894d12b611b41d3896f09f239e43068ed08c8f1ed475f854887a3050c3da8d80858b191c1e882c51c7110ae214842a8c8f0f441628471057620221acc40106b11626238888087a30f44162878287a30b144be43b5996e0f1a162c2c504220ed415d8471101d0ed616286470422107423883b5057620141d582fd1c061ff21dac471056a0aec3ff43598cba186451983d0858b0844162882486673b3c4b142c58c8e08442c4851307f211c419982c5102d0cce70d835910350b161fc846d0a2611c440d86a70d461e441da83330a5e197432d86630c3230bc3168de518e61054209816f058a032c67447f192963b4c4a047e1855e0d6609983588cdb144c336477f855e1a5e0998ece8c8f08446b587f108e20aec4034643874e0bf2309cdf10cb5) (q (ReplayFast.packedGroup 6 0x6762468e9a8337034c1b08097003a0d0a0c5c4bf09d5040625f849281fb031403440558d6602c420680fd0202062c37b8e530cb630bc65a83fd0ac2091c33c86630c5a183c32e86070a2e018c02f80550db60e9c6ce8c510c56104c1e383c5075a05c4065837b1956155c2b386130849062e0ce821f01fa04040cd86b3051e0a6c729806303160b3c154827b101d0a3e0ce821f01fa04040cd80b1081a1acc09682c907fa191c14742c983360a6e38582a70f050a3e031806100be0ff42b0828f17de300c5d381c917c10a3e0328061088a1a246028bf317ce072606186590062322a0e3c56900d5067607e81010d66394c32d8c2f0a2e02c4206806500c209dc0ce83fd196a24f42b0818b038e0a2c2228bf2838f0194031806118422fbc22083bf0ab5062e1fe851703161ab42388732833b0a1c10f80fd0202066c09682a91ca61974303873b1b3a03fc3508517059e38a4058840d0d661d540ce419b8d66394c32d8c2f0cba181c058840d0336071c1fd419b83361acc058840d00c607246c8870a83930194031806107fa15846118c1d094e10fc14d84590e09066e058840d03361be43598e530cb630bc3c181c780c60ff41868cb48337018c0308590821f109c46f41018dbe0a3c10f80fd0dbe19fc3a386b30162103402f8055003e005c167810f02021cbc39e8c710ac219b432e86630c0e18b465f82fb1219043e058840d0eaa0406164806500c601841d285090a1a116c08082a7054104063a086ff05fa106c39f40fd8e8602c4206821f0d66018c03080fd025a040408785910e11043e09680fb0e6e1d9c25b8d9b038e0a2c3a8410191fa1aca07ec0b1081a1acc1ff806500c6018402f80550ece23f434086f30e6e03f408082b50e4504060e3868100ca018c02f8055059e0a9c38486bb021e04041458ba712322f82080c10d04ee0e9c7378d9b0202066a0e3c3a70a3a0194031806100be0f1c1da8b8f17de2fcc3088389088a030c3038d4518a1066e08785cb175e2e9c087851d051607240e38cb51c5619c4065837b0ca60b9c64940fd972a2f6c6018c0517d200c407e819a8b2309ec15044b7882a18a430389211b390da615e866083370efc28e83fd082a18a43138607185e066c6288cb505ba0da469d43d7828639fa186c6051839087e10f830d07931c8c15a86f2877b141c6b5430d843e0f2418683f50a0a0ef4359871507ee1c4a1e4c2b5061a0fd4359821f0a0a1b7c1fb86e3077b360c345430d8d66087c288850301620154297865d0cb6198c30c8c2f0c5a0c341de82870a5614a420683c90cfa1c7439385f3095a19b42b0871f0e42129c12384b7093612441978c270e2a0cfc3878413082a0e4c0b98d4687930ad4288852f0cc618b445b85070a0a1a1c6c182af0d2e1b8a1d6c0df075a0f1a1dec5110a5e0c3432e8607043e0f241de86da87930ad4186821f0a221c44297865d0c0e0ef6030805f1b3a03ec75b430d843e38ba147c2b50e25087e1e480b1043e1034147869d0d660c34167851105220f5c297865b185e24040cec52f0cc618b432d860f0cba186430380550e8e1cec3a686bd1b3a0e9c3158c271986104c08082fd078e0f14065817105ca0e0409983bd033a072473143d78e161bf41eb86fe8a5b12341a243c98162087c206828f0d3a1acc18683c9052214142968d830d2114b628282c907af14b421b82cf0a2214bc0c5c3a70cba196c3318607185e183c3168d9d18a231cc72083c50826105407f82dd02e60e24065818b0b220c42148c06300c23a9210fc4fb0a0e02c41488409043e0abc1eb8536843f0b6410f849f09361a9210fc50701660084156820b043e0b62344c06500be2ebc2228bb0877b018c02f8ba717f201ac0a78cca85230a3c18685110a0e1acc75c813305220ef4398877f0e5d110e7268014877b019402f852f0cba198c30386190c5a3734209873d071a314417d832c85233ae4147869d0d660c3428885050d12360c1f683d90a5e197433186070c5a104c3488e4f002e02ac04b8d9d18a203fc3468353069a2f62147c69d0d660c3414783bd0522149c1fb83f508861d2429385051b060af434d44438a2214a4297865d07820fdc0be83f5088623e2344c4fb0a0a1b52221c6071b3a03fc22185050e06360c3444443859e1414490844303962472221c6831b061ac21ffc06100be04c2148c52705210ef61ff875507ea0ef434e43ff8d660ff43aa83f50d3a0f2628283fe851f0fd434e86b30a0a0a3c3aa83c907fa0ffe15e8d830d410fee030805f0e76247c6ce43c98d3a0a3c3aa83f5077b1414164cd831c9d0a3e1868527051e0a463a0846b0d5d0a3e29485270a721a74359830d0a220ffc1fd83bd0e0a09dc729828f0cb6172414882c9074e1cd2164c2cf0486183c1e4855b05ce0c442f285d505910ef635983f7061a0fd434e8511077a14bc32d85c90c1e0f2437482770522110c17e46e98a521ba438146fb8e0e0e4437d46e98a5214146c182bd0d110ef6294852700ca018c03083a7077a38c45f646d587c614dc71b84ce8d3b1a7418685270dd11a7618686b30dbe02c420686f707fa1a740318065184201845f9866d18460a2c15386d48d3b1acc36f86f707fa02c4206830d00c6018434e8bef0dbe0efc36f86f707fa234436d469d8a2210fc376852b0daa184c1d386da8c8f) (ReplayFast.packedGroup 6 0x2af42e885ff0ace07b403845d189ae19ac567818319ed16ee5838b25157619840a6815715ae15060278108826304641128b25009604c40ddc2eb0e1104c608c8225164a012c10e8b1d00ae039c13184d716520de4098806b000600c456b810902be053457f8c95164504c61bc85630ada1784301839706960c6c00d8b2719da10dc21f81db1635046608d826304d2083426b82fb006a04c408c8225165601ac2b3856d0bfe06ec09e8b288377089403585630b2e2cac10e80e704c6135c2f486030cd62cb40dd85411c7a02440848e9515ae345c57f41bb87960f7c0dd8afe8a830d0c627834700520b6c59386a503b60dec18882a5887e2c6a0ddc16f00d60c342b18ad70b2e011c084814d026e03940918aee823308341348263023604c401a82fb01ce14cc25184d706ee04645668abb04361994035856d0c0619ac567813d15960d0c1e583df156e059c0b7830d1ce62aca09ec34d0a810466073820d006a04f408c8b2a827b00d403586610aca05340ab85711ce634e45734131806a2c1c58a826f1572046608c8d388237139427e84fb1136139402b84fd04c6128c08d80631bb6076c6f0802903262c7424984e5165e090403d820d07360d1467b8b2902da11fc1c285ba8237139408d813104360a8a098cb2f16362c9421e81ed1106215c1cd82ff109d046e27284fd09f6098c1cd831908aa006c0ed87b3165e2c9c58d824503da1a7200dc01b1a0501b612281ed00d9046646d857281cf0464096811901ce03a45808d531642046c012826315e613ec280829f169a076459981e5032a331208cc11b00ce354c06e826911a205b408c813105520a1c09e8ad715de2c1c01881110186322a09ec263004a234428084ff023203e427d82690236019c09882a9054a076c21b828703060374019813d09ca06ec2b1877e837705b42e8858b0c5e044457d8af5117e2be209ec8d1023209a408d806702620aa4143816d01ba21ec09e806b1bba2bda09ec8d10a0213fc08c80f90236060c299813d04d6135c0dd48d1803e33da43dc0c701862c523bfc1f300dd046e135877f003e13f427d8263023602dc43d832308b521ee0128cbb023213ec280812f053d046e43d8263004a076c134877f09f6140445288bd023604bc15048bd85522d4421f8b32914b009c18b487b8efe0c8c3bf8d5310f604bc590487b84d61dfc19584a3065204bc093812b10f62d3c5ab8af316a210cc1e08a4890cb294423888648eff09a46a980dd004a098c54e888f050e046c54c877f155a13945588a9b02e204442c98c87114a076c54f843d03ce3862452c4fd09f6226e18f84548eff22343bf488f85522a92446c12d15491dfe1c6826904d6128c26b887b152e2a6c0658aaf0cd610442ff86011946169c0ba80dd031a053c3bf8b01154a03bc5798e5b06462d423bfc2a9050e046c32c812f153106ee6a981bb00661dfa0ddc0c71aa60834446806b0aca15b42b885ab0c06223c58b8b2d118207cc567821d167a065c0dd488f86fa009c00c866b072e0d2c04b830915720d4c587488d818e2b5c56a8ae903e63a3a43dc01f0a0213fc6238185030603e2407ccbd072d20061a7815716251e0e27d8501023a0a923bfc03115ad1d9e6f08ddb045d1996014801d0cc9109625e84248ebf004418747558eaa07b40f38b9a8eab30240f98ba08ea339d430286a48e931d245fd81ed17211d260f981e717251d1e3a4873f0e8e1d2439f8b988e9b206433b88408e9307c40f981e7173d1d1e0f58b968e871bdc20647418662319c1e746398a0e142c22a4479805e11e434d86390ad91cfe0f681f503e6301a39ecd5902c51cee5dc843317891cde0a8818c8e6b129461b4733840a021411780d1012d1cc6155850e8e5f1cbc4ab447d88fa260423389848e5f0bfc4a3471f818e03145a3471d844a070238ac8bb05b11c4e67c829a8e230654387c237039d1c2e67c806e8e130d8c1844707818e3362382c53319f51c0e67984568dfb077c73a84ea8df3109c264849285ef0bdc1ed83488def060c15746f38a4e132422b418f8822063a374c057018a08d405442598c8e07bc12c46e388da1f8a36dc3f91c811b5616f83371c2e0c0a04cc04301311af61d58de88ab3156415946b1893e081415882ad0a1603d474a84968d4b109c43d40ed81d203b41f246a1897a352a34ec3891d211a6e05d80688d231a440f881e718211a4660581eb1811054e0a98afd02ae2ada0a9c153029e2ae233fc6810cfe221c44b8461111d1a2e44388290372204a344c1b3036a261a340c6810d1222142338882836f06dc49381b3117906de0db81b511351a26231846d11191a06235847108e629e233fc67f150611a453d467f88ca11bc54446478066191a33ec1f500e119e6019806a82270394089465387be384a324c1710b95096666e82588c8f07bc034462785ca0e041884613805e01aa079c0f30241184603d807917a118160d3824f03b10716178831680273584188800d002607122f9c33f1ab9077e12981de8abb31442ae8e528b23196c72944b7896e20022a0c379072d12de46c847111ad11066f18540884b109c22b43ff8c923b1c62843fb879a2fda103c20703fe00521dac05718fd0c3601880e1029e030c09b88a500d50b9e1a68e6a85930bc46268dbf084e0c5a14dc38105ca0c3a147c17d19d5))) (q (ReplayFast.packedGroup 6 0x39446080b516ea232c1bf8bcb117a05b405a8b751cf60a1c6ef83191789232e072807902da02d42be48c1848e2f0a45ecbb9006607cc66a8679850e076224cc3db09320bda120c65916e904961208bcf046a2efc09286788e7708e45df85d981b233ca2e8c605177916ae5d98bb70ba2092c14381db086e04bc751832b06462f145e58bc705ba0dec18885e51892326408a8bb507822f340c1880889770b7c173425b886e093c5de824b177e094c5e780590466375c312825b09b612ea12dc0b50a7214ec2068bcc83a70b440c841b1849e2ef403d824b177e094c5e78059046602d4066837f09ba160c2bd85d90b3212e425d847f0a7214ec5e48bcd081e0f2c1ef8bb51b7a04ea0cbc009001633ba08bc1d3191e045a092c07b08a22f1c02e80b9015a02bc0cb8b7501ae20245e58bb7177e0dec26f8235041e07c40928c80832f065c0d88451178e10dc05c803303e601a42af85630aca15ac5e485b9117a16ac2e28bbf046a083c6d981bd04b611ec39d84df05d62f2c1ad8344917b03645e588bd06f60dfc5e38451179d22f65db80b900f622f411f8bc2917b015c2e8864491373224034467981b22f2c44d80b901aa2dd45db817100ae19e42b387b31785226e1bc837b179207145e3488f9c8a2f0a440c37d187d21ee05c8bcb01ae20d633e8b749013017c06a80b6900305cc11c86448f6701ec11f8caa8f0704a45e04781991201c2176c2ed1b711d0626f813c824b05c40928bb28e13031c0344399819a137c1cc469d852a2f02332cc99176919660978bc08c5f1284275406d887a18bc036464b978a35341908b748c5f00040058d368bcf33c45d945c79bc22ef212fc1ef1771097611d84dd019a0dec02e8bb7178605cc12e8db105b60034172858319d22f242ec834b1a7a11ec1a2425d8b8e18bc12f8bb703d62eec5e1817309ba033411d825d041a0dec02e85e7195218946558d3d00f611ec62b8bbc8c5f2edc1688bc28b8f08ec1bd85c30b82171c654862f0c0636c469e8cb305b60b9423d834b068a2f222e8c173178504960928bc08b1b0fbc404432787561d02150c9cf13821af44e6411b87e20db2073c0c7199204f2027c04f01ce2a6c0978b0b01cf013c13480e7050e223c0958269009e039c143888f0552083456e811b158623042b98ca9054213941938b59169e0c845a8835185ba36c2150c26901ce0a1c1548add041a046c561804f111e135c5aa88c10aee180c05e82a906460ca45a88b4f06f6349a08dc26901ce0a1c1548add009e223c10e822516762c8403d8197007a049c195832306522bcc5aa8b51169e01640b880df169a032c1bd82dd047e324a073c04f041a0a840738a9906a22a5c6a88659154e2a542c6821d044a329c550811b15390d4627d8501054209a402780e7111e04b414f40e78256039c022812f05420d443028cbb15e62c8456e8b3b0326016406f8659007a01ec2c68323065215445a882dd169d0d4609782a109f6140414f4045808a3402150c04f024e054a08dc19703f10466465845100520c5a073c04f09f6140413480e7153e2ccc67282a881cf039c08c811a82a704a4552411b80c209a4027888f023a33da08cc12701cf039c27d850104d21e0402784fb0a0209a410682a1111e2b0c5798d5102562b72073c04f09f6140413480e702320a84191888e8233140427d82690f01039e280822509f609a43c084fb09fa116c28082a1117a2c840f38834809f046c08c803304d2013c063806b0ac6162c0738ac3055204b41438ab302522ae432c8ab481cf013c0638119006601ac2b28571071a128c0d8822f041a192c69c834b069e17441068661009e031c08c803300d615942b88d390c96158c25181b1045e015c0738153025a083402780c70c960d3c1a58119006601ac2b285711a720e3425181b1045e2b841a88ae482a705341a5807702ae20040a98b0f1d2a0bac58b8b0d068a0df40bf848d0c8a091c58c45d189462d3c5a9835185d622041a2404f894604640d8822f01ce098c134820d0ba219940848017003a013c34e80bb0c9619843098563069602ec03b80570e122d7c58a835102e605441a28b05091a3a545b98b71048e0e2c32247098176015c272870903e610cc3bfc8410ecf0ad4410470980ee2d6c5b38b0f02e6091c0a8864516060e2c6838b648d3b2b1c0f9843310821a0e15c87728ccb0534330812d1585174602b80e7041a17445738ab309ca02ec330861315d6158c56a814d00ee05445698adf02e6091c3228d5f07162b9474a8ae88ba309a410685d10cca0aa4299816b0d06139427e84fb09460c7c22a87670f051a0e2518119036208bc135857903e61a0a332cac30cc2055c58545d1959a19840ab8b148b7702ec325435196c60d445b641fb808e04220ddc04b037504c61a6813d08fe17f42f6833682370874151411984c609a408c80c301762c1c1378ab88233046408d826304d208340988b2b16c609bc10d8051159a1994719864a8263046408d80e7041a04c42dd81fb161e2b1c330814d02ae39cc57041fb8436199429984a3041a0144184834b06e607ec3258ab883f701440e1819f0326008410d866506120d2c073820d09ae1a74739864b157e2af4559823d006201ac2b1856d0b72180c0fd83970ba211ec0528ab706920f2c186469d8a6608340a681670cc2) (q (ReplayFast.packedGroup 6 0x2ecc0c380dd003e003c05b880901722dd45db81710222155c6248001038d016e03d80ef1766061c06e8025001e05ec12b8bbf00b62eec12582c90aae0c4e0858bcf08a2076a164c24b03fb009433c405b81de2ecc145819904ae2efc0bd807b00b2061c01382c90b7a174c65581fd059a12d45e7824d00b62dd417385b684af03bc5d9802704ae2eec145831284af2acc12b8bb501ea03dc11e88a4859316cc6708e0a84af03740778bb302f6095c09d83cb05922eec145802706270c5c21b8e0b0b6a17541638bb68593061c0778bb302f601640fb82c91bae18940138313179e229421b844b1b7e2f2426d847f09710e1614381dc8593009c164831388a20c5a164cbcf070a0b245e4425781de2ecc0bd807b00b2061c2cd859d0ace02a40fc8bbb04ae094c5e7837f17960c643254257804e007c00780b7062e11445e7837f10f507e62cf85d70b7e166c2d98199051607e40e682571a350bde5dd82e7801e07ac0f68bbf10122dd2122c01f001e090605c80b681df03bc07882ae847b112c229850e839f2f2c06c80d7106a2efa0c3c18711822f3a0c3c233003e061c0138019004a2acc14181cf03b6074622488a2839f009c00f80190506069e07b82ae822f05d44404115848a0f04222811682170dfc1c48bcb0cae2f1a07ec539176e05c41438bbf001e019c06d8bc30e76178a008c17b0ace01640d487b3177a158c2f0810b00120044322824304722eec5df80fd16ea378421b84510c9e2f1a07ec1a70b561812003c17b00b206a400180070ac6159c2f0858b0222002400880fd179e04645e3837b0c9e1ecc21b85c6800f06a4035400382f601640d48001000e000c0198111177216546518ddb0bd210dc3278bc708a22f3c07ec37f048e32aa036c1e901f9016e007824d1011003e0078bcb035204545dd806d06fa2f3402d8b7503da0742036c06d16ea016e02d8323178d01b60078bcb00da06a60658bb680db01b408a8187847a2eea036c115177607b40e780010351016e08a8bbb1786090c0078bcb176e032c02d8b7506f601b40f6854e80db045421f8bba80b7003c5e5837b00da2ecc0c08bb500f205b408a8bbb00b62edc0658bc3048632ac654824080db003c5e5837b022a2eec0b68bb7019601b41e08bcd03062f0c5da8dbd04860a2c0c342418652336c5e2406d801e2f2c5db837b01961954120400f8482003c009c0c3176d003e0078115177607b40b6806d178e10fc009823d84862f0a036c06d179201f400781cf822a2eec0f681d1179a01c42b38dd3178501b608a8bbb03da0744007816d06322f1401a806d179e06a411e8bbd091a073a0d4c1151776016c0b68c7f00f22ed40c081a880db07b4122806c839f1f1c626835d028e3a02007c115177607b40e78bcf014207445e68387178e003c12cc56300e1074608a8bbb02da06144478bb2839f02840538115177605b41c58bcd030a06a62f38bc2801f325c2cb80a7022a2eec0d48437193a073c0e88bbd001e09645d9829985162f0a12cc16d030206145da8bcd07062f24178848d1a3e0d220d4c0a1022a2eec0b68bc303522f340c28e45176506a61c181c51791047e0648bb6822b090408f8115176e030c02b8185179a2f0c0d4816d015a02d403485630ad6159c2dc85c504b207643028193033e2ef45dc8d150f6607e45df838b06fa08341388bcf09ca2f2a12cc69d0229047e08a80b501622acc019803517722f140cf81db03b214ac14c811f05d9045632c811483bf060c70d41a98cb22dd405a81f317722f0473d8295022b2ecc08a8bb6830f01e42ab400d801a2ef418984371bc104565ba80c3178605b405a80b11566061c5e78259022a07cc5dc8bc1033e39ec6ed8553052e0a4c143843708922f1c2878499179a060c5da8dbd1932377c2ca8c49178a17a42b482ed00d60ec4003864f06222f2c1c08c3a822b09640c38bcf16ea030c5e1816d016a015c5598115050e31ec5dc803303be07643028069086e113c2288193177a158c2b381a9178e08fc3d985b90abe0e1c5e48bcd05ee11ec0fe4115830e2f3c5ba80c302da170c5dc803319aa01a45da85630aca060c2c585dd179a045408883c100222f1c228831b038a0c7c5e28bc905ce2f2a2e1c187179e2dd40618bc30aa62f1c24c8071179a158c0c1858b0cc909660c38bcf16ea030c5e1816d016a2efc0fa820f050e32942eb82c6841f2dd40fa8bc305a208e40618e7b177200cc12c820d041e2ef40d38c331852082c5e38437091a157c5e4418796ea030c5e1816d016a23040c38bb503062f3429d86bf177e136c0fa85e30cd20a1c2e18e7b0ace191c5dc46bf96ea030c0c38bb503062f341c588c1178605b405a80b100ae2acc35f81f317722f040cf8e7b0932376c143829705262f1c225850f01ee0bb45e28cd91bbe20ac2b146bf979a0e2c35f828718f62ee445fcc9b117b181403d8bbc8d7f2f0c5e6853b0716129c061816d194a175c31288bf086e152c6ed86bf19362ee22f1c0c305a207d468682ca8aa702d42288dd48933030c0b680ad016a0f041c385e30caa091c11c823f17962f3c5df8bbd09ca086c1384187918205b45ba8079030e2f1c21d83890aa6232c0f9819f1771061e0858133030e01e446084a716ea2acc45e80290356067c0d38bb9062e07cc2298c9b03520e1424c8bc8917b) (ReplayFast.packedGroup 6 0x2ecc0bd865916ea004c05c80ab000a2acc0cc8bbf17820a4c14b81a9177200cc0f783b48353067c17641998cb2001c5ba41878f062ecc5e1817b002602e432c8b75023f07b472240f7806a1c22009c013030e2eec11b865916ea07a408f878301ee2f0a006c00d1799061e0c38253179e004c0cc8bcb178619645ba8005001e09745e380f9086e075c0908bb302f606c20ccc187002619645ba81f504a62f3c26d824f177a2f0c08f865916ea066412c807b023e19645ba805710022eda0ccc253179e2f0c32c8b7507122f1c18c8bc51a9a15ac2e28669176d065e6a68bc4832b0d2c19b418780c6003c05b401380262efa073c03501cd03f63028c7b045d03be0f2819500661c240de85ad0ad5004e32c8b75002610dc07e8013001e10f421f8bcf178e093446a4013802603ba09dc0331135004e32c8b7500c62eec0f6806100262f0c12180f681df19645ba800f01de07b41c540ef8cb22dd4007813b177615e45de80ef02931e0464e413b801e33ca07ec0fd177504c611c8bc2822b0dec66b40f9801e03e45df8317035200a416d82e905e22f145e483791bc2201c5de8bcf09ba04c207ec00f01f333cc73a80d91796001e5e08287052a2ecc0038bc281ef2ecc0bd85e681df004c5ba40a186322f1401a8065001e02dc32b80b9177e01a45db84db0ad617143348bc2804b00345e68387063e2f1a006cbb716ea00340128bbf09ca2f0c0328bc707022f2405080a700c62eec05980ab15660a2c66f8bb904e2089c29b835d07450036007800d01bb09342c7402580c60092006cbb716ea2efc06e800f016e00345dd80ef01fa003c20640ef96ea083c06ec253004b2eec006c651178500165598027000a2f1c07c8bb501ea03dc0068389070e0e045e78bcd17920f7c1a4848b0a1e150c205400d804a2eec0068bcd000a2f1c00780dd0352047c1228bcb177e0c4c126824908122f3c5de84451c16391c09d40dd81de2ecc0e38bc301de2ecc0128bbb030e03741458149179e04542ab4149829203bc5d9818701ba155c0028bc7004a2eec22284a7001a2f3407c8bb5004e007c007807b00fa1ae45de8bc907be0d2405b8815091e1f720a4c025177600345e680f9176a00145e38027001e052403d807d177a2f2412883df06922f3c207848f088a1f7435c414981de07f45d94025804a00345e6824f177a094c5e7807b030e092c5df811f01de2ecc02c8bc302f6160c2f8813b001e102209dc0f9176a00145e383cb07be0ce45e440258276091407c8bb501ee03d40778bb3030e03740128ab302922dd45db8171032e2f3c0e8811503c20a1c2ab4197800a2f1c077802503b216ac12e8bbe829303bc5d98245030e03740128149038e15f20a4c00d179a03e45da800f00fa2f241ef8408827700345e6824501f22ed40778bb3030e037400f8025001e2f2c5db80b702e2035c5ba840907be2f2403e857c801b2f0c0028bc701ba03bc5d98149051e16542f48ca302762eec0be83c100b2061c0cb8caf0f6600320cbc11f177e092c122414982762eec1648bbf023e0a1c0778bb302fa00940ee825b03b104ee0778bb3053204ec5df8005178e05245e78445033203bc5d9817d0782061c06e8245032e32ba0ccc005178e03bc5d980dd04922ef45e1828b04ae0a3a0a4c13b177e03bc5d9817d000a2f1c1e0818701ba09341228ca1022b03e45da8027022904ee5db8005178e03bc5d980dd17860a2c1478d13058d045603d807d177a2f242468149069103e65e18115177e03e45dd80ef17660a2c09d4115822a2f3c07c8bbb01de2ecc0bb8079000a2f1c0c380dd003e003c1268245016e03645e5837b0532155a09dc13b023e03e45dd827d000a2f1c0778bb3003e003c1bd80b71796035c5ba8651176d04ee08f8115179e03e45dd80ef176605dc0028bc7030e0374013800f04a22f0c5de828b03f209f409d838707020f2c5e68bc906921334207411581f22eec0778bb3022a2efc08f81ce822b09040028bc701f22eec0778bb302ee03740078249177a2f0c0cc828b022a199c5e685b10b32398409d4241803e003c12080ef176603e45dd81cf853200141668bc681f300940e780f9023e39945df40f98266073c07c8025070a09f207cc005178e03bc5d9801f004a003c1c4838706f62f3c5e68bcb04a6163c0f080b704fe035c07c8b75076203f440a42cd871209f60778bb300f205dc0fec0dd030e155a0e7cbc3026600145e380ef1766007c007844b04a609140fe837b016e2f2c0e780d901ae2edc2b18bbf0b163264143820e83fb03bc00281330896094c1228449176605dc03c8bc700b2061c06e80270032007c012800f1566160405485d7189207f41478bcd059a14e420783b104fa0762225c8a70c72115428480f880b703d407b823c800b00140778bb300b60a645dd405b800a0a1c0128cbb0c0a2efc5de811f00b62f0a1c5ccf317750c4e0778bb3001e03645e18cf305162eea0e3c17b178500161c58c490ad20c8c5ba80051776071c5df811f0cf9071e012800f038e092c189400586462dd41c58c490ad2164c6438187089600145df80a1038d00160c381ed000a01a2225c1e900da001600281cc87172f0c0778bb301ba05ec08841c781de2ecc06e81c7049a092c1248bcf17762f0c5de843d1c16321c2c98d3a84af323c70541c781de))))) (q (q (q (ReplayFast.packedGroup 6 0x14c40f3854703b600f4138817b894a0c2206fc1e3153d0186032806300c2017c29b8aa7152e2a7c54c8aab02f6090c14580df06f619ec2ab41e785b2008201ec021059e02cc055806300be09c410684a504521bec01e817103ce2e0472e8b78807b0084167806100be2dfc5c48b8b16ee00f40b985a283cf0084167805f02e20a2c5c18bab173a2dec02085a282131a5415e86de803f153c058857d081a007c00b810903cd0b2e05980ab002e0c9427382ca83cf02cc055806300be005c10f8e1f03ce2a7c5d283250e8e14dc69082cb86d60d7c13883750745079e29c80b30156018c02f82cb0e8e151c27282710746129429b81e715390b2e01082cf00c2017c5c28b8d02e2037c5d68243051634ec68982ca8afb087c2a480548a9f14fc02a821f0a9202c40968e348a7f0b5c01044c380c6017c3a4430f86f60c3a1e4c3cb0685008629f8e25079200842a7846b0dd90086031805f016602ac26182730042005c0e187471c4d130e2618054813b0274035455382ea06322a7c2b50a7f1c8c2a787210a7e1c9c26186aa8a9f1c8c23687188a7f14e402a420984120aca284c49f1b123632271ca73199a22a2260c78d057a22b225cc5170a321bfa25ac50b0a0e143422d8e0f0c7112661978c26891f14c427443b192ce0ec44b4448b8f96275a241ca7f1496297435e8a0688ff0cc4499445390a228342378a088627145c189444f94da2a1c5418a811bf6297a225c3ab139d016e18a805b0055110e1688c9e884327ac21089f4882710d41028635082610d410288df020213242214413886a1e5410287c108961e4c161851f089e237c253853f0ce617341568275082604943d086cf0ed9104e49d84130f3d110e221893a889f239c21a444b91ea10d2222c0490385110e3d084690ed9104e237876c881f01a414f803100050f3e1028d10876b03343a043b192fe10044ae438b8ef629ba1c4c3890ef2118c3ba438988ca11c43f7438585b210d21b8ca8d15261184543435980f608d465543399a1600d438543378a0e142c22b409586e602541b64319897a20ba0aac1550fd50c5e49582bd0f5d08fe121823f181d0c4e28c851313510c361e88525137d0bde3ff8a6682ef05bc0bb427d844e09f2176c16f06190ba628e8d7885cf01ec37440c5818a19f216dc3811c750b361bd8d0a8593109c37942c78176184a14fc02f0d35040624d81008533126c350429780ee184214ac0c51aad0a4e1ef8e70834b01340d24177817a1cda089c17702250a3e01981f30e110946128848d1ad9046e20983cf071a0cbc08d427f87de110a13ec7350029097e28685050a920f74157425d894a0aac394828284b7094c73d4259874e145c297862b0cba196c33186070c1e18b46ce8c51078e0eb4209803f02e2040c06585871a31095e03a808701b5093e1f481830819092e479811f094e0e3471642499d5a0f8a122c0ff077506fe0df8e7284831814156408f8662023c2414227893a30da107c37b072d07f60e081c3094633420fcc37b0ca907860b8818c83b7138c29b41d986ee0fb41a4836e83a312ac74441cf8a4e15220e6c167008e05920e3c0e9029506f6023809683631ffc53b41a9828638a46e881668333127471f4137807602f40a88dc5026d065e24f8205045d061e25f85468263126c35086a5189e387208ec11d04f60a7a092c4bd021d047e2518d708217130405b40f9894613c2053c91b12120e4446c40a584d20b52051c3ab06b1028628280258e86360a009c58914dd004624f8205092d003e19f8d28801b12742528014801712943ed400986fa05fc3224007819634ba002c04b1089000e0018287030e2eec3c18bb3000a004c0038c7b177204942e8400780122efa001c005001a2f0c00980d91796061c5dd80070f062ecc32c8b75000a029c05180b9048e000c5e780690ac600447214007802602bc17b80050cb22dd40078bc304721cec5df8bcb000e002a006c131177d00260988005800a02945df865916ea07a40048bba800b001432c80a50026036c0068bc70f062ecc0578b75014200945e74009814a2efc002865916ea002412f40a5800a02943c18bb3002602e4057865916ea03645e580f917762f0c1738e4481f300345e3865916ea0dfc5e7845101f100363c18bb30cb20dec1c48387179600345e74009833e004c057865916ea076c00481f5177d002600980af001e03640858bcb179e0dec2288bc6800b1e0c5d98013017219645ba8bc302f6001408f8bba800b1e0c5d9865916ea00245df8bb7000a31ec5dc88bf001719645ba8c7b03e62ee2004c0050cb22dd400481ef03d206645dc819f1775002600980b90cb22dd43c18bb3178605ec0048e4517750026002865916ea00240198bb9033e004c05781d880131e0c5d98bc302f619645ba8057002602e463f800517861e0c5d98013015e01ec000800b177a00245dc81a10332065c2b18c97035239ec5dd41a9851607320ccc013015e19645ba81e903b22eea0cbc013017219640348b74801300143c18bb3178619645ba81ef00122eec14586a8801322f4002cbc3030e2eec002800900020a1c3c18bb302f6004c05c865916ea37740354005850e1e0c5d9817b002602e432c8b7500ae19142b181a9033200140cb8bbe8353004c05c865916ea015c5e580d9176e0dc45df40058f06) (q (ReplayFast.packedGroup 6 0x12cc21e828d1d75047619a811c828300542d540ab82da0504055858c80e70ff403945b1809a00aa2d6c0190ede11c43d645ab8b56138c238876b057a1fea122c019048a11c415e8926848b205c419882d05fe09122d5c2bb09c60afc75e45a38032185c4d045198a2e14644d2425784ae08aa2cfce4107620ad46d4883e8b33200c72085990586254c4d6458981a62b42260c2bd10410a161428c388857130421582bf0f491606714886e8a9f202c15d88208a27208415e877282d70124026816a88570aec2604389816a02b41384327904e0af43bb425795a208b20efc39f016d062625f8e10830f118c2388307109e222c438841d064d028e1c483e108561a0a00cc0191c06153c05185291bfe061c10883f503be05b412b8513023a0f840c4846b08b9062644187730a2a062431540a384f6006418b85130b0211ac2c48a491ca61b9c0518a5a8b130064701851307c21604215c46b0855160600c8e030a261d9c1f045138032380c2318471108613d615a882288ff128c0b484f08713118c23883890572210a224c449023a0ff41d94449866a0ff4183441787ea0f8e1f18c5506690f8e62a811c87c327a42358840875b11ac42a4317862e0eb21e3ca491b3a289a08ec11d10f10f16231847107120af441143b390c611ac524438b8716295a1d6c88908d629f21d2c47108d6240c4c0431788c611c4448430788c6219208ec46b14d102961f781411bf100662a78019054e14ac08e80a50f0e126c25e810909d50c16056840c859713d445840738db601ca11ec86108e2290a0ebc79714ad075649f8a60834f144c1c6856118aa004a00cc54f0032173c0ef840c82db0e8405b4111897a109c46f843480b7126c25e84e8803304442d581d70a9e14ac13d80190dce016c21384bd053211542c0823d07c20aba02dce010a2614bc32e8607020a0abc0a380b700ea016c2248119065a0bec0a283a5076e1ec20a2c3e30a66143a02dc59f09dd006613d81110b5607540eb854f0a56006402d8427097a11542c083b3034e08f202dce010a2614bc32e8607020a0abc1d682cb05f60c14183802b028a016c2d8858880b704cc0b6805a85970dbc1568e071d2d05b625080b7185a01d40b682fb11e21ec20b6c36d065a14cc11e405b8cc618b432e86190b2a016c03983f91bca22dc3e1407382da28f202dc7d1057a257200cc54f022209ec70085130a5e197430c8607055e04cc00c85890b5a004c6618a0309ee298200cc54f0a5604c40998e0104f6144c297865d0c3216ac0ea81d700321eac0a28317094e16041d98455059601cc19682fb00b623c405187c50572273a02dc59508fe016c15c87c280b7379415a895a8033380405b807504ae0c5c0a584a7003234242c0805b0659095e00a80b702d2095a1d6c105001600520b6c47110bd04462a785ab03ae0e8405b816d07360e34700852b050e09ec3d58111028e0aba088c131055e04cc3e085130a5e198c3168317082e04441d8840107fa1e12088c52f0cb6183c32e86070f6236741d38c51075a0f141e3811118960d4220bc59508fe105c2bc81890f9d11fe51d89ff1486291423f8a12862f144c297865b185e197430385610b460ec415a8595062e13dc2cc43b3862a0ecc11e45b198a216b642e8471145516ae295827b1021168e3e58e408b3f0ab40b48c568b33279436d89de8b1f14c427845138a26163a2cac83d08e2276a2c9c84908e227ba2c7c5170b13293c238886a8b0708ac222822c8b03123c29884eb0bb215f602788588af3144c1fc8c548a6b14d4275454f9c06153a12cc3fd04b1153e2a7855788da10862bc84208a9f155c701854e8af30ad46d14557930a0ad470189ea8a9f11cc6d182b5108115163f382bd130914fe15c82bd1269132e1fe85608973368c15e84b8898729ac239887889731f9c2398772894b28a4239885488bb27a4215c2b90fc50f5e08784cb0c7a02da032c3f100c90f5626580b6873b0eac69a403d897e126c0c38d0f0a0e140c01e82ae86eb12fc274435f827e087a184c0d104e5005e00b8e8480b7005c02d41a5802e069212ec01704b90b2e00b842a8523005c62d410b802e042a002c0170009037600b80dc8517005c6224283802e1c52121c0170e0908a600b8a30843f005c45d41e7802e35ea0f1c0170739062e00b828282f7005c2bc4169802e33da0acc0171a0d042600b8c58816f005c05b402b802e00aa011c205004502ce25f88df040a142c2818d2505660a4c2a240b1869a3152055c60d07cd0196049879102d20cbc1ea40239a4a008c08040638a4e392a030c2050c6a004202fc3d708bd0156264810e807b0a4c2484023885a0d0a010c49b0315005e00b86bb0046005c010806500be0cb417d8291097214bc32e86070d5a3144357402380420e3402a86b3043e0a4425c8d7318a9007e1c68c54802f005c00f853f00420a9c1f7845d097214bc32e860702120fb4359802305f6314474f40238972042429786630c5a00f474f852f0cba181c1d38d9d00460eda01ec06500be233c20b402380460af434682ff0d31008e0ac8686803f015410f80b11c45005e02a8e1f043e007c05980ab00ca018c02f8023002e1cfc0f681f31636151c29b81db059609c40bd832c803f387c3598021016602ac01180170a7e0a9c096821f00aa130c00f80cb00c2) (ReplayFast.packedGroup 6 0x7361998d7700260ccc14880f9014a19fc1a08427040a0e9411483ef02860732199c2c9052303e41e280f900260a44238846d0666368a1e2c3f1188614041628282834b0d040d242cb85960f3a1afc33f08bd0a461f88d990a020abc09f8290868300a475a42c983820292088c6f90c0a0b2207cc111068203e2088c341002604441e24091840a02440cb4341823e11b4238801308260d7c1678205056204cc1a0441388da10ac08f81098736004c238805b02110d7e1348205079e0246132809104510bde2808d6e859f0cfc030411f823e0ad408f8013059e0ae4209411f823e0af4238881908e2118c009811d1b460d7c0e0411f80260474231846d08e21db415d8777023e04443dc411f823e0a1625e88f30381047e3c48269023e16241e7426f865e37d208ec11d050a0294137811d814a004c21a8463023a049407c4265885a0bda08bc0cb022d04de0b78136814b02940acc01302b2018c33f4159804212fc24d826509d2151c687850702b20aba0d3c2050d621e72052c0a500260ec40528013010a08140d3826904ce007433f8427021e0e941ea83eb828e0ac21d8c2cb01090e961a1801082ab0ec40aa435f91e612f441142cb840a0d7c15840a5803202941d24155950a11cc44440a58596055420b847100260fac25e849b053213ac15f82bb014a1db220bc4e3029a0b3c48382bb12a209644af43eb8576368a0aac013079a12f4352815500b50f36263880b08e6243a1d2c3a50a9e042623183cc814b029408443e38fd60af44c443cd901a0aec41143c78716005a0b1c163043a0b621d9c183016d0a6625e86a5053218146278458876311c42368898875f293452f8a810d7a28221d6c46f0fe90e2e056840886e3282452f833115010d0643988671d9e21f219ec4cd016d077644a846f151d06ae0d589a70a4226d20d5c5230a4a2942080c1dd0c0a06ac0804335880a1632085c10b09250c9e2538dfc862f050c1f783af06820fa2183c307145e1eea186c0af09a50c1e51b84a91469076e1b881db08ce11b453e42fd9982298217bc33d1a5106c63ff81b105ee0fdc52a42a1854210f421f8c248543305c21d8c1e842730245ea8213181d000e018802f00050646061819082d7107c0b5420185020804156428d87ee046a142c2b90f1506d633b874d036a2272137cc5f1269092e28b830c831f032c0c741f9818607e2122c0570e9d06a61f781a883af0324400400782ea001a0d3c49f0e65063e0ba818e83471bdc0e7416b889627320a0c17b055901964af82b513b5004e009814100ca05aa0a0c01300ca050423881a3083a368c0d382fd074e219a0a0c065002629ac0a0801503ae30ac32e86070c32069c6ce80fb1c52364c52e83f709050196009846d08e6050400a887910c6394c32e86630c0e186431684a5074e31446ce82fb01f616041fb80651d06213211ecc610eae345c6f241fd93ca0ad44ba40a5815a02920edca8508c62a2a0ebc86708e2292a0d3c4f31451068e0098a7f08e2224a0c3c18708ce1b8a0c3c77708d61fb20b5c019136211c441b41418026050423684b88283004c2a28471064d04763ea82bd0ee103e623687bc80a714fc3c587b6802705040098053073603e40278e788157254c1c540538156014c07c814102d2013c00c8013094604fc08e82c509d209fc1f083070a0e0ac4253852f0a92087432e816307ea181c07d8187078e36741d6411d80a6050425180ab0bf103e607c814080a704740a0816b02d21314055811f002604fc029826f03461cf2029c141002605ac0278169027e006415782b1096a087418a818b06360c8c029416b828202ac07c411d8156242c0a040ab828235dc1c68141002602ac08e816902d600644db831708920f8a08ec0ab07420e340098141023a069c0b583b2834f0504251857f125a160a0b5c019058a141c1f084170a9104760a084a309d502ae05584e500320c7c19a40ab8282173c009816b094e131408e83ef01560fd40d3411d87420504009816b098a02dc08e84a3027e068c2c181c3044201340b1411d80320aa40a08013094608ac302869102d60d1c1d084c5016e129c2e780190552004c09f8313034e14bc1d8865b023a30bc6068bf50b3e0f3443b416b8946075c29a816b03fa070c110892c83af006411581558c0a1bba08ec0190626047429784330cba0ad430c828509160a8208ec019062614bc32d8c2f0b32265a009c141002602b41d0847e8147051c03983e70a1a1bda039c14707d1004e0a080131aee173c051401380320c4c0a08013062e1124146824b0239004e0a084a3002605a405b84c503fe13bc115822d07362b42009c45d02aa0064189852f0cb630bc00981db094e39041fa8073020a08f46c783eb03ad05560aa82b90b2501ce72083f50a3201ca0edc335063e13ba009c45d09ea05040278019062614bc32d8c2f094e076c1228013047a390420083f503ae146608283eb828e39fc1f5424580320c4c297865b185e197430387c1099639042ca80730fee0fb42d182450b5913d600c814109460cd418f84e8896704141f3445d9aee05021d9c4a302d2079c27543358c72090422c428d866a0064297865b185e17241d9846b08c60a3441943b3866a117423884f4860f0c1c1d942a18542274a1f0c5150a310cd61f0846308e2210a146c2c30fee))) (q (ReplayFast.packedGroup 6 0x3ac01d81fa81eb001460a80d700ea2e8421685630bd600ec0008c1b015a03d40a58e95038d04360028c1501ae01d45d0842d0ac617ac01d8bfd0002306c0568151021a2fdc60c80f5029602261e58e6c8077001460a8bfd01ae306c0448bf7023e03540678c1117aa355401d8353158a304c16982d104721c342d7837b02430c8c60b411f829a001460a8bfd0906035c60d8ba1006a34b406dc5cb17aa034425a8c10811305340028c1500022ff4241850b0a0e143406b8c1b01722ccc08f8ba100ae10b4696856717aa034406d808918221cc47068c0f18320de41ac411f829a001460a8bfd0906035c60d80b901aa033c6088bd5108e15d42d384a8800b00141948ba0821b055c08f40f185da2fda002cbfd01e22fac0b8806700ae000406b8c1b01720c6c60b837b021a0344608815b0ace0d6460781ad024201f403c8c1917ee03d400241218242304a0adc06702b504860338bfd0636305c08680d11822035c60d837b00ae075c2b1815a81e3000405680f104f604820e3c3cb1cda30620adcba1058e11245ea80d10d4504f61bc8c1882732ccc29b411f894a2f72040c1c717ed000606b8c1b0102305c02e837b01ce2f54000811f182a0d4c6098bfd01aa304403b81d70ade0a7a08fc329000300040408c1701ce2ff4086cbd5174200bc1cc85730b3617bc086411797ee194c60c410d81ae306c1c583cb021a0d3c60c83df17ee05440b78138821b02e40568e5501060b6c24540e7819e03445d08c11018a033c5fe80d1182215ac2e280e70d4603ce3348c1281cf034460880d709be306a06dc0cf05f6035c196408181ae306c18d8c1501022f5406780d117421a8c6088d4d09be15ac07386371832071421b847508ee10cc084811f1812021c0e040819666000418d8c1501ae306c05c83530102304406a8bfd1742124c0768c1f01b607141798c190a8604f426b8c3c81db0dfc1cb40db982a035c60d835300fe00040568b3305ea113406d836f060a0e2c26483cb07ba004c14e8bf7140203cc4cf8137021a2faa06dc3db0715020606b807f04aa0c8c06d400181ae306c60e800108222ff2000cc1d01da305c0008bd517fa01dc02e80d718360df405c81750102045c65583991742035426f8c10810302045d080d50469020611d80d718360df405c802f073215cc2ff839506960d3c1a98c19182a0bac2968c0f042a056c040423b81ae306c1be80b9183e08ec60880d51742094460c834f09260e52128cc1f0476304406a8ba117fa017406b8c1b04a210fc3358493873217fa21fc23b18222ff40ba80d51742035c60d837d017212bc258843f182a0e642ff8623072a100c1a583cb1c250e662b382c684a32e845fe807701ae306c0038563058d08ee03b805d01ae306c11d84dd022e2ff2000cc1d01a2304406b8c1b06fa0e645fe80cf1742035c60d80b90002034411ac4cd182103b606b8c1b183a0df426284c718320bc40768bd5019e03445d08c11047608d425c8c1f181e17fc296856701160d8c1288c150f7e03da076cc1d01ae306c1be80ed0ae615dc2b386030972304406a849281db307426284c718320bc42678ba101aa30445fe823b046a307c607852d091a0d2c62680391caa0fb46048bdd01da06842d844cf81ae306c1be80b9058e15b4301839506a60c6c60a44c781ae306c1be84c70bfe159c2668c1101a203542498bd4899b08e460944c781ae306c05c8395069e2f5406883991821131606b8c1b183a0df418e8bd5019e0344608839917422ff406b8c1b0172000602b85ff0bf6159c003800100d512e606b839918350c765fe807701ae306c60e837d063a12e4003431d81ae306c05c85630bf60e541a98c15063a184c5d044b980ae01d45d0448b97ba129460c4127824e2faa14fce5502562f7206bc0d901a6035c6088bd51742122c0fa829e896b0b4460944ad9a2e2fda252c14d02a22fdc0748e5e89172ff4241831f182e15a42d380d71742015c5fe80d317aa036460880b909160e0421584a5183112a667e8c12894b0a4c6098bf705a234c2245c56300ee122a249c2c71741122e0eb8c12890705cc609441383be395a186c1430a110996241841284bb07fc11642579ade081447786b104ca141c1588549187a09720f1c49f040a23bc03086b1099e0c3461e82568017078c0054483931a0b6433f826905762452240c5230a3626fa23fc2bd0fd111761ef8342872f13641cb4459941628342568a0e889f1a2c2278689103a22ba227c8870d122442225c4d50c6510061d584011a69000e001806a8893030c03842fd80ba01f41c08caa836b06d43a6893503662332098c1310a560a62165c1b1039a02ae17e80ab149d069e16581a686ab36342858010811f107461a808f0c3a17dc26c83548437109c249821b038110fe1a98c41022910ee1bc834d0cdd10d62c585e107820e1c3af8e5a885b00d403587070186300217ec0ab05f90d761ae848084e702d405682728857305c1c38c1c86e30dc4227441f83be0dca08dc2fb0235105e3f5898901fe28aa1d6c3ad0ef1104e4f882b513190f3e44f89d4878b27d415a899486bf283c17f8a38801f18ec0cc800f0be60c14148c183002d042e24d810a8213004c07c83f10522042404983cf009e3932084c10905210cce6d182bb07990a460e68556845312741f88ead06bd) (q (ReplayFast.packedGroup 6 0x2641068d41029a010c0258c1b06f601740388bfd0196001c5ee829317ee059403c80e102de0fbc1a38c13192a303c2468dcf183e304412384dd088501d60258c1b004e30540388bfd000e2f7438385630b2e0a4c256407197fa012c60d80cb000e2f7460e8175082234140138c150b4a159c3838ba10242009c60a85a50ace1c1c5d08ca9183a0164166404b97fa0c7c00e4027800e2f740138bd5064a000c0ab8bfc804f012c0008363012e38541f7800106c637641758027068900de1b383650271009e5998760800b001c5ee818101e22ff2001c075174200140038bdd000603845fb8c1b006e00e41a5834f18320bac22e8026800701d45d08c1b0182001c5ee803700fe000c038866080eb0ca4002cc1b182a34b45d0800717ba00dc09088470ae6177c6548353000a0b7408a8461060500161bd83530009009e60e8bfd000e2f740ab8411004d01c62b285851a6501be1a5832f06b60d840388c1517aa15cc2ba857100ee02f465185a700ea2fdc190806e80eb001c5ee838d01c205dc09b8dad0226049a037c293182e01740038bdd00023074215817500b215ec412823317d6060405b401d803a019e1958ba0803b01bc60b800717ba000403a85630ad217842d38067029a055c5ea80970336026c00e83df068a307421a8beb11ea36ba033c001064a30541d18351183e1394241806680eb030c00387f117b901be1958ba10186001c5ee803117ee01ac2b3806e80e3001c5ee834b06c239545ea406f800e2f742cd8d1680cf304460980c919f901661e08126808f1c1c671843a80770d2c1b1813d0729009e05d82c700e215a460e85a70aa5001e599800700b20d740134039858e02ec6954027800e00041d1803917aa009c0a68083182a0c7c60b82dd02562e8416386610ac608342f08db1183e139401d8c108073011c003402780b2001c000802706c206f2013c02702562e82013cbd5000e020c60a806f004e354c01c4027858e158c01385e100ce001c02c8083182a1a8c3aa8075073613942738345183e086c1a881c5182d01d6003800107460d2c2dd820d037d01be033806f1ce61d52037c00701063054739803997aa0b1c2b2857100023024219806f06960e6c2dd8039041a084c27c8c1080df0e8c08e84d708f101660918058808f011c1b58161027101665f58c1901063054003812b063e2e8460b838100b201d414d833917aa17943518755189202046564059800e0c7c60b838102562e8402c807d010630541e08c1d00de05345fe80cf80b20004061817119b2158c2cb8645046602dc0c18dc317ed01be003831f182e0e040418c1502562e8401a82df00fa000403785630bc217ac31384370542304c5fe81d7182234fc272847b032a0e8a037cba100de0b1c3518755195a2f52041c325000d02060af808080e3032c01782c70aca15a42b885a70106371c0bb834b022d001e60d812b02462ff45d08beb00e2305c18d8c150e0e158c2b585eb0b8a033c60e808917ee001c60886a309be03ca067c7070ada180c2b485a7019610441be81e10cde053406d40898526060c60c802b81121022003c7070aca17742b1858b006a305c0b8805701962ccc03c80e50226326429280cf000e19141bf8379183e306422382f118260a240738551032600ac02681071812036c73540e785c20b8c17740cf8e0e158c2c58c99006a304c00082c1047e19240a6815117aa087463e407197fa048c5f5817102562e8402b8c1b01960dec0fc83c1183a01c45fb807901ae32ac2668c11019e2f5401781510cc20adc2e540cf82562e845fe812317d605c460d80cb03f20f0460e80e700e22fdc03c80d70b36039417d83bf0786033c22485630bc2162c64c80eb181200cc07a8c1906c60bac70440f585ca189c122843904f237b42ad859110b503ae656814d1b85035e5d0856701ad01c65d08293030630640758567058e01c45ea86a30eaa057c65640eb80020bf411980b681cf04ac185832c81b700041a58353037a2f5206bc2c700e22f5435180cf8e3a1d5205cc24f080d02060898bf680eb1c4c163403b842e070460440058182203c04140018002039c5ea4001800a30745fe817501ae306c208837d017200ec1ca86010b4e063403a8bdd17fa0004056814d02a2020201dc0d718360d4c01d8c1480eb035c60d8005183a2ff4208837d017200dc0ab8075182a00ec32f80828077000406b8c1b06960d3c7098c188013331c69c40018796002401d8bf700022f540a88bfc800300041e5803b17ee00240a68bfd029e2f7407581fa8077035c60d8005183a0df40008c13055605fc607803b17aa033c0688ba118222ff4173841105a2169c0c8403b8002304c1558c0f000a30740bf80d718360df405c803b182203545d0805707321eca01dcc13000a30740bf80d7183602e45fe84110076074a004cbfd0012304a03ac3530cbe211a004c005183a05d406b8c1b082200245ea80b9031a00ee0028c1d02ea035c60d841100ee0df405c85a10b52188430184030cd60e5429c853b09ae0d3c60f88b31832123411f831d0c8a017460b400981ae306c0028c1d0172033c0688ba118222ff402b841118260b4c1688239031e168438b8008800b035c60d8bfd0906001460a8075174210b401a85650ae200ec42380da807704345ea8bfd01ea2fdc0a78bdd0002) (ReplayFast.packedGroup 6 0x33a03cc07d00f218646b180cf0e561b6415e80310d1d01ee02380c9008e0adc36186c100fa01e430c8d630d8e033c15e82290d0901de03b807b008d032615b86c480ef17d403b86190192033c02382b705721b140188692819b011c15a86dc8193011c061c2b50199011e00b80130186005c0e680d7008e005c06480db0d7211ac35b40db86320a6206bc0db002e035c06140db81b6005a023c017008e036e06181cd08e61ada023c017018607343ad804701b6030c00b81cd0d6d036e00b80c3014a11ac00982850d7101de03e80771b2d035e0e6875a819f004c00b40cd80f201f436e8d630dc9032600c80168187005c38d80bd8032010a00bc6f5002e0ad4392407b856a1baa024c2050561005e03c807d002e1d2c39c8d630c36182437a82bd0d3e0aec369804901f636743a24049802e1d4c03e80790e961ce46b1861d0bee01dc6c98d770e5a0d5c3b2401780921d8c05e869f07de1d4c00b8015028622e4365807b0eca3934259850101831bdc05b407b82861da403c807709ae12ac03d872d0126017c158819d17a5012637a80bd0d3e0c5c0a182bb0da608141d88d8d052e01240c540bf82860fbc6c5407b80fa01dc03d848706ad005e12f80bd0d3e050c22f83bd066a0ac42a38017091a1ed205ec2bd0de9010e0e680430182042405e899b0cba030c05f88c30192231205fc6190212004c07c81cd019a00c405f89c4819b186400980f9039a032401880bf139d030e0608043021207344e380c9006d02fe76780bf184d03060e68043002603e405e88c7018200c44ec40c18086073408489c3079627340b58e511335010e08484710182212c07c8109017a12dc23684630026081401880c31ca6197430383a70cb6145c0218275056a0acc4a1869700fd030e4fc812513f50306236847108c6030417f80c3056a004c07c803101920bfc06688310aaa28fa064c51718ee13da061c0bd0aba2012060c013017a00dc0648e53056a196c6178857019a030406140cd802604946d140c9942e286409288dc818723b401e88e8818322d449e88dc817f04cc1978354817b02f40e6820d0f32073415f82bb00fe083415b897304b2228205ec2bb002611b401e8d9e8147028c0e140bb8fae1f62051c029093e10bc1018343092d027e1008014813b0f441258a548137067c22240998a52386c6d28dff03060f1c2a34097931e261a045cbd7019a02fc5be406f904e022c353403980de0d12017c02f0071025624d8374811b0f840d5408b912e0734442408984d2128c1028d6f0502160a041c6cd135d020612b81e280ff207c4ba807f08de25ea03fc07f010225dc092801312f9020640f846512e901fe4be833b039a25d203ac26304b901ce05d8dc1081d01c624c849080df011c1a4406b90da0c22033cc6b09ed01760db88170ffa06e4419405982ba222448981b31311012e2278b20808f0fb42508d89055a012c19f804707be0412023c4a1008e012c19f8059035a0aba02cc20b1d662b62025c4a107da14dc25083ed09fe01cc0258e57073e05ec00b84ea809713fc1f6807300960e7c0bd80170c5d012e27f845f008e0fb4250809501a20e12023c4a107da011c0518537009e012c118822b011607fc00b81df09d9012e02384a107da14dc05182a303fe08842094047808e12841f683df1b15011e167810507da128412440438ab610c41db403f87aa043a000c1cb000100ee046822c806f289407188e110a6004c239846b14460494510403187de0c32013c33311c9007600a844a800f14542404005815e0934381400180022ff2001c03f1a1617942f48c490ada02744124001804e001460d8411003a30640018c170002305402383231741000e00180011829000e00e8c1905ca009c0028c1b0822032c1c1834d008e0e545d085ff006e32a41874001800a000c5ea802718361044065817500020ca406b85a50bfe00c40c64005804e05d400e8c19000e2f741928c15007e0014195831f1742305c061806b0ace0bf2002c00500cd00de02c8026800b027c0038bdd064a305401f801d1832009c1c1806b0ac60c7c60b8d45086a2fac2668005182203741504005803a30640c083fb000900c60a6803b1ab5009e0138c1c805719a40eb85c08007001c5ee81570005009e015801d1832009c60b82e5070201740038bdd00020c941948c1b1742032c018806b01ae158c2cd85e106220a8460981730f66303c00b8183095900ae00e8c19004e305c1c0805d00fa001c5ee8001182a00ac1958ba1018633642b184830c8a08cc05b8183030a2fdc5f5814f019d00ae0138c15003a306460d834d0196305c01b8bf70306010c10785fd0bda00aa021c00109be1364608828b183d00de00e8c1918360d34065800717ba00fc172838100ba01f4070814f00062f5402183b501da00dc6088c1f1812093425d84331826176c36a8c950a9a11ec6078193043a082a021c14f02de038401f85ff0c02161c2d38103056a320a01bc01d18320d34000820f076a03b426b8c11183e09341128270804f001c5ee831b182a0c7c60d832317421c1c2b185970bd60224256401d800e2f745fe803717aa055c001831f006e2f545fe800717ba055c0018027182a00fc00e834b00de00e45d04037806e01c45fe800717ba010c60b8c4f1c1a0f2c1918bf705da2e82021c0751742)))) (q (q (ReplayFast.packedGroup 6 0x115433f4025863e007c00b80050a0214c412982d9004e08c406980c0803f13f427d8024801f003c55480411539006e00281ed03d62a8a00bc67f00360c7c00f8019054e005a00fc4fd09f606bc12d845a803707045528005167e07d400d8da30a0201ec3f0401b800a0b52007c03500662c92002c00f003e001406a80d901a20cb400d802f050e00dc0278016806f0704227804b153a2c1c0968129019900be27e84fb0a62016407e804f004b116c33f401b81a2035405684fd09f609b4133805d1c06113c54e8abb0cfe368c22d8cbb00360d2c15d85ba800b007c00784fd09f614c4070800510da00bc0e08271089e2c9c701875108b60092017c2f7000b003c017867f035e038400282610a02087c0d184d0805f007c07140258a62099437e82a4803f006401b800f0086007c03f887905762414027847314d5007e01782fb007a0c4c021850109fe007c057838d18aa0374041895f057a0092041c03d062614bc32e860701063672057c4fd0a620cb4097801310da02dc16b80da810700f418980430a6613fc1c68c5507ea03741fe83e50286105a00fc043007a0c4c00f402f807a0c4c021852f0cba181c01780af003f2854515808307fa007a057c043007a0c4c297865d0c0e140427f855d197e0eec4af8a3d01fe009601287d2810700f402185010a622854515895109960aec25388e3035e13a46b78306806f00f400780af015a035406c832d05f6006418980430a5e1974303802f006e28545158855099611ac25381af144d00de2ae83bb12be03ec07f82430fa500be01b8c511485003e27e8531005e21b400780db0cae020c17b8026810713ec280804f091e016408c8810802f368c1e282b5043227b2007c02f0a6613ec27f800f002e013c0e0844f1c062c1c3a884251636035c0e28083012a2cac05c84111659005e00784fd0a6200bc43680170cfe380c08882f7071207042278657081a2c1c59684111655005e43f8a6d08de29d2007c02f002e003c00c80430985003e017800f002f013c072839b0591003e01e850102aa003c6b782c8801f00f400c8313008614bc331862d09fa13fc1a5800f0596315420a85610cda032c12384d902e61d6400b40e5809e0b24299853100b60714673836c805f004c01780e3809e0072017c0e3005e00141308501016e19fc0d1867f000a098427e84fb0a02134422b82d7054e0902002c4fd09f60e2413880050cfd00be05680d501b20344133805d089e2cac54e8b07157619fc18a802f0f8e114c1a78b28805f2aec16385650ae214c41a581d9005e39540a6815115ae2bfc074854081c714c407080d501b2034407187c705e20c6c0ec40e38a6614c41b980e3009e123c0e0844f02322cac58d8a9d16522aec0f6834f10a1038e299853106e623941068da308a60f140718aad06d22b32071c39110fe11bc53640e181b614040a040dd8362010c055405d843e0702025c1c10095016615481c11642113c0da805d007a01641618b4c81b715f413940d7809e0704272839b059209942278b1b087a2cba066caef03922b5a023c0471bc901c61fc8070819318fc058c3a9090901c61d4844080cb0ea41fc811b197d01561408208807b056401e802700260154340403d807a004a000c0c902b2000405482b501920004294804312a10006064852700ca135c23e80c902b214a402181fd019214a402180cd02b21444297865d0c32181c0008cbf056a02c2000c0c9057a019426b85390002149c1de818680cb033429480c9008601c406d80d702b20e9c03240db82b225ac49a83bd15c5035e06485290086033403882b50a52056449781590c0e0ee407f89df077a1eda038c3a902b2004c288852f0cba181c30c83b701ae02c4038849b056a367a038c503056a368c4af84bf00e102c64e489db07ee02c461340d782b207f2066c52901920564009849d019a010c28880d70a5e197433186070c3218b43cd83b705f6036c032828d00a5036e29480c90086056401140d7819214a40ac804303f9033e20d84231501033628185050332150c31d40c98192149c132882908ca261a064c0c9110e149c13280cd08d22a0a066c7a91aee263a064c0cd019e216c43482770192149c132841b0a2205e2067c52708ca0992066c52704ca14a423288388193214427d82bd04fa1de2061c405028e3ae2054c9d51076274200bc0171a4500ae00b802a80fb005c054402393e625aa000c07d01860004532807d0186000452f85cf04ca119443a4001804600040e6896b057635dc47d4023800225bc15d80cf11fd0006011800102122972000c01306320624080810905520002011c0230f4500064d58a5b000221ba011c013004627844b740c380fa032406680d714c6030a06bc4d7019f01e400940cd90ea11bc52f40818c9a138412a82d880f301e402a80808193032415d80c28193032446480c28193030c3f981cd0f1d030e3e4897080fb0754533407b9ade004a03cc1a7040a1e7447780870562060c19e4077840a0f5a023ce051bcd005e00b8019008e1aa403b865d1856005a023c01700f211c43ae8017008e01dc03d8471019e11ac35c84270ce21fdc15b84a711be1b2203dc01700ee1974729870080f3005c2398079019e005c23586b900aa1b446d14079802e11ac2e786b880ef033403b807b0c32011c03c80c3059e) (q (ReplayFast.packedGroup 6 0x27da022c003152500f60018a0e8077000c52a4037800629da019c003137d009e0018a388033000c4cc4013800623da008c0031025003e0018ebb0f9a003c00180151d7635dc49b400f8006002c0ee80038022003c0018013006e009a007c0030022003c00c80038022004c1028003006300c413582ad0a1618f40854031840a127c6f98085007600c4051400380061a0200cc0bd0c1500462d580bd0022000c00980bb057a02243f184670fcd0046001804b017a11ac4c0400380060704008803d0032004c08e80330d4a12f40988605084a0cdc05040338022000c0134011802600dc2d58003817a004c019810f040a129c00882cf000636d405580770ac20f8a001c013002202446b78d530a1a141c0018d930fad00460098427024a081402280bd06820e940188053084e0d041d282050022127c026858300aa0f6400f404d87d6087a022c013014a0112019c013093e006408840278592009a012c0250022206c00882050065012e02680bd009622240ac877e8097012c05e804f00a200141f7814300b2015c42082b102ce333c052405987fa218a02bc051000a31c432d8c2f017a3a4c373883280a331c4331862d0cb630bc32e86190c0e02f4027884d0d6a012c1fc85790db61d5c336838f072605cc123807d0b3a08f442a404f809602f401e888918e2197433186070c3218b40278773001a0144002806510a9014605e804f0ee608a4009404f817a1302026c0bd0a25012e05e8878808b127c115806b045d010e05f8004805f26f44dc8e69133d002e3708043009a2a044c38a4d000a29b4022847f00962a1c1f88093005e1f9454184ab1bf60c0419781331172002a022c04b1cfa01144f6404d930e293473e89ed1c0626cc13b8043000a127c102804b150e1474536804d094e125419788df08321002026c3ab05d20c0433881330c3209bc1aa404b930e263c370804b01860a0a025ca6d009601e45418987057a1fa40118a090722221c23482650a4e073c2a383f5094e020430c83ae809735dc3704043930e11fc04b802300860b62022cd7706e1010e0a181a90561000e00181a48083000c13f40378006089a01ac0031b3100ce0018558805f000c73c402d80063932015c003186d0096001850e8047000c13e401f800614da00dc1430009005e0018734801f000c00740098946024c03a83f104f60b1420f4005802e0024021800480130024011401780320012004c005039a0022007ce79059100263c7886f000a35dc2398a5c800b297c4b882b513c61fe46bb8488800700140978002800b000c0028b3f06560c8c2c78b5509be001459f800309fa13ec33f806f08b607c40228b208007140415782a300060024002853109e213ac1d082908007006c00b800f0012135c0028325003e0c9418f84d7025204b400180c503ea15ac2e28025162219a45ae4025818a15ac2e2856303ea10d4576866915e9000e0028b4116862bc456d83870782000a00fcb4916ca2d840fa8d4d0ad617143348b168037005c007800916ae2c2c0028b3f00ae135c18f8b5103ea0e1c0158b4c802f2abc0a98a9902fa003c18f832515562aa41e083871a1617946248825111a2a5a007c009000a163a004c017001e001433f84370012006c00f8aa316722cc438f8148803f006c004867f086e005c00780050a6200940e085830326007c38f802d166e1e04387402d89be01ba00fc01b00de003c019401b802e006c0fa802c8037001400b801b166100260078005003e07040d08ccf041a070c0288009168e2a8c560803516810026004801f0342070c02881c1041a333c00b800f005e07a459b8abd166a00d61a985ba805f002400b802d80362a7a004c01f199e003c0d081c300a2013401681c1041a005c002806f0012022c01984df166e2b3411b806900e615ac2e28e58801300145a38aa315822d0400480f6803f19fc00b800f000a13f427d8025168e2a8c58f8b3108b6007c10680ef08660c6c5a04025802e0094037800f005e00ce26f8aac805f005c012806f001e00bc26f8b36805f19fc00b802500de00bc01984370e22325c2b1806c805f003c26f8b2a804b00940178a9d03d22c6a017c1ef01bd00960028aa3163e0794598401f8cfe10dc00b800f000a13f427d845708b61d1c037801f09be2ab459b8b2b0e3e04ec388401f804e00142998531163e113c01e82c9033a0c6c1b640178cfe003c00285330a62007c5a38025033e00d404d81c116820ddc56080170b0500960128005003e2a8c58f81f300dd0096002801f1546003c5a3843709b22d2c2288b43065a00940638005006a2c7c0f9828f0aca15c40178ac10066157c0dd8b44805f15a42d38005025a04a456d8b0915e239540ab839103c100960028b3f003f10dc007801f004a136c26f8b7308a22da4196802f006b0144680402f83ea001438f8531165600cc2af8b6d03762b341188217079a113a012c01f03ea01ba00fc00f155a137c00285330a6201bc0f88a9d033e340404d81c100a20ddc54a85831552005e30283530032114a007c017000a13f427d85010a6213fc18f8325001e007c012802f0cfe10dc025822b006a06740a28041006d012e18f801f0546181470180268083181400c81b0806f00145578b6b16920a545b7403589f61522017c31f09fa13ec0174025863e13f427d8025005f) (ReplayFast.packedGroup 5 0x7473484ab060201b200ec0690662007404040078012009400283f9027e04cc24f820500c223bc19784a707a6187c15a86750a7a001c28f80a300ae18c401f4025804a380c002801704f610847348d6f001d009600b8133000a002c011827b07f201d46e6861d0c3e190433a80a10a56009c00784270049009e0348dab03a1005e0998d77002e01746bb80050016017c03c8029001e1074013861b0c3a19046f381f7055a002413d80930162015a014c3f9024a018447788f501460cbc25380070fbe0f4a013c33107a631bc03e4005809600c4013802300d639fc01088b90d9601dc70d802d000a1f1c2688345005210a446987428063009c011803d001600c4007841d0662386c019800904ee00dc01d809d073900c60248027804601ac09f801b004e0814213849f007e125c04383c90682065a013c01b0266008c022800b001e00f4013809b006101ae0ed804b9aee012c02fc2b5001101760048047856a01aa017c01b004200ba01cc039084101066bb8097001500e623780a6806f020c01b83f7007500c61d4808e800b0f94002402f87ce0012016c3e9000900861f78004803b147420040099b42367c00e8d77017635dc74c8001003201fc02c802100be001400482b1055a04cc13d864300b90026010805f000a00046bb8e9900b201fc007800b083a00640fb800900ba147c16180711d9a1df2004c02100be0014000805900fe003c005841d0032386c0048133008e01ba010c09f001e002c20e800100320cbc01c810505f20bc41fa840b11560abc1588e1b0146141c103805d0dae147c193401d840a36846cf8d77006202ea000c021003a128c27881690186007401084a309d213c404c826b094e185404a85cf000200b42a4827507660ac400781f7011100760108095003900b62a486f703cd00862e7802f004202cc01682c5008204fc13a850704f60ac42a381f7094e003c044c0a30016029404680891d4d00b60178021005a00042a3854909ca101474b83f2804300bc05680b5004213942a3854b0a0e0302010c021002a0e12017c16d00020842001c003005d002e001800a814f000c3f040a58006033a00ec00300390276001809c8147000c13240a18006116204dc00306bd025e00183ac8127000c1e740918006112a045c0030e5d02260018134810b000c053408380061e9a040c00314a501f60018a4680f7000c4b240798006279a03ac00313f901ce001899e80df000c4a3406d80062802035c003139501a60018a0c80cb000c502405d800624a202cc00312ad015e001899c80ab000c43f4053800623aa028c0031235013e0018908809b000c53a404b8006))) (q (ReplayFast.packedGroup 3 0x4c1fb8066800b000c029804f002a00840218035001a014425b808500160bfc00984f707fe181c19786291d9200ba001c00305ae0b6410f813f056204b40b140038016000c00480010071000e00180210036007c158822302cd000e00180490046000c002800b001e001c6bb8009002e0cc4023401780120ac40fb8e1b083a017c6b28057019202a2003c00f0046001c001800500161074516801c800f008c0028003000e003c00b806519a601f200bc00f001610741fc8e69056207dc3788e1b00e5001e02480038006015400b8003009a11bc0054003802e04cc002800b004a0024003800f083a008c007800304ee) (q (ReplayFast.packedGroup 2 0x1640378c510c0e18a400680010936277400c400d80fe367c23083910146018c63a8018800f0aec002c003002a00141c68007001a016c051400d8006002c2328010800f0014001800d00560212002c003001a001401584b6800b002c0018007000900360028003002a003424d84b7010a002c003c053009e) (ReplayFast.packedGroup 1 0x10012001415e80030082000c05d4005800e0242000c091000a0aec0118003002a002c03d807f0116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21793 : (runProg 6 (evenMask 217) (s21793,get4 s21793 0) p21793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h80 h84 h90 h93 h95 h100 h103 h108 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21793 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5062 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1054 93),(R (R Z5723 u107 107) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2413,(R Z7418 u80 80),Z2413,Z2413⟩,Z3692⟩,⟨⟨Z268,(R (R Z5177 u84 84) u112 112),Z268,Z268⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5858 u114 114) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2738,(R Z3967 u124 124)⟩,⟨⟨Z460,(R Z5290 u124 124),Z460,Z460⟩,⟨Z1732,(R Z6254 u28 28),Z1732,Z1732⟩,(R u121 Z2953 121),(R Z4335 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z5403 u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),Z6735,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388,Z4924⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R Z5769 u106 106) u112 112),Z1108,Z1108⟩,⟨(R u57 Z2516 57),Z7615,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3750⟩,⟨⟨(R u7 Z306 7),(R (R Z5198 u90 90) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1391,Z5982,Z1391,Z1391⟩,(R u126 Z2812 126),Z4118⟩,⟨⟨(R Z545 u107 107),(R (R Z5318 u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u100 Z1851 100),(R Z6362 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z3032 57),Z4458⟩,⟨⟨(R u65 Z843 65),(R (R Z5467 u106 106) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z2075 100),(R Z6808 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3469,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5121 u84 84) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R Z5794 u107 107) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2625,Z3806⟩,⟨⟨(R u7 Z338 7),(R Z5220 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1558,Z6058,Z1558,Z1558⟩,Z2855,(R Z4191 u90 90)⟩,⟨⟨Z629,(R (R Z5363 u90 90) u106 106),Z629,Z629⟩,⟨Z1914,Z6502,Z1914,Z1914⟩,(R (R Z3234 u61 61) u64 64),(R Z4602 u107 107)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5598 u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2207,(R Z6891 u28 28),Z2207,Z2207⟩,Z3545,Z4990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,(R Z5827 u114 114),Z1210,Z1210⟩,(R u52 Z2667 52),Z3861⟩,⟨⟨(R u1 Z392 1),(R (R Z5270 u106 106) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1668 1),Z6138,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2902 u54 54) u64 64),(R Z4281 u90 90)⟩,⟨⟨Z696,(R (R Z5386 u90 90) u107 107),Z696,Z696⟩,⟨Z1954,(R Z6590 u95 95),Z1954,Z1954⟩,Z3341,(R Z4703 u124 124)⟩,⟨⟨Z969,Z5629,Z969,Z969⟩,⟨Z2339,Z7104,Z2339,Z2339⟩,Z3642,(R (R Z5040 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5066 u84 84) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1067 93),(R (R Z5741 u114 114) u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7491 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3710⟩,⟨⟨Z288,(R (R Z5182 u84 84) u114 114),Z288,Z288⟩,⟨Z1353,(R Z5866 u124 124),Z1353,Z1353⟩,(R (R Z2744 u54 54) u61 61),Z4062⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5296 u112 112) u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6306 u80 80),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u121 Z2961 121),(R Z4362 u124 124)⟩,⟨⟨Z774,(R (R Z5407 u90 90) u114 114),Z774,Z774⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3417,Z4932⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R Z5776 u106 106) u114 114),Z1118,Z1118⟩,(R u121 Z2547 121),Z3759⟩,⟨⟨(R u7 Z317 7),(R (R Z5202 u90 90) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5998,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2826,(R Z4131 u84 84)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5325 u90 90) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6378,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u121 Z3057 121),Z4467⟩,⟨⟨(R u65 Z851 65),(R Z5480 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3475,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5126 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R (R Z5802 u107 107) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2652,Z3824⟩,⟨⟨(R u7 Z342 7),Z5239,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1577 u29 29),Z6074,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2862,(R Z4231 u114 114)⟩,⟨⟨(R u93 Z644 93),(R Z5372 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6522,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R (R Z3260 u95 95) u125 125) u128 128),Z4630⟩,⟨⟨Z922,(R Z5602 u114 114),Z922,Z922⟩,⟨(R Z2213 u44 44),Z6895,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3572,(R Z5017 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1223,(R (R Z5838 u112 112) u114 114),Z1223,Z1223⟩,(R u52 Z2673 52),Z3868⟩,⟨⟨(R u65 Z418 65),(R Z5274 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z6158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2925 u116 116) u128 128),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R Z703 u94 94),(R (R Z5390 u90 90) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1965,Z6634,Z1965,Z1965⟩,Z3355,(R Z4731 u124 124)⟩,⟨⟨Z976,(R Z5638 u114 114),Z976,Z976⟩,⟨(R Z2346 u125 125),(R Z7199 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3651,(R (R Z5045 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5070 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1081 30),(R (R Z5753 u106 106) u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2463,(R Z7578 u28 28),Z2463,Z2463⟩,Z3718⟩,⟨⟨Z292,(R Z5186 u84 84),Z292,Z292⟩,⟨(R Z1365 u28 28),Z5870,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2766 u125 125),(R Z4082 u106 106)⟩,⟨⟨(R Z514 u12 12),(R (R Z5301 u114 114) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1788 u36 36),(R Z6322 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3018,(R Z4430 u106 106)⟩,⟨⟨(R Z783 u12 12),(R (R Z5413 u90 90) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2044,(R Z6779 u80 80),Z2044,Z2044⟩,Z3427,Z4936⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5093 u84 84) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1128 u94 94),(R Z5782 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u52 Z2563 52),Z3776⟩,⟨⟨(R u71 Z327 71),(R Z5207 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z6026,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,Z2834,(R Z4158 u84 84)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5344 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1879,Z6406,Z1879,Z1879⟩,(R u126 Z3204 126),(R Z4558 u106 106)⟩,⟨⟨Z864,(R Z5496 u114 114),Z864,Z864⟩,⟨(R u121 Z2128 121),Z6882,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5146 u84 84) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R (R Z5809 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2658,Z3833⟩,⟨⟨(R u71 Z363 71),Z5244,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,Z6098,Z1614,Z1614⟩,(R Z2875 u103 103),Z4243⟩,⟨⟨Z654,(R (R (R Z5376 u90 90) u106 106) u114 114),Z654,Z654⟩,⟨Z1931,(R Z6542 u28 28),Z1931,Z1931⟩,Z3319,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z942,(R (R Z5611 u106 106) u114 114),Z942,Z942⟩,⟨(R (R Z2318 u46 46) u61 61),Z6920,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3606,(R (R Z5022 u107 107) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5167 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1231 u84 84),(R (R Z5845 u112 112) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u52 Z2681 52),Z3882⟩,⟨⟨(R u65 Z427 65),(R (R Z5278 u107 107) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z6190,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2930 u116 116) u128 128),(R (R Z4305 u90 90) u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z5395 u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1973,Z6678,Z1973,Z1973⟩,Z3373,(R Z4908 u84 84)⟩,⟨⟨(R u52 Z983 52),(R Z5645 u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u126 Z2394 126),(R Z7254 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3670,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5075 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1093 30),(R (R Z5758 u106 106) u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,Z3735⟩,⟨⟨(R Z296 u69 69),(R Z5191 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1381,Z5962,Z1381,Z1381⟩,(R Z2771 u125 125),(R Z4098 u114 114)⟩,⟨⟨(R u76 Z520 76),Z5309,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u100 Z1845 100),(R Z6346 u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3022 57),(R Z4446 u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R Z5417 u90 90) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2055 u36 36),Z6795,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3443,(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5100 u84 84) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5788 u106 106) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u52 Z2616 52),Z3800⟩,⟨⟨Z334,Z5214,Z334,Z334⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6042 u80 80),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2848,(R Z4171 u84 84)⟩,⟨⟨(R Z623 u29 29),(R Z5348 u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1897,Z6450,Z1897,Z1897⟩,Z3211,(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z882,(R Z5504 u124 124),Z882,Z882⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6887,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3517,Z4986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5154 u84 84) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,(R (R Z5821 u112 112) u124 124),Z1203,Z1203⟩,(R Z2662 u116 116),Z3854⟩,⟨⟨(R u71 Z370 71),(R Z5266 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z6118,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,(R u52 Z2884 52),(R Z4271 u90 90)⟩,⟨⟨(R u30 Z664 30),(R (R Z5381 u90 90) u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6566 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3326,(R Z4681 u114 114)⟩,⟨⟨(R Z964 u84 84),(R Z5617 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2330,Z7024,Z2330,Z2330⟩,Z3613,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5172 u84 84) u112 112) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5854 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u52 (R Z2692 u36 36) 52),(R Z3911 u90 90)⟩,⟨⟨Z436,(R Z5285 u112 112),Z436,Z436⟩,⟨(R u65 Z1704 65),Z6222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4318⟩,⟨⟨(R u7 Z719 7),(R (R Z5399 u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1981 7),Z6718,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3382,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R Z1044 u29 29),(R Z5712 u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2404,Z7329,Z2404,Z2404⟩,Z3677,(R Z5056 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5063 u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1056,Z5731,Z1056,Z1056⟩,⟨Z2425,(R Z7420 u80 80),Z2425,Z2425⟩,Z3696⟩,⟨⟨Z269,(R (R Z5178 u84 84) u114 114),Z269,Z269⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5860 u114 114) u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2740 u54 54) u61 61),(R Z4050 u84 84)⟩,⟨⟨(R Z461 u12 12),Z5291,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1735 u36 36),Z6262,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2955 121),Z4338⟩,⟨⟨(R u71 Z746 71),(R (R Z5404 u90 90) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),(R Z6739 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390,Z4926⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5083 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R (R Z5771 u106 106) u112 112),Z1112,Z1112⟩,⟨(R u57 Z2518 57),(R Z7751 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3753⟩,⟨⟨(R u7 Z314 7),(R (R Z5199 u90 90) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1392 u95 95),Z5986,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u126 Z2813 126),(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5319 u90 90),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6366 u95 95),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u57 Z3033 57),(R Z4462 u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5475 u107 107) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6811,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3470,(R Z4948 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5122 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2629,Z3808⟩,⟨⟨(R u7 Z339 7),Z5236,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,(R Z6062 u28 28),Z1560,Z1560⟩,Z2856,Z4211⟩,⟨⟨(R u93 Z635 93),(R Z5365 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6506,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3254,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5599 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2209,(R Z6892 u95 95),Z2209,Z2209⟩,Z3547,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1212,Z5832,Z1212,Z1212⟩,(R u52 Z2668 52),Z3863⟩,⟨⟨(R u1 Z395 1),(R (R Z5271 u106 106) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1669 1),Z6142,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2908,(R Z4282 u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5387 u90 90) u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,Z3351,(R Z4715 u124 124)⟩,⟨⟨Z971,(R Z5630 u124 124),Z971,Z971⟩,⟨(R Z2342 u125 125),Z7106,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3645,(R Z5042 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5067 u84 84) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1072 u69 69),(R Z5745 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7512 u28 28),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3712⟩,⟨⟨Z289,(R Z5183 u84 84),Z289,Z289⟩,⟨Z1358,Z5867,Z1358,Z1358⟩,Z2757,Z4070⟩,⟨⟨Z493,(R Z5298 u114 114),Z493,Z493⟩,⟨Z1765,(R (R Z6310 u28 28) u80 80),Z1765,Z1765⟩,(R u121 Z2962 121),Z4366⟩,⟨⟨(R Z779 u12 12),(R Z5409 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1997 7),(R Z6755 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422,Z4933⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5087 u84 84) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1124 u94 94),(R (R Z5778 u106 106) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2548 121),Z3760⟩,⟨⟨(R u71 Z319 71),(R Z5204 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1490 93),Z6002,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2827,(R Z4138 u84 84)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5341 u90 90),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6382,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u121 Z3059 121),Z4523⟩,⟨⟨(R u65 Z853 65),(R Z5482 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2095 57),(R Z6848 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3489,Z4953⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5139 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5804 u107 107) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2655,Z3825⟩,⟨⟨(R u7 Z343 7),(R Z5240 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1578,Z6078,Z1578,Z1578⟩,Z2864,Z4237⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1924,Z6530,Z1924,Z1924⟩,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4643 u124 124)⟩,⟨⟨Z926,(R Z5606 u124 124),Z926,Z926⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,Z3574,(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5164 u84 84) u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1224,(R (R Z5840 u112 112) u114 114),Z1224,Z1224⟩,(R u52 Z2675 52),Z3875⟩,⟨⟨(R u65 Z421 65),(R (R Z5275 u106 106) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z6166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5391 u90 90) u114 114),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1966,Z6642,Z1966,Z1966⟩,Z3357,(R Z4904 u84 84)⟩,⟨⟨(R u52 Z977 52),(R Z5640 u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2347 u125 125),(R Z7217 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3661,(R Z5046 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5071 u84 84) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7588 u28 28) u95 95),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3719⟩,⟨⟨Z293,(R Z5187 u84 84),Z293,Z293⟩,⟨Z1369,(R Z5872 u124 124),Z1369,Z1369⟩,(R Z2767 u125 125),(R Z4083 u106 106)⟩,⟨⟨(R Z515 u12 12),(R Z5302 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1791,(R Z6326 u80 80),Z1791,Z1791⟩,(R u57 Z3019 57),(R Z4434 u107 107)⟩,⟨⟨Z811,(R Z5414 u90 90),Z811,Z811⟩,⟨Z2045,(R Z6780 u80 80),Z2045,Z2045⟩,Z3428,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5096 u84 84) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5783 u106 106),Z1129,Z1129⟩,(R u52 Z2576 52),Z3778⟩,⟨⟨(R u71 Z328 71),Z5209,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6030,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2836,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z599,(R (R Z5345 u90 90) u112 112),Z599,Z599⟩,⟨Z1885,(R Z6410 u28 28),Z1885,Z1885⟩,(R u126 Z3205 126),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨Z875,(R (R Z5497 u114 114) u124 124),Z875,Z875⟩,⟨(R (R Z2131 u106 106) u107 107),Z6884,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3501,Z4983⟩⟩,⟨⟨⟨Z87,(R (R (R Z5150 u84 84) u106 106) u112 112),Z87,Z87⟩,⟨(R u71 Z1174 71),(R (R Z5814 u107 107) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2659,Z3835⟩,⟨⟨(R u71 Z364 71),(R Z5245 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z6106,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,(R Z2876 u103 103),(R Z4247 u124 124)⟩,⟨⟨Z657,(R (R Z5378 u90 90) u106 106),Z657,Z657⟩,⟨Z1937,(R Z6546 u28 28),Z1937,Z1937⟩,Z3322,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z943,(R Z5613 u106 106),Z943,Z943⟩,⟨(R (R Z2319 u46 46) u61 61),Z6931,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3609,(R (R Z5023 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5169 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1233 u84 84),(R (R Z5848 u112 112) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u52 Z2684 52),Z3883⟩,⟨⟨(R u65 Z428 65),(R (R Z5279 u107 107) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z6194 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2939 57),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z5396 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1974,Z6686,Z1974,Z1974⟩,Z3375,(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u52 Z986 52),(R Z5648 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7275,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3671,(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1103,Z1103⟩,⟨(R u57 Z2509 57),(R Z7592 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨(R Z297 u69 69),(R Z5193 u90 90),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1388 u95 95),(R Z5970 u80 80),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u126 Z2800 126),Z4102⟩,⟨⟨(R u76 Z522 76),(R Z5310 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6350,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u57 Z3029 57),(R Z4447 u114 114)⟩,⟨⟨(R u1 Z825 1),(R Z5434 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z2068 100),(R Z6796 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3445,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5117 u84 84) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5789 u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u52 Z2619 52),Z3801⟩,⟨⟨(R u7 Z335 7),(R Z5215 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6046,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2850,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R Z625 u29 29),(R Z5349 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1902,(R Z6454 u28 28),Z1902,Z1902⟩,Z3231,(R Z4586 u106 106)⟩,⟨⟨Z885,Z5505,Z885,Z885⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6888,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3519,Z4987⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1205,(R Z5823 u114 114),Z1205,Z1205⟩,(R Z2663 u116 116),Z3858⟩,⟨⟨(R Z386 u80 80),Z5267,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1659,Z6126,Z1659,Z1659⟩,(R u52 Z2885 52),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u30 Z666 30),(R (R Z5382 u90 90) u107 107),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1951,(R Z6570 u95 95),Z1951,Z1951⟩,Z3327,(R Z4683 u114 114)⟩,⟨⟨(R Z966 u84 84),(R (R Z5619 u107 107) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2332,(R Z7079 u80 80),Z2332,Z2332⟩,Z3632,(R (R Z5036 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5173 u84 84) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5855 u114 114) u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2719,Z3915⟩,⟨⟨Z440,(R Z5286 u114 114),Z440,Z440⟩,⟨Z1712,Z6230,Z1712,Z1712⟩,(R u121 Z2949 121),Z4326⟩,⟨⟨(R u7 Z722 7),(R (R Z5400 u90 90) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),(R Z6722 u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3384,(R Z4920 u84 84)⟩,⟨⟨Z1046,(R Z5714 u106 106),Z1046,Z1046⟩,⟨Z2406,(R Z7398 u80 80),Z2406,Z2406⟩,Z3689,(R (R Z5057 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5064 u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1058 93),(R (R Z5736 u112 112) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2443,(R Z7471 u80 80),Z2443,Z2443⟩,Z3707⟩,⟨⟨Z270,(R (R Z5180 u84 84) u114 114),Z270,Z270⟩,⟨(R u30 Z1305 30),(R Z5861 u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2741 u54 54) u61 61),Z4055⟩,⟨⟨(R u76 Z467 76),(R (R Z5292 u112 112) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u100 Z1739 100),Z6274,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2956 121),Z4350⟩,⟨⟨(R u71 Z749 71),(R (R Z5405 u90 90) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1993 7),Z6743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5084 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1114,Z1114⟩,⟨(R u57 Z2522 57),(R Z7753 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3756⟩,⟨⟨(R u7 Z315 7),(R Z5200 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1393 u95 95),(R Z5990 u28 28),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u126 Z2818 126),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u76 Z580 76),(R (R Z5320 u90 90) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6370,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u57 Z3034 57),(R Z4463 u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5476 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,Z3471,(R Z4949 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5124 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R Z5798 u107 107) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2632,Z3818⟩,⟨⟨(R u7 Z340 7),(R Z5237 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1571,(R Z6066 u95 95),Z1571,Z1571⟩,Z2858,(R Z4215 u106 106)⟩,⟨⟨(R u93 Z637 93),(R (R Z5366 u90 90) u112 112),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6510,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5600,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z2210 u44 44),Z6893,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3550,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5160 u84 84) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1217,(R Z5835 u124 124),Z1217,Z1217⟩,(R u52 Z2670 52),Z3864⟩,⟨⟨(R u1 Z398 1),(R Z5272 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z6146,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2914,(R Z4283 u90 90)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1959,Z6618,Z1959,Z1959⟩,Z3352,(R Z4723 u124 124)⟩,⟨⟨Z973,(R (R Z5632 u112 112) u114 114),Z973,Z973⟩,⟨(R Z2344 u125 125),Z7149,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3647,(R Z5043 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5068 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R Z5750 u124 124),Z1076,Z1076⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z7525 u28 28),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3713⟩,⟨⟨Z290,(R Z5184 u84 84),Z290,Z290⟩,⟨(R Z1363 u28 28),(R Z5868 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2761,Z4078⟩,⟨⟨Z509,(R Z5299 u114 114),Z509,Z509⟩,⟨Z1779,(R (R Z6314 u80 80) u95 95),Z1779,Z1779⟩,(R u121 Z2963 121),Z4425⟩,⟨⟨(R Z780 u12 12),(R (R Z5410 u90 90) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,Z3424,Z4934⟩⟩,⟨⟨⟨Z35,(R Z5091 u84 84),Z35,Z35⟩,⟨(R Z1126 u94 94),(R Z5779 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨(R u71 Z320 71),(R Z5205 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z6010,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,Z2830,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5342 u90 90) u106 106),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6390,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z3069 u107 107) u124 124),(R Z4547 u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z5488 u112 112) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2099 57),(R Z6851 u95 95),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3495,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5142 u84 84) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2656,Z3827⟩,⟨⟨(R u7 Z344 7),(R Z5241 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1579 u29 29),Z6082,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2866,Z4238⟩,⟨⟨Z652,(R (R Z5374 u90 90) u106 106),Z652,Z652⟩,⟨Z1925,(R (R Z6534 u28 28) u95 95),Z1925,Z1925⟩,Z3317,Z4646⟩,⟨⟨Z938,(R (R Z5608 u106 106) u107 107),Z938,Z938⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,Z3575,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5165 u84 84) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1228,(R (R (R Z5841 u112 112) u114 114) u124 124),Z1228,Z1228⟩,(R u52 Z2677 52),Z3880⟩,⟨⟨(R u65 Z422 65),(R Z5276 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R Z6174 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2928 u128 128),(R Z4294 u90 90)⟩,⟨⟨Z705,(R Z5393 u90 90),Z705,Z705⟩,⟨Z1971,Z6654,Z1971,Z1971⟩,Z3359,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u52 Z980 52),(R (R Z5641 u114 114) u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u126 Z2382 126),Z7220,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5072 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1084 30),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7589 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R Z294 u69 69),(R (R Z5188 u84 84) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1375,Z5954,Z1375,Z1375⟩,(R Z2769 u125 125),(R Z4086 u107 107)⟩,⟨⟨(R Z518 u12 12),(R Z5305 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u100 Z1794 100),(R Z6330 u80 80),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z3020 57),Z4438⟩,⟨⟨(R u1 Z814 1),(R (R Z5415 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2052 u36 36),(R Z6790 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3430,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5097 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5785 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2585 u54 54) u58 58),Z3782⟩,⟨⟨(R u71 Z330 71),(R Z5212 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6034,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2839,(R (R Z4165 u84 84) u114 114)⟩,⟨⟨(R Z620 u29 29),(R (R Z5346 u90 90) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1893,Z6418,Z1893,Z1893⟩,(R u126 Z3207 126),(R Z4570 u106 106)⟩,⟨⟨Z877,(R Z5501 u124 124),Z877,Z877⟩,⟨Z2145,Z6885,Z2145,Z2145⟩,Z3503,(R Z4984 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5151 u84 84) u106 106) u114 114),Z88,Z88⟩,⟨Z1182,(R (R Z5816 u107 107) u124 124),Z1182,Z1182⟩,(R Z2660 u116 116),Z3837⟩,⟨⟨(R u71 Z366 71),Z5246,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z6110 u80 80),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,(R Z2877 u103 103),(R Z4254 u90 90)⟩,⟨⟨(R u30 Z658 30),(R (R Z5379 u90 90) u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6550 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3323,(R Z4670 u112 112)⟩,⟨⟨Z958,(R (R Z5615 u106 106) u124 124),Z958,Z958⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3610,(R Z5030 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5170 u84 84) u124 124),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1235,(R (R Z5850 u112 112) u124 124),Z1235,Z1235⟩,(R u52 (R Z2689 u36 36) 52),Z3885⟩,⟨⟨(R u65 Z430 65),(R Z5281 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),(R Z6198 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2940 57),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5397 u90 90) u112 112) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1975,Z6713,Z1975,Z1975⟩,Z3376,(R Z4916 u84 84)⟩,⟨⟨(R u52 Z989 52),(R Z5650 u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2401,(R Z7310 u28 28),Z2401,Z2401⟩,Z3672,(R Z5054 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5080 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5761 u106 106) u112 112),Z1105,Z1105⟩,⟨(R u57 Z2512 57),(R Z7594 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩,⟨⟨(R u7 Z304 7),(R Z5195 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1389 u95 95),Z5974,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u126 Z2806 126),(R Z4114 u124 124)⟩,⟨⟨(R u76 Z525 76),(R Z5312 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u100 Z1848 100),Z6354,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3030 57),Z4450⟩,⟨⟨(R u1 Z827 1),(R Z5441 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z2069 100),(R Z6797 u95 95),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3446,(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5118 u84 84) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u52 Z2620 52),Z3803⟩,⟨⟨(R u7 Z336 7),(R Z5216 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6050,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2852,(R Z4186 u84 84)⟩,⟨⟨Z626,(R (R Z5350 u90 90) u124 124),Z626,Z626⟩,⟨Z1903,Z6482,Z1903,Z1903⟩,(R (R Z3232 u61 61) u64 64),(R Z4590 u107 107)⟩,⟨⟨Z887,(R Z5506 u124 124),Z887,Z887⟩,⟨Z2200,Z6889,Z2200,Z2200⟩,Z3521,Z4988⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5156 u84 84) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,(R Z5825 u114 114),Z1206,Z1206⟩,(R Z2664 u116 116),Z3859⟩,⟨⟨Z387,(R (R Z5268 u106 106) u107 107),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z6130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2888,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1952,(R Z6574 u95 95),Z1952,Z1952⟩,Z3337,(R Z4691 u114 114)⟩,⟨⟨(R Z967 u84 84),(R Z5625 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2334,(R Z7097 u28 28),Z2334,Z2334⟩,Z3633,(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5175 u84 84) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5856 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2731,Z3923⟩,⟨⟨Z450,Z5288,Z450,Z450⟩,⟨Z1720,(R Z6234 u80 80),Z1720,Z1720⟩,(R u121 Z2951 121),(R Z4330 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),Z6726,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385,(R Z4921 u90 90)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5715 u106 106) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2407,(R (R Z7413 u28 28) u80 80),Z2407,Z2407⟩,Z3690,(R Z5058 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5065 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1064 93),(R Z5740 u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z7490,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3708⟩,⟨⟨Z287,(R (R (R Z5181 u84 84) u114 114) u124 124),Z287,Z287⟩,⟨Z1341,(R (R Z5862 u114 114) u124 124),Z1341,Z1341⟩,(R (R Z2743 u54 54) u61 61),(R Z4058 u90 90)⟩,⟨⟨(R u76 Z477 76),(R Z5294 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u100 Z1751 100),(R Z6294 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2957 121),Z4358⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R (R Z5406 u90 90) u114 114) u124 124),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u7 Z1995 7),Z6745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5085 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5774 u106 106) u114 114),Z1115,Z1115⟩,(R u121 Z2544 121),Z3758⟩,⟨⟨(R u7 Z316 7),(R (R Z5201 u90 90) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u76 Z1426 76),(R Z5994 u95 95),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2825,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5321 u90 90) u114 114),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u100 Z1857 100),Z6374,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z3055 121),Z4466⟩,⟨⟨(R u65 Z849 65),(R (R Z5479 u107 107) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),Z6815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472,(R (R Z4950 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5125 u84 84) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2651,Z3823⟩,⟨⟨(R u7 Z341 7),(R Z5238 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1574 u29 29),Z6070,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2860,Z4223⟩,⟨⟨(R u93 Z641 93),(R (R Z5371 u90 90) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6514,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4618 u107 107)⟩,⟨⟨Z919,(R Z5601 u112 112),Z919,Z919⟩,⟨(R Z2212 u44 44),Z6894,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3551,(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5162 u84 84) u107 107),Z141,Z141⟩,⟨Z1222,(R Z5837 u124 124),Z1222,Z1222⟩,(R u52 Z2671 52),Z3866⟩,⟨⟨(R u65 Z415 65),(R Z5273 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1675 1),Z6150,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2920,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5389 u90 90) u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1960,Z6626,Z1960,Z1960⟩,Z3353,(R Z4730 u124 124)⟩,⟨⟨(R u52 Z974 52),(R (R Z5636 u112 112) u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z2345 u125 125),Z7155,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3649,(R Z5044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5069 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R Z5752 u124 124),Z1077,Z1077⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z7568 u28 28),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3716⟩,⟨⟨Z291,(R (R Z5185 u84 84) u124 124),Z291,Z291⟩,⟨(R Z1364 u28 28),(R Z5869 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2764,Z4079⟩,⟨⟨Z512,(R Z5300 u114 114),Z512,Z512⟩,⟨(R Z1787 u36 36),(R Z6318 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R u121 Z2964 121) u125 125),Z4426⟩,⟨⟨Z782,(R Z5412 u90 90),Z782,Z782⟩,⟨Z2032,Z6761,Z2032,Z2032⟩,Z3425,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5092 u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),(R Z5780 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R u71 Z321 71),(R (R Z5206 u90 90) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z6018,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,Z2832,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5343 u90 90) u107 107),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5492 u112 112) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498,Z4980⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5143 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R (R Z5806 u107 107) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2657,Z3830⟩,⟨⟨(R u71 Z361 71),Z5243,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,(R Z2874 u103 103),Z4239⟩,⟨⟨Z653,(R (R (R Z5375 u90 90) u106 106) u112 112),Z653,Z653⟩,⟨Z1928,(R Z6538 u28 28),Z1928,Z1928⟩,Z3318,(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z940,(R Z5609 u106 106),Z940,Z940⟩,⟨(R (R Z2316 u46 46) u61 61),Z6900,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3579,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5166 u84 84) u114 114),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1229 u84 84),(R (R Z5842 u112 112) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u52 Z2679 52),Z3881⟩,⟨⟨(R u65 Z424 65),(R Z5277 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),Z6178,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2929 u116 116) u128 128),(R Z4298 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5394 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1972,Z6662,Z1972,Z1972⟩,Z3372,(R Z4906 u84 84)⟩,⟨⟨Z982,(R Z5642 u114 114),Z982,Z982⟩,⟨(R u126 Z2384 126),Z7224,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3665,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5073 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R (R Z5756 u106 106) u107 107),Z1088,Z1088⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7590 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R Z295 u69 69),(R (R Z5190 u84 84) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1376,Z5958,Z1376,Z1376⟩,(R Z2770 u125 125),(R Z4094 u112 112)⟩,⟨⟨Z519,(R Z5308 u124 124),Z519,Z519⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6338 u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u57 Z3021 57),(R Z4443 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z5416 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2053 u36 36),Z6793,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3441,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5099 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z5787 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2613,Z3799⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z5213 u107 107),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6038,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2842,(R (R Z4167 u84 84) u114 114)⟩,⟨⟨Z621,(R Z5347 u90 90),Z621,Z621⟩,⟨Z1894,Z6430,Z1894,Z1894⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z879,Z5502,Z879,Z879⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6886 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3505,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5152 u84 84) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,(R (R Z5817 u112 112) u114 114),Z1193,Z1193⟩,(R Z2661 u116 116),Z3840⟩,⟨⟨(R u71 Z367 71),(R Z5262 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z6114,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,Z2878,(R Z4262 u90 90)⟩,⟨⟨Z663,(R (R (R Z5380 u90 90) u106 106) u124 124),Z663,Z663⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6558 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3324,(R Z4675 u114 114)⟩,⟨⟨Z961,(R Z5616 u106 106),Z961,Z961⟩,⟨Z2325,Z6987,Z2325,Z2325⟩,Z3611,Z5033⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5171 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5852 u112 112) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u52 (R Z2691 u36 36) 52),Z3899⟩,⟨⟨(R u65 Z431 65),(R (R Z5283 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z6214,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2945 57),(R Z4310 u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5398 u90 90) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1976,Z6714,Z1976,Z1976⟩,Z3380,(R Z4918 u84 84)⟩,⟨⟨Z1023,(R Z5652 u124 124),Z1023,Z1023⟩,⟨Z2402,(R Z7322 u28 28),Z2402,Z2402⟩,Z3675,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R (R Z5766 u106 106) u124 124),Z1106,Z1106⟩,⟨(R u57 Z2515 57),(R Z7596 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3739⟩,⟨⟨(R u7 Z305 7),(R Z5197 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1390 u95 95),Z5978,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u126 Z2807 126),(R Z4115 u124 124)⟩,⟨⟨Z531,(R (R Z5317 u90 90) u106 106),Z531,Z531⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6358,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u57 Z3031 57),Z4454⟩,⟨⟨(R u65 Z840 65),(R Z5462 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2072,Z6807,Z2072,Z2072⟩,Z3447,(R (R Z4946 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5120 u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R Z5791 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u52 Z2623 52),Z3805⟩,⟨⟨(R u7 Z337 7),Z5218,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6054,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2853,(R Z4187 u84 84)⟩,⟨⟨(R u93 Z628 93),(R Z5351 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1905,(R Z6494 u28 28),Z1905,Z1905⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5508 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2204,Z6890,Z2204,Z2204⟩,Z3524,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5157 u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1207,(R (R Z5826 u114 114) u124 124),Z1207,Z1207⟩,Z2665,Z3860⟩,⟨⟨(R u1 Z389 1),(R Z5269 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),(R Z6134 u95 95),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2897 52),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z683,(R (R (R Z5384 u90 90) u107 107) u114 114),Z683,Z683⟩,⟨Z1953,(R Z6582 u95 95),Z1953,Z1953⟩,Z3339,(R Z4702 u124 124)⟩,⟨⟨(R Z968 u84 84),(R Z5626 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2336,Z7100,Z2336,Z2336⟩,Z3635,(R Z5039 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5176 u84 84) u112 112) u124 124),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5857 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2735,(R Z3939 u107 107)⟩,⟨⟨Z459,Z5289,Z459,Z459⟩,⟨Z1729,Z6238,Z1729,Z1729⟩,(R u121 Z2952 121),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z5402 u90 90) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1987 7),Z6731,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3386,Z4922⟩,⟨⟨(R u93 Z1051 93),(R (R Z5718 u107 107) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2408,(R Z7416 u80 80),Z2408,Z2408⟩,Z3691,(R Z5060 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21793 ok21793)
