import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12482723847) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 917568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 8412724213885960978504) (lf 44535388872717) (lf 44535388872717)) (node (lf 876623) (lf 6272568601973985820684) (lf 876623) (lf 876623))) (node (node (lf 106507) (lf 116557561413716) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 837764092986343468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 1117010363386036310) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 8560081973902582349860) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 125351037190168) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455803985946) (lf 8264979114614571089974) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 10537312397) (lf 8412679153700431380508) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289283) (lf 954865382698156090) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274535) (lf 138002669437008) (lf 7047274535) (lf 7047274535)) (lf 3539291))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8412670172889455689804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7453250294686092181516) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 9329049690) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 94564040310828) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1117015860944126048) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 1044931877553094704) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 125354795368476) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 900819987072614454) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609909481630) (lf 1130507970141470742) (lf 122609909481630) (lf 122609909481630)) (lf 3522871)) (node (node (lf 12819095707) (lf 1035913683316555804) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 109957203165248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 1130525565817438282) (lf 57731273498697) (lf 57731273498697)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 100061598367755) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 14362165334) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 9150611993433217990732) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 855785094202769428) (lf 991351) (lf 991351))) (node (node (lf 1302673) (lf 13690830872) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 918828889500385324) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159665344712) (lf 138000118751274) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293453) (lf 936853181466984510) (lf 3293453) (lf 3293453))) (node (node (lf 963857191810515078) (lf 6863008536317934354460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356260913) (lf 1008906379606097974) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248821457) (lf 1130525562596212762) (lf 17248821457) (lf 17248821457)) (lf 3342661)) (node (node (lf 6644097059) (lf 11543642156) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 117655261069376) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 101164197134344) (lf 128108541542600) (lf 128108541542600)) (lf 3408249))) (node (node (node (lf 581639) (lf 9328869440) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 15301738596) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1035944469642133588) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583272) (lf 7674755344256643710998) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957261) (lf 100062672109592) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1008900881645305900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1130514566271811592) (lf 1810525) (lf 1810525)) (lf 3162395)) (node (node (lf 87421711769747) (lf 1035913683047809052) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 1035930175722225722) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1130525563401519142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 11611185315) (lf 116560715481146) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 918844281186779208) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194637) (lf 8560226073697495678984) (lf 7584194637) (lf 7584194637)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 13690830859) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 8486529204579442917448) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 6272586616372495335436) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155211) (lf 116557561593940) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 7896044227642150830124) (lf 97318457409680) (lf 97318457409680)) (node (lf 51132995625029) (lf 1117015860944044122) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754267504860) (lf 7010555475006696325162) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12013707411) (lf 125351439925272) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 900819985864589366) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338139) (lf 1130500273425743892) (lf 6510338139) (lf 6510338139)) (lf 3309867)) (node (node (lf 1302559) (lf 1008892084881145884) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 102261695660090) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1130514569895690302) (lf 6912794663) (lf 6912794663)) (lf 3440993))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 117661971955796) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 8412679180088710447180) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 123152819290123) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606357) (lf 94565114052652) (lf 12416606357) (lf 12416606357)) (node (lf 16577650839) (lf 9150621013826612281444) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 999903583229689918) (lf 3482023) (lf 3482023))) (node (node (lf 14295474325) (lf 6862963500321660567580) (lf 14295474325) (lf 14295474325)) (node (lf 4362592287) (lf 9150485880549023481910) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 1130525562327777302) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506491)) (node (node (lf 14966841503) (lf 100067101294636) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1008918473160097856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 6272523563778688778248) (lf 66528037642341) (lf 66528037642341)) (lf 3244399))) (node (node (node (lf 10000343173) (lf 102260621656075) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 15301640282) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 1117004865827897420) (lf 62128917192783) (lf 62128917192783)) (node (lf 974951) (lf 7674728321559367811092) (lf 974951) (lf 974951))) (node (node (lf 1433739) (lf 15301640216) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 8412670155297269645356) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354475966664) (lf 1130480481410842632) (lf 136354475966664) (lf 136354475966664)) (node (lf 3244303) (lf 936856480001867844) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 837755296893321244) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702576) (lf 1026920778115612726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504023779) (lf 1130507971080994852) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 11476967587) (lf 109963377180726) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 7516930112) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 855758700689211400) (lf 7315742795) (lf 7315742795)) (lf 3506553))) (node (node (node (lf 1122313) (lf 9329000512) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 1026938369496268886) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130745) (lf 765696603746287642) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 109955995140120) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 666609718516678668) (lf 6241869853) (lf 6241869853)) (lf 3375389)) (node (node (lf 711654513434574986) (lf 7822320292945868685340) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 7527172404258653405242) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1130511270018580522) (lf 125909316706469) (lf 125909316706469)) (lf 3424597)) (node (node (lf 15369347237) (lf 126456320278586) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 954873078205808712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 6051198665889813790732) (lf 7315497005) (lf 7315497005)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 1138778) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 13422641224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 1035937872572366920) (lf 130305886871693) (lf 130305886871693)) (node (lf 974965) (lf 8191048000041778364428) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 117655261069323) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8486340038001930223660) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 126450951569498) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 210014640521278) (lf 855785096081817648) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 100061598449718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087639) (lf 1130517865612050452) (lf 6376087639) (lf 6376087639)) (lf 3522861)) (node (node (lf 4228112407) (lf 1116978477548650524) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1026922976736215098) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108013067185963174) (lf 138001863196740) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3391845))) (node (node (node (lf 1597603) (lf 963864884028997643) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 126458065109076) (lf 33538124849165) (lf 33538124849165)) (node (lf 663631) (lf 112157300310092) (lf 663631) (lf 663631)) (node (lf 2056371) (lf 1044936278015803404) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 125351842578443) (lf 385041) (lf 385041)) (node (lf 12349489300) (lf 8412616112101741101100) (lf 12349489300) (lf 12349489300)) (node (lf 16711868629) (lf 126451354255462) (lf 16711868629) (lf 16711868629)) (node (lf 3178761) (lf 1044942878038360132) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 7822194192156302082076) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911309487) (lf 8412679167994082541622) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821471) (lf 1130496975293464602) (lf 17248821471) (lf 17248821471)) (lf 3375425)) (node (node (lf 15033680028) (lf 112161729380396) (lf 15033680028) (lf 15033680028)) (node (lf 1646665) (lf 116554273030208) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 8559955857719852957704) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 102261695397899) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 16643981402) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1008922871206723668) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 8191120063133374562326) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 16643981336) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8412679162496524402732) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 1130493675550572552) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 999913472794427462) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 837755299711893532) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1116992771199991862) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 125351439925312) (lf 14027399305) (lf 14027399305)) (node (lf 7181262891) (lf 7453367386077380771848) (lf 7181262891) (lf 7181262891)) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 954873077803057163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 6863008545114027376684) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1117010363385856086) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 909828290133966874) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187977) (lf 1026930672914726936) (lf 1187977) (lf 1187977)) (node (lf 1531963) (lf 1116987273641803820) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1130493675819008012) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 900822187169611834) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1130525563669954602) (lf 130307497435301) (lf 130307497435301)) (lf 3408215)) (node (node (lf 10846928735012479320070) (lf 13690830912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263389532298) (lf 9150539933640156676168) (lf 113263389532298) (lf 113263389532298)) (node (lf 130307430383788) (lf 828743704692031500) (lf 130307430383788) (lf 130307430383788)) (lf 85767946993675)))) (node (node (node (node (lf 1204357) (lf 868363) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 117661435084876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 1117002666804592712) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 125353654517850) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 900814488306450476) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 136347495825498) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 882802288686039088) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 100063074844726) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926440472734) (lf 1130494776001740822) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309873)) (node (node (lf 1302679) (lf 9150593952646429409308) (lf 1302679) (lf 1302679)) (node (lf 125908377182341) (lf 102262098444346) (lf 125908377182341) (lf 125908377182341)) (node (lf 135255434215590) (lf 138002668585030) (lf 135255434215590) (lf 135255434215590)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 94567329038380) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 14362034262) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1008918474234003532) (lf 6375989319) (lf 6375989319)) (node (lf 1126035161941164210) (lf 909804095509413900) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647199) (lf 11543085080) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 918828888023990316) (lf 1499191) (lf 1499191)) (node (lf 15101239497) (lf 137998105485324) (lf 15101239497) (lf 15101239497)) (node (lf 3326217) (lf 1044949475108126800) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 8486276978811053899804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015844192414) (lf 1035927976699183158) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305041) (lf 1130511268944838682) (lf 15101305041) (lf 15101305041)) (lf 3506497)) (node (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 116555749425216) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608659657) (lf 7674638242969750470664) (lf 128108608659657) (lf 128108608659657)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 116553870213131) (lf 13221798021) (lf 13221798021)) (node (lf 401455) (lf 15033303136) (lf 401455) (lf 401455)) (node (lf 101553901350691461298487312) (lf 1008922871877861460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 7231979443291280621590) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 94565113888792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 1026915279752085548) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625000986) (lf 138001058430984) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293463)) (node (node (lf 50031738740763) (lf 918820090991345692) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570617411) (lf 963872580610555962) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1130511269750145062) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 7517061184) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 999873890375745544) (lf 7315742821) (lf 7315742821)) (lf 3473789))) (node (node (node (lf 900799099506311300) (lf 112156226453515) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446957) (lf 8412535047308448284716) (lf 62126769446957) (lf 62126769446957)) (node (lf 102157552558725185994768402) (lf 1026938369899003990) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 893021) (lf 936833390257684506) (lf 893021) (lf 893021))) (node (node (lf 1712273) (lf 1026937269984591896) (lf 1712273) (lf 1712273)) (node (lf 34638576050203) (lf 7527109351664846848054) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1130507969470382092) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 10537361557) (lf 918820093407363100) (lf 10537361557) (lf 10537361557)) (node (lf 97926090784102505085681668) (lf 8486421110491804434490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062975421309026468) (lf 1130517867491098672) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391835)) (node (node (lf 127005875298467) (lf 15033172032) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1026930672914874440) (lf 44535388921925) (lf 44535388921925)) (node (lf 925799) (lf 7453151215494289850380) (lf 925799) (lf 925799)) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 12483387450) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 16643981376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827885064449117683724) (lf 1008916274808094792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 843855) (lf 7231799293808627335180) (lf 843855) (lf 843855))) (node (node (lf 221195) (lf 1026937272601968724) (lf 221195) (lf 221195)) (node (lf 11216124835161333678096) (lf 7379535393577343860780) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 1035951066443415642) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 7674701308757696561188) (lf 2056413) (lf 2056413))) (node (node (lf 5570256915) (lf 7114276888) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276699) (lf 8486340043499488362550) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008927826794610844) (lf 1130485979774369812) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162411)) (node (node (lf 14832345237) (lf 963856089278496796) (lf 14832345237) (lf 14832345237)) (node (lf 125907840311491) (lf 954865383100809274) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024039) (lf 138003608961118) (lf 6913024039) (lf 6913024039)) (lf 3318163))) (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 13691076684) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 954875278705459276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 7674611223571009454092) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552835717) (lf 123154362876000) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 1008900880973955116) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 1117015860944175200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 882809992917844030) (lf 3326211) (lf 3326211))) (node (node (lf 14295408787) (lf 126454307012636) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 8412616117599299239990) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 137998776188950) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 14966579355) (lf 1035913683719208988) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 109958276907072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1130525566220091472) (lf 66528037642343) (lf 66528037642343)) (lf 3506539))) (node (node (node (lf 4630618117) (lf 100063074762763) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 14362214486) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1035940071595622476) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 1044936278552674324) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 14227767320) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 9150503889449974857772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475983060) (lf 138001460928574) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326221) (lf 1044939574134489150) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 819740898383806492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 9150593966940080570422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 3422904355) (lf 136350985551916) (lf 3422904355) (lf 3422904355)) (node (lf 57729259970569) (lf 123151745499200) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 936849886690279432) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633))) (node (node (node (lf 1122439) (lf 123151745286155) (lf 1122439) (lf 1122439)) (node (lf 385063) (lf 136354743648356) (lf 385063) (lf 385063)) (node (lf 123709085556881) (lf 1035944470044786772) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 8560226081394077073430) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 102258876825624) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1008900882047959084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1130517864806744072) (lf 6510321755) (lf 6510321755)) (lf 3195163)) (node (node (lf 102815008792731) (lf 85769021030428) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 102261695447098) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 1130500274902138922) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342675)) (node (node (lf 125905692565667) (lf 12482986042) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 8412634141893413404744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 8560289124092278980616) (lf 7584194605) (lf 7584194605)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 13422510152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 1026930673317609544) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161841) (lf 7010456379322219577356) (lf 7584161841) (lf 7584161841))) (node (node (lf 1269899) (lf 1008923970718318603) (lf 1269899) (lf 1269899)) (node (lf 97318457409680) (lf 837764094731173932) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509879364) (lf 1035953265466703962) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974943) (lf 8560081977201117233194) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 125351842578456) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 918834384642506806) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338135) (lf 1130507970007253012) (lf 6510338135) (lf 6510338135)) (lf 3391789)) (node (node (lf 2080595991) (lf 1026906483659063324) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 102262098313274) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608643239) (lf 936853183950094398) (lf 128108608643239) (lf 128108608643239)) (lf 3490145))) (node (node (node (lf 1597579) (lf 94562295316491) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 14227816532) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 963882477557563468) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 125353386131556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12013838485) (lf 94565516705836) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 125351842627684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 1044939579503476798) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 774704902110019612) (lf 14295408773) (lf 14295408773)) (node (lf 4228341815) (lf 8412634131997808754742) (lf 4228341815) (lf 4228341815)) (node (lf 193520556818512) (lf 1130531059885998102) (lf 193520556818512) (lf 193520556818512)) (lf 3522875)) (node (node (lf 15100780689) (lf 102266124582956) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 112157300195392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 7231754255613330292744) (lf 62129454227529) (lf 62129454227529)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 102263910252602) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 15435874394) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 8412679184486756958292) (lf 53331750395977) (lf 53331750395977)) (node (lf 974935) (lf 1044916484390305812) (lf 974935) (lf 974935))) (node (node (lf 1695883) (lf 15435874328) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 954857686116761644) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 1130484879457419272) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 1044942872669372484) (lf 3260687) (lf 3260687))) (node (node (lf 153933305790484) (lf 7379535384781250838556) (lf 153933305790484) (lf 153933305790484)) (node (lf 175926223028272) (lf 9150611981338590085174) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 137999715713060) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 12013838499) (lf 112162400469046) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 1026943867054456896) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 7674701293364533772296) (lf 7315742763) (lf 7315742763)) (lf 3539321))) (node (node (node (lf 40133852209157) (lf 7516717067) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819243183) (lf 917610) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1035945568885227606) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018089) (lf 7453250302382673575962) (lf 17249018089) (lf 17249018089))) (node (node (lf 1187981) (lf 116553870213144) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 1035922479409578028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 837756402579759242) (lf 900805693421453340) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1017928978064244931) (lf 7822320309438543102010) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307766132933) (lf 138000118366250) (lf 130307766132933) (lf 130307766132933)) (lf 3473749)) (node (node (lf 125905692565637) (lf 12483117114) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532354) (lf 8412670170690432434248) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906676941) (lf 6124985642184786214924) (lf 15906676941) (lf 15906676941)) (lf 94560952975371)))) (node (node (node (node (lf 548899) (lf 15033171979) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 13422690376) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301381) (lf 1035937872975020104) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 7010501415318493364236) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 123151745499147) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 837764095804915756) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509764628) (lf 126451354222682) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018081) (lf 1044936280431722544) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 10469507100) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 1008906378532094006) (lf 4362575931) (lf 4362575931)) (node (lf 6376087631) (lf 1130525562193559572) (lf 6376087631) (lf 6376087631)) (lf 3178801)) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1026922977138868282) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558852821158) (lf 1130517868833275972) (lf 127558852821158) (lf 127558852821158)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 14227947604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 112157702963276) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7453340366678639755276) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 7517061131) (lf 647185) (lf 647185)) (node (lf 101167016476820) (lf 900814490588217388) (lf 101167016476820) (lf 101167016476820)) (node (lf 15101255881) (lf 1117019159479009382) (lf 15101255881) (lf 15101255881)) (node (lf 3211529) (lf 114361557975110) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 774704903854850076) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309471) (lf 963870383332311094) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 1130500273828397082) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 15033680016) (lf 116559775957036) (lf 15033680016) (lf 15033680016)) (node (lf 44535120453701) (lf 1026937269984591936) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 675614715594063880) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 102263910383674) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 125359358771296) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1026937269984641108) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130775) (lf 8560081966206000955414) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 918828887084204056) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 963864885371519020) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1130494775062216712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 1044949469739221062) (lf 3162391) (lf 3162391))) (node (node (lf 32437673631771) (lf 837755300114546716) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033730115) (lf 900822184887844922) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 1130500274633703462) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244363)) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 125351842578496) (lf 128107132035209) (lf 128107132035209)) (node (lf 13355929156955920744490) (lf 7674728314962298044424) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3391869))) (node (node (node (lf 9740205143287027277830) (lf 1026930672914726923) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 819749694476828716) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8486511197877514797142) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315186360) (lf 1044936278955327514) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11879456905) (lf 109958679560216) (lf 11879456905) (lf 11879456905)) (node (lf 34638710399003) (lf 1116987273641852972) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820701) (lf 1130494775330652172) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 15944730714125) (lf 918820091930968092) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 900822187572265018) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040516) (lf 1130507971886301232) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424599)) (node (node (lf 10847144907794593103878) (lf 14227767360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163810721930) (lf 8412679177889687191624) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584178279) (lf 7010429357724455305228) (lf 7584178279) (lf 7584178279)) (lf 1026906483658555403)))) (node (node (node (node (lf 1335429) (lf 1138794) (lf 1335429) (lf 1335429)) (node (lf 837765199746654346) (lf 13690945612) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 1117002666804641864) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7010528436916257636364) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 7114276875) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466515) (lf 918828887084367916) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 1026943867859796064) (lf 14295802005) (lf 14295802005)) (node (lf 3219847) (lf 7674728336952530599984) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575901) (lf 1116992771199598646) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340830) (lf 1130496975025029142) (lf 123160269340830) (lf 123160269340830)) (lf 3326257)) (node (node (lf 1564831) (lf 8486529180390187106332) (lf 1564831) (lf 1564831)) (node (lf 8412670172896167502018) (lf 1116994970223247418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 138003608223814) (lf 1908841) (lf 1908841)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 837769590141796363) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 647239) (lf 9150593979034708475980) (lf 647239) (lf 647239)) (node (lf 991349) (lf 8191264172823892541452) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 12482723864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 8265060173910305767468) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950549) (lf 137998776573974) (lf 16711950549) (lf 16711950549)) (node (lf 3178765) (lf 882809985267433534) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 774704904928591900) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015844126878) (lf 100062672404534) (lf 105015844126878) (lf 105015844126878)) (node (lf 17248821457) (lf 137999044624410) (lf 17248821457) (lf 17248821457)) (lf 3522881)) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 117653784674368) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 8560081958509419560968) (lf 136904835915977) (lf 136904835915977)) (lf 3391859))) (node (node (node (lf 73735) (lf 116557561364544) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 1026937270387376212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 7674701301061115166742) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 94565516541976) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 94565114265644) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955624935450) (lf 1130507969201946632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3424537)) (node (node (lf 85231410240267290920763402) (lf 963856087936139292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 102260621705274) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304280644) (lf 137999849930790) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178833)) (node (node (lf 1351717) (lf 12482773050) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 136347495776320) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742797) (lf 1044909887320539144) (lf 7315742797) (lf 7315742797)) (lf 3506557))) (node (node (node (lf 109960357789828) (lf 112159514902604) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446929) (lf 819749697295401004) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 1026938370301657174) (lf 14430150867) (lf 14430150867)) (node (lf 892989) (lf 7010528450110397169700) (lf 892989) (lf 892989))) (node (node (lf 14027202705) (lf 116555749425176) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 7822257256844736544822) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 137998105100300) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 10537361549) (lf 8412670146501176623132) (lf 10537361549) (lf 10537361549)) (node (lf 112713432342723) (lf 918836585679126586) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062977070777794724) (lf 1130525564072607792) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440987)) (node (node (lf 127005875364007) (lf 15301640256) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 109958277054536) (lf 59928820162635) (lf 59928820162635)) (node (lf 925775) (lf 7674512144379207122956) (lf 925775) (lf 925775)) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 524299) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1008916275210747976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521123394619293742) (lf 7453160222693544607756) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 352267) (lf 116555346771979) (lf 352267) (lf 352267)) (node (lf 97318457409680) (lf 7527109346167288709164) (lf 97318457409680) (lf 97318457409680)) (node (lf 963886882651390098) (lf 123152416637018) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2105581) (lf 101166210400294) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 7516930072) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 837769593363054646) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 14832345229) (lf 963856089681149980) (lf 14832345229) (lf 14832345229)) (node (lf 125908377182403) (lf 9150548933142830039098) (lf 125908377182403) (lf 125908377182403)) (node (lf 7986798663) (lf 1130511271360757822) (lf 7986798663) (lf 7986798663)) (lf 3375457))) (node (node (node (lf 1597575) (lf 837764092583575559) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 13691125836) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 9150539935839179931724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 8191120057635816423436) (lf 2056439) (lf 2056439))) (node (node (lf 112711552966797) (lf 123152416636939) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 1026915279751872556) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 1035953265735155812) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 104465953243198) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 10469851164) (lf 10537312389) (lf 10537312389)) (node (lf 4362592315) (lf 900819988146356278) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457348688) (lf 1130514567211335702) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803)) (node (node (lf 12819095703) (lf 85769424027676) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 109958679560256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243913) (lf 5460866824533992112136) (lf 62129454243913) (lf 62129454243913)) (lf 3539307))) (node (node (node (lf 4630814725) (lf 102258876825611) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 136353804124246) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059751022794) (lf 1035940071998275660) (lf 122059751022794) (lf 122059751022794)) (node (lf 8121147479) (lf 7674701299961603538964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 14362001432) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 7896161321232462676012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136353804878024) (lf 138002266234954) (lf 136353804878024) (lf 136353804878024)) (node (lf 3162383) (lf 8191291221909447508030) (lf 3162383) (lf 3162383))) (node (node (lf 963870386419851398) (lf 7379517370382741323804) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047702576) (lf 8486529194683838267446) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 6644129827) (lf 102266795671606) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874249) (lf 125351037190208) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 1044936277747367944) (lf 136355080093896) (lf 136355080093896)) (lf 3449251))) (node (node (node (lf 1237127) (lf 125351036977163) (lf 1237127) (lf 1237127)) (node (lf 516143) (lf 15435907174) (lf 516143) (lf 516143)) (node (lf 1008921229322191048) (lf 116555749605460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956300009) (lf 6494019610548032061466) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5435957257) (lf 900822184887795736) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1026915280154820652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1130525561388253192) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 102814874558611) (lf 85769423683612) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 102262098100282) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 138001058709546) (lf 128108474425509) (lf 128108474425509)) (lf 3375445)) (node (node (lf 15369281699) (lf 123157785346106) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 918844282260521032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 5534689831825006821388) (lf 7315693645) (lf 7315693645)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 14362435670) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 125357748158536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1026930673720262728) (lf 130305886871749) (lf 130305886871749)) (node (lf 7583965233) (lf 7231817308207136849932) (lf 7583965233) (lf 7583965233))) (node (node (lf 1400971) (lf 1035945568885194763) (lf 1400971) (lf 1400971)) (node (lf 11879694480) (lf 8264979109117012951084) (lf 11879694480) (lf 11879694480)) (node (lf 12544308438262509879316) (lf 125351439925338) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974911) (lf 1044936280029069354) (lf 974911) (lf 974911))) (node (node (lf 10403111059) (lf 7517061144) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998013082) (lf 954863182198341686) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690001951) (lf 137998641971220) (lf 53332690001951) (lf 53332690001951)) (lf 3440941)) (node (node (lf 4228112411) (lf 1035913683048022044) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1008908578226700346) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805324288167) (lf 1130517868430622782) (lf 135805324288167) (lf 135805324288167)) (lf 3514795))) (node (node (node (lf 1335443) (lf 94567328645164) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1008918473160212556) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 855785093665898508) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980775231620) (lf 125351439925259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416491669) (lf 7527172396562072010796) (lf 12416491669) (lf 12416491669)) (node (lf 15101255893) (lf 1117018059967381604) (lf 15101255893) (lf 15101255893)) (node (lf 3547567) (lf 107764488126532) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 7379472334386467536924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341791) (lf 8412670160794827784246) (lf 4228341791) (lf 4228341791)) (node (lf 193520556802128) (lf 1130493676758532122) (lf 193520556802128) (lf 193520556802128)) (lf 3277119)) (node (node (lf 10604478608) (lf 11543248940) (lf 10604478608) (lf 10604478608)) (node (lf 98531217821735768226848774) (lf 112157702848576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 7453115184498247565320) (lf 66527500738633) (lf 66527500738633)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 1035930177937129530) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 868442) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 963886875604074580) (lf 62127843418185) (lf 62127843418185)) (node (lf 974903) (lf 7674755343157132083220) (lf 974903) (lf 974903))) (node (node (lf 1302663) (lf 868376) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 954857686519414828) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 1130485978969063432) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293455) (lf 8560199085085080240196) (lf 3293455) (lf 3293455))) (node (node (lf 1261021641035644936) (lf 7527109337371195686940) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223011888) (lf 1035927976967716918) (lf 175926223011888) (lf 175926223011888)) (node (lf 15369789603) (lf 1130514568150859812) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 123152416636992) (lf 13490495625) (lf 13490495625)) (node (lf 7181459531) (lf 8560145008904202862600) (lf 7181459531) (lf 7181459531)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 9329049664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 16643981418) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 117654858448982) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 7674611231267590848538) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 7114063896) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 1035922479812231212) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 1130485979237498892) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 837755303000948874) (lf 8412616103305648078876) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1613893) (lf 900822186095870010) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1130514568553513002) (lf 130307766132901) (lf 130307766132901)) (lf 3490133)) (node (node (lf 15369281669) (lf 12483166266) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 954873079279550536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 6272559594774731063308) (lf 15906676909) (lf 15906676909)) (lf 819740897712504843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 136352864600136) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 9150620998433449492552) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 8560027917512914272268) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 125353386082394) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 837764096207568940) (lf 1499315) (lf 1499315)) (node (lf 14295916741) (lf 7517061210) (lf 14295916741) (lf 14295916741)) (node (lf 17249009888) (lf 7453340386469849055280) (lf 17249009888) (lf 17249009888))) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 1035927976698970166) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 1130488178931875862) (lf 6376087583) (lf 6376087583)) (lf 3211569)) (node (node (lf 6375858207) (lf 1008892085552283676) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1035930175990972474) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108013067185963174) (lf 1130525565414785092) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3506533))) (node (node (node (lf 1089541) (lf 94565113888779) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 14227996756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 8412724216084984234060) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7674701295563557027852) (lf 1859763) (lf 1859763))) (node (node (lf 647179) (lf 9329049706) (lf 647179) (lf 647179)) (node (lf 11946721428) (lf 900814490990870572) (lf 11946721428) (lf 11946721428)) (node (lf 16711950551) (lf 1117019159479058534) (lf 16711950551) (lf 16711950551)) (node (lf 3227913) (lf 127555697705030) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 8264916049926136627228) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 860289795624386718) (lf 9150548930943806783542) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321425) (lf 138001058578458) (lf 15101321425) (lf 15101321425)) (lf 3440961)) (node (node (lf 15033663632) (lf 117659287601196) (lf 15033663632) (lf 15033663632)) (node (lf 57729259987013) (lf 1035944469373550656) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 7231916385199915925512) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 102262098051083) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 116555346821204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 855785094336987158) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 954857684640038936) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 963864885774172204) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 1130496974085505032) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 1044957166320730182) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 9150422815860589019164) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570601027) (lf 918836583665762362) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 138001058676774) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 12013887651) (lf 12214681654) (lf 12013887651) (lf 12013887651)) (node (lf 15638012041) (lf 126450951569472) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 109958276907019) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622125) (lf 7379517379178834346028) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 1008923971792142422) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 7453340374375221149722) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 963882476215304216) (lf 14026940553) (lf 14026940553)) (node (lf 33539064422427) (lf 837769590544482358) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241755165) (lf 1130496974353940492) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 10478164998020038606860) (lf 8412634117704157593628) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042086981) (lf 9150485882748046737466) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040484) (lf 138000521019440) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490135)) (node (node (lf 10847144912193109417990) (lf 14362001472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263322349706) (lf 963880278534307912) (lf 113263322349706) (lf 113263322349706)) (node (lf 925803) (lf 7231790286609372577804) (lf 925803) (lf 925803)) (lf 85769020735499)))) (node (node (node (node (lf 1597573) (lf 1106032) (lf 1597573) (lf 1597573)) (node (lf 837764100167843978) (lf 123158993305676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 954875277229064268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 7231889365801174908940) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 9329000538) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 954857684640202796) (lf 12550856883) (lf 12550856883)) (node (lf 990909030104334484) (lf 1035951067114553440) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3252619) (lf 8560172052492199690288) (lf 3252619) (lf 3252619))) (node (node (lf 10182728842672787832836) (lf 10469720092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 7527172402059630149686) (lf 4094009373) (lf 4094009373)) (node (lf 123160269275294) (lf 1130500273559961622) (lf 123160269275294) (lf 123160269275294)) (lf 3359031)) (node (node (lf 1826975) (lf 1026906484061798428) (lf 1826975) (lf 1826975)) (node (lf 7822338331541218279556) (lf 918844280247222336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1130517869235929162) (lf 62129454243941) (lf 62129454243941)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 100059853537291) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 125358687682646) (lf 130303739125925) (lf 130303739125925)) (node (lf 778319) (lf 1026932872340865100) (lf 778319) (lf 778319)) (node (lf 958565) (lf 8191029990041315360788) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 524312) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 8412634126500250615852) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711852233) (lf 137999716098084) (lf 16711852233) (lf 16711852233)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 774704905331245084) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015575691422) (lf 8412724203990356328502) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843409) (lf 1130514567479771162) (lf 1843409) (lf 1843409)) (lf 3547567)) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 1026938369496236096) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 855785093397463048) (lf 136904835899593) (lf 136904835899593)) (lf 3252619))) (node (node (node (lf 188423) (lf 117653516058635) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1026937270790029396) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 7453367393773962166294) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 837769590141796376) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 94565516918828) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765561280206010400794) (lf 1130511267736879112) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3490073)) (node (node (lf 85232590831888008332066826) (lf 85767947288604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570650179) (lf 1008908577555349562) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280612) (lf 1130514568285077542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211601)) (node (node (lf 1315075282931302404) (lf 109963645616186) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 136347495825472) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 7674755336560062316552) (lf 7315742765) (lf 7315742765)) (lf 3539325))) (node (node (node (lf 109960827576454) (lf 112157300195339) (lf 109960827576454) (lf 109960827576454)) (node (lf 11215908654132681342992) (lf 819749697698054188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 9150611998930776129622) (lf 14295916739) (lf 14295916739)) (node (lf 761917) (lf 8560054952304818077732) (lf 761917) (lf 761917))) (node (node (lf 1204243) (lf 117654858416152) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051498) (lf 7896044233139708969014) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832804045) (lf 1130514566540247052) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 14832345243) (lf 954848890023739420) (lf 14832345243) (lf 14832345243)) (node (lf 117111478853827) (lf 918836586081779770) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 138001461477438) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 819750800901554310) (lf 15435874368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 109958679707720) (lf 44535388921869) (lf 44535388921869)) (node (lf 925743) (lf 8191020978444014092300) (lf 925743) (lf 925743)) (lf 12214255627))))) (node (node (node (node (node (lf 548869) (lf 1138752) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 9150593976835685220424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194609) (lf 7674521151578461880332) (lf 7584194609) (lf 7584194609))) (node (node (lf 614411) (lf 116555749425163) (lf 614411) (lf 614411)) (node (lf 11879694508) (lf 7822257251347178405932) (lf 11879694508) (lf 11879694508)) (node (lf 1744981) (lf 123152819290202) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 1044936279760633894) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 123152819290136) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (lf 3244331)) (node (node (lf 990878240020267148) (lf 9150548916650155622428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747322053) (lf 1035930175722438714) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 138001460543550) (lf 7986798631) (lf 7986798631)) (lf 3408225))) (node (node (node (lf 1204363) (lf 837764092583575563) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 963882476483821644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 8560054939110678544396) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 123154631311456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606373) (lf 1035922479140831276) (lf 12416606373) (lf 12416606373)) (node (lf 14967038103) (lf 1035953266137808996) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 10469900316) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592311) (lf 900819988549009462) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 1130517865746268182) (lf 193520556818524) (lf 193520556818524)) (lf 3440955)) (node (node (lf 14966579351) (lf 1116978477548830748) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 112156226453568) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 5682227753418909384712) (lf 66527500755017) (lf 66527500755017)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 954865384912748602) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 15033172058) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 112157703094348) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 15033171992) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 954857685043019820) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475983048) (lf 138003608412254) (lf 136354475983048) (lf 136354475983048)) (node (lf 3211535) (lf 8560226103384309628990) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551422750854) (lf 9150404801462079504412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028284) (lf 1026920777712959542) (lf 175926223028284) (lf 175926223028284)) (node (lf 7181475939) (lf 1130500274499485732) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 11208532131) (lf 12214337590) (lf 11208532131) (lf 11208532131)) (node (lf 12101532530700077023300) (lf 7114276928) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080077512) (lf 7231979435594699227144) (lf 136355080077512) (lf 136355080077512)) (lf 3473785))) (node (node (node (lf 1368199) (lf 7114063883) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 15435956326) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 1117009263874359380) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956299961) (lf 7231889373497756303386) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5436219409) (lf 102262098051096) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1026915280557473836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 1130531058946473992) (lf 6241869901) (lf 6241869901)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 7527172387765978988572) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 1116994970222854202) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681061) (lf 1130507971483648042) (lf 130307497681061) (lf 130307497681061)) (lf 3391829)) (node (node (lf 11611185285) (lf 125356808634426) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 9150503904843137646664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 5682263784414951669772) (lf 7315693613) (lf 7315693613)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 737287) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 126457259802696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312604388730732592) (lf 7453178237092054122508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1663115) (lf 117654858416139) (lf 1663115) (lf 1663115)) (node (lf 11879678096) (lf 8412553061706957799468) (lf 11879678096) (lf 11879678096)) (node (lf 12544308434414017740820) (lf 125351842578522) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 778303) (lf 7453340383171314171946) (lf 778303) (lf 778303))) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 963870381587300406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338079) (lf 1130514567077117972) (lf 6510338079) (lf 6510338079)) (lf 3457325)) (node (node (lf 6375596059) (lf 85769423896604) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 1008908578629353530) (lf 117111478853765) (lf 117111478853765)) (node (lf 135255501365474) (lf 1130525565012131902) (lf 135255501365474) (lf 135255501365474)) (lf 3539297))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 125358553464916) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 1026932871938129996) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 125353654567012) (lf 253969) (lf 253969)) (node (lf 12349489316) (lf 900814489514475564) (lf 12349489316) (lf 12349489316)) (node (lf 14430150857) (lf 1117018059967430756) (lf 14430150857) (lf 14430150857)) (node (lf 3383707) (lf 936856486981271620) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 954863184077553718) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 1130494776270176282) (lf 15101321425) (lf 15101321425)) (lf 3350935)) (node (node (lf 123155906789520) (lf 109962706092076) (lf 123155906789520) (lf 123155906789520)) (node (lf 98531217821735768159698950) (lf 963886874261880896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 7674476113383164837896) (lf 66528037642313) (lf 66528037642313)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 102261695397895) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 917594) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 963886876006727764) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 917528) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 963864884297777196) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 1130488177992351752) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 8560226106682844512324) (lf 3326223) (lf 3326223))) (node (node (lf 153933305774088) (lf 8412553052910864777244) (lf 153933305774088) (lf 153933305774088)) (node (lf 1597507) (lf 1035927977370370102) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1130525563267301412) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 123152819290176) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181459499) (lf 882780298453483528) (lf 7181459499) (lf 7181459499)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 918844280247222283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 16643981424) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 117655261102166) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018041) (lf 828759098794573850) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940557) (lf 7516717080) (lf 14026940557) (lf 14026940557)) (node (lf 16644513974) (lf 94565517049900) (lf 16644513974) (lf 16644513974)) (node (lf 6510321693) (lf 1130488178260787212) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 837756402512576650) (lf 900805694897848348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 8412616119798322495546) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 1130517867088445482) (lf 128108474179749) (lf 128108474179749)) (lf 3359063)) (node (node (lf 1026915284114751620) (lf 13422362688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 954873079682203720) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 6493920523659648335884) (lf 15906480301) (lf 15906480301)) (lf 85766202163211)))) (node (node (node (node (lf 1138821) (lf 1106026) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 116561923440716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 109958679838792) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 7453232280287582666764) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 125351037190155) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 9150422824656682041388) (lf 1532083) (lf 1532083)) (node (lf 14295916693) (lf 136347495776346) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 8191210149419573297200) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 100062672191542) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 1130493676490096662) (lf 123160269340878) (lf 123160269340878)) (lf 3244337)) (node (node (lf 1302683) (lf 1008892085954936860) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 1035930176393625658) (lf 125907840311429) (lf 125907840311429)) (node (lf 135255501365414) (lf 138002265882694) (lf 135255501365414) (lf 135255501365414)) (lf 3228009))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 647243) (lf 1008918473831350348) (lf 647243) (lf 647243)) (node (lf 1728691) (lf 7453367388276404027404) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 85769423388696) (lf 385055) (lf 385055)) (node (lf 12349374612) (lf 7896125292435443646508) (lf 12349374612) (lf 12349374612)) (node (lf 16711868617) (lf 136347495825514) (lf 16711868617) (lf 16711868617)) (node (lf 3293449) (lf 999913478834339920) (lf 3293449) (lf 3293449))) (node (node (lf 84023517438318590189256710) (lf 8412490002516081475612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015844192430) (lf 1026920777310224438) (lf 105015844192430) (lf 105015844192430)) (node (lf 1843421) (lf 1130507970409906202) (lf 1843421) (lf 1843421)) (lf 3473729)) (node (node (lf 1335331) (lf 11543461932) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 116555346772032) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 792708305905909768) (lf 136904835916005) (lf 136904835916005)) (lf 3539313))) (node (node (node (lf 13221666949) (lf 1116994970222804999) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 15033253984) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 116555749474388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781975) (lf 1044936278686892054) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 1026915279751708696) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 9150548925446248644652) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955625001034) (lf 1130500272620437512) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 8560289163674697580624) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 900805692213428252) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 954865381221597242) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520133) (lf 1130507971215212582) (lf 59930162520133) (lf 59930162520133)) (lf 3391821)) (node (node (lf 15235113123) (lf 12214730806) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 126451354222656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7584194667) (lf 936823494653034504) (lf 7584194667) (lf 7584194667)) (lf 3441021))) (node (node (node (lf 900799099506311300) (lf 954875280517398604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605713) (lf 7527091331768779194412) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 9150593984532266614870) (lf 6107619411) (lf 6107619411)) (node (lf 958525) (lf 7674701303260138422298) (lf 958525) (lf 958525))) (node (node (lf 1450129) (lf 1026932871938015256) (lf 1450129) (lf 1450129)) (node (lf 34638576115739) (lf 7379535399074901999670) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 1130500272888872972) (lf 15101305045) (lf 15101305045)) (lf 3162407)) (node (node (lf 10478164998020038557708) (lf 918820093004709916) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55530505150469) (lf 918836584605384762) (lf 55530505150469) (lf 55530505150469)) (node (lf 1044961022799544484) (lf 1130514568956166192) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359067)) (node (node (lf 88859811120685952352403462) (lf 737344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 963880278936961096) (lf 1679437) (lf 1679437)) (node (lf 7584178255) (lf 666609715362562060) (lf 7584178255) (lf 7584178255)) (lf 85769423388683)))) (node (node (node (node (lf 1138823) (lf 1138800) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 125358016593996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 8265096220299510841420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 765688907164893196) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 7516930059) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 963864884029161516) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 123152819372128) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 936845484885590064) (lf 3293443) (lf 3293443))) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 138001058545686) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424567)) (node (node (lf 10671579287) (lf 1026906484464451612) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 954873077803057216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 999910175803162698) (lf 66527500755045) (lf 66527500755045)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 900819990360948790) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 126458199326806) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1026932872743518284) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 8560081965106489327636) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 13422362648) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 918828889097732140) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950537) (lf 137999850315814) (lf 16711950537) (lf 16711950537)) (node (lf 3244301) (lf 8560172060188781084734) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 9150359765465805717532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 1008906379203444790) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2105569) (lf 1130517866014703642) (lf 2105569) (lf 2105569)) (lf 3227973)) (node (node (lf 3422871587) (lf 11543593004) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874309) (lf 117654858416192) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093924) (lf 882806691161735176) (lf 136355080093924) (lf 136355080093924)) (lf 3375481))) (node (node (node (lf 319495) (lf 6040322059) (lf 319495) (lf 319495)) (node (lf 385067) (lf 15301689444) (lf 385067) (lf 385067)) (node (lf 123709085556937) (lf 9150611997831264501844) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 7674728322658879438870) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 100059853537304) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 1116987273641672748) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 137997836664840) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522841)) (node (node (lf 85232590957989897410068490) (lf 1026906483658850332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 1026922976333267002) (lf 6644392003) (lf 6644392003)) (node (lf 107598678058756990325784612) (lf 1130517866820010022) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244369)) (node (node (lf 10773348923200854310916) (lf 112162668904506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 7822338331533634011208) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 8191291192222633558024) (lf 7584194661) (lf 7584194661)) (lf 3359103))) (node (node (node (lf 1138699) (lf 112157702848523) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 9150404810258172526636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 1117010363385987158) (lf 14295916691) (lf 14295916691)) (node (lf 1711431637323710524) (lf 7010555471708161441828) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1812111379) (lf 117655261069336) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455804051482) (lf 837769592289312822) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832803997) (lf 1130517865075179532) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 86322065875085) (lf 954848890426392604) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 8412670162993851039802) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274567) (lf 138002266783818) (lf 7047274567) (lf 7047274567)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 868416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1117002666804461640) (lf 42336231399437) (lf 42336231399437)) (node (lf 876647) (lf 8559955859918876213260) (lf 876647) (lf 876647)) (lf 12214951990))))))
set_option maxRecDepth 524288 in
private def p28928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96433a819b1f46030c06780d7066e0ae4822904720964124218843d1abe3c3c6b0504b83263e446b0504980ba02ec7f68138a08f410c6ad504581c6037c6698f9b19e540e607e81012071410e24f84a10a423582820c0e7017540fe3f08722a07b03e429e81b2a077038c06f8fdb1f3e332281ccfab1a5d3fc604783f119f6102c6cc4fd997aa17e47f8469b810e3f6469880bb0d8e1b2434d869d0dc61b540ae813909a6127c2908d70a06f3e8406d80e701c6037c6b78cd519ea066c031804700ee0224055845f036534ae31686250b2234ac3058581196140d61118cf0a067012479c5031807201b2817cd5d0b12365a38ac71501313e2e7c5827ea05b34bc2c48d3a9e03188c33f8f010f711f7e3ef8690a05718ec7bb87df8cfe3c043ef5029841a1be4813c7cf0e093fae7f586faa04b017c80450238d8a1f3435d50218cea17d45ca501f8cea324c5cb81571345407634180470092061a7cfc43f1f3d3f8621b843b1b2d1a963a680bb0d4a1b3a350c6f70dfe1a5c35086b10e963f8280dc69d20331b2405d50179fb6096433a8fdd1a6235ac6b78cd5087618346498b9702b2405605d86c50d921a5c34e86b10e8e3f867f08070a0270d44808c0bb07561b24807c7bd0e8d403637f87830e95402e02f80611ab5360e7ca8d82a01306f40f94f9f81123e7a803c35709420eba802c02d043d400e02f867503e23e4c0db8d63200309bc10f4fff887635d27c7c08b1f1d3ff6218843d1ade3c3c6b84ffb81fa04047d58d309fd304047f44ff980da000c09a43d380960f4a140c28101751c5635e87cf0e293fde21f80d89feb066c7f24fe99fd202ea7f9c7bd0da93fc65ec85ff17ad3fbe46685f5119d3fb636a8feb8f7a1b227f4c6cb1fcf3cd409a4fe584e219d419d42818d9a0a0438cc6a10e313f8e0c5818f1a513f8600383aa9fbf17445264fdd810602146984fdb81ce038c6714fd99a62062c68d4f87811206047c34fd78f9a1b4a7c4cf890d613f5625081389fa709c403382cb03f91b963d586e49fa319d410385ff13d13f3e2ff89bc9f9b15f41d74fcb8cea0b2c19b4fc984de3e8a7e3c25500be19d405d86c90d3a0cdc37d82b903e13e967d286f69f8b05ec7d64fc38f9a1bda7e0c7cf0dc53efe34086750496093c046826f1f753ef606080c306753eee0e4821e9f731f343a14fb7885a01840c780bb0d8a1b2434b869d0eb61d1c22a850707513ed637187cf0d8d3ece0cd8fb18cea3ebe135833a9f5b19d40b5c08b02d53eae0d08f7e9f531b5c3d586fc9f4f04d403686d31f4b1f343584fa38cea066c19d4fa18cea3e5e0468f969f3f102c1f84f29811e3ca27cec6a10dfd3e6e02380748f3b1f543ce4f998dfe02ec35086cc9f1f19d47c74f9784de086a7cac675059a0cda7c9c1bd03e13e46299851c9f1f04340b74f8d84fa3e2e05d87131f131f343624f87809e029a7c2c06704e23e0e0e381fc8f67019c13881c703fd1aa635487b29f0303c403a4f7f8cea0ce6045816e866f0ce406983368e43035419d46ad8d5a1c820e9c1d103a618e2355c6ab0f913df627785268e631cc41a3409b8136109a7bdc6430b4e197a7bcc7bf0d5f1abc3ef8f778c821a427accf590e451a9e3e186a70e6a0d127bac29505613dce79680329ee31cc435787df1ed93dbe0e4805103dd3db632686909ed71cc438ec7e10e393da62928f678ece1f543c34f658c76198a7b1c13305851bb637687698f8a1da23bbc7770fc21ba236ec6ab0db93d8602a81ee9ebf1dfc3c687289ebb1d947adc7e10eed3d663f087be8e3f1a9c38f82c29eaf1d943b7c7e10edd3d5633a830b061a0a8c10c4f53805a00bc2a94f518c9e3d3e09984a284f709ec1a64f4d84da08627a5c4fd0bd60e4c20e4f498cbe3d1e292846f8f861f143c4446588ca03142374f458c7e11cc2454f43803200bc1ce4f41839607241874f3f86160c3c04681c904de086279ec06301e601d203dc06307aa01ea79dc6f70f9a1c4a187c675061d3ce603180f100ed3cde3a48f358f561b5a799c297055d3cc606580d100653cbe33f87930f8a1f5a796c1cb039a18e2795c08f19ca3ca622183f49e4f194c28b4f2580c603e41e880769e4703c40cc81ac9e4313e42114f1f88823c760ce85188a5314242944f1b81e23c660318074879b03c403183cd00ed3c5e787851a9e2b041409641b589f2109a0d8c1b5018206c21e9c06307a601e21e7c063079e01e2789c0f7051915063a187cd0eb514e62a085390d113c46220846d0182147228dcce109a633921f6c08f06c20fb228bc51b01aa145a787c19d1e1b14d4220851c87db102421f83ec9e1719fc1a287d30faa1cca784c1ed03ca00ca783c5010d113c1627383dd0bb63c0e26b867f0eee3c063f087d09dff073c10b4efd8c7619842ae8efb8f821e463ea87909df317bc77bc4f90d11144e289843709bd3bd627184d89de71efc778c7e10fbd3bbe31d86450cc53bb608a81689dd718cc314858e9dd318ec4b2c6470cc5254e4b283130636254a4b2c965062e2d92773cbb906322b32772c31b063a2aaa771c965063224f2770c47d08fe00ca76ecedd1dbf17745354edd83d2270276dc5e304f2183a17ec29306420c4c17e4ed989c6141c23b84d6878f112c1e3423384f2178c119465f8c76197a61dc44d08a230ea1e3c3a7078d) (q (ReplayFast.packedGroup 6 0x98c21e82c121061b9c0f986ff0f061b343a580bb212603746c48cf909a641ec5e383438ba2359a160c26300b6038c05d86c50d921f343de87130df60a0c0f985f30afa3f6215ec19701a6427c0ce82bd1f4634da15ec0d3213e428484b90a304c6412c041818900b60af46c680e5085e02ec36487bd0df61b9c0f942bda14a0b0415e904b0202016c37381f30dfe1e0c3a590931b1210d42698342a127035406383f51b0e0d3c2508439075d1b9e2c48d868d3f04a424e43439986020c0c4805b0d9a1a7c37380bb02ba038c0b8831b21260d0c00a873306ba0d7c3ddc7d50f76188a852d04b0202062402d826303e21bfc3c186d9027212846c350a381a63e8a850cfa31b1d427e84b812f0c62189418f82bf05d6427a360c08304c2034c063805b0cea0be40ab8d71043e086c83d81b7044234040f880dd006e025436086fea13f19d484ec3251389426e0de82f90442082a84cc19d1a812d6e1938afc95ff0c9c57f4b118cea2c441958b5aa12f06746b080d31f4642563478d56969f17d45a750938182031c01a8037007a33e48498d84a097034c0638675036e06f48255093882e02a2848c52f1b1901ce02d8072a11f127c2918516a11b09741298d729f9b17446d04fc7806e00e46798fc71a09080e06a80d3019a031c6c483f51b0e00c41a784a11f9a080a7c1c0d3019a3e0a845c3b707553fe62be81fe9f4f016c7fc87830dfe07c400780051f4d3fe602d86b70db23fe27f5cfeb03e92bfe33a832515fd422606080d30519421e1958844a10b088414250839ae60afc68e5081820a0ac283fc6cd04161c263c18708a0fb19d46a38d631f7702347dd5073839241ca39fc7bd0e7d1d36397874ca0f7022433a82390435408e81180ba9f6b1b1c05d46d185f202ec7da815a823b1b4408e50799ac60be46b95077811a3e2283ac0ed050941ce33a808d046e08727e9c1c71fa541c635a86bea0df138c23b850709b141b633a8fae8ef3019c3bc4faf83423eba835c085041541a60d082ea8e4718ec39150678d0219d4127824d20cb099c10f4f898cea3e22392c7d50e49418603180491f011b063c186c0a0bb09a4146505981da090414250299f6634ca7e4cd1f0e693e560ed82b49f13073c136821e9a571c2400a87830d3d206e3478d288cc3198440cc67f0f821f543e947e981763e2403747c38c764162355c6ab0ed91de61348f828e6311bc29347238c821982331cfc91aa518763f185158faa1de2059c67513d627fc192831301662754289cf870e461f8439840b38cea27ac4ff8313064a145409786310c4a02cc66182e5068e1ccc39a87d50f8a1c943e182ff0c3a198c82e40b3857219d440d8d2b032e05bc07e80191f8a27ac4ff8313064a14540978a4d1032205c31886251f660cec061825104e20b9c1a387330e761f5439e87250ef21fa417f80750c421874289869103261444059904919ee037466b4d2b8cea27ac4ff83251a6e3ecc0cd8337067634cc15c825104de09c4697902904f229aa68fc7c50f85145628a8d1e99771b3405d45158cea27ac526906120c63ecc7ca83370596347465d82ed1a3229b469586410b361452831cd371f1e3482830c32513fd347e68f8f8f1a69417e3ba878d0fcd41761768a6ca0b718ec32090598cc611d427287c1091a1d9e3ea8766a097087c6b34b058cea412c58250578c1a2e62814c05f1a623f740de90291f25414e3478d40a0970cac1928b16960b0c9c58250478c96142c348503b886e36227fec08b0cea3ff281ac1a1067d3ff610e821b005a034c7bf4ffb832e3f127f3c59f1df93e3e0cf8f8e9f8f022c33a8fc69fab022c33a8037007233e46858fc7820e05fc0b64f8785260cac17f46af81d63e1a28ac273063e198405987bf0a2a1aba368c6d10f9e1aca7d5c9bf0bea270278bcd310ba234f228dc51b199d35160ac85151a811c0e02e8d711ad63fec0c98fd48dfb19d40d282cd067d1bde0838faa8c073f9c02f86cb0dfa02ec30181f68d3b1f34381469b9a8a40d467a407b809601ea05ac05f04b202ec364869d0df602d2059c0b31f911a5e046826f0cea087c0db8fc6816b19d47c982b9066d02ce8238f9504b219d40cd8fa30186032406b826f066e06b415c817101661a6c7df80a51f8a0fc405a904b01c63f6c66a8ccf1e2e3f7a05acce101c6412a059c0b3016a10c421b843d08763ff466f86f70d2e1aec81d8d9d1e1e368281dc3f11fe20fdc01b80968d3719d419b82b91f4609bc06b80c900be096434d83f5207600bc7d58fdd01761b2434e86fb20a541560de858903ed414e02f8f9303ea16246b5469b8cea0cdc15c8fa304de017c12c869b19c235b4071808501763fac7c950378f7a1bea34dc1710cea0cdc15c8fa304de035c0cd8f9500be09648298fc50d36174482580e31fb6333c78b8a4c8d37346c7fd90370d35414e04381710336017c12c904d01761b2434e86d50df6414c68d8ffb0d3605e4828505380be09647c950519a36341c66a904f829204d2826c0e301be3322825cfdd00be02ec364869d0df63e4c68d8ffb0d3635b26a2c22d044e3512823c063033603c40d68075203a00647bf46b58f7a1ad237bc05f04b21b1437b80bb0c064022818c05f20613f267ca8fc8a08b17446ae503981d201d27e4cff520723f246a850399fea34640428ff52072) (ReplayFast.packedGroup 6 0x1c0c6b283ed087e0fc41fa8025069e036486284630bfe17e464f50db9b0e356c05a8d74a03f10f4041818f08b21a3c12f805b01761b243de86fb0e8e1b143e6875b217e080c695901f21a7080c33a870321830cec6c3501f9aca366280dc2030cea3ede19d8d569ad30ae419f4d2b811e34aa6b2c25f0406016c33a8d5f1b1a06f42c4833f057207da695c43f01f63edc1fa470380b60eec04785110a120ea422a834f07ee0fca22cc68f08b21bf683b8ff51acd116634790bf011e10f40c780830dfa116406b825104de099c1fa8d871aae35cc1b0858901c643046c244598dfa42fc1018675217a116419d8f9888b3023c33a821f00620fcc1fb83f5087e086c11086250c5a166421e818f0106016c05d86c50f9a1aec3ad90d721a602942848703203e11646af85891b311c0e2fa85f92042055c4d046fd8d1e42fc21e818f0106016c6a88d6704c61c0c85e901b0df91c0e6a882631ad642fc04780d707e20fd41fb834f06c234ac6b446fd8daa080c33a833f05721c0c68d86fd1ac943668638f9f1af142f604782030cea036c07180dd01ca42f410f802301b210fc6bc907b19fd435e01b8098a1a733fc6798cfb0776433e2c48228a17f134c21e818f0106433c8698d6d0d1e3624138826b217e436286ac49f0289434e86784d321ad42fe07190bea19f134c8698d6d04be10f40c7808300b6433c05d80e31aee3ecc86a50cf89a6434c6b6825f040619d436487bd0df61a3c6c4833f0572433c7fa8d5ca1a7134c21e818f0106434c07180dd1aee41ec67e50d99aba02d46bb50d784de43563478d88a1a7016c33a808d1f12087c6ae81b704c6434681782c0a19f016c7c950cb8856016c1ab90caa19b016c865c3bb07551b0602d86751f12087c6b081c904c21b046a750c980b610e480d90c4a18f038c06e8cf6a18b016c3a386fb07560edc8048d589ad3063c041805b217a35ac6b480dd006e10e41db82bd857a02ea861c75b08ad43061db8228a17f3ecc6bb50af8752127c0a04ff980b606dc00981bd07563fe46ae4fb7804a03627c1c2231f5534ae04180e507763eda360c0bb00760af636486b500e1080e0cb820301ba039415e8cef1a7e3e7c7c142bd8406039406e80d50cea066c0ce8d2b1fe242fc15e90af1b1e368417c86c0a15f0af485f820301ba039406a8d2b1fe2066c33a90c117121a3c85750c1833634ac15e82f91b0d0af615e819d033641dc85c50bf8406037407280d51a563fc40ce819b1b0e42d4695819d09a6366a859c53d08d934ae0ce819b0332080c07280dd057a41dc33a8d2b217242fc17c8b890ba242cc85a50bf8c5e18942558d8f1a42363467c84a11f3e42bc6364d2b833a066c10180e501ba038c84f90b3216a134c6958d7aa1671a3c82ccd011f3e368a695c2bd20ee080c06e80e5033a42f40cd909f05f2066485981010162065c7ee80d306ae134c68085d11a5641646a7509f9b1e363467c84d3213d42ce8598ced1f3e349a85ecd7119ea35bc2698f9f1ad934ae02d803b037634ac10850bb85f2057a7e6c68f1f9942e68548d66a16f1b3c05d50b58d1e368280ac4e905f2174426984d506be083c10883e5198e1a3418e9014a16734a42698d24a1631a3c6cd50ab84ca42aa857c5d11b1142b62fa8b8aa157097c6b3472d87ea1cb41b08d8490373f74855815f0202206a855c2f92151429e1fb83f0a14b0eec0a4806ea1330fdc22a508b829204da101d089040540560e281c30bd23c027c1c2bd20ee065c78bcf1701650fa62e883e8938b0bcc780472d8d921ef43a3834f0062016c1db8ff907551a2e15c81fc86bb06740cd8d8e8407080c1ae819b1ae50f8618e8f0086bf097417c80110026057c1f0821086bb080c0ce832f8d1e35ea114c05b2029080e0cb82bd20ee3f740c4805b1fea425c197819d1a6e330c6b38d8f0332429469080bb02021b1c10187cf0ba2134c37187050ea2057c0ae83e707d20bec17a84f50d16004c1af835d04520832197d0a5033a0af47fa9077212e27140cb8fdd0312016c05d86c50d961f343d587130e5a1a3c84c8d7105f20cbc15c8f831a9e088c13e49c580b6065c15e8ff520ee425c8458fdd0312429c85585d1214a02ec36487bd0e8e429434785ff033a0354063805b1b420fd46cd834f06c22712852c43d2149429e05990a721570674854c68f1ae1429e17c90a2a14b10ec0ce8d9aa14719d44f5508ba0ee3f740c4819d1a6e330c6b38d8f0332422c69080bb02021b1c3e786e30e0a1d4410185d109a60fa41ae815d07ce004c0af835f063613d4345820d05f608a61148f008407062484580bb0d921ef43a382030572361c2509048a1431b1405d509f9f3e362284bd08d04ae359a849cfdd1a6206f4160508b8872361a7ccc26304ca355a0eec03b03b927168458d948dff162480446e78b12422a360c5d117110af60cc82bc85833e640f942bd857a067469480d30d1e3e8c69042bd8c6218940979097057a0b0418f82eb0dce1bfc0ce82bf0d1e19d46bd8b110d822bd237fd097057a0b0415f812f0c62189418f82eb0dce016c071868f033a020c13086750dfe35c417c89c48dff062406a80d3018e19d410f821b006208841fa8f8d086e3682373c1970d9b1a3c84c42c1832e428c69b909701a6067485082bd214a065c69b8083209604bc0c480d300b6))) (q (q (ReplayFast.packedGroup 6 0x172c78141c583ba0974041818d00b602ec36387cf0dc61c143a88093198a0f8403386c90f7a1d1c36287cd0eb60be4058850501ae11046ce83bb1ff208441058221038a35dc42682250c1a0eac22b83591e09071606280d70511070e291845a81270be412e818d010619d426a84cf06be17441f2821110a6083c1fb85e9001e06ec0e281c304421a340ad8171063a024c7808cb9197a014405643e183ba0974041818d00b602ec36387cf0ea21c1437182f90c5a189433a859907c22e5e8178715a0422e5a1f0c6250c5a166417c825d031a020c33a84d5099e0d7c2e883e504222e5410785e9001e06f40e281c30b0a056c65f83e088b3016c1dd83a9211e11520eec18d0162020c33a81dd011e110c1f883f507ee00c41b084591aaa087c10e8267044210ec6ba8d91086200f47f887151a9535566b5842d1e1e35ba22cc2030886148424f808f07ea0d841a7802500620c7c02d867508b23e2410f8f9904ce02ec36487bd0e8e35646aa8d5a9ab3016c1d483af076e16246ac44598886023c1fa834f00b635ac22c87470f7a1b2413280ba83bb3f84132818d0162020c02d80bb0d8a1b243e687bd0eb61d1c0ee90771ada35ac6a7d07706ae353c22cc20300b6148428e849f07520eec22c4d4f86ae41dc02d84411ade0eec6a2d0cb0752127c28b85230bf2116a0eec265031a02c46a281551a9e02c40c680831ab6099402d80bb03ba033c6aac08d0d921ef437d86c50f9a1c4c132820300b619d46ba8d4b0442087401681b703e20ae415f813f1a45352e132827f0c1a1bce7878d9883bb023433a821b043e08840db81c90d8a1f3437981dd1a95353e04682650106063402d80bb0d921ef437d8747040619d46a68d5d205e07cc0fa81b700260ae415f821f075e349406790d49a9b020c02d80bb0d921ef43a3820306ae0f6c67880d70a42147424f83a90776350e2978d5e99e3023436287cd0de619d410d821f044206dc0e481dd1a850f6e1ab808d00b602ec36487bd0e8e080c33a8589075e127c29080d7043e06dc1604155811a020c02d80bb0cea099c83983410436087c11081b702aa365c36387cf0d321b143e686bb0106016c6a58cfb00760f6a0aac08300b602ec36387cf0d321b143e686bb19e200ec4e28d5d19e60d5c0aa49c580b62712678c6c70f9e1a6436287cd0d76020c02d8d4d19e20d5c01b815582aa02526a2c2650106063402d80bb0d921ef43a38d6d1aa235ac101805b06ae16241d790cb093e35bc663c4410a411c1e15f8fa688c7095c1308d5288b314bc6b7422f82020afc82440b188b202c46cd822f0e0e06fc6c784631b063f8a231c46304be10ec041805b037a27162c482c0837f1c1c041818d05f206fa383c0dd01ca41620dfc25f037e366c21d808f00b602ec36287cd0d761c1c6bd8229109a368c7cf843f0dce3402426c6750c1a17fc5cc4707837e366c21d825f00b602ec36287cd0d921ef43a386fb0e0e019c36387cf0e0a1d6c10182691a56368c42690cd0afa07fc0db85ff0421213612f808f069e004c1f9821107ee17d422b470784be366c21d820300b618b431286751ac216640de858903ee21341d682b9057e127c0a28d28845f11640588d9b0876023c0418d711f1235841318589138a08bc6c7818d0e0d271622c8d710162038c85e82671af51c1e0df82291b3506fe6cd83b7077636541f68da2816311640418da1037e038c06e8d7b1a023ecc6c783411ae2174417c80b10c0f09a478940b18cea038c6bd80dd1a020d046b880b11ac206f410887070f7a1bec30387038bf22e62303c0b100b640222c3cd610c5a189433a8d9b0b32160e2c48b948683099c83d41bf88b2368421b81bf1b1e08bc6b885d10682118e7fa8d60868311641178d710106054433a82bb1af602d46a289ea8577080c7d8422f840619d40e0c26f067506fe22c84370106016c0c6826501761b1c3e786e30e0a1d440df90771ae2174417c90150422003c0ad41bf88b210dc041818d00b6099405d86c70f9e1c146b081bf1ae2174417c81bd042106fe22c8d61086e020c0c6805b04ca02ec26784d5198e118c6bd822f0c0e366c21b8083031a099405d86c90f7a1bec3a3862d0c4a0d5c2c4859905820ebc0fa9021037e070432789c4845f023413280bb0d921ef437d86c50f9a1c4c663867505063e2c1a08221043a06dc0e482c103e2353c2c38583057608bc7804463811a1b1c3e786990d8a1f3435d84590106016c33a826720f6086c10f8d01044206dc01b83dba1ae02541ed815582aa005222cc4630d1e116406e80e51fea427a22cc459217e118c347825f011e10f40c7808300b602ec36286c90f9a1ef435d875b0e8e36047fa8d731b0e1c0c6c68d55213d1b9e11386e69b0310f4041818f08b242fc231868f04be016c05d86c90f7a1d1c36287cd0eb6080c1348d2b21a636347e58d809acb42641f94d55844e10fc373d0a721ad118e85f84630d1e1b9c07180dd01ca427c13590d88dcf42fc22c84630d1e023c06b83f506c20d3c128843d031e020c02d80bb0d921ef43a386e704d6436c86485890cc51b9e02d8d871aae1b9c6c24463a17e1a3c23180e301ba039484f8fb321b1118e22c868f04be42fc21e818f0106016c05d86c50d921f343de875b203e118c86d46638cc63552231c6fb0e8e097c04782030a12) (ReplayFast.packedGroup 6 0x363c6ab818f0b1202ec64886c50d9217d43e687bd0eb61d1c22d850b07d51b060d78f99077610b4058808302a2080c02d818d01761b1c36487cf0f7a1b8c3a383eb093e03dc360808f07ea009401780d904ce050440d46c18d921ef43a386c70f9e1d4421680b101061b04866902f0b120f8c679c3e907fa1bce6a8834119e51b061ab90b487d70ea41d6834f06ae2e6481741af877610b4058808300b618b431281af1b1e355c0c78f990b32162405d8c910d8a1b242fa87cd0f7a1d6c3a3845b0a160eb20e2ccf90682359a0d7c3bb085a111c041820300b606347cc844501761b143e6875b035e127c0e280d1019605040aa802f0a4635920e2c083031a016c05d86c70f9e1b8c06b80cb0162054433a881b0d82087c25081b7138a34620d7c6c90f7a1d1c36387cf0dc61b143e6875b031a031406583bb085a02c4041820300b60ea41a7801107e605741fb817108aa148c0d74155818a06ca058c0b1038a055407180e50d9e3ecc1f0415587d6055437980b087d735347fa83ea9a9b055410183eb1f620fea6a2c15913d90fee316862507f635d22c2c0bb1fda04da1f5c155038a361a0aac0b10406055428e81c507d616147fa90908b0b0fac2c281550162020c02d843b0dfa33143a387bd0d9202ec0ac8f0f0c4a18b42cc8d5f0b121c52426c0bb0d8a1b243e687bd0d621d1c1d48703800e01c2367cf0f1b190fae2c280b10406055428e85230a42127c0e2808300b610b41dd83eb20ee3fd46b38d7304be183422d875f0ec21ef439787470d9e0eb405d815910990fae1dd842d0b0a02c410181550a3a148c290849f0106016c662870302b202ec0e183ea8e07189431685991a9a1c0a2c2c0b1038a350c2c282030162055428e8cb9038a355402d81550162080c290849f0a3a148c1dd842d010619d41ab83a90e861d1c3e687bd0eb61b2422d845507ba17f405d815909662dc22a0c57d0a8116160e280b10b0a350e7878fb31b191bf621d82030a42127c28e805b0dfa0d3c1ab8b99205e0f941d64b99811e0fd237ec43b0406148424f851d00b60ebc2c48d428b0b07142c285891f66355a2c2c05b02aa02c41018521093e147429181c5077616141f5843b0c4a18b42cc80830dfa1c0e21d90210a830eb42a0845a87d710ec36286c90f9a1ef43ad874708aa0ea41d683f7069e0fac8174585877607140aa843b0c4a18b42cc80b1040614742918521093e020c02d835707521d0c3a387cd0f7a1d6c364845b0b0a1bf60ac80bb04a2098c80d45858bf21c521fdc60d0b32083e53385ff14d5055610180d70cea0714860820301ae19d40e280b10882055419d8d8c82ab0714058844308521414041805b0cea0eec0aa825f041e1bf47fa8d89198635cc26785d10c1a2e640ac82f501761b1436487cd0f7a1d6c3a3845721960fec2c287de83871b243de87470d8a1f343ad83bb00b60d5c86583a90b12127c6a985170c1a070a107c1c50162110c37e820f1b123f2c6bf420f9a8a055412f80c501ae020c33a85d1041e1c0c5ca420f8afa432c3a282890f9e0884382820e9a8b02c422181c51a8a35567d98d889a8b10a404180b102aa097c02d815901761b243de87470d8a1f343ad83bb06ae351237ec1c50162055422180d7040619d437e8d55067636226aac6250c5a16640e280d7040619d42e88b950b123eda37ec1c50162055412f84430852035c041820300b619d40ac80bb0d921ef43a386fb203606f42c490cb03ee35a46c44155838a1bf4058844102aa0eec221842901ae032c0a8862d0c4a19d42cc8b79043608846a581590e2a35362c4884d1aa51c5633a87149a973314041805b1a9a35dc3068f8a998b09641318d5296f3016c0348d631aa2162480b4155838a1bf40e280b10886110431686250b3205545cb8b79198a0d047d98d66998b07147d98cf896f31a0c340809107fa108c5bc4b978cea2e5a5bcc67516f617fc5bc4155838a02c421480d70106080c33a815902ae33143ae815506820cec6b341558162110c2148cf502aa33ca662c0b1088610a46b68d5d02ab098c0aa475d806e0d5c1fe80970d7e1af43de87cf0e8e1d7422c4cbf888236620e2c0b1040607147c84cbd80ce09a406c41c58162110c0e243e19e1e35e21afcf0f03bb33fc1a08d6e838b071407280dd01c602c42208d9d1af233fc1a08d6f05f2174485140938dc61c143a88092838b07140ee80b108621bca0eec43b038b02c410181c5088614742918521093e023c1fa8361069e0fc41fb81dd04ba0634041805b01761b1436487cd0f7a1aec3ad874706be364401e83e11ab632e46ba8cbd1fe2089c04c4cbd8782115265cc08f07ea0d8401283f10d0209a469580d901da06d21f0c1c5011e02c422183f506c2080c28e83f107ee0d3c290849f03ba0974041818d00b602ec36287cd0eb61b243de874706be08be11784a71a450d7e02d845907520edc2978d92838b02c40e2835f1b2e02c40e2835f08561bca1afc20308521474219842d07c107160ee825d031a020c02d80bb0d8e1f3c37187050ea207140498d96845f0634041822e838b077412e8083031a016c05d86c90f7a1d1c36387cf0ea21c1437182f9016214141018093198a0714290851d093e0f941af83a887cb0eec1f0c52f1b390d7e38286e301060044009835902b6084410584e9063a)) (q (ReplayFast.packedGroup 6 0xbe437f8d5688af18943168599016219d45c485ff170d1116312862d0b323e6400183fb067e02c4041805b0cea11146ab8d67011a162464882c1036e17d410e82211f15111600183fb0106016c7cc80bb0d921ef43a384451aa2115c37e8cfa88af035c67844458c4a18b42cc80b10d810fee0c686cf1ac90cfe00880b1067e0fae6ba8ff50e86354a19fc0111aea00446b9818d0106016c13280bb0d921ef43a386c70f9e1d440018d7904060cfc83b875d1e1a06fa19fcd7905ea110437e40038862000c008833f1fea0fea1acc32505050cfe19f800306b2361c83b8003016219d46b5860d05f22e2a1acc33f016218b4312859905f50cfe0088d7500070044058862d0c4a000c7fa859905f60cfc6a98589035f17d46484003802206bc1dd80b10406016c1ac90770cc6000c6b285210a3a183417d849f0a461502001c35920ee42ac05880110cc606bc1dd808300b602ec36286c70f9a1f3c3ad87510006359c30683e91142115c8538d8880070d6483b90ab0106016c05d86c70f9e1b8c36287cd0eb61ac405880110cc606bc1dd820307d60be400143eb8c1a116c34785230a3a35c21acc011035e02c4041805b0c5a18947cc859906b202ec0c682fb1ae50d66312862d0b32080c36487bd0e8e0fac24f852105ea0bee306833e85eb0cbc6b941af802202c40d790771fea198c17a818d1aca359c221860d1b12174464a42f5816200440d790771fea198c85583bb0106016c05d86c50d8e1b243e687cf0f7a1ac43ad86e30e8e111400182f905f60bd4661860d192a116c22b85cf0b9617fc27690cd075a192c1ac8f00800702c4041805b02be000c03846638cea41e46bf44459ace358c3068c950d1e17fc6b890cb088635b20e1cd7b094234720d7c3bb002202c431686250b3233140e1818d067e18340d78d72867f32542ff8c92835f016c6a981af0b121a820e1c011198a035c041820300b619d405d84450d921ef437d81c3067e0ae482a86628387004466284450106016c05d86250c5a16641dd89e3103635846ab844305f2070c5cb49e38022331484a881b8106433a3aec68f1ae5111600880d7019619d40a884470776206c10d821f044200c4041805b01761b143e6875b0eba278c6a5844493c70eec1f983f7138b183422b481b8c4a18b42cc8b788ebb354c83e81b9138906be10180d70cea0cfc15c80cb2006354a0a9c2f913c5004610181af0022054c3ae843d1aaa366a3aec153085209a42198439085e34ac7f0442f9b46367465c851c82a710a4216842b085e147465c8d968023054c008818d1f66350c6b240119f6600440a981af04d2019c05882030e5a1d743478d908ebb363407d8d2b10360362396ccbf2162361a008cfb302a606bc13490770162020c101805b0e5a42ac05d86c70f9e1d443ae868f002206fc28e8cb91a9e0fa41f2472d82a606bc83b808300b61cb485580bb1abe36342208d8e9abf1b1c3e7875102a606bc83b80b1010635a40df844108860fa46ce475d9ace363469583e91b11054e0d7826900ce02c404182030cea357c6c0818d1f6603dc6b280d90112023c4258d8719f236240a9875c9b033ecc6af81af1b02360c6c88d869037206c6c44d91a0ee02c410186751b36147465c8d6b05f22e242e88d969b0736043478d869b03357c0d790770162020c101805b07761cb485580bb0d8e1f3c3a880111ace363c1f4851d19723622008c6c90f7a1d1c36387cf0ea21b8c0d790770162020c101805b037e148428e849f19720ea46a78011217506fe05880831ae206fc1f48da08e5b357c0d7826920ee019c058808300b642ac05d86c70f9e1d443478d6707d23624047872c87d30d5c1f44d7fa15a2e226b4d0771ae2110c6a7c6c90f7a1d1c36287cd0eb641dc6a78d6c9acb06340c78d8e9abf031482e81af9f6606ba679cfeb0175206e046834311391d0e3168625103506be0d78d57016218b4312881b1b0d06be0d7874319e6356621d8d558852080c6aa4cf3887642c23a1c743035e33cc0c6808300b6080c7cc80bb0d921ef43a386fd1aab14742978d9899e702c43168625088232fc6af881b8b321b023a1ccfb0e0702c431686250b3242c4360c589192217d464943e78d1e368a117c0d71e2506be218822f1aae06bc058820307ce148428e849f0a46361c316862507760fac2c485990e8632443e685f50eb6116a1f3c0b10106110c6c38d890b120d5c8658d550e8a1f3c3a8422f886206bc1f38f99045d1166046826701b108be1018521093e020c0c6805b01761b243de874707d608bc6ad43f1811e0fc21f5c05b07760faa1f3c18d035e02c4041805b08863e6405d86c50d8e1b243e687cf0f7a1d6c3a8874707ce356c6ae835719e611621f3c083031a016c05d86c70f9e1d4438286c50f9a1aec22180d7019602c433a86c10776365c38183e707c61744003881a8d83020c0c6805b01761b1c3e787510e0a1b143e686b1088602c46ac8d970e061b041f14d5981060634867442f885e366a6a6c05b01761b143e686b100e2001416041af835e35346c34d5587d20f8c6b383fd068233e26a6c1af216133ee3478d60903735ac1a0821b19f6088404c470384c20314065808307ee0fe41fe8d9119f60d040298d6b213602aa360c05b0e0506be058808300b618b4312842d077606bc7cc85990d82) (ReplayFast.packedGroup 6 0x356c0718f8f02de041c3d543db88ae070c04782030cea0f6c0b7802f07ea180c21f844307cd0f6e231800300b634cc697902d0876038c1968b9906c234e41db8d4d0d42002c0f9432d8886173a0e1c1c31b2e0cb40e18003016641dc2e88d6a865b070c3528f8f065a0644691432d88ae070c7cc86a50cea022c101816f020e1d447c787b71f32115c0e186a51f1e18c431282eb0dae10dc7fe80870cea022c101816f020e03f43a88f8f00b602ec36286c90f9a1ef435886d5065a0f6c7e38d191a0a052403643db810e016c05d86c90f7a1bec36287cd0e261aec1108003016609fc7c685f315fe0b040fa83dd000a06e415f80991a2e08ec676432d80b6347468486c11aa5070e22b80030166070c83b86fd1f1e1d4437386fd0cea022c101816f020e3e3c1328fe100b60cb41ed8d6d1a4a343c0428039029202ec36287cd0d6201bc1dd83e50de614721edc2031f22099402d808701761b143e686b1000602cc7c786750116080c0b7810708821744217432d8dfa19d4045820302de041c07e8f8f1fc2000c059805b065a021c05d86c90f7a1b5437185d100b6341c2e58d70865b016c6b68d251a1e368404281490942161217acd770ba2358a0e1c45700063e6419681c302a61d7430186f28387115c7cc832d0cea022c101816f020e03f40168f8f0ea20bd47c88f9908ae0cb40458f8f0ea219d4101816f005a03f408382f51fc2016c40d80bb0d921ef436a874308ae3e641968f8f103619d4045820302de03f43a88fe107b6070c7fe82210e59206e3178625095618b42cc80871a4a368481784a111191cb6312862d0b32016c7c68f8b0b1240841908cf2838735dc8418d1d0386021c82443db865a022c7c787510cea080c0b7802d01fa041c17a8fe100b61cb48548085037a434217ac67501ae087c17a432d8c4a18b42cc8fe100061bf469e8d2f0b120f6c196871487b7021c0018d3301c60f6c82947e9935a0c944d547ab9a461eac68647b79aba349468787ab857e05247d3475d8006080c7c881528ea3080c7e290c68e5b0d5c219808708c619d4045820302de041c07e8f8f00b602ec36286c70d921f343e787bd0d621a6436a86fb0e061cb43a1cd191a0a410c845472d8cea022c101816f020e03f47c7805b037a005401c8d03057e3e4a381c6750116080c0b781071f1e341c68d87031aa11c1684690971ac510be217805b1a0e346c6b7803921491c0e0a4903088af000c059820300b619d422b8d3720c6022c0b78fd5005e041c68581490e06021412f85d11b120fd46c38429087e110c2178d8d1b1e0eec0c987e88e07115c1af82671acd1b5e33a808b040605bc08380fd1f1e000c059805b010e10dc2e88d511a0e346c0a482bf026a1b5c3d586cb0176037437fcfc519e9115e11782031f2208bc001820308ae023c1fa802f1efe414a22bc22f000602cc10185cf08ae099c7e690a888af19d422b46fd80063c5a379c0d70196000c05982030cea11042218d3f1b3a05bc2e8802d043e35ba17ac429000602cc02d82f5010a02ec36487bd0daa17446ae8d250d82343a17ac42901ae032c02d806905ea354468d8087057e02ec7f690508d4b000c69d46038cea035c065820302de00b410f810701fa3e3c00180b30d4a110c30186e783223494371c5d11a35180e13280030166180c331858920891b0615f904e8c07039421480d70196016c0588d5d05ea34943018d0e8d4b3e3c33a80d70196080c0b7802d043e041c07e80e50d1e000c0a9826500b635c46b08d291a26180e04281bd057e052430146638b1235422e7c00320a5172e250908a8a8309846a84457811605bc01080f701b110be001820301ba039467f8fc51a7d0fae250908b1a210fa607b8cbc87c33ee4358435f8006080c33a8d371ace077604581dc85eb000c10186751a7a35b40eed00502dd054e0c881951a523e3c6a040b180b6021c35290ca800702c400180e302a60fac7d9815385ea080c058800301c6037407281dd02a633e47cf8fdf1b110d666ab862d0c4a16646c3858919210cfe3db873d0e760d320a9c6750162054c17ac00301c6039419f83e105e90cfe00180dd01ca0d7c0e2833f20ee42a219fc00301ba1bcc072835f0e05077631686250cea35e46c681dd05f21a3c5c48da30ba217fc6ce8b87088610bc2cc420b9f821d120dfc2271515004657f8b108007004421e800308763c3c6cd4003802210f40018d591b4500460088ff5016218b43128a4d0bfe16645254011816206fc00883591b0d00460df800307f6020c02d833f0022082c83b909701761b1c3e787510d8a1f3435d80b108ae36341f48d89011e3e7c21f86e719f1115e0df80b106b30be41ac4445893e14821acc6751afd06fe10590771ad6082c83b80031ade359c1fd808300b60cfc008909701761b1c3e787511e1e1a3c0df420b80060fec19f808300b63e6405d86c50d8e1b243e687cf0f7a1c4c37187050df6111422b8d870162000c3968f9907f6020c33a82f91712057c007820b044e3fc482280b100b60d648044457888a361c2228d5b00060fec041805b1f3202ec36287cd0e260cfc058854108ae0d6633a85ff0bf20d645c44541888a35aa22bc08d01761b143e687130cea33cc16082b9036e2bfc10e822104f9111600183fb0106016c7cc80bb0d921ef437d844508ae)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc80e852300ed024e041818d0022118c0df8f0f033a10dc04981c3068202d4787800319c618341a180eb033a14cc0d943438006338c34186810cea332421183fd064a2df21a0c1c50681024e00881bf01263c3c0ce82f5016b03c403180b480ef01dc1d8845a8683000c6698fdb19c6017c05d860d0d8a1f34389828285eb000c33a8cd519c60be42e89056837f42d400181bf0d1e33940e2c0f100c6023433a8039038a01d20e1c08d000619d466b80f10072070c0e2c01b008e419c10e41c380063c6466b41bf837e080c15d41bf8022070c0df90b88387000c66b8d6306820712049c4630cea0bd46a98d6320f23ffc4278b8916c60c9c04987cf0df241546ba41bf85f20044231818d01061a0433a824b037e070c11380df1516209454984d307be358405d81bd20fd06fe00186750a3606fc664434185f23c3c00186810cea335c6bd84d3007209246a38a8b045633dc0238f24865f1b2c05d432d885641020e2c1c50407011c0319038838b1a0c34086750496108c0e282f90386080c6bc8da3044e134c54541c38d02092c33a8cf71a02134c0e18a8a840719d41fe8a8516ee089c2698d7a838b1a041258d6319ea35c46b784d307fa2ae40e1c69b0073012c78d4011807200443668d36826f012c79e4011810600e48058fe1002236246ab8d8720960d5c2c481991a42040409b85d11ace07148398d490082005434c87cf0e8a401c1ae413786b2134c0ce8d8e8023189401c862d0b3218c41018039033a04dc01c80c101a60334063867500220aec85c81c3043d080e6ae902f04060bac69282bf169e2d32101c1a7216904de0cc8039826e000c01c8cce826f04dc0018cdb007300e4046867504ce080c10f41378cea00e40468267043e008c839834104360884041818d026e03cc0e141379fc2402c0018ce1026e0aec17bc0fb05e7110406c420381e6080a15dc0030d1e3392101c0230387006c03a41378006334c6718cd11992098402083fd01c202de8118098807318b4312867500723c5c0c68d891aae359c2e885991b0e0d642c48159172902d609b81ac807302d478b8625000618b433a85990072336c6c48d571b0e018c07985890ba2070c1ac40398c4a18b42cc80b51e2e18c401c82eb0cea0be405b8d5d1a4a40bc15f8b02816f02d478b86310c4a00e417580b6823b25041938948816f0be433a85d1160a2d8a008c2f90c621894175801109a6047205acf170c62189401c82eb1ace35b46a88d1b057e330431686250cea35ac2cc866316062ce45a682f705e61354267868d0b9a1724780403980723c5c05b8065016a3c8a0e1cb9502ae268409bd01d00e904762e88586816f000c31686250cea334c66d8ce105f217442cc858319bd02d680e8f8080733f740018cd51ada10dc6a8805f00ca00e405b80bb21723c3c05a8d6e816f000c66a84371aa2017c07980650d921ef43a38d6b06ae198c1d583af0762127c03b8019028102d60708cf5008e40e201cc03904ba096c6ab40398a82359a001c0031fea04da001c137040619d401c808f000605bc01783f501ae3e8a001c1370006080c33a80b5038234c205ac1c3000634bc01c8d3b016a02e405780b7026e02cc02d862d0c4a16648168fd1137a40247df86a11f3e0eec69f4039826e080c33a82bb011605bc01690010576080c0e18137000602cc17a8fc51f7e3eac01c85d1044e33f201cc6750116080c0b780fd1f5a05c409b86f71f1e02d40578d070e06346c01c814902390aee09b82030cea070437e40b5826e0aec7fa80b485770aec09b40b5816a023c1018675065e05bc01783f501ae0cb2197c1c3026e000c02d862d0c4a34bc69d8d3304aa166421d85892126205434b40b5826e02d41018fe4816b04dc05a82bb857641b43a842bb81c604dc0019028816b02d433a81370406094419d40b5816a000c30080b2816b04dc196826f016a02140438d6c816b000c05981c3026e0aec196826f05ea016c05d86c50f9a1ac438185d1016a3572196cfa3026d0aee0e180031a6634f46978437000634f404381370d2e1bf20e1c2bb026f000c101805b0cea115c0e18d371ae6418c0458f8f02de1d44016802f01fa041c09b8d8907ea0fcc6c380d7085210fc22183f706be087c8558d8f010a064c1f580ba826f000c0e180b3026e355c83b8342826b016c05d805b0d921ef436a868b026904de04380030386418c69b86750116080c0b781071a1605247d6817108ae1d447ea90310d661f3c35e81370326363c3678fc519f20ff404b413788ae070c6b9800320c634dc33a808b040605bc0838d0b02921d4481886b10f9a1b4c3628255010e03f402d80bb026e10a421a849f0a42363a0e1c4570006070c1ed806720ee1c141f2808f0006080c33a832d1a7605bc01783f5088642c2196c08f0406016c33a83e7065a05bc3a8802f01fa041c1fa83f3085210fc22183f7065e0fac05d808501021bfa1f5c05b0d8a1b243e687bd0eb61b542178d2707d6368a217c3bb13890cb6001820300b634cc68a8fdd01c610ec05d86c90f7a1d1c1968b99069e0d8469c83b70752127c25085211a810f9e001820300b63e3c6998fdd01c610ec05d86c90f7a1d1c1968b99005e0d3c1b08d39076e42ba1edc1c300060f6c1f2c15308861d721edc45708c6070c0478003040619d41ed8d751a76) (ReplayFast.packedGroup 6 0x2bfe093849c951715342a5803293c713bc3ec494189160db421384470a591f4627287d0911b3f241a3484f83b6209609482b4846b09e411a481b8baa1a223f0c29706111f760e482188fb7021c04287d28f3f347c3cf47d98106020418d81748faf41bc3bd87d59a3e3d923e9c5470ba51f4623a84dc8f9f09bc18290348f9b017c3a5900f1f3a406400581f28f8b0fc45cc836103691ef61ab83bd07c30eac1f0807085e7067407c82f28f73017425084351e6e04e23dbc03d01c60f0c03847b58b1238e23d7c10d04ad1eb60cf810d02cd1eae2f784248f4f18242bf8604879f03cc02683ce8f4315bc1e5839e8f37041c0cb817902cd1e660f7829905611e5e0cd81b287a30f44031428981f60a222a9c5530c711e4e04481868f1b13fc344428b84d60a2a1d4c74d07511b46042825d0da11e2e377839c8f0703dc142477f88ea135a3bacfa503e11dce14a82ae8edb03ec146476381da0a323b0cf6b06891d7600c8f188eb310c4382475781a606b23a8c4fd0d111d3e17c818d02b51d1e14e830e8e8709ac14642f784d606a417b4741825a0424157473d893e050239dc6ef07410b6616e82d90c711cbe2738f0a8e5b19c4177472b854e18e238ac6710b8d1c4e12286888e2340fc26a470f9e5a07ba385c4a102711c1635e90c28e07129c0a246ff852e0c3a37ec04b1e311bee1a883aa8def066c0d646f58bbe146a379c2f106691bc62a086a5068d1bbe1b283630c711bae07c846685d30ba40a046e78ce2171215dc18105750ba632d82e285c30b8431582e88dc740341d5413580ce04d205bc081016d0b0602f82c08dc3017c67940b1886602c2350c0610d411b7e0309054886b10d480346db8cea3cfa36bc42d219901c602d807080db016c036406f80b601ba2afc63d0abd158631e856082b7020c0ad41f180be07c204cc08101310836042820c82bb020c0ae415f8106057a1d5c061075502560408094875301841d443af80c20eba1d6c061075907de02f81f683e7017c0f941f580be07d209cc05d02710f8e04383e2812f020404b448f8c7e123a249c63f0925124631f8490891b18fc2464211810a0842245c63f09151b567728ee284670c6411945638c7a158a2adc63d0ab5157631e855c8da71f143b946cf8f8a1b6a366c7c50f25146e3ea851a8d971f543ab46c98faa1c2a363c7d50dd51b163de87968d831ef437a46bd8f9a4282359c7cd0f4d1a9639e873a8d471cf4395469b8e7a1c4234cc73d0de11a5e39e86de8d1b1e343c5468b8f1a1dfa33fc78d0ee9198e3c6876c8c471e343a746038f1a1bba300c7b50f41173e3da875888c71f8423145cd8fc21e6a22bc72f08ad172e39787ae8b931cbc3b045878e5e1d022c2c7830f59160e3c187988a831f7433f45358fb619fa28dc7d30cfd13563e8867e899f1f6433f44798fae19fa231c7b90c45115e3b18478802b1a8c00a442f811a3d32056c089015902ae04480aa83fb019c0fe43ef811e0fba1f9c08f07e50806033820083ff019c0ff421f811a087a10bc08d042d086604682188437023410d430b811a3bfa10ec08d0439051e33a830a827f019409f414580ca051203ec065028d018e031807c8153022405440a78112029a0a1c06502850506032814080f3018c03c43118cea0c42186c67506190c2633a830887eb022c7764169811605a20b3c08b02cd05b6045816c816702340594153831a054a1e9c0f507a50f3602683cc87d7000c67143e78006337a1f2c00319b90f7e0018cd687b7000c66a435f8006334a1aec00319a10d660018cca8687000c66443418006333a196c00319b50bee0018ce685eb1ed438742bb81d606b212bc065033204fa0e2c5ef0491070e29a8f1e837f14f40d841738a6e14fc344416f8a6606c20acc50b159d02ee7d9801080eb1f34370401180ea004404580030cea065c0b7802100323e046708cdb010e065c7d6817902e23f147c7800319ae33348268cc91996095c02e8191007e056404a86bd0f9e1b1c19680bb19c610d47878ce482b3000c11082271ffa335203ac011011619d40cb816f005a01d4059c67520c901d600886750116065c0b780190042054403a80b280ef000c66c407581ee01d40018ce10ba23352008c01100ee34f469d8061086605646998d371a6a000c66780f120ee34c412e8fdd00ce00e403a8d2d003200d4023804d0446070c6778d391a2a037c1ff8191016d01de0df801100ee35cc0018cdb01e241dc6b38d8900ce1a0c340803900ea35241248049008e407402682231a1633e40b98d8480ef000c66d80f120ee019c3408076837f06fc078801100ce18c401c807500920ad20e1c06703320b4409f41bf82b2004483b800319ae338415d8f0f05e905ce212817307fe24ba0acc607002101de0ac807701ee09a4144415980ce012c7c040b5838e07ba03bcf9b0499004603b80111a6e34cc0018ccf0d0219d401c81c51a5a34c412482230fd101de008808300ee36246ab8d73207602d436780e70c1a06fc6ab862d0c4a16646c382fb0b12056438a41bf8006336c01c8d4904aa017c7c58223038a359a05acd8f09a6000c66d8039038a35cc6a486811ace092411189b68127018c025807880ef020c0088003031a118c0df819d1e1e024c6708d5d1aee367402f843101ce183405d86c50f9a1d6c0788063035a)) (q (ReplayFast.packedGroup 6 0xd4e1a983e29aa735546a9428381ce0a0a3dcc1930f711e9e21d87a6816303940584f2b888e3eda04cc04101313c0e1de8f0282bf063c0af4d238b3e348a694c19d1a51137e23b84de89b7138c26d46df84be1b7a21ac061086914a627185289de7068c7cd4d3b8a023bca68bc5d91a2d339e2ce8ce69a630c9c7b6400380063caa697c0831a76021469890771a5e18b43128fd49fbf19d40b6802f02d603545cc81a100213e7e0d18f9e861709b41854fdd8b120f827edc61f09b93f562c4859910293f46043888f1db2226a439c1c703f921c625f84bb10e60dd44384fcd853a0b8a7e4c06906da0f5a7e3c1c704013f162ef855a8d430a5c0a343e187c21a826cdc1bd1b3525ce2728972987f30fc7e285e10bbe30f27e2cc3f195617946234c3f8bae176c2ec8c3e92e713cc27889729a4316ac6904ca98b5616942d78ca89f6f0eec7644c118bf217d46084fb38cb215242c74fb1942a168c5074fad941a34862d78a629a0b0dd41b98a04982b16742d585a9182930266078d21181100de01b8d049f4f038421880b69f4b18e43778fa38aa200ca217c1cf085d341606e8d0500d93e7e08a833887ab03c41ea4f9b888614727c9c26903fd3e462f2855a8d83179477e40e98b1203a20efc6bf0d82077a7c7c56f1f1b0a5415a4f8989fa12727c1c4e508ea122a7c0c53f0199009601280d117311a9e35387229a07340c296451f8a5e147a7bcd06b0e1234b27b5c4850c713d8e2f58f069e9b18a431b82ea9e7f10242344f3799720cd2792c2791d970c641a64ec99d920f041e18ed29d933b241e28eca9e4718cc24e4f0387723c0a04cc22d01313c7e10382fc8d571aac391406580ca18cc31384aa9e2f06f41604f0d84b64092782cf790e4537767c183da9b5f37741ff8dae9a9f13946a74f03876a374a780c5470bb21572383c5490ae9165e2e385c50a9215e2130c2610e0d164e2cb86270b253bfe1db8eae9de717bc05284269ddb0c947bb469f89fe1a7a772ce7f1b813b8e275852687c3004c00283e0819b033405f81b29d5b138c3ef4e7f87760f047564de387760ee46f14e5f8bda1a22703c65505da381a71cc1f71f5204e23a9c7531ea138a606780bf0519384e2f681e919a20aba703c06700ca0a541734e038a9216523a9c76f0f090f561ea80628d431a840f9473f9ed60d1a215c29d028d03a613181f2808f011c07443e388560fe41f183790e7e1d4a0aac0d502a9134e0e981fc82bf134c0af4da38316040409c4da1890236761b486389b37096c0fb4d99832204e2074c0e900f1365e44687228ed31da439a4d958c021df26c9c14105d51dde3bb81749b2319d43444d8f88f6363632d86389b0f17946c34d898a8e156a6c3c3710b5a156a6c2c19b1a01360e1b98cc499bf13ac66f4d718a9235c26c0c29b02460ad26bfc4e30a12135a6bdc5ef014a092a68cc3271a3135e631d84ef1aad35de7468e31044e3a4a6bac76f094535ce279811b19c935c62dc8572914f15d431a82ae913b229c284889c9adf35bc70383f91c0535be1fe83ff1cbd35b606580bd08d935ae31b82b09ad3340c2934d67862a206631d88189acb198c2454d6389e2355a6b0c5010845357e28d8d5d8f821c8a41cc089011a17b441c4d5b8d0e092a6acc089011613fc09481869aaf1f5423c4d558456088c7144d539c26089c73f4d518a8e15724b2c4791a3e2c4240cc81912c9353e23a848c9a9b193c7b14d4b804e005c0964d49849622d606480bd05191ef621987bc907307a412648378c6a0ad238fc71f116a178c41b471f8bae177441c42c38c8e0b0a356c71f0fc90b0e1618f650d5a1f2a388c1570e220bfa6a3c46d0845350e28484d89a831aac2464b39967211e2667cccf0915198631d86609a7f09b40e781fe9a7b09a46954d39945e285c1b88a0683ab07540eb86389a6f18e40eb830e9a6b1454699c7870a4d34b60428253197534ae0e381fe9a5314cc28f4437886e0d5c2c483ae9a4f03dc0ce80d89a4b00bc67c8ee10259348e2d685a91825339e2ef8ce69a43168c2d3859f181934762d485631a373bec32f4d1986320d1a68bc5470ac1345602c873a9a270ff41fc8df49a17342c1774d118c76343e77483191031343618c82791e15342e0cd84b50365342630e84d89a0f03e40758dfa9a0b41c404a4d038d1a14d2680c08d04de036267fc113067133ee02c803299f3153c67bc6590c7133ce2bc85eb0bda02b2678c2530376088c1064cef887615fc1d542838c1a0a0a147c20506110a1e14780c3050d09161228181056933b61958ee91de61a42673c5450ab93396239848c99bf11cc66f4ce38a4e338634687e699bf411c24687690fc9059e083816699bb0c7c8234cdb8c4a1a2266cc26f067933061898cc099af03bc2354cd58d1217b42e043a5999e124a1cdc39b003a0e92669c053081e0d841ce4cd18c6a15e2667c6630a693336349868899971424664c4e30a4d1f6e2ec87da998b1d9c3c8855b0c3e122a661c4f106ea101a26fc51109bd33061928300997f07a415a4cb9852e0ad2649c65b09552e5e32d82e4972b133c30085d297170a541594b89872615e2393c7690e4d2e1e18f814696f31d9c2858b778f0e14925a7c54d0065136e28484da969b198c3e48f6496731da42464b118c823d92582c7c11ec9101622785e10809) (ReplayFast.packedGroup 6 0x307403281510c7e0094608816302ca3d145bb836f08962de45678f811c0e19c47994c1197f62abc5d0831922010096012910b2211033e1768f74804b00946a14065852e1a8436d8f3305da440a012c77d0d5200945598ba31822305a012c5ff0bea304a011c0650a020e5c2f58d47004a0e0c2f59035052e1f8418781a102ca381c7998b4f05da008c0674e0783ca381c78450f18a223d6c26c4065819a130414b8f45019a43c40b1816516ee01947c0910d0046381e70380cea21b0e7478485769f03120488640cf852e2ddc0198f81019e0cf43f0510b8a12442a886c6750ca6019431c4f45824a07b415a4b7996f23d12567cbbb06322b3a885c36f08963da67b48f82a213288c2fa85ff1889441e6288053030d44161b78ccea1e343c485d86db003600c41ce8576804b0e5c28085eb004a43d42b94c91885e0b2c18447b1a1a6146c29a87b10d16406c6a18c9519222f1c5fd8adb0b4a3042881c19b19b144068639101202d33661878cd9028d304676d84511821440627585350d1617fc6a18a4a87230e442bb49b9937209e44fc50ff88860fba87ec54920b130b62a48576983b30b460e50fb84f20d327a3cf471ec943e687886db217615e400d868718a3061c07580aa983f006c018839c983b307c27684e31839307e60f84e718a143de87886db0ae933de2a48cf6a1c7438c2ed85dd1571350e23a8d42a1eb15342a590ec872f14042f5801d01420e5c64246ab8d56123a032c16502c6022c2a6854b1e62019487650f18c6a153485d4d478112023c05e80cb1a8d40262729008a06b40d47c0d0f121d92dde0458029217503462718b76804b02fc068802508da1072066c0cd07320e1427f8675052e04a43c982b50ae207943448f8121d92dde837850716ed43ce31d8d56819b13fc14b8129093a1e4c15a847d08fe033478440658a3a0192857c3dd215d43c60678218a1df41340cd8146861b051c186808d21d143b6874803321d7059485d50e985460a94019479381161e4a873c6470c8a2c3a872c4d51eb641bc26e88fd07ba23d2826c18701d606ca642d04d08491cbe8638c37193e2b846428bcd04f21cba863d0c70bb617742eb8ac09fd301747f450e395b617a461850e18a162eea83ec57320fa15ea86fc31f1b2543760fc8594a1b717ac6b850d98bd6424a857c4e309aa3d6c26786010a12136c6bf81510c3e186c2e987df040a42ba86bc15109b9364e32a829d0e6b0c240a3842f02c605946c9470d8e6a0d321a4c2790e1a1cd4119820506120c7c1a450d58a361ccc1a650d389d6138c62a50d18a163df2863d0c7188e17a457750cf89de13b44bb50cd8ef61b4c7a850c986c20fca863c5e10bc62afa862c6d30ef532ae65585e30bbe2b92655ccab0bce2bba861c4ed09c630c266ecef119b942d633a90b4a09714248254c2f89da138c61750c18cb2154431c49998a22142463b49919322322427489989323138c2778990a17f142439850b18c6618a485850bd8632340a85dc30f028e09bc10c4b3d967a138c59b50b989c613b45d34efd8b5a3bf285ac29d1b1d42c60fc8598a15f0c7c18647318e623d92856c36d093942ae31d8964a153085412650a78cae18e2841c5d92105429614e833106113dc67b883469327264c27684ef12e930d627a891e932730d427a8992a147016402a849c970f3ddc0a88b86a14319d414e86550c71427e7a387229a37176468d8d88a137179c28d509986e6425e6c48d659aca1e5204dc501013542562f28375199d424e33a8f06a12311d4667508f86ea3312846c6410632355a845c3190a6930b627284f109d630b2841c5dd154941fe10287d2a0c7418c3ca4fe78a8a190c7f35007828e3d9418f90070f7d2d3e2bd8575072e2d3a83ec6350db541ee32c82e6a0f303dc3ab8284999f18fc6674d9d86ce367283bc5d920ed30f661e85e70bca2afa61ecae50bd230f283bc5dd0bb62af2839c471091941c61938346a0cf09cc124506581de02a2831c66309250246048824ea0b3195c2c750578cea0a7467c5055861206840b44f2f9e5e1572829c367022a3cc45cc505182ae25b2827c64b0a221f7a826cb99087e109a237c52708de197a825c50b18d12bfe27e839515fd41161938feca08719146ab504184ce087a81fc02d005e087c06b8b98a063034c06a903096ef14545bb50238bbe408a81dc46101b140e624080328fa717643e9475986521d627edc4471a7536561b48b98928314043e087c90ece1a344a04b958cc61e52309cb950c2618542e98d9509b92e5626a8b951eb63f6a01fc03f016d40d60eb81c90ae940c610f902f80622e626b8c3891ae140b61729029833e04340b4502581f211b2811c5a91abd40860a88146a03f16dc2a4901ca037406c632501d8ca2163a80dc5f918c132762fa85ff1939405e2fa85ff18c536861b3802f0cea194c2558da1053a04fa80ac4830c71402623a8f5d0fa1401e77890469ebb3d742454c738a2231ca649c4830276324a754c5111d51401608d87c2969b2d34249500381a606ca800c46f0e453ffe06780329ff30e242bc4ff180b2109a7f6c88d1dd13fae1cb81eb83d615e27f2c6411df93f8e133828c9fc33eec1274fd58f82197a6aac63d1aa93ede0e7826d043d35562ec8547172933b63268cec8f4301643d046d1831a1b421f1c0f100c5))) (q (q (ReplayFast.packedGroup 6 0x1f9c31c90a11a6219445a248e180460cfc61e80cd185e14a447a86768f0b0a5c61488f708ee19fc7a88d69165618fc1768aa1184119de634904b052e24046b485270c7e18543c48c530da604a47a882b105da2cda332cbd10bea2f4a294c023019a34cc33b833f0a522f4c18c8abd156e2b92294c0cd004623bc2fa8bd0819b14a4011833f187a03344758665096214243c282970c7a23d418c8aef0ed62b323c2c4e30c7a35a418c8ac08ccb18f4332878511c20c6446d48e18a12138c28d90af0fc623f4698904721be23823c2c50909c623d418c8ab715a611dc33f8f510a4e1e1453d4ab78a120f7456a8a7789c634d476c48f58a12234e2718d688ccb1424271866511ea234c32584770632439455c87de8ccb14242718665156e11dc33f8f510a4e29dc3c2d0530f092a8609482b091d714a4527477182323e52066c529067e2a8406684b117b20a5c5d6876b177103365508297004614240668bbf11da192c23b867f1ea2128c58b812f0caa0bb417382af0562015405a467f8c9614243b8867f0a2a1f9c8378ab90d210336550833f052e14a4011854713e20f743b580cd163219546c982ed06660abc1588055023e050405a82e6819b1424011833f187a17fc14b8b770572193447584ff025234dc0a884db0efa1a2c30087e70ba6033434848eb91d62ed40a88651167d2a865e485298c7a008c19f8c3d15c223bc2588c1d169232ac4d985f5157e113c1ba8f550a5123be011833f187a2a84271850911de17d455f8ad3089e337481a4aa1954223bc2fa90c29dc7113c6814ae1a1723b8c25889f70a1227cc2fa8bab15c20dd47b44f559ece3e0a771d0b91eaa40242fa8bbf15c2405c66ec52502a21e1466e86a0867f008c242833f20ee3b8c5e98c8f15ce142427183190962317431f8d689dc741dc0118501090a0cfc258860f13f61dec771907ca11714243324ee3852e1424771507d8bea316a3bdc60f15b2314c18c863f0ef541de2808023090a0cfc83b8a4f0a12138c14b84b120fa3b8c566507d8046121483b8a4f0a12138c31e907d0cca2f6283ec0230a02121419f84b1052e41dc52784e30c7a422c3f286630d1641f451a50bd8232353a845ca0120ef1a6c0118501090a0cfc14b84b11692138c284907713663b8e77187870ece145483ecd4f1a8604640a890eea0ef138c655c63d11dd2d264db863d063228ac275877a8d3717d44ff4233863218f42a0869b0ba208ca3bdc51b0e6643ea242ccab0bae17742ec8ae6867f12140a88023067e412c3bd8bd3191e31ec325906f0d161f9c698869121be2d223bdc33f004612140a8904b0ef641f4271907711de184430a8ef50d161f9c69886910bea0c7c6c98b46a0fb17d4646477ba0962ef480b8bc48ac30db42b0433f890a054419f81590ef641dc56a8add20de138c69a507782b22a8481a85f515a540d6837868b0fce34c4823831f0bea364c53d4aa18bea2b6a3bdc159153e2aac80b8aa0867f18f424281510ef640d4271833f149d414e66e8d92867f09e427183190bea434c25e833f17f540ee2fa8c6ca06b0c644778d69203714242858c6e91df09e418c90d48ef7406c7aa8bc1179223bc23b906f0ef61a2c36987e71ea2411c86f8b18a0373d5480490170bea2efa80bc47720de1dec34586d30fce411c18f85f51b262c5c7a888eca01317d45e3433f8b56114419f41598a120562242c29709093d5628490e09a6f4134069819b1ea912162428d370db619a415744858a0243bc85d8031005a04a42424d378cea34dc85d4fcda2061a826b8c4eb09c6315a307c4eb09c6314a19fc33f0c1d1a5e34b878e9a8f04cc72948eb91d62ec2699cbc506322b6222ec45d20752e562488b951b111dae1ee83751f0640243b581510c0241fc1874c3da0ee30f2475cb0d11d62ebc64ec47719392cfe33a90bb061e00b459f4c9d8a0e43348374b3f806212140ea4ae197b2113c5d548a383360cf23f2c5dd21151f5e32287d68ea71204784472f8222050a336c7530a4911ae07c81b301aa11aa1cbc27913e5033618f82050fc1008e0118a470046327452b40238cda17ac0118d71072e03343978a4d0faa406a397c5eb1ae21cbc2ff8a4a8e5f1f546094397804603347e683971942228c62c85bd0c7e1f945708bcd06321cbc18f83270fc2351c59f43979f9a008c3368389072e17ac6998a6c8cdb3f3406690d30cda315456d90e3186218fc64a844f217a2f1a336c0cd0cda28ca7e6cc9d1f0317d45274c9d993a381e2fa8a589a8f10bc32a82ed1f9932760118c9d071243641cb85eb0d2a34ce2de907d0ae615ec045816502c6152c7034c9d819a19b4609c5f5146919b614b850909c619b46994c11890218e25d3c43f07e1008e01180cd09912de655c8d428fcb0a5c2f590f702ca3d145bb90f50ae615d41c18f088fab142427586410faa1dec3f28d431eee2ae60a887b1863e1a82336c4750ece1454245848d1a860db408c815121f1199618c8d68804b18ec8464023804619d414b8f45004a140486c85eb0cda199415782b10aca07942b786db02fe18e48298424804b009452b8023004a16dc64e4025804603342db802500cb405c5194025819a01940a880230b6e18fc01290c722021ec2012c0cd0046166c2db8c1d00ca05440128b79174e0c6455c4b79819a008c2cd85b7052e) (ReplayFast.packedGroup 6 0x1e1431e908c8cc7008c2d485f50cc62b6c23a87230f821c34662851106e62b4c2598ab28f0b280401185a90bea2f1c39184750f821c34662851106e62efc2598ba28db711d42398bba8cef304c51946638632183e31e9022846711dc7a74025852e0092066c375019900960128277157a008c51b823315e22f6c64b831909ca42441b984b3183108ce51b89c3157a18f40118a030632183c27284750fca333c331868b06e6123408c82b503b61b6c0a887d1046612cc60d460f8bea326213bc4b50045009613b8abd0c7a183c6338af118fe2f6c18c8c9709ca0092307cabd0c7a28dc52884e50bea2f74579860f1901199617782ae84ef09dc29a84e51466139460945359f02293213bc277090a14d431e80230cee199432884bf0f0a2bbc2fc8aea8f0b18f43ca837321220c647ec46658c7a19dc23a8b3f02a21e143ef8ab30cca2b4a3efc4750c7a1e541b9909109160c643b290f1177d1e565d1860f17e91e1625f80228cef2edc565860f1899199628883731eba136229ac023090a09dc29a85f50cee194425f8fcf08ea18f433283732122425c18c85a117ad19de011848504ee17d429a8b3f02a212fc33b8ad5155619fc18f83271b2629f233bc63d0cca0dcc8488319140119965d28bf70c1f0c6401245358c7a17d47738025189d09de0118485145609dc6c9831f13ee14d46368adb08e60c646678373097e2fea29ac5350bea2b7229ac3190cca31bc2398ccf06e612fc5fe4277890a18f44fb827715b62cec64a83271a1909de51589f704ee11cc2fa8c6e84ef008c13b8add0f0a12fc55742778632333c1b98023097e282a066c37317cd00962888534804700943ca8025004609dc06684e319190336012802304ee183c64684ff019a32b445788ab0cea0a5c0948677056a1b6c0a887d718f211ec24e84af00b2302c47b8ca51ef61f2434685090a4d183e01180cd004a09dc6568c5b0faa323213bc297168a0094011867516ee1f7c407867d09c6183c23d8c2f178a225457f9045166e17fc13b8c8a901f1f7c407847b09fe008c33a8129056a127402c89651b1e07340f74965901e04a456f480f968a00940118a79170e177485547df968a009401187df101e138c63486411eca1efc77885ff208e322c18f86590e69183e01280230c1d23d63209006901f2d140128023101e17745688ad902b2190447a480f901e13fc5bb8b450c76009401181291a6e05445a38964901f2d140128023157217745648ad115b211cc3208159101d2ae631d896514f32de469983190faa2b223efcb45004a008c3ef867d167a138c8228bc48fbf2ae45a28025004604a415a86db02a22d1c3ef90830bba29e45688ad916930c9c33f47df969231a45de87df16612ae65a2802500462ae433e84eb176641145964ab9804600945a28ab90bba2e1e56487d515b12ae60118025168a18ec5bc8b870c8e3d946ab8d0f0f7e34cc55c8ac8970f2cb43ea8b3696f32ecc3ea8bc4969318ec8214b479a661f5c5de831915a12d1601280cd0046298a3efc5090c9a34c419387e30fbe145430a8ef4804b0a5c0124b2b8cae18e458cc54f1f4514d623b8535209e1a2c18f902109b12b968608032804b009452b80251c0d2b8627284751587144438643818702127255fc03103dd2ade32581331a6228e682f84a291ef195c7d248f588ee203e3868f648eb311d4386c7c10f7e14547788b8709b11b360a887d68c4713ac515427799f2430487642759aea1efa012c2750c4600943ea8abf149909d655b8129056a1b6c0a882b1019a008c33a82750a1213fc09481db05de2b0c3eb8277136914ae2ec88f484ef1f5c2718a410bce1b344fa4275956e04a415a82b109fe076c06680230cea0bbc4db8ac3149a179c3208f650f921a343df8ef10f821e7468f854711ea1f6c77e85a913ee203c47b8a3906321c34276850b208e14ac13b82750eb12b0e23d8ac295bf0ac406682ee956f2adc0668129056a29b406686db02a2076c27f850909c62af450189c30d9b18f418c87e508f21a2c36684d91a2e11c48564ac3893a196c02c870e957f1f547c048f78c7642344fb40258c462afc47b864113e6009485f8ac6957f138c5154623804603343118a5b995a17d46574623819a188c52d4ab98a1213ac7788f5b16f23db255bc0cd14a11dae240854f214d188e55b84eb052e2ddc0668ab915e22b7c284876b0a4e2b0c3c385010ece14546a786231a852ae627580cd157a18f455c8bdb2116325a55cc4eb052e033431e8abf0fca198c3458a511a86054455c4ac1890233e255fc0cd14052af62f385d915e12ae636d90bd05692ade0668a36954335043914a7b84a63de2480c0e70c1a09647c548f78bce176456548f58cbe3bec6a847718f221d9c6a88771091923be17782b091d70bbc79948e185da2a823cac02314a503363ca80cd14ad1e560668e068f0b17642d590988cff192c23b85111a121a4233bc02d21d5199631e8d0c8c4704640a88d368a53188c3ca433f99c61a42066c023067e03342948677187a199433f84b111ea1dee31f907d18b919fe61e84b10ef6323a33bc66506322b942fa8ae68a53008c19f8c3d019a30bc29485170cca19dc14b904b0f0a238431f861511d6242463c8c5b0cfe04a47a882b105da2d1a475c6150cea0f742ff8d7f1b3e1a2c1f9836706d2)) (q (ReplayFast.packedGroup 6 0x1474146824b017a0324146880710061fec44e881e9fef03240638ff68e8f023404587469d2f02240468c78913b0c9413c85f5113a3a5a7ffcde90ab237d27fbc43506753fb624d83a08dff1a141254435811a022c37f420b886a082c0af4b4f8bd62d3a7f5c62b055d1586238861f0ac23dea7f2c5eb0ae53c8e27e83931e462e220f5c5ed073207aa7eec54d03c62e227ecc5d721e534762ef866088af177c68e440b881603bc21f8468802b115c00a488d8c8e22327e7c65905d53ec6189832105fa0d1410290669e170c841898f0a83a307f40e882ae9f5733147ea42d78c7216640e982d69f4b085418742d784e20b5c0fe40ad809e02b27d1c31906893e862f681e90e0d2c5e2f6857483532c5c01941a3834606a26d9c05b1b653e5e340824918cd36ce02e80611b653d2632285071e9128e63258a390d213e2e5d1836100213e062f5857a9ef713fc24e4b1596c20cac58a4f7988763f72531c3711f21167e31f84f30a35069e0d3852083bf077c5318a6f0b3a29a20efc1df14c2168c52e41df8b3e16a45334099808208b40ef80989c9f00ac1cf415d82020572725ce4f0776392a1a0cfdf06812ac62f185df15613db606080d508d11b0e00c86c29ed30a4c17f4f5d834e05127aac08501063822361c02f073d161e2c386c287a303d41e84f51839e09b40fe4f4f833241320cfc10d033d0b06006801305813cbe1e586e69dfb178c2ee8604858b017402f82c49df704140a14ee7834a051276cc4f321e533262838cc8954311cc5504ed78b52177c76ac63d0cc218647974ecf82523dd275bc31b20e1238614a88e09d3f13f42134e9b862e146a744c05917ad335e2058cd69cf7283c50885f31425381e2c485811d6937762f08a229b83175c2ed8a248d5b19343568f6c9b73084c01140f9832e022c07c8ff69b3f17bc14349c581ce271215ec05b0579364e0468089048e1fea385c1930e15363607180709b13192c3569046837310ec0dc86e29b0f055c8374d7f876e3b3a398c4eb0e6135d631a862705cd358e14884629abf18e424b82b48507096414148af814a22ba6abc5ef1fd534962ec8d88971317ac5c4409981be0262666c5ed199910860188d2485470a8c184441f88421a1c20f4d538b1210dc80681f48dc7162437180e89aa318f484d4ce18a4a33843484d4389ce11e26a0c0571e8604b269bc04900f134d602b839c9a67076c2b1488d911a197a44ac5a31129345e2848f6c884b02240478424962f0a8458b4d0f86420d12686c54b070a15ca43dc4e509e221ea684c0c91ffd338e31a862705c9237619288dc99bb19642ca4b3ba1d22cea56ec39915b92cee27f8b3b006533362a681e30ae932b608581869913030c8014ad5832e0ce24ccc99915aa3222655c03302ca0c32652c165022d304632d8c108e1b14243864adf83da2b7a64cc1791f99325e14a8cf887b70f7c1ed8342991b0e4c2134c8b870a11f424e4c81811602341874c7f8bd2112c2768d0298f3354c7448e1b045a39ea638c0bd018e06ca5ebc08f17ad06a60d4814698db059408f818698d30c9c1928a7098cf0f7c0088ba506b90a1605e80c90509316e07b81b298a7013479c419f833e0502617c2cf028d0a2e7de828a87b73e847d5822707b530a60e4821c98270a5c1584bdd83420ce25edcf5b09b52f5e1b0803297770fcc2a583610af12ed6137821e974b3e5c6ee420d8ba208325d1cb9900212e1e1b383ee96f30b9c17181a502812dde59f8753962e1d4a268c7250f76134417f4b6784e207fa0b0c1610332045a5adc63b1abd2d1e1898325068d2d161898f86967f0a546c642e985d20b8259ecdb91d360edc74f4b3b824205948774adf9e122bbc56f4ad98cb20a8431c496592ca2b6256fc11f05611b461928af681ff03fc36849c795be42744e34b379daa378c76b4ad195a23ada58dc3b9078a370258bc65b20292c362ba86350a96153415a8af1823e00ca577c299053600ca56ec38515b90a8614f82a0895312a4252863885430a840194adf864e0cac4ed4add82522b4a56dc19d20992b665b3832b16352b562858c7095a7360415a829900652b463478ea695970c841898fec959304a415b4abd8cb6120c150863895730adc15a829505dd2abe0f4824e94fb02946b04a79864a2d6a47bc05711ee0e720c2c1850d1128de5ab832b161925961938325160d23de14a86ee91df13ec66641098212042c31c48af8a021eaa455cfb1142522562f08660901f18ec6b1464f8c82346a26bc64f08ee0f7427385110466431426b4785962e23b40998bbe8e6b151c6c34715840a0f642e9453f8186030419e43498b4232d2012c297004a04a415887850a7e121415a81db004612b427d84b90e2a1f943918fe50f82347c2a185470a8a1e442b1836d093a18a439a82cb0b2a2f546588aeb06320d223f2c5ad0b52284a3c2c785004914fe3f2853f00451f9633a802309f61a242f88297004a1e144708a6d004a1e1414b81290562008c25c871511c212b44078aff0c5218cc39a82cb0fc9203e14b8023004a1e144708129056a0ac425c8715016a07bc0e481cd06120b3c3f2c5950bfe17d465a47df852e1e5609488ee8f0b0a5c09482b1004612ec17742338a2208ca331c47508e631ba012c297090a009433b866309ca293c27285f51499198e3c286631382) (ReplayFast.packedGroup 6 0x37ec6ef8deb04ae06346f681bd085204346f38dd5003203a42c48701085e1d340c786e51bfa0d5c2218df8865f095c0c68ded0852377c6f5810d1bce37542208df71bfa16240c7842e84af1ea4072903d1bf506360c68df3065e37c41668256865f10a46ef8deb00be04346f380831baa006465d90191f3a403c197843f1bee37ec2c4835b0dcb10a406283ab0dae3922197c10d1bce020c6ea84291bbe37ac02f832f0dca406480780c501fa00640168df9043e0bc40af8dfd088237dc6fd858906ae432c1d58e499b4a0ec403c4b03973237e20c6c021004e1ea40c680db01ca03646fd8441160506360868de7031a0c7c6ef8deb00be043c6ea802f005a39046f681bd05f2392410885d11bf23ca45814e49810637548138a7b1f6939060a3821e9bbf14346ef422599d610ec2be80830f52051432b86390b1637fc1de8225045138e601681fe9bbf00b40fe4dd59baa094401681fd1baa099458a4dd584c637aa6d1c7a9028134b60a08de49a270a7c85890c08e2f098c25085890e2d0b266f981911bca06346f3810d0f52095c164830906710a2613382889a171ea419e425f8766404a106c25f041933ee2c48cefa0ba37aa674cf9d1b3503960728b7e851308dc1444c6981c62dfe1e88da4962b133c6f94b1389ee127253dc43b1bed1ea60cd8df3033a2c0a3d3c4a1075915662ac8a3c8f433d440428dec8ebf0ae40fe458381ee37ba287c2651be6097c2878dec8a430eec2d843d583fa00b40a143d187aa37fc1e88dfb0b0637da0fbc0d701a61a3c2908dfc801f064402e82bf01ce40648249037001e07da073c009001638e203dc60d01ce0944138826f1bd637b403d8de91e1a3cec2d9471b84a209a41358deb1be606f415f871783ee3ea46d147099bca0b6c6f94705827e3792362c49f094201f235ac3bb0a5e37ea12ec08504ba4062359c6ef19f5174e0c885cf9be20b446f2445b9bde039c12c860d1a7e09fc1118dec801b003422d40f181e2341c6d285b5007616c203ec07d1bc916c607280708b070f346fa83510b6a07cc2bf8cef0c1237bc3a581370b063ffc2d885cb8cba2ae22dac3bb076636941e68df48b67088c13f458580f637ac0e380e70d661d6c3d4900f0b0a10ec03083bb08b600342be8d3f1a5637b41388d2d1be606446f282010a1b0b446f8400d877610ec36b90cb075a00346fc850d031237f2287cf51099f0b2c6f8442f810a3c5a03dc1f31bfe0a0c03d8da486b7004c074428381ce098c1dd8f78850310246fa418983121834073842d05020eac807875f138a116c1fb852321fe3bcc0178de7031a062c6f98de505b604fa140c34f1e51089612b8df0801b0d446fa800d069e07cc6ff82590c1a039c2168061216e32ec38285c90b961c241fb845b044a18142be85891bd61e846f48cf11a7e37b2112c4ed06ae0d441ad8013001a039c216806119d2176c20387550b9e173426785d3044a0a041898a7a83e71c5c14187170afe0ee412c860d01ce10b40308ce904fe0c640f983ab0e96403c2c185850ebe16cc2da87a71dfa271422d84ed1aa213543f185cd0fb64064194850f1eed07ce306825901ce1c5c13f83190afe0ee42168061001a07cc1d6874b201e160c2c2875f203216d477e89c508b60ca428784ed205507ce006860d04b2039c38b827f063215fc1dc842d00c233a40f9875f0f5240644e2845b1dfa1c6a0f9c3511bea004c003860d04b2039c38b827f044215fc1dc86b5206e1b1403881f30b6636946f58555009a02d46f48223085e37b238dc4ed0a1a35a238bc57f07721834073842d0e2e1c6c80785c919de0eb44e2845b069e0d5c28583f71bf243fc6fe42578312095c08681451bce06346f9853f1a152c0e3478dfc960316241a8843b075d24b61578f7511bf015409648dd864a2782450cbb3064a2dfa44ecb15064e0c94581489998d229cc1958a8091132c4c1958b5c9107344c72443ff910639341ff8dfa910710041fc8df8910301641d1487b861e0684184487791ba237a430c325064e2c0207ac0f51a6d1b4619386d090b70c6c189894a90970c6418d892c81e70eec1d98dd480c703cc031482d9bbe0ef4768481188f6429a406c645101d1e4e2768ee28a83113c29640cb8bd6032a19dc4750236123217ecee91eb20bf2065c4fd0726109200fc0c7017a06cc0d684fb0f260464094801f01960cec2d488a120b6222219dc89920b6220a065c0c7017a06b40d984fb0f2604a421a80cb102220e438f8119101a007c31d854110c2216c4168475062a2ce2065c0cb0192031c0478089005617ac790833b174614e22a0c0c7017a06cc0d684fb0f260464094880d1072007c38f83130c761504423c6a5168d203621a880d003d204643d888109ce21da406c84720b6212a401c5ef1e0d1ffe31586350b1d1bfe0a48e40866b166c1de8ec8803f007c411430d8caa032405e8089011a0bb414686ff0ce5007e186801f0192031c3a3833a803f0c3432a859b05da007c339430d861a0cd43fdc0c7017a06b219ac7ff100e032406380bd062210d4156833510060c841468e971b250c4606380bd036613ec3c9430d818e0324046808b0b360cf400f86730c56194c18880c701961484064833d100e1ffc4018811101a0c84754401f81960324063801f017a02240158017011a022c3428693061a))))) (q (q (q (ReplayFast.packedGroup 6 0x37a43a5856f038e1c640f7822104fd0036306842d07a236941dd8c690d621ae47dc85c9001901f66fb805d04e60f446d28d2b1bd200ec29086b70e32116a037c2530b6501766f78cef00ba37fc03e80fd1bee0f446d2806f1bf2023c6fa83b71bee01746ff80fd00fa01bc6fc808f1bea0d44058408f87923cfa037cdf700fa10ec07e806f06ae023c1d58745204e0a341438267044237b40de820c816310ec37181b9037a37a41448dec811f0ec4859407d81fa01f40898dec80fb01f46fc8df71bf633bc102806f07a236948658745204e06f412d80b11be20b24106826b210901f66fb8dfb085a0f446d283bb01ca03f4037805b001e1ea40478cbd1bd6044c6f6828d1be209ac6f982c904ba403c81b83ad0dbe127c15c82bf00f9044e3d4810f9c52116207ec0d7051901be67d8df680bb01742bf8df680bb38a42cd805d0b26017400f859b0f5232f42148df70ffe03f46fd843f0882143c6fc8dfd00de1de46f48257021d01be1e88da5010e0ef40378257045103f61e88da5077a007c0078ceb01ca043c6f48779038e19643598df500f600f43a686b90b61017600f80fd1bd6017469e8de904ae043c6fb411183a607fa087c3d11b4a0ef401d8429001e1ea43de80711bf21ac42218fb91bfa0eb43d385cf0d8903f61e88da504c6095c6fb843b01d30ef41f040e7894e37f2057c00f1b4501ee21683b30df501be0c981950e1101763d483e8804337ec009c7a92079003e6fb800f087210b4088400f801e004c7898dee802737dc02e8deb01ce37f40078021004e0f441798da5050637ea007c06f00ba37ac6fb80131bca37540578589001e37cc135826f1bde37b403d8f0d1bf61c043a68437160237e41f68df4815f035c037805d1bd6039c6fe8df70026379407e80af01ca31a46fd8def0422099c09c8ded0db21624674406f9bee127c02e8deb01ce37f4010802707a214cc6d2806f05e637ec1418def02aa349a037c0d71a5101760738dfd0f5201bc06b844507a23694087857d0026379402e806f04d237bc6348dd504da37b404282711be6064480c900f01d2379c08a81131bee33ac0fb83ad0cae0ef4160410f81ce37f4037826d1bda02146ea82691bde31a40098de504e237cc0c880d701fa00b43d48445021d01be03781a71bee004c6f280fd005a0f446d283bb1c7215f41d687491e6a07f415c8d99162901be0d380e71bfa37dc0098de51baa00b424f806f02620f446d28533044a37e410580b080df2dfc0098de5093e069c0738dfd02be375407e802d00de04d40c88df3005a05ba160c6390b1637fa112c4431e3901be6fb83bb01ce37f401787a9010e00046fc806f08860fbc35c851907ee17242918454834f039c6fe8021004e0bcc6fd415f8042009c3d480db01ca03642208dfa81cf00b40738deb034e09c43af80e71bd6069c13880131bca064c6fb84a101d2379c6ea80fd02be41240428ded060a3eda0afc02d02be082e2be81fe834f1a3c6f940e78026379407382bf044a37ca073c20b1bde37dc2c481a7002637940c984a11baa03f40af80e7209108961058def1bee16240d387a905720cf20d3cdf70026379407e826704d637b46f982bf034e1c2a105cc69002637940c98df7094237540c6c5890f9a0b041d740e981d237ac0098de5031637dc6ea8589087606341058def18d20bc415f82251be5082e0c680d71bee03a46f58589002637943d4826704d637b46f981bd0e360afc38b849f05e237f4072851f1bf506366fb80e91bd616240098de501fa008401387a9031a0bdc06d80e502be03646fd82bf088210fc6f98dfd1bf21bcc10542f7802637940748deb05e20afc6f9818d1a150bc66fb843b002637940c58dd5010603a46f585890dc106366fb843b01d237ac2c480131bca062c0418dd505721b840afcdf70026379407e8021004e1ea406d80e501b237ec220843f1bfa1ee46fc40e9805a057c0748c691f2637ba074c15f14f600b4178826d04e237b46f980e903190bc671c815f805a057c138816f899e07f20afc15f01ca31a46fd8def04d21db20afc57d1be6057c6fb843b031a37b40b782f11f6d05be6fb80131bca020c0c580fd1baa41242508dfd00ba3ed47e0816f02b506366fb80131bca020c0c580fd1baa41242508dfd00ba3ed47e0874f02df05c40b7415f9bee10ec0098de50316020c02e8dd501fa00bc01687a9057206346f78c6903fa3d447da90b701ae37b47e0874d05f22e646fc835702be0ebc2228dfc844b09ac1378def1bda31a421742118026379401080270f520bdc07d8df3197a0afc6f542019b1a00140f841a79f52366a0c6c269005a1d7a088cdfb1e1e37f2087d04901d30ae41004013821e1be40c680131bde09a46f582671bda06f40748df6821f04346f3818d002637bc1358df304ce37b417c82691bd606f406b8dd5005e409c10885d11605004e6fb80131bd631a40d38da51be204346f3810f0222375401682d1044a08020d3c18d01861d72009cc69065e37f421e81a700be04346f380831baa40648078cbb1f3a1ea46fb858901d21b8400982b9075e127c0a2432f94f631a40d3810d1bce020c6ea87a91bee162437082b90e05069e0c680d7021a379c0c78dfd094e069a0c6cdf7004e00843d4818d01b2377c6f58dd501b60f4468385b51ef236920c6cdf7065e) (q (ReplayFast.packedGroup 6 0x14e0298361081e0e7a1f4c1a11a010f867728eb287a313e42f5845f07930e2420e43c79f2a158a1d7c4ed06ea3eaa1d6d0011ef90eae2768540875314a41e343a58a1633821cac32106b50e4601185ef21250de6099832b052636220ecc1f903b10d6e1498d4c86af18fc59c427584ea197a1a4c4f1211d0cbe2f78d9086470a4c38842f9863611e217bc2f7196a17fc65b42f78bea17e465942f38c7a18fc5f542f18aa2087a169c1e9157109c602b8fec82230b94173827102210b267a887e1061e09c40d0833c858f0bb43b942c38cd61a22160c29516ed0afe14987ba812f010c1bc8587012d0af658888470f950a2619290468507129c7ae428187123e0213fc27f12560c4c494427f86320c544a4427d863a0c6c551426f863a0c5c54b4131888604c2136c63f074909866e983fd1ba1095e6b78e5c84a3094412b8a1e84bf006c016812c84bb030c3ab425b805a00c460f8b4f0741095e69c825106de283212ac125023e2c62129c0570e7509466828d38845b0154028818684570dd45ca4229821640e2113c295192e2b92112ca8b03d201ea111c1e915a508460838168841b013c832420b820e065c0b440eb81d602a602780a884030a6c0a141f799a20ad20fac72b0ce507ce5778ba30c7107c653c8b0e83a7074c2ce85a51419074e50785ab14b9070e2d08a60800b001465481c30b5a169c65341c3995232bc2aa8ca9069106f6018821c837700b400c81ee8373012c79c41b586d20fca0d9c1ed1971044e0928112834f049465c4195864222320c9caef0569064641b8576831b0dd47c84189872a3e220b7c5490b720e420afc1e7024a0ad209fc61b09e62ce209aceab1d1a0be4739413186c22e62089c1e7197103f62f0910481e309e47d140e989e625aa073c50714ed001e0038e2b1c2a088c71340e588be06d205fcc6b0a16320a05cd01b190d02c6314863705c902be06981fe80cf17bc234400b80ce002a047c29b023e32fa03dc5ed0af101ce110802280e311dc561406f86560a4c09982c280db18ac31481291ef60ad4035c36d1a65017618c8d5080b70784854403d83ce04ac15a40358bde008a010c0ef014d004e2f78a7c801f18d431382e2801b103c864400990ee0c9c19588e2800f001c745822b1d01001e11682271cf900166048d23182a306a000c001001a03dc12c8dee800329ec0028deb0002003406187a91be20b2c7e98f36800b00146f7800d07a2369468382831bed00060068583001a036c1e88da500b6001c6f28df30322002480c90370d7a1ac40008deb057e0984100802100d614846fb40018002001c6f28df303220f446d2805b001a036c00486bd0d62030c43980351bd1002600080071bca37cc0048deb057e1ff2004c7a1000337cc0008deb002600f46fa800f010a37b40e780871bf2003405f8e891bd2002415c80071bca00d43588fd71b32127c6fb870b1bfa14cc1124035806a003201ec00d0b06004c0438df9010a37b40068d07007a3ee402e8d3e807b0f446d283c1001a031467586b10eb61edc6ff8d3f1be2162c32c82c70c7227141fb8b868027001c6f28191001a036c1e88da500b61af43588021007a004c6fa405d9bee15f403d403d800e37940c883d11b4a016c00680db0d7a1ac405f80bd001e33ac6f882c705a6002c6f4803581e237da005c1c70d65001607b800c80030ae40038de51be6064400680db07a2369468380f71bde37dc1dd80050002002c3ba8d8c800f003407b8df7000e1ac401e8deb015e127c2c484a7006a37f2003c00f0f5204fc6f7803d1bd602bc24f82b901ce09541e88da5001a10e468385b50a42080400383a90e0100f600787a90a1a04fa01ac4391f7200341e88da5075a0eec683400d801a37da009c03d078216c2006c00f0f52003405c8034801b003c3d4801305721c1403783d11b4a01740068deb04aa162463483e10f52064c6fe86b50365004e03780131bf60f446d2805d18d200346f582550b1203a41f083b71bea37fc03680711aa637e421f808e80e3003c3d4849f026234b2036c00d1bd6004c6fd858907a2369402e825503ea3f0c35887010e9a01bc634800f0f5201b400383af093e05046f28193038637f2037c00f0f5200d601a873d00e210cc21c8df900de37f2038c05d001a37ac12a8c69031901be0098dfb08820f446d2806f07620edc35a828108cd01be02e800d1bd609541e88da518d23de201ac05d001a37ac6f280131bf6095463487a90876063424f84a1198e37f2009c05d001a37ac1e882831b49001602d86bd20320af442686b1206e0014039813303e1003602e8c6907a2369402d800f19d6019c01a80c904a209b41388ded1be602140098dfb086218346fb83bb03e601bc6ff8de9038e1614006857d0b1a181434785d11be237f46fc807d0312097c6fa400d80ba004c6fd8df703e637fc00686e71be1003601a805d002637ec1368ded010a09c46f9825118d20f446d283b100de37a46fb83b1086231a41e88da503e637fc006857d1f8e02c41e88da5007a0f2c6fa400d83e600346ff406f810a016c01d8223037601c435886b70d3a1c64678906b00de09f419185f70d7902c62e982bc80fb0a9c35940358042017401a8dff03e637da01ac05d1bee01f42be8259001b18340068c6907a236942908035000e00f401d86d71bea) (ReplayFast.packedGroup 6 0x2fea2abc6951e0d13463028b23065623c4037872317e61efc2568ef11802345c5fc4445864611144e289dd14260cac2d487231e0a17d43df8ef117f6345c2888c03095a2fd2222c323164620fc57b871b0e92190418a84ff14ea04a44b5836d1a362c92191c557088a2ca45ba897106560c5c19144458c0a11142ab80e905e61c64323873d05261984391832b0f821c947b489690bbe2fbc2688bfc8e7b2dbc68e8b72888b155c3a9873d088a0c5c4b747538aae1dd42ab87490c8e197c3e0876716d6252c5b6833b11c91d2657b83171289155e30282f30ea6155c5f88c0f18362ca45ba8bff0c9a177c149847509ca135423185471831155e3a9855689a313447824719964e2c8c5018a0c8aaf0bcc52e86470cbe1d2438c832b0c8e197c3e0872505e63da42ab8bef17d233b426590228aaf0a4c32382f319da13445fe85f517f5134632f87c10ece3e0c27284d10aae2d6a38ccb6b16e61c645b647498f8214543b38beb17f2139423a8d4f1f062d6c3bc811906da1d243a24a5d85e62c9c5918a0320451d4e3a98c1b0bea30623a9c723138a1f043a98a5d1416298c5f785f517d9298e17987230f82191c18a87670cfa19ec66284751a9e0db415f81190a8e09443e0851515661d26280874894bb2dcc2fa8b708ea714543b3867d0cf62c7c57b8b210ea6331418a84751a9e14041b68a7502321d224e2cc0d0bea302a4b4d05117f103a607489c512d10c8e1798bf1181e306c5948b7517fe25c407485df064528362ef8b5a94072c7c2728b208ef3347c3e082f307f2146c3bc8be91a862f7a3a9cb1f164e1d4c58e47458e8a2ac460649c589e613a45f446d18da22c24368832b16a507560ea821c938740a417549978eee13724b6c47b11c525ae24e86d708fe11f40f381e10065216e42d877516a51dc63ff82b08e0b1b0c3594199833205121fcc7050ee22f8a130c2611b5e0fe42008dac92cf2b540c34949893a11ec263473f8252304a1adc4e721e50c86190873f06b5250e2718f488337066c826493f84921d8c126492b833e3d3a384c70916a60c6454149298f5e3d3a39ec73d16e9242612f82b48b9305a410881bb1971133626685c8835313340d443ed899a0fb21f4c4cd07d1088e2668222832713340c94225899a089212dc4cd04b508a626682289203133458c48e3899a2caa12ac4cd04a907ce26681f2844f133411346b3899a1aca03ec4cd00f922562668e88911b133456c4877899a2a2a07cc4cd01f121362668caa909713345864847899a2cea41bc4cd17ad10de2668436903b133456f42c1899a0b0240bc4cd15dd1f962668adc85431334150445d899a11723e6c4cd21d11ef62668b4e8f7313346c24421899a10823dbc4cd1e11036626680d88067133401947ab899a3b823d4c31b06991e9e0cf82e48f43212c4ab831d15311e3619780248ef313942788be08eeb0c4c18b89568ee317942ec8be48ebf13cc27889668ebb076c7804757859a3b9a3a9c5a90cfa0dd43a686190c3635947e2474f999e186c87943af89e20dd41d786190c3635947c8474d86923f523a5c36d1fb614b23a4c0a5115e061c1ec90d68e8b179c2ec8ab281d31394074472782ae0cec3938f688e7b2dbc2d48b728e5717bc052824c8e372c9c2d48b288e33139481147178c8e1982388c1191ee91c2e1a48d5c8e130c541898a988e0b17842f28c0c8e07013c0288cb8819b2fc40668c0e8e03085428080a50e020d8c1b387aa8e0313346558033060a32b20d6c19702f206b237fc30502d51bee266812515e11be607b8fe28de704140a0426184c236aa373c47306ad1b960f485ed114d1b8e2f28d428dc311cc15f46d78dae0ad236fc129104a18dc7bd46d98c9a0cac19f43c98bd60f222a2c11b0a891b5e31b849c8d8b17b43c644cd903a17d440b4015899a005235cc63710491ade05285ef049d1ad62f688ee875f17941d746b1825235ac7bd469d8bb21dc2335c4e91d35192618a8317127d03ce0798de11afe3b4a237c50b08dd190e02c879881e73cac0798dda822b045462846058c0a1f947d68a608c0b29bc6908a14873b0e841ce85eb0e0d17de04080871c1d174e0418fe88ba3021404080871c41173e13c890e8b933b8424e41a9982206a2030c061087640422dac477176116ce1b38c9684af35bc12b8e05080239822d8c5ef01c916ae193831b0de1168653789c304f2280a2cec4ed1869163664d850b18f5162637f8dbc851b0a344bc84ef1871161e27a84f112d116167038e868b0702140408e1e8a8b13c41ba90630319150631586350b2114a62f084d48a4316842a28a628a3f192428486908a3318f42ef8e9a85ff1c9428a82ff0c423bd2289cf5f09b50be62ef82f88a1f0c84289450d802e393a267c5b90e0d129e1928d9689430c9c7b8411d823a0c94195894288b713bc378428d89da13d44cb40df851a091a05bc0df016d116622c890b0bb2243222cc5df0bae2422222c5a90b5e2dbc18b896c869317941a4433b89ca0cea0e1c5a5038503ce1dc80f2888319d47cb40258aaa009221fc23b1edd0e0627e838087b73efc1ed443d887e335a075c18101d5082e0bc820a887302047aa44218056108221bc2950ea510ce3218894885f10c448042338c9608ca216c67518cd103e33a8ba4880b13b420243fd853e43021f6c0551ee5))) (q (q (ReplayFast.packedGroup 6 0x178487984f1144a0e247f282810a961c22146c58d1422069c1c68ad303ca07b400f87ab09720a3430584af147a1784879428d89c20a342f58572942316342f081a70c822bbc56f90db142243ca577c6410b1a17845778ed915b12bbe2c685e1034e436c50890aa8bc3069c2cd8b1b0bc22bbc0f482809637436c7d090c68b1b249c58d858d163b12e40d3458d9522191c0d38a5909de3ba487987c911ca1a34257858d1ef92c6e3208927146a13cc87988e514c12c661cb89b2962b18ec23c8d1f1dde43cc32389ce82df07b40b74b0f9e4a27ca50dc4e91435284658c8a10961b248427a8a1e954f175c6ee4a918c16275a547c6450c8e2cc251ec6450c8e2cca508cc2309ea25fa2a0c6370c56134c2a049c58fc221ec19e40d98d421f840b18db901b125ee508831906262a424baca8f147924de4ba8936817f02fc2848c72926f27144bd474f926e1d3c4af45738ae612724b0cb1512260c644874939954e24e418c8960954f0c6c18e8aa695eb0c545ae438f82521ac4158837d871e0df440b4ae3855e0adc092881695ab1bec15a4a738df6205c1584a7194e60c641898a7094e72bd418a8a728b3b167450e84ef122d25d627984f112e9237e15782b10376237a484c29912112ace867899492e725cc56a45a7944613d449241a7834e169a491c92309ea28824dec9bd1442274c4fe85e91a2115ce091857293d329944e989bd13d2081c4fe426d86de09b22d7c1e50f55069e0d382fe8b5b17bc3a841a7956616bc0d3860b0b3616b42568ae316190d6e5d6835b17912c364eb8a6b144a233c52184d7149d2bae575897909ce263a575c4f509d230ca571c54915d52ace2cd85ad1f422acc011859b0b5a069c2a48aeb0b5e18ec52c8a2513821b5463f4ab38b5e166c2d681a70a922bac863860b13ae296451289c113da13b46b34aad870a0a643bc45ad8b5e16b45304335866a3c0c6e783bf1bad281658d8dc3077a3aca3a7c31d1549069e2cd8b0f1f42069c50381a70b5e28d20d3cb0f0a922b8c58681a713de2acc305874f135e272450284f11a211d3e32e860b003e166c580870985de20720d3cb0d15c619745598b0f0a92182c00f859b185a1c1c1b686810bd6069c384874f09e22e745568be5163a081c5b441a7983e32e414b81a70e361312586c60b15c62acc4d789c9122a191c5864ae3961e182c2cd85af15c628044e089d7164f3444592c4e5149d2c8e27884e518652c86590831306322a52590caab062a2d9258fc4f309ca263a571c5d51dba1c1a55ac023193e2f3c5a08ae3040e2e3a559cab3182e177455a4ab38bae178c5594b1989e613c44bc4b15863a0c6c4d64b0f8cba1812547c31306322a3a103c20705f92c3618e8ed8960724042c84a778ad229da580c3831fc92bde126824901da02a2558cd3f15612bc6084812c95df22ac2d18a9695db00cc43b8c1095cb0c6418989aa91572b9445545e18bc2168c6e08a6a8bc3178465885db18892a0e1c28a8295d70e4c7f24ae58bae178c5754ae1921a177446d45e18bae17846214adf924e168c4914add8582131256cca310b4628d256aca1709ea2462557c5ed155d2b0e5618a0095a7007c2cd85770322298e2a58a629587168c4fe460b8c16083c2fa85a314c92ac60ff826904912a6654c85a314aa13ac5184a999ae2296254bcedf138122ae65885dd15d9169e2d3865d1155169e2d785a714cd2a3618a89ac951719742614333866615da541c5490732252a305c59b1f66182a53ec9e1062a26ca111c779044529ee08381468e631de424e45738b36343400f85730c6618b4313873092d325a40084a77892a18e253ac7b70a960b02531c54d0ef129760a082e494933d4c084493786320c6c49b4a3d954a0c545af4a11954e0c545b04a0d863635e23f1cf53157909fe13f87e3062e0c745404a03806200740f749c589ea30824b8c4e509e2286a4b4c0bb07b5252e3d5888c866700e41eb433186620ccc06c494586322a32210c01d084123d60cf86a091e70a54166908102811de609587788f4f0a743d381468fc70c6c13f473187da1272305c7e30cba182c25986048c1719743f1860b0b52181452c84af146a190430585a90e6223c62848a4e91cb176453547e38c1616a432e86050fc6239425c8a3491cb182c2d48a01052a290c77782bd13da2b8452748e38a223bb241fcc1313d91f8e30585a91486182c2d48a591dde1f2434687539992293a305c65d0c0a1d4c259860a8ef3048c019460b94c228f432e86050ea627ec777860b097228ba305c60b13ce0a743bc47d78bea297a3bccae114911d7e14e875f028d182e18983250c151d4e3a98a528ebf067c17547538c1219743028753095e1d7c62e477583f233723afc6410e62142464747538c1231ec3a98eef17261efc778828917a51d4e14e88f502a21f5c64746099492138c32085090c123d1a305cb110f961a9430583448e930414173473d8636167a38dc229214d1c6624088e285ff0bfc50946ad820e04b22c3c75f0b0e2f7a17fc5f51421027e04f839e82af0c5c1958d170a12055c17f87e289a30c546a844cb82663622222c5091d590c8e09985110d5901be50a860513920c8c4ee8445099623cc195872300de1efc5fb8ef1095a301468b8bfc8997191c26885df0cbe19843e0872506563c142fa8f870996) (ReplayFast.packedGroup 6 0xc4c46a874d16f9127e17784ff159204a41c781b91252171c1d5cdc51cae05247214195949619740a686470cbe1f043ce87910f7e0bbc1d584850046065457285471e0234943ed871703b601143328c7105222b8c2da8463069e127c00a89e087571974323865f0f921a345388a6114a628bc27583ab159614b450f89e7088e140405288eb022631b469d801303c220da538c65f0f821e743c8865d0bb23c0429581db183a23ac879831313c21d344ef4a4b8cba053432382ef0cbe1f043ce87910cba27ec4fc8f0103b62b2447589f3147a276c275852b09a313444d64127870a205a090c127024221da103c8bb040e22e226bcf851ea21f820cac14d0046135c0ca89e68d3b34ec41b80128c872b2409486430d6116d677487bf0e3a1f0439286470bb21a7438b84630b6a3c7c4f04a4989de2d6a51ec9f30e9a27c2514c11b13492846524812c8e971d2c5c8471b98b2332c62a42fd8bba175c55542c58046191c0a68ab50e3625442ee819515290afe2eb85db1759082618983191509040e54d831516a9005677487bf0e3a1f0439286470c760a4c5a282fd04120afc1628103002903d607a83b71b8914ae2ec852a909720e42f6884a8c130adc709811906da1822425c5750c6a212a295c52b0a8e346c4e5c1db06da1c52425cf45109526f65c480cb13791c7e38f90c7171226f65318f2292eb0c6c822495f9b02089403d86350079088e41c85ed1a1a33342bd8399044510de317843686430c4c190478d8a021e3212dc02904b51ef64ac87bc8dc31b842d7cd590b5d256e2dc90fc871f35641c746ff83421bfa4acc54b160117de04185f6870311f41c040b38d02093c059824c8457179411546118626065209fc611027d25462758660925b0a5449644378c6610da12dc01b04b5089641c8224903b207457147158e561c5445749419d623ad41d98eb88e83015c3a048e5953e0c744ad474b862619f433d814d171a23941d78cc50e962dea3f2c14d075b2f344b18bbf0a160eb2370cd590fc91a764a0865f0f7e1c743e08a7104fe19f431d8d1b0a56151c1b681db0dbe2544370831516ae1a745ac46e18c7616d454f86e11501254613f89411a360db429581db0dbe151c32f87bf0e3a1f04538867d0c760c6418985b515121a762398d630d39253e4a68aa9062a2d8a4a6c31906262a4a497c92f12b20c7454d492f86320c6c497493b92762aa418e896292770c6418d893a9283191432390e706262bf2472cb8106262eda407c80f16aa0c5c4ac481990322d8c18b896291ab2e0c1898bb890330c6c1898950901f0c6c189894c901b0074051805719091e4e7618dcd076e3afa0c4c637055206223b8c14900110e8e02b83a2891318e437784991a6901ae03586b088c718ec2a38d1b0912118a38dcbb9165e3194566820717050df66ac86df06fa2092384c435052e304c091896c8dcb076c15690ad0ac504c6008813109551a1e31b818987020a643bc8189102d16d654e8a87158a0e5446a45a38b6a2eba2cdc4e909ea30c2199d0cf156613d461b41df9ae626d20d3c919063a26ca0a6c1df0c16166c32e82ef0dca05344b0860b0cba0bbc0ef81a7003e166c2d18b21052e23ac6098f45103a047c43b833315860c644e0433396020dfc19945a38cba182c0d3814d12c20bbc0ef867d003e166c2d18687052e23ac6098f45103a047c43b837f160226f4199ceeb06660daa343cae5151a276a08ac6870d0218e408481148c1319f45a6459d92fe0c6c5dc4573821e0c220efc65d029a15cc30581df0c12190433e81a70b3612e41778a351eca1f043b3859d1486339408c87708b3b182c2b98641029a19740d38a010636249c7b287c10632077c548801f0e3616740128ae68b3b044c14b86750b391826384860915210a36146894f06362d7a384c60914b21c24527471b8c8e166c31d89ed095e28d45278475057e150c82c46098b521824529459d85de199415881e10b391c263238f650f921a3466546dda0e618e22f0c0231641167612a871a89af008c4ba428d86260c5c4af414d8c160a340a685a313a6182c0d3814d051a16742d184d70bc212e486d89cd139613c42598b14866715245d383328bc316740d3814d0b46135c146860b0c7627444e990db0f26272a146c28d0b3b05342b9c5a90fad0a362f081a70ae612bc1c690db029a168c26b828d003e16bc2ce860b162917860d3857321b60a3460e81a7029a168c26b88188ae705342d181a709ae0a3452a8647003e15cc879838d09de16bc56f44d78bae299486d8aa6851b17840d384b9029a069c40c828d21b612cc4b88a29118628cc50b84d714550a362d18ad909ca292a0a6c1a70c1605342578a3d0e120a340a684ff034e007c09486dd187e12141c3896a8dbb1b7452c90f309c6293a384c01f051a05340d3838d0b5f04a436f8f7b03da16ba36ecb1d02990a0645987db116105361468281146a2a44323814d14b213ac77486dd21e6175424288e5014a250423a8c8e829b069c0a684b314851b765488647187e203c512414d919e2a440d38ee90f921b743e087670cba077c305859b08e604cc3ff870908be0bbc1588119091e3f240a64709987e203451242818c82069c14090db0bc243cc2c6ca2509e228d2140c28115b115ce54c90f285032a44323828d034e182c00f859b0cba)) (q (ReplayFast.packedGroup 6 0x5ac08b471b8e3629ba441c3c107763a621ffc3ff1106391a343c3c10d0d23d62ec85d714c1114601783a0889723d42258451144923d652c844d143923ae2bb81910a9a152c37d48d998362f9c2278c0691ab13fc280839a8e3b1c74468466b924e18ec527866b13d90c8e31b847d0ef20ad2149c32b05260c8a40bc53d01e51c9e23480f2833f067c1704581902e1c9a1b5c62906d515fe2c0857f1d09233675c8eb1080238c23abc75711e9230e02b8af09177015c1d0486d84760c3a426c90d0bc62362408c8fd0a22240a403cabf07411f96017801d02591b7608c82a90db91eee2328d6d06a90cd66da83b31b6d03ce19a80f28f2b015c02c82b68f0b126c15a474b87d60f941d983e68c87190c3a583c5077e36fa3a5cdc507823ac236dca050e950f861f086db1dfe370a3a5cdc51d720eec75a40b9a03602e23a0c6350a9e1544393c77905611c764ec813314890f7651383dd14a11c6e2d28a688e2f1d9c6b947098896312205ccc750a2202e236dce7f076636fa358c2af0562015478a4697862e1c9a343c3b71cf1191e02b8271005e04b2321ceb91b860f0c75746119c2607a43a082b68c1f1a5c0a7460998ae13a44bf40ef9e46032c1c984fd0bd6322c6428051099a3f7405380c501de2e647a545e1923a139448c45a399f22404446455b8d6e35ec69d80130392023402c8361112a213481f413f827e1982295c08d01123522275c7910ece156c30f849089a30234044824c83ef353c7c1811906da07da231c4f308c5127e2a38d1b13963c02162c2c5062625121e7c0c31c81011e02383cf049d118e272895c87571b6c2d1439583c2064a1adc30f10f608421aac9590f6e1ef2169c5eb0b2e3e02162caf515450a460f4838d12bd01ae32e88ea802b00544ea8015119a00540358291127641141aa4291802a01ac148814d0c8e197c3e586a51d6e2492148c06b029a191c32f87c10ece005432e82ef12c60b1440c8b6305222edc279811b09260db47098bd10c1e2f62148c8690cba0b4c1488bd085a70534323865f0f82258c31d8bd90bbe19ac5e342c5802a0534323865f0f8201ac4b18767058a2edc19d8bc6858b00540a686470cbe1f04035865d05de3ccc0f48bd103ce076c60986750f222f646738bd50e121e1477d87e51cae12e42e3406b802a0d5403582d3129a0534323865f0f961a9416242d38cba0bbc03582fd0c8e0054609811914661f0c52642c5937e29ac4f582791a1d01ae1aa814d0c8e197c3e586a50f821d9c39280150cba0bbc03585ed107201140f482d31c2620747998fb102320db41c18b8116f613c4249406b802a0d6c0358a33058a0e3e52f85df14d50b16323814d0cc21394526406b802a0534323865f0f821e4432e82ef1ab20b1461f806a86b700541aa814d0c8e197c3e087910cba0bbc33d806b071e297c32e82ef002a28cc05285ef062619f433d87c90d1a1f043c8814d198a360c1b682ff01ca1d2c7998c1303b604641ad855c871f19741778015029a191c32f87c10f2219ec0358a5f029a0054323865f071e1f02035c14d00d6297a1c7ca330692288a1adc7c90d1a1f043b380150c3e123438d4355802a27fa17ec0450c850b1609486870f2901ae0358ac8802b00542fa89d6802b17d400a42bf902e0aba00aca01002a0534323865f0f961a9468c89c0832b15244084015832a005432e82ef058a197415f42c583d20b4c3a08e12857f20e4148c1e905a6384c55682ae832b17d446785f50522065415f8a3513822a5c59342bf8522065400a814d0c8e197c3e586a50f821d9c392865d05de17b441c81e905a6384c40e8f331f6204641b6838317062c8c2494291829a00540ca8291057e191c500865d05de201c4f989ad103a00bc00e82fd09663ce403b82c50e320a5c4ed89f7062a13947ec42fd8cba0bbc0a189f50266131472b85b9058b17cc4fe42bf8bea197400a81950c8e0bbc5dc886d03d2384c40e860907060afc1ad4291832a0bf400a829100460b1432e8a8b0992256c2f989e8858b178416242fd832a00540a686470522008c17e835486ff06e48198ab886ab27e44f989ad13b60c544a842918cba0bbc41c8e13103a0dfc26442078d6e1be43954195802a197417780458d6235641c2881c802b011400a89fb0bea25d44cf40458bea0534323865f0f821e4478081db0cba0bbc5008f330c2227b200ac5f5008a0054268814d0c8e197c3e087670cba31740ca82bd172506561778c130232353c6474045829a191c32f87c10f221974177849f032a1974177814d159204a41c784ad0372171c0cc83aa802b13440a686470cbe1f043ce87910cba0bbc78081db159223ac00a80450a56081a022c64711861d344604015829a1344323865f0f821e4478081db0cba0bbc56488eb055e0a442fa85d90c8e197c3e0879d002a43cc590852b09d50056323865f0f821e44692863b0a8e1eec1aa8f01008a1e743ed87bf0e3a118c5c18395002913464fd814d0c8e197c3e087911e02076c32e82ef159223ac15782910cbe1f043c88d2506da3c040ed85470bb21e743df8a3d13e6276c38a846309a106560ca81b08b6b0934820824e832b0534323865f0f821e4432e82ef1496065422c849f0cba232446388c31e0225440ed831311d622ea24fcac903b63c0446441958cba053424f819489d7) (ReplayFast.packedGroup 6 0x2222093c5f9035d02ce04c806b0cba257c03d86110c5a02cc34a85031cbd02ce04c806b1c26053439187c10ece19744af807b0a9225cc054854d0c6a0ad408c85ed156215ec2cb86270c6602cc18f82cd1e0a141403284ab154212340fb903b0cc502ce17584b30ead02a632e809900d6257c03d86270a9218d42a6862d0bda2ac415a861101520f3c05982eb020a04b40278aaf14220932054c7ad20d2059a035c65d06da02640a68ab9023202a433a82971e6601ac0b781270a921c8c3e0876700ca3e0c24984f3131e17e44c6416f9072088c4d1849907f9049e33a80570d5a30bc46140a98cba026455c80570bda02a431686350c4e152443b854d04460414083801515620f3c17580b39f7a2ed43a181c48153197404c8ab910722c5c0b785b9206602cc4de8127093200548648cf7002202ec7de80a907b502ce55c86111212350432c8a1d0166334c0088bb5017607120b7c099162e19741e585c4813305bc370865d029a026421a82971e6632e41cb81b70af217542f586650e461f043b3867712e204646a7867516b61b74672865b159d06de32e816f013206dc1b68cb902320a5c33a86e1029a199467b84710d5619da0dbc36d02de026465c8119086a0e5c33a865d029a15d40db87230f821d9c14584931a9e123c278847108e62cfc613428b82de1b8403241b780d602660b786e1029a0d942a48015052a1dcc32c82b5013215e434085eb0e461f043b3867712e21b7204cc36d02de005414a82b5023e04641b282871e8a1b840a6855505a611c467b8681099e40cc14583df06ba2eec006883707ee0d0c0db809885a71aac53e82d286cb19741b2816f0dc205341fa85010bd615d4212839687eb01944b890c706d62d6a1cbc6350a96153456a436586ca0e241b6816f002a0a5415a81190dc2053439187c10ece0e5c25983f486cb0054143816f052a0ad408f865d0b8a1d340b786e10cba171400a8295056a053481982fb1a6a0d9460884c487eb0194249848f09e211cc50c4397983a124c518843313c10b4e35589f31366237451a83970d4d05be38f8549002a1964216829505a605bc26742d3802a1c7c216829505a619d467b890907e90b4e216814d0cba172c16985dc8b970db4216814d0c321c8c3e087670b9604642f084928e3f10b400a82950e3e276465c45dd84fe25cc2ee8b5a8e3f10b40a6871e8e9b28143de471f84fe18ec39187c10e3e23ec28d471f952e17e4455461993e623744fe442d802a0a5421686190cb215242bc86811abd18664de814d0e3e1d345ad89390bfe24ea216c42d093632e2216c015071a314c4de82950cba1fa432c854921920a2c21645dd84fe177430c8d968fd3053413f89bd0e3e2d6c3a6c9230bfe169a30cc7e90bd2277c19289f0885b122455c428b80220a2c21645458a8a18643a6416f82de1a0457882b482af261c5c28157166916ce08f829503c21bec35985b3115d213657085d71099289e0dd88f593d6259c02880aa8bbb26b42ee89fe8aa71bbc2a942758c8a09d21c7c8f5071d2816046801f011228121e7c5ed04be0f3c57b8a11976a099c72043cf84be2abc50880a9176a0f3a50ec5eb0a92230c2bc4a118492091c2f6804f1421037e0468089017a032406f4a05800e364a2bac5eb140a15d2148c6ef0521116e18d845a940b3fe42e245c9852e172485d43f5a17608641fa45c9843217224fec1a71b2e27ca2a9cf2d0aa527ae1168c5091030e5401944339366285c2198a3487470e8c4fd40458dc201142d782a714ed143e189850e874727c44fc83af13e50a461d188810569088e0f482910b8a088a308c2ef0c2127a62f28c2293cf00f415781e10b0110ce18a843292db13dc64545e18bc213a42798a2a928331bc62b8d73131d220e095896c866b24046af4273967a220c19a40f59d6a3ac407a8940812309cc0484079817a01e21b7c63f176503361b780cc93b3097c4cf4877907221da4d2c2a909110086642804f0042029c20e80c51b29268e1c2877893431bbc7b54933809e04b20cfc19f028d24c63058b5a91f723ec03284f30bea17e44d048fb80ca13cc4d285ff1345182658f860891b7236c27984e9158d236e49884e51265222647f8aa111f50e661cc88da90c3218444449d59c9636c20ebc35b03ae267e85d8219042121ee1c38e9e8433034c10c887a92ff1ebc66c81a5028d25ee27890948fbb3edc2c943ff814a0dec2d842618fba271212bc3ff04c2052412b493d8936191a46bcdcd1d7e0f047634793933e2bcc2ef8ae8876b1e4c1da8dc7077a3aea1dac3c3076a37221ccc97f0bbe235a093c399024d17ce2f9832b064e2d522f9caf9064a2c2a2a7c5df0bce24f205fc3c3078a3af2055c9670156030419c40b9817217e405f436b9642253c2f9897a8413153c1b5858e8207082408141f183e20cac53c8b58905b20b41e28de31bb1272e6e68ec707763b0a1b7c9cb06de317a1b9ca37064a0c9c57d436f86de0dcc62049cb86e20dcc61248d99876236247cc63d0c7e23e246dc97f11b5267e2f185e7195d25fe2f185e7121525d63188955837240cc15a491d95c607840f38a728b13162472a46498b8e2472137c64904de25524adc56f0b85256620d89668d3f11ec34f4951997e07a431a8b16929b126c6a043dd87ba29b24a2c059100d247630282fa82d7)))) (q (q (q (ReplayFast.packedGroup 6 0x11400385c101fa06e473d80f3043314f410c436b89fe25aa135d08918b5074e06b806681fb39ec1f186df01f9070e4d785c1142627244f78a0903a609e46a34045800e0bbc0e1804500b20a9c13586690e7509ae02282a70386016400385c105de0dac0f087ab04d50dae1778059022b07bc0e6866f0cd212540fa4045800e39ec03d81c318a6170449e804502290a7e3498ef8822b32e408a81b0803300642284115866e14f44ea8115139509ae334855284c30c2413589c483870f8c00380451cf603f62e08817098102b631e877a80fb1e843a28915140e1244504407b8386074c533404582d20bba003c00705de02b4338866f0cd20a7c7b18045183e3d0c03e8397134a32e473d806506d6083c03d847301fa133a10cc155204902b600382ef0ce219bc08e8951000e0bbc337811d0cd205a426080ad03da0a9c2e5878a815b0db465c8065015a083c239807a82d312ec0d8411d893625342e584c0822b0474004811b06e503be10c8169217502b6032827f085a083c66784f30bea249203dc5f51481001e177800700f602b42d786710cde19a4260859d11d63d8c47784fb03da0a9c2b3811511ea098406180d708d2173a056c00705de19c42ce8e7b01e602b429e84c0815b12ec0778464800f0bbc15680070ce223aa003c2ad20660aa417786710af615dc7c085ed0a9a02b4143820f03ae087419b8e7b076a226444e85a5000d173e0798e7a8b9717ac77b4321864222fa03dccbf03d218d403d459da06606e46298190864327244f789dd064228222bac5cf124d04467ba805503ca0444160454b937609e45304545919e22e413c88bc8a4307a43b940af852a19540578f75024605043b94503842a051a07ec4f101f913ae12686f9049d133e2fc8a20854334fc5b38308822318cc316854b0cb60a8408880328927124c66544a5832e316a249cf671a9d124627986e6891f19543498672890f3d5c6a7446f905a2cda230cf7d134d0a36146835c885b2a5c2f185d7137d108e41b8422818f12c432a80c6815f0a542168f75015e07843b94433886628b42728a468867138c311442d852a10b417182b3037605065bc87b31a560b940698140885b0a543b98f75024a047c05a8b7885c7097c057c0af16ce1d245bc40af85ca0b8c05786f2884b177c2f389c08753231c46288cb117e0ea446042d9894a0b62207c02d003200bc55e894b09810fd66ce83f2879f2bfc42343a986e20ea429043cb91b2328c3848c1a875b02240458501030d0e964f98d4f13ed0e5614e85a28547085415140c7852a009c0638ff714b90b5e32c8295125a1ac4085907b05ca162c7fa82d68717028c1c585b086ef1ecc173400f9fee162c0074353823e1a721a4c1f916f10a3e28080a11fe1026e230809a851b103c1ef426387b241fa0dbcd4f149d05de017826282df023c0db8a1f012305bc04781b7012219f414682970c82053432f817706362604038898a82ef0534320865f052e2ef40388bc482df023c0db8b0d02ee06dc0478b0d011e06dc048816f151e43ca0bbc60b02de2d6a048c28f012205dc04781b7002a0d2414a814d056a36045ad828d063619d421a899d110617fc4cd4177836e023c49b8091029a0a3c5ad831b1241024600a8295029a0a3c0db808f0cf6175433c85db187a267439182b50f821f2c08c86c70d4a1ea40488176869312b44c9428f811e27ec0dbc1b7072a0f2c18d83a4836f00541ca83cf069206dc14a83f5090e0c6c33e860b0c821c8c1a983b109720eb42fa8d1b06ee2614038828f13110eb6320898308de26521a9c015072a182c391834906361f043c889250bea1cd44b741b7872a06dc1a4c0150c160e541e78425075a0a541a4848707ea0d4c1d8867d0c821c8c2fa8d1b06ee2f04038828f178510961a984b906910fd61ca88190bea254a1e7c3cf07b712b40d843cf872a0f3c0dbc31b002a0a5415a81190c160f6c0db83d087b71c2c4be43cf86a612bc1a4c395002a182c39187c1079e0d241e8c5f50b3906de1ba81b70c36346a1e7cbb712c615144764353802a182c4ff864f06e227ba147c7bf1de21f043ce850b00e2411c84f8353063e0a3c3e943a786ea12421cac16f002a0e5430583a716b50f2e5d585f517590e961d28976874f286c48b43a58bea25e21cac015072a169c2fa8aea872b1794498436589ea3b52169c11909d50a9600d83948447069411141478aa2051a14fc1e910950a2e272875884c700ac38c422b89d2265a112c2a514f5088e4798ee683ef023438041f18316174a0ecc64b074906de278822a835f01c46264193805e047c0c9416f811e30fa09dc3750ac5044609d811082cf035c39041218c6604847bd4147853e0762093cd13043902e65dd8010816707c436883a7113902767528ea7077636f204cc2631f4d023e04c8015052a1dcc0358f4510720e5c03d808f10961b84103809d0b72196460f878b106e02a600882cb0b31027604c806b002a1dcc41c839700f63cbc425406b81520264035807b0a9a18d42f685491562197431386331c26257c0a68611013a02cc18f82cd1e0a02e428284aa8167270c0a3409d813201ac0a687230f821d9c059865d107201ec31a82b512be184405481190bda15ec2cb85490c4e18cc2d883d1009e0274112810514f60cc42218065095607dc09389410c12) (ReplayFast.packedGroup 6 0xbda030c2971e660154066806100c61ab47e6406380c2033479980630392015414b84350cea1604071817701ea07a44cf40f5852e25fc2e386051cae005438e40e380c2005417b4061819a3ccc03181c900aa0a5c21a80610d6204140b6858080c33ccc03181c900aa018407b849b052e018483d85c51e66018c0e480cd133e07a430280f51cf501860668f3300c6072402a903300be0a5c21a8675054215f432c842105ca1de437f82d715e21524302843f0e763a4c6e28e311cae3ac475a80f51ce60964071808106a2062c03040cd9e66018c0e48055086a04a408f8a73019a05b408740f7852e10d433a80f682db3ccc0e48297086a19d40b6819f158229d432d85c50c0a1acc07a824d141d067e14b8223033d05b614b867505420b6c16f8ac10f4d043e79981c900aa0a5c21a867501ee0a8456084c481ef35d406dc1a90989033614b8c9880c70a5c105830e80bf0a5c21a8063050e422411780f718263ccc08c8055048208dc0f481e106120c3c0b685c70c0a0cc408380fb1c62036c0198eb9069e043c10881711d9e0e6c75888cd0c86033402f905b17c1043e6098297061e041c79981e100aa1a741ad40f7845e422414b843505de03dc198857281f708bc84480fb0eda043c85242f3863a0bca18bc5b71f410c461768655052a314c03b87950e750c0e19b81f283e307c425e88d081230fdc04841f1895e07c447f86450606053432f87c90d1a0c4486888b686230c4400a829d095e07c447f8303097213fc09490ef0d9a2412188c4af03e223fc322831712160c44582431781da0c5a188c791062e07c400a860b121a0c44780431783e2239c18188b7062e0c8400a860b08b22922190c1f111ce22dc18b830309de12bc47f8645029a198404781e91099066e1c384fd097212bc1be8129016a06ec7c4892b1e9a2f740cd431183b60df2181c1f10972241a0f8c4b9118e12bc0f885f511f909d61fe877883e319040a6865f0bfa17d43e08515002a0ae4481894320de141c23b844908a607c413a42f389ea17a423c424d8afe161211ccefb0e5e3e22107c9cb06423b041de8dca83c7078c107421b911a134a0f1c5f90bea29920c7cc950a12327a05dc305176902de209846709ee0e6a04cc12d00aa3cca04bc5230361017e2008096808f18f42ef84d4808719d42ab40418bde155a006c2ed1e3601da001c62d000607a458b40038d0619d410383f70bda08840068fb70006078c11b856f04762ed42138f99088e0f4c1f3900b07ca0d041ef83430876010c1fd80b6800719d40068fb7040e3f7c69786310c5a189431783f70bda088410d83890706011c1a0835d06be017c11c824f068602ec020840900060fac0c78098847319d47db835f00be088420b823907d60f7c306842f1a8a293a006c62d1aae081c2f681e9049a33cc0e2800d0175081e0f48206855319d48188f7e854f13fc094896a853f044c14b816518da21b40c9426188ba004a124c64d06561112121c50711a508b63eb8a60843715e4340863882db0a5c13040ab815605b2106c495074107d625888e1000e1cfa0e9c1e9011d0736176800683870b8c7ba40798a9627ea00bc01700f106962db8b168313069437941618cea1d1c1ca412b8046086a08ac60b1da903f60ed8ab881db0e342d740e98bd63fe205fc337002101f6028871303dd01161818cfe800f0bbc00380450c5a19c480e404585de001c80f804505de01f400380bf0ce203a433883110ca203b402c81c303de02d40e6859481db3dec319866f022903a63ff8824817f001c074872d01da130419b82ef000e194407482a71a2a1cb40dc804500fa1a4c08a86330a7a04ac07e89c7017d04ae0a18161028903f631984fb0ca203f414f870f045a05444e489ef0a1e277207ec6d1066e03f208ec243050d03a60228007056a1cb43ff40bf91ae02fc6e583bf1b8d01f61778671000e19bc03e81150a9205a407441158ca23bac0fa40e980fa0a9c17780070ca2345400382ef0ce219bc03e80e901db135c2c940e981d206e40c440e98982216c17980e90da203b408a407d80fa001c177867104ba1502076c53710361bc2059c5b5049203b43a1407d856a0116177800705520ab402286710ca201f40598eeb0c7102ce31982550192134a03ec595072e0952022c2ad05de0ea415682a905de001c32886710cde02cc0228d8102560cd2022c93d20662424260804500fa047429c81d3053e17240c441d39eda08342f882470fba084466c411da06603ca03ec0f300fa14e2059c2ad023a30b203ec2870eda03ec0e9404589820464022829f00f901162c382f307f20112003c0070c62255433a8337065a02cc1f3400785de001c1da8311055a0ea21dac7fb000d0ea63388397916a2812190c3c5077237220c4c337138e0ed208acb0911d22d4c5cf89570d2e2e8207ec8bf1392282412881331cb1011648a89c90b5627ba003c00705de170402280fd031201640e18115100d070e15381e10cde19a440187048313011400380fd05de070c19082b50536050c0c44373894a061a0c4c5c118a60c8415a829b197201ec46a866f0d120dcc2608189089611946f08e6313aa05241d488c886e7235425d895907350c8615481290cd2094a0e1c1c319720c820e1c8d505de0aa477d812904a60e6c3338cdb1006367c0e188be81fb)) (q (ReplayFast.packedGroup 6 0x1a3485a81590a4d022e00a860b0bca02440ed84f5022a09fc13e831b0c82038c1d786c10f92069c2a1868d216a4344472406f87ee1d3c4c9806f154a01e41fb863b069a1ccc61e851a80df17a41fb89930e9e42aa026c675017d00de1ed801708f613fc01b8129095a013432b892915b612aa026c4b1002e0bbc01b84ff0252061c05284af08f63dec1e684ad096211942e286db05fd00de094847b1ef613fc25884ad002e1ebc04584af05de005403780370cea058c026809d073e027c8518373048e055437587cf0a3a0f2c568409d895a13fc23d85ef014a0f3c1b981a4806f005c00a84ff09620bbc256833712ca35f402680370bde02941b98c891fc235ea026c4b1095a1a543624037802e0cdc25882ef08f63dec0b884af04420e7c04f804d1c5a162401b8dbc80df12c400a82ef095a11ec7bd801d07020e140aa8c890dd6065c79c833d031a0274037418d89621f7a098c0330f9a3e92049cc81031a00ca00bc4af002e093c0f484b1052a196c23d824d0aa6001600285c303720bea00bc24f03ce024c00b81310b59005e23d8295012633e432d824f1e5a07a425884ad073e0a7c24e812307da3cc405e846707da005c15685c704810a7e27f83da826312c425686948127093c0f484b108f61a0c0dc80770262024c156849c8263093c23d8683037201dc09882ad05963e2c24e41318c5a196c2cc40938c5a196c062809300ee0a7c16582d102610a7e2e38594813f027c7bd424f852a093c15a425981e60bfa127c49b049b12b40f5c20d036107a614a8cbf052a07ac6c785ed03d2134453141eb895e18b40f58295049a000c79c8cbf01d625a2126c0030bda07a45dd42418c860bfa09ac4b30361023600f8089011a022c09a8d771051072e2548b96831b072c0e490551e8104fe0c6861f027d08de2b78d14846b1054232409d92ca0272083cc5509d225f204cc1070f3605e404c422583d20aba111c4b1097a0732108c63d06dd08366ac82a6841718f437a41d787be000c14341b78bca1e44278837505a60f1a0d9c1f1098d06960f0824e834307a4163419f8bea01b20bbc2ed015d033634284ea80db2804030806d13ad01860668a6f140205dc52184b1019a29bc17680611ee9044608885490581064e10c83e080c3046451a806114b2124c527417782ee249c527806114b20c6c66487870f1e1454352906f1b0e0d1c0a887b113d905de0308a59019a29bc17688e11eea28d4219811919ca1d9c3c38752819b28040308a5900da275c07187c90d1a332c527406180c203320b6c027053d05761b1820c80f70ec403d413f89e20e9a097c0270325036618c80d8821f13943bf410d8aa21dd2085c549034903be0c5815c81b700a415240458342011206cc5e3046901ae21a80d880c3233c5008061124e01ac06d84b513da290c5a384bb0e661c5c51a40db853a018432a82ed1eea12d425d848f05ae0b8a030ca0100c2036c51a88cf0216275c0778a6f096a290c3258473021a1d94778876f149e144434884a3063e0c9409780b119c642844f6410d80c2280406d8a35119e042c4eb8711036d03be03080db146a233c500810b13ae1c4482d8a4e81b7018450088cf02163b3c4eb406180c203364eb8a0100db042c467406180da018451a82ed14de2c943058a0113820c642168b5a80db0bb453781d305da29bc3058061146a2984036870b144901b653082ed14de182c3208b110f821e443ce8a6b071e127a030c2ed00c2207c537860b03a62984094836b0c820db468d8a6a80c313ec500881f13820a1c1768295095a04a453788cf104a290c3058eef0f821e4403680ed03da07942d7896d07c600cc06d856f220e0434066806080db076c5378a61084a3f9c2ae806d14ce150c25c85c70b1d01ae537892700d628d408d8b110f82043c1c7873d140101ae537892700d604fc00a860b01c61f2434680ef1486434452c8a010636129c4f684b900b903be537806b0c82249c1c784ad1402283452c406b94de2c440e989c100d607940f6863b124e207c3e08d1f05e6289427e839301b6133401782ab1dba03bc335413f924e298400a860b01c628043e0831b0f22129c4f68cb903b63c04535410f924e13cc0e9814d0daa10b409f410b8216043c52c410b8216290c0b684ad146905b6527810b14860ae425a8a6f05de416c08c8acb107d043e47883270c9a128433e833e8217293c23b8511156d03de33982ed097e12d400340e38c161c8a06dc39309fa1eac39840cd844216843918d1f04f20c6431d90c7144a350c52740619ca636ec0a48e3e80bf017465c85c703ca06cc21a829705620bbc33a85c519ee1eac2b280da80bb0184156805d0b8e023c53785f514d9017603082ef03c61964156805f052e10d433a805d20ae0ff467b86390ef21bec45d860503ae033407a859305960892066c2970cea09441fa816f07ba3b3202ec06105de078c32c82ad086a18cc066860500ba437419140cd821618cc14b84350cea30b41aa848880bb0464071810b00c20bbc0f18659055a40cc02f8297086a19d412980cd00ba140c07a825107ea3b3426283dd15821bec0b740f58bde1adc499824e80bb01742d040cd9b76033474e40e39416285482d8a06819b0edc750405d80f22c443e08767074a033413c805d149e139451a40cd936e353c4d94063811e) (ReplayFast.packedGroup 6 0x1734041808709d21f4426e861509762164443831b0bae1352023c8210106021c023810b0bea227c25d87d1110d042e04180f9810e226c3e884df110a12b444740479eb603e402385f50501011e433889b115a0c6c2748047116503e63c086a31eb620843498001022a020c04285ed01f2219c44d88b30636330427488511b22172c27b887d110a18fc29440f9904217fc07c40c180021fd42fa87f680d70004041808700d61fbc3f884db01821df43f68601104200040d087f30fb61fd2035c083010e01ac18d885f09b61df4300886710421f6c2ff886501f30c5c40a406b89de020c043808100d6217c3bb84da80d713bc4108083010e02144f186e90c063d6c39c84db00d6068444b8d55113501ae035834681ab020c0428855198221aa022c08301020c6c27a817480032084000804481830c9c041808709b6187468b406b864e2102022c0450046030417680c100d6020c04380811c5e042c73840c180d601140438081010a0cdc06080d5104e20ec1938e8f1c66215413c8e9504ce41d206ac04500d6030419b8083010e02041928e7502f638ca060c083010e20ac4228863107a0c547c387290d16136c42f406b808a020c042806b1056209c66087250e662d1a035c06b10aa17d4428406b80d6020c042831506021c9439980c0819b020404288b301b2219a060c34710d617d4433406b818201ac07c80cd01aa042e0bf80ce819b03e406680d481f30c9c84340d5907a0c9441d40cd810202141768e1881830564035407f8bf201b2035c04500d604ac10e80d7205d01ae04280830872011421e82871cda065c73240458182042c02285f70102021c0428e2100d601fc7198fbd07d101fe04380450102042c03f8198818301ac08580450102021c0428e2101ae17dc06a81dc808b030408584390102021467a806b019a3ebc19b80451af619541fa40cd821601fc0d340c180d603040e0815900fe042c041808101f23842060c06b206101fe0ce806b02163e6c7938087010233f42fb833919fe3e7c01686390a3a020404380851c42035c178818d102901ae085812500fe03047cd806a8183020c0408085018203540b18e090f721a82035c10b024a01fc280803501060204042806b1c1238440c38213101a07dc066833d01f31a3c70540cda14205546ca406b824a0e440858081010a01ac182866f1c3101ae15180cd0186035c03540cd82ca042c0928391006a03e434e828f019903e607c807f806a01fc0438081010a358471085f7042a084c0b180bb04c238cc7888198824b04940d241a781020214712868f1c3506960aa810b0102021c2fb80851c420c1471981630102021c28e81998d1e38ea0c6c7b503fe385a092c3f101aa110c0da83f306ce36848508199034a0632085c17b021602940cc81a70249042e0418087115221ac44f81ab09b614243be868b0c021f9c6988843053a10ac187831f04760a0428f810b102906ae0418087010a21ac42a889f0a2633020d3c083010e020420285f50eaa2f6c44d41a589da069c0d2886a834f021c04084050bea1d547ad8fd0834b020c44f8843169222420ccc8a50bea22a20c6c87f024b17d443e40018106021c042869309f6000409288ef031a1c4c11f81991cd605fc25f84b5039a0ada0ccc12511de08fc34988030d6a020c04290c902f639a404280831cce12fc0418085081639b41d98198831b1a4c09288030d6a06342e88583010202148648ba71c3a388c1d984bf033321c4437418d824a1a4c40186b5010e02040c684bf09760e6c1288e36832f1834036418d831a12ec27d81ab030e1a4c09288030d6a020c04084bf1a6e14f41cd8da705fe1a1c706418d824a23bc11e86931006056418383f107ea031433481ad056d0566818903f067104960438081010a19d4697812519ea056467e41259ff634ba000c081010a00046978ffd1ff633d2000c693024a12fc0cb8f63031a1e3406783370102021425a83e3039a066415b8799185201446d48e011c361dc40004197824a13ec25a81cd18260adc158829b11e9049625f8197025204944778693010e020404281a507360e84206841b031a38843c681bc834b1a4c2b58571096a07347f58672832f04a408c88ef0baa12fc0cb82ff0ff220244058805063213c4136419b876e0bfa0cbc4bf07c623bc0418087096a07340bc8197082239c20cbc083010238346d3853d0d0e0bfa0c6c8b10bea22b20acd03f055104567ef8d2e817f089c2df4027804e00bc4f381ba813f0a540e582d906ed027653285f500c1024618989e081170a5c16440738122179c110865d00e6022c04e860b01c61f043c8809f09fe15540948ab903b606ec4b3856301420db40cd8948813f024404584ff00e608842aa865d0252289c55c409d81160244110865d05de0bf2045c0730116244c04582bd122101ce0458073002a038c3e586a5122608842ba8eca8123005404580910632244c32e801501220c6434a83150c1615541d1839113b5024630584330bce2d6a045c0150bce0c743058b5b09de27e407187cb0d4a3c94036406f8122076c03780150bca182c045809d063a0d9204ec08b00de247c04881db0bca0054305829509da045413f83190c82038c360861f0e1a2572045c09103b601bc00a860b0bca022c49a864101c613b41d786c10cc21f240d3854304fe))) (q (q (ReplayFast.packedGroup 6 0xac2005c65918a60a54176831100ee031c24a87410c710016002800b05da0c4425880ae80170a5400582b5052a00142e08c5300f60bec001803f05aa3454058804503c2021c2a9404580b21704629807b05f6014a01fcf75001700142e08c5300f60bec0018295007e0b7c005403f80ba00142e08c5300f60bec0018295007e0b347de816705ba062436d846d095a094a01fc003020a0a5401f82e9027a036201fc003000a1704629807b05f60a5416a800b8dde09c2002cc53000a000c005803f05a2011416a829500c618e4254808080c715a4031403f852a0ac4290828718a6001403b80030016033474985a1011e03642b4865b013d002e176848f0db61eec08280ce800b17142b782c68007002c17680670b8a019c002800b05da0a5432c803f157202a47e781f90b16015c14a85c701be268c001810915da2682054c2ed0cb20b2c2e385490b3100fe143803f0016001403380b5023e0a5441280570cb20bb462980a90dde094c04788231a261bea054c2950c5e19d414680a91f9d02d602b865905da314c14380b50c8e3504096808f0a9204242d081d6816b015c32c8295024612640b080a905d63fdc14685a28153196414a81f90616162c41b84410c71019e0028c53052a019c32c80a905f61bbc15a805709360e72054c067000a002c176801f01523e8455c893d05da2ae402b8fa1021a196414a8825025e095439d883719ba3f2c00840a98c16019c32c800500160bb4629803f0c0a0a1c2d087070a920f7c2f589a480cf001414a8785000a002c1768c53052a096c262865b019a0bec05482eb03fe032403340a984b60a547fb8067856a0bb4262865b09920a5402b8229095614c412985cb11ed00fe0028f8c802f34240ff400580160bb4002865b0cb20b3c263895b18a6086429980b4800b002c1768c53052a005c4ad80050ad202a4165803f000a02a47fb8c530016005c176895b00ce10dc26240a998a6002c00b82ed12b600140338569052a0bac69580c901ae3e2c56e406783ca15a402c8295070a019c1758d2b0192035c3d581f280cf079417682951fee0b2c3d5803f808a18e2002c01700160bb40028059007e014e0ae870e807f0a540028d1500b21bbc060839e802f016400582ed18a60a5403380170c921cea00bc06700160ab41768c531b660a5405880b70442005c0f080870152225402983610d86045c1fb85ef08123ca426380bb02e60d645d1832d06860fac214815304ca038401f40bb8bde02ec061906d049502de02c82ed03de171c08640a98016019c0588059055a314c14a81e1016e1b0c3598901015102de14a8087016e0b2c06180d58c5a1662061c2ed0183005c06084c6816f0bb400b84c7070217bc14a8fcf002207ec10d85ad0a72162c29880b588de1a3c10740b180b200a428681ef0bde14aa033c5690ade163a005cc53052a01dc033865920f60b940fc8ff7055e002c05a80b1003208dc2b4848f081d02d60fc865918a601dc14a800b0162006408884c481630a54541802680cf314c14a80b705ca02c45cb82e10caa34fc3f08feb00b2256c69581c70db6032406180d301ae019c05a80d5005e29cc06c816a816f02dc2e2829501f102de14a80b701f3195417387b3058d02de14a82af016e017460940b7852a1ecc173865b00b2314c36d8ff71f7a059c03380b703ca03540178a730ded036624d84c4816f251476786f680cf314c36d8077044a019c05b86890a76131a06ac35508d10336305871a818317bc0b940b990e60742001c5ed000602e204bc63d0c7e2cb2043c03d0f55020e7f789d3147e295409984cb0a16188451c4081892a1312035c0ed008f12e40d840458c4a18b417d814d0b220bda000c0970106011443e80010f821b2c040804711090006035800081031b2c06080970106011443e85e5010e020425c887506e2100c22688b28183025c041804510fa17940008805029a021c0408073114a20d41d784ed110a1c8c3e086c70d96278c20387f5010b0db41064045812e000402280148107025c0008015008a22cc0008805002a19740418081010a038c3e086c70d921c9406c8cc1106a21442f780c1114a1a544f190930fe9030600080150106038c3e0851501f1025e0008015012e22b407187c10d9203340e98834812f17d400080150bfe205404180871162038c3e087250a2a035433a829d113e1f4426f8887032a2242035cf650c820002023c08701021794661404581c61e7c3ed4001900a030402280470fd60c6c41080830102000441984bb096a20bc41884f3023611cc24686ed02e900060008096808f030418d88210106020403589e302ea204c279804680d7180c39c806b0ffa3adc060406b81820c6c02288210002020c04080850caa01b413c80d9050e0bd439b8345063e0bb414a902d1cdd011603588210106021c06080451126042c51681150dd23d6c26f84b11115045603580450182224c27487d910c5042e44988630636020c043808108ea08aa023c4bb1015011641086930182020c0438085008e1e943d186a30d16042c022811509d21f4426f81250636184c6aa85d71161049641088590962217208ac083010e021442f8897063633046aa884909c213d41978878808b03044108693008e1e9434c8001022a049442f80450b9621e2092c0c11042011c3d1868b0216) (ReplayFast.packedGroup 6 0x1040518033052a14542f7853500b610741ec8f29192600b440c802709ca043c1058a291021009e083802680b714d403180e30f7e3bc43e0876706da04d47c1805f189a238c5c040438cba000403180150096004c03180170866038c3e4868d00861f02020c00100c6005c32e801501c61f04025801300561f2434685ef0b6a01040728433008720641058c9f031e149a020c1db01c61f2c35287c10ece1e44305836d0abe158c30f867909162e045a38bb680270a542f78501014a24740af80410026016c0b68032808317bc021829502be029402e872b0d6e3cf402089692062316a02ec0a50a020ab41b98c891f7635ea025c00101c61f043c8860b0bde1d1c26881db1e02214c15e8868805b1f043b385351a9e041c0d78027970225f428c8c64804b005c011c4c308be0f5c10185b08003005407187cb0d4a1f1c354804b00e6148c01383f700c60ec40a6805d004600b4012806d1db609e42fe85fb04f61154054875b1002000202ec19f13fd012e4d6802d00960534253404b804626aa013c015011e038c3e586a50f82053414a802713e606dc4f84027829a01b40138f251361009e01181b713662374078402581c61f2c352832501e20182011c0150c1615540168023090a2d6a011c025004610cc03e801501c61f043c8860b02de1d741994025804a009c2568535002a038c3e08767005a155431d804b09d201741058d5107320cec566404b8a6a0054016854f1262012c46d806f0c1101f600b8062804f023c013801501c61f043b38fef121e077c4d94027802a018400a802700df038c3e586a5161d009e0168555002a0a7446f85e701c61f042cf80150bea17e404e865901c61f2c352829d12c6009c18f80f080971394498402d805a012c53e801501c61f0414a860b0c821e4403782b502321f0c29a406f83b63c044a7404b804a2582016c67d0cf6155432e8063002e023c00a80730c16038c3e087910a2a01bc1be84af05fa04a427f81db03661b944958561092a14d401681bb03de27ac47a8703009605440b18155207a13645c382570a122aea016c01b005a314401180aa80d7179409d40598062036a029c7611a99014625e80028093429449f40358c7a0be2015c1e11211008614b8c1301323f3200cc39b00b2006427c85ef0845005e25e8017002a12e401a802b0a6a005c1c384fd095e26447f7806b133201240ab80510baa17bc13780210c7a296a028c47701ce0f6420e84470a4a19b43c38b511696251c28c8b06806b12e407684fd070e04a424e847f08e207c400b84af047205c401585350a2e00d41d6896701420294266837d039200543c9804900a22cd45a58b0714fe18f418a824280a31e4c0288c7d170a2b5c31e831504910146271813306f2327451c866d1c7a394442b8b9b0862114c07f404993ca2d0c1498c76806b00544cc402b808e12e40948387006a13f41c08c85014a008a010c4790a361b4c3c3802100563df44a38233130d00ae2fa8ca0802f005c22f81b101da00ac00b845f070e13f409488e106fa127434a81bb0c5e0e443a8841912cd00ae00b845f070e07aa00bc017070e34ec04381b0804311846514017805613f4024801707922e64062802100a203b405340218bd6032c1c384fd01d23c8c0908020809300ac25c804902aa2e62024c02b070e13f420e80530d021a1402480bd09fa344c044807d064502f61c3808904ea3e22024c387009212f42df83d680570e04357847d003a00bc0158049097a0e1c27e887b002e1a0405f83d680930e1c27e8049070e080c20f8b9920c20e02024c0c51e321bf402486d68177177c4f440b78caa19ca05ac3e105fd02c6328869301ed02be08c80fc81530ca41a540078006001a04fc29505da12f446f408f8972018a046c16f0eba169a043c4b9000502062fc809c80f706a4261406f80de24ba009c0a50bde117c00987c502ce08bc2ad40679ae61da475b40638006005202fc9f308c60eac245405d89d2146a029c387083d011610782fe807f003c001402799221d7a00bc5eb1919000600086bc801f16e47d9400b823e0502001c00305fd001632c858e8007002c29e8005001e0ab401382ed000603cc2e38597011e17b42d0828704e5003e007800b02e6005c002803f05da01142e380030016009c40b40458ada3eca00bc003000a0bb40058045007e009c007829500ba014c0f681e50b8a03cc29785391926159c53a8c1109523fdc00b82ea80bb001401f802700160bb400184c509ee127423e847f00a607b40f287b71e62171405e80cb0e4d014e00282ed0016000c01385c3102d0116314865b1626131201fc00505da2ae2013c00505da0dfa007c9750016000c29e874a801700141768003098e132434f81b0800b000c0c981b90ee5000e001829518a6001432c800b0a92003c17682d11c0603542b78cf70dde023c02f802709121264461820710461bec0938146804f002c00286590006314c00782d11f1e380a007c5490cb20a5403b8cf71eea0a5437785210932230c3b9881d0ade10d47fb82850119002e002865918a6000c14a800b004e00fc03b8b8b00ae041412984990c72003c2d1403f807e002a013c027007f0bb42e3402780b21964629829500ee1bbc11b80271a2602c4019400b800a000c14a8c530016196432486ef007e0b442c9403f84e2)) (q (ReplayFast.packedGroup 6 0x4028800a8023002c03080190021002e00f800b1145007e000802d096e006400f807f000a020a00fc001005a001425b8fef003e00bc15b401f800200b400285bb0016194405c8eab003e00640d882550b2900b601a8005007a3a8c000800507c636f403b8019005a119411a8ea5082600941618eaa805b00141f18dbd1d4e00b4752403d806a00141f18dbd03363a9201ac021066d00a625b802080170064644400580020c7c00c80290caa0a5400182e5001616ec25e80cf058e1ac402a811f18e22404002400b800200a414a831f0caa0b94000800b000612dc0bb400b8002000c14a8655001e12dc2de84bd016e1a1445380cf00161ac2014c9c700020c7c3508c13004212f404c4019800212fc00c80350042271a00cc001006a006419b84bf004100660008029006a006409b869300ee14dc08e8688806b000425f8002803300040148693003212fc1f180770a7a14dc344856d0ae2090200cc001005212d47f78019005f0ac4100803c8033000401a802903c21a4c25d84bf07c601dc29e8ef901d600640174035800200a425a81bb028600d401e85451d2100f601c8588806b00040148a03097e09c400084bf07c614f405a4029800212fc7998003138e000401e865100520abc31a85988053000400183e31e660cdc01e865109763fbc03b84b51ea2181c01480d3028a162408c82bb048e31e401a8534805307f426983d5003600a4018858915c600fa01ec0010976000c79989c700020f8c03b80031e660cdc25a86930086046401e82af09f618dc31586731fde060429a8cd5066e00d40ea828718f100d64da89b3006a26a2021c2b30536050c2c48fee807b00041f180031e660cdc25a825f0fca352c0df8045057e013c02b803d1c26170201ec25d1fde0cdc83c821718f226d448789ad1366019c4d4402f84a23a8a010c0010042073401e4021800212d40d88001052e000c4bf8021096a194c02184810956068c017404380420a5c001897f086a010c08980471102120c6524047822610d408f81790261010e00082770043000400181f5039a0082020c179036100fe319849715e100f60008003004207d40b44037896e000201ac487046500060cf8000806705440688534805f055428e402d87760bfa015c3c105fd009e1e282fe804b0ef417f4023877e0bfa00ec3c305fd005e04f8002802b27d419389ce8027142436c4001800229b2008c5f514ad000600a800100da00fc040400180da1f5c00a860b01c61f043c88011004605bc0ed8f011a3e004c00e853508fe11f431b8017000218ec01e809310321b8a011c02503b6008a012c017002a038c00980010f821e4430585e5010a158a011c01d0d72004a00ec0150026005c2f2860b01c61f043c88063008e13fc1be86e51d9d005e00b85df0b520044011801d002a05bc40780e303b61f0476a87910119007600a82950026038c04787bf1de21f043c880130002008c0088037002e16a4012801d175500964278f008047004400980170b520054071829d0f821e440118f0103b620940b740238022005c5d5802302de25dc0ed831b0b363b5a011c0110026000401b8c2b0c8a005414e8017109e004c000808508ad00766158c3705122dea00bc011188e053439187c10f22004c00880011a4a3c041b681db041a05ba009c0150022182c2aa8c3f01c61f043c88013003a15740ed865d0ece2ae408c8016803b007400885471445007607187c10ece1e44305865d027e02bc03540179a9e14d2009c0130022285a009c01101c61f043c8860b0002004c00b86750e8e0a7400e8c651e0217fc0ed8c630a0614d42c680710046313a00ec5350026005c00e81db09ce0a7400087470cea038c2fc85f500e23184626850300471dac56a401d81c61f043c8860b1e0228ca00bc017012227ca00bc0e31a3e18ec37185348027182c00880bb01c61f043c8816f03b63c0468f863b0a6a350c4be831b176d004600a801100c6005c32e80010c16012c011801d01c61f043c8879d052a0dec0098d1f0a6a00d4492401d86f600bc00b85ef0a0202941ff88af01361bf400e82ad0aae19d44b3401d86d20074018829500ee01ea011c01d005e00c400b82950bde0ad407a87e506a6029407d85b4802717642a38f0103b60ad438a87e4802300540258063002e0a5400080e30f821e743b387910c1617bc2aa865d002617642a38d251e020db40ed8715056a242408c80270b6a028c0198105004a14d40088fb7176a3f3c6a7806480230a5415a81050bde16d400b81c501661d8c13480111f9e16fc3f18022804b0a5415a81050bde17642a38715002e24242da855507b21f4c10281c501661d8c117826917463f3c2df87e30049009e00a860b01c61f043c88f0103b600042ec863b00c6005c3ce8d2506da009c219851b052a0ad408c87670a6a353c00a860b01c61f043c88f0103b61e742ec80010a8e34941b6871500c6005c1e840278bde13e422f841d04c60122009c0150096018c00b82950002038c68f865d002600ac013802d071600cc29a803512fa139414580710a0a324c4c1403589d2190401a9005146500d64768035121900b600a80e31a3e018c00b84330a6a01040168035179a1f544f94041932a1f544be402d993e1f54632402780c6010c22f84f90002005c32e801501c61f0402580130056) (ReplayFast.packedGroup 5 0x1e30006004400580010a7a32242c981fd0aa20052000c017000206c4004800709c213fc280853502fa002c00786a1000a003401b83e311aa004a002c2c51642040c2278004801b30f400d800d0a36006423a873310c2007c5d4897b1795006e31e863f0c2e084404b88f900f222840298c4a803330f42848d68800f002c003401387ae00a2006c9f3004a4352003c003001200040aa8c890362005c0038013003231c400785931ea200340fe8873003600c42a8829917460c0c15a8689023206042ea84710866003c644878300da02b44e3802118f20d5c57289ac801300040d880130012002c21a808b052e044c7e68165160500260018019000600040d88155002e001c009800b001e009c015802d0ffe0a4400e82090011007612281848013000c00081b100261ffc0af826b00120ab408f8c7115aa091c0e78b028013000c0008155191209ac0d880130016003c003802700561ffc0af8f1b002e0a44016843300b2087c6ad8535030e24a40a88009003a00dc011402d80260fbc3ff8d9c80570fc402640279a763e2c40140239fde19fc12b8a18803b0cdc0048027003a008c0158dcc803b372c00e8ec6804f3af46e380271d7d002620f800904ae17ca012c9f3004a26ca014c00300220962012c27900d900864f989cd13c22c64785401f869626e403640018162000200cc2230001005e80f8000802b407400040138ca20002008c6710001001e3378000800b001c0028fef000200541f58003055a04640088523086614b43c486cf0296053c00c80171b160764741866f007606c43cd81710306060473b86891c6a062c08085d501ba340c11880950d7e1aec7f980750272056c00980ee8033010435040158232148c21980691fde183c2964005800e00141f180110a4610cc00c81d9079a00e40008ebd000619c476384b71d0606442ac4005802a004400589c71c8a372c7f781491cb60a0c0028ec48033005400bc00b138d0056008800b002e1a8429181551a5214d40198509002a3b1200bc02900010046291800b001f14fc3cb400d8016022a003c0011fde001c00584b7097e28ec51689d113f211cc55b85110a69001e000800b0006008401a83e3000e21846e586711d8e00947604007800212d40038002801700041768002800b142429a40038002002c00184b70002002c14a8005058e3dd402a800d023e000c32a801902820d2400785bb1ec200e418685b30d6611ac1eb4005800200440058061003e000c00280171eea148408c80ad096e08b42ef869b08b6246466f891a802f000400f800b00060a5432a8017096e070a00bc0010016000c0078016803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28928 : (runProg 6 (evenMask 217) (s28928,get4 s28928 0) p28928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h76 h80 h84 h90 h94 h96 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4133 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z5687,Z1937,Z1937⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6905,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4560 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,(R Z5222 u96 96),Z1206,Z1206⟩,⟨(R u121 Z2123 121),(R Z5814 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z7520,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4877 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u61 61),Z5424,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3506⟩,⟨⟨(R u80 Z689 80),Z5023,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1743,(R Z5547 u117 117),Z1743,Z1743⟩,⟨(R u55 Z2620 55),(R Z6552 u28 28),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4183 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5143 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1973,Z5711,Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,(R (R Z4640 u109 109) u120 120),Z291,Z291⟩,⟨(R u121 Z1277 121),(R (R Z5239 u96 96) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z5848 u117 117),Z2207,Z2207⟩,⟨Z3326,(R Z7716 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z473,(R (R Z4915 u20 20) u84 84),Z473,Z473⟩,⟨Z1554,(R Z5446 u109 109),Z1554,Z1554⟩,⟨(R (R Z2453 u109 109) u127 127),Z6200,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R Z5047 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R (R Z5590 u96 96) u109 109),Z1762,Z1762⟩,⟨Z2669,Z6664,Z2669,Z2669⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4339 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7128 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z5265 u120 120),Z1361,Z1361⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5906,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3378,(R Z7777 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z541 u76 76),Z4952,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1608,(R Z5491 u120 120),Z1608,Z1608⟩,⟨(R u80 Z2500 80),Z6284,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3641⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,(R (R Z5622 u96 96) u120 120),Z1831,Z1831⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6841 u28 28) u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4440 u96 96) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z5779 u117 117),Z2069,Z2069⟩,⟨(R (R Z3093 u28 28) u64 64),Z7278,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4809 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5294 u117 117),Z1388,Z1388⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,Z3441⟩,⟨⟨Z626,(R Z4986 u96 96),Z626,Z626⟩,⟨(R u65 Z1692 65),(R Z5516 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6440,Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u90 Z895 90),(R (R Z5105 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1888,(R Z5655 u109 109),Z1888,Z1888⟩,⟨(R u62 Z2786 62),Z6876,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4147 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,(R (R Z5129 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1951,Z5693,Z1951,Z1951⟩,⟨(R u55 Z2884 55),Z6920,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4580 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5226,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2141,(R Z5821 u109 109),Z2141,Z2141⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7634,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4890 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u94 94),(R Z5431 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2404 63),Z6128,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3524⟩,⟨⟨Z705,(R Z5029 u109 109),Z705,Z705⟩,⟨Z1750,(R (R Z5562 u109 109) u117 117),Z1750,Z1750⟩,⟨(R u55 Z2632 55),Z6580,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1080,(R (R Z5148 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1977,Z5719,Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6983,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R Z4663 u120 120),Z295,Z295⟩,⟨(R u90 Z1317 90),(R (R Z5243 u96 96) u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2225 108),Z5855,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3335,(R Z7738 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u90 Z485 90),Z4923,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1563 63),Z5452,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6224,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R u71 Z751 71),(R (R Z5058 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5601 u96 96),Z1787,Z1787⟩,⟨Z2677,Z6719,Z2677,Z2677⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,(R Z5750 u120 120),Z2038,Z2038⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7147,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5956,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3385,(R Z7798 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z4966 u96 96),Z548,Z548⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5496 u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u121 Z2535 121),Z6368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R Z5090 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,(R (R (R Z5629 u96 96) u109 109) u120 120),Z1856,Z1856⟩,⟨(R u55 Z2722 55),(R Z6849 u99 99),(R u55 Z2722 55),(R u55 Z2722 55)⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4456 u96 96) u117 117),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R Z5790 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u108 Z3107 108),(R Z7336 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4826 u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨(R u62 Z2358 62),Z6029,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3451⟩,⟨⟨(R Z647 u109 109),Z4992,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1704 65),Z5521,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6464,Z2596,Z2596⟩,Z3710⟩,⟨⟨(R u90 Z908 90),(R (R Z5110 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1897,(R Z5664 u109 109),Z1897,Z1897⟩,⟨(R u62 Z2792 62),Z6887,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1049,Z1049⟩,⟨Z1960,(R Z5698 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2933 57),Z6929,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z247,(R Z4611 u120 120),Z247,Z247⟩,⟨Z1235,Z5230,Z1235,Z1235⟩,⟨Z2161,(R (R Z5828 u109 109) u117 117),Z2161,Z2161⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7688 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4907 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R (R Z5435 u96 96) u109 109),Z1499,Z1499⟩,⟨(R u63 Z2413 63),Z6152,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R Z5034 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5573 u117 117),Z1754,Z1754⟩,⟨(R Z2661 u119 119),(R Z6604 u99 99),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4219,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z5152 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u55 (R u7 Z1987 7) 55),(R (R Z5728 u109 109) u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2960 121),(R Z6999 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4683 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5252,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2271 108),(R (R Z5863 u117 117) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3351,(R Z7746 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z500,Z4927,Z500,Z500⟩,⟨Z1590,Z5475,Z1590,Z1590⟩,⟨(R u108 Z2486 108),Z6248,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3614⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R Z5062 u20 20) u84 84),(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨Z1818,(R (R Z5609 u96 96) u109 109),Z1818,Z1818⟩,⟨Z2687,Z6746,Z2687,Z2687⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4407 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1129,Z1129⟩,⟨Z2047,(R Z5761 u109 109),Z2047,Z2047⟩,⟨(R u121 Z3046 121),Z7235,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5279,Z1375,Z1375⟩,⟨Z2308,Z5976,Z2308,Z2308⟩,⟨Z3413,(R Z7824 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4975 u117 117),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5506 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u65 Z851 65),(R (R Z5095 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1862 108),(R (R Z5639 u96 96) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u55 Z2735 55),Z6857,(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4475,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),Z5208,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z5794 u109 109),Z2083,Z2083⟩,⟨(R u108 Z3117 108),(R Z7356 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4843 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1447,(R Z5308 u117 117),Z1447,Z1447⟩,⟨(R u62 Z2365 62),Z6048,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3458⟩,⟨⟨Z652,Z5000,Z652,Z652⟩,⟨Z1724,(R Z5528 u117 117),Z1724,Z1724⟩,⟨Z2605,Z6484,Z2605,Z2605⟩,Z3718⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5670,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6891 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z5139 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R Z5703 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R Z4628 u109 109),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5235 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2171,(R (R Z5835 u109 109) u120 120),Z2171,Z2171⟩,⟨Z3319,(R Z7705 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R Z4911 u20 20) u84 84),Z440,Z440⟩,⟨(R u62 Z1515 62),(R (R Z5440 u96 96) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2449 u109 109),Z6184,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3550⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5040,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1758,(R (R Z5581 u117 117) u120 120),Z1758,Z1758⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z6636 u99 99),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4244 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5735 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7016 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5260 u109 109),Z1341,Z1341⟩,⟨(R u108 Z2279 108),Z5878,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3359,(R Z7761 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5483 u109 109),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u80 Z2495 80),Z6264,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3618⟩,⟨⟨(R u1 Z814 1),(R (R Z5066 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R (R Z5614 u96 96) u120 120),Z1824,Z1824⟩,⟨Z2695,Z6834,Z2695,Z2695⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4431 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2054,(R Z5770 u117 117),Z2054,Z2054⟩,⟨(R u121 Z3059 121),Z7257,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4780 u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R Z5286 u109 109),Z1379,Z1379⟩,⟨(R Z2318 u61 61),(R Z5992 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3428⟩,⟨⟨Z615,(R Z4980 u96 96),Z615,Z615⟩,⟨(R u1 Z1674 1),(R Z5512 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6420,Z2576,Z2576⟩,Z3675⟩,⟨⟨Z859,(R (R Z5100 u20 20) u84 84),Z859,Z859⟩,⟨Z1871,(R (R (R Z5647 u96 96) u117 117) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z6866 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4523 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1197,Z5216,Z1197,Z1197⟩,⟨Z2105,(R Z5803 u117 117),Z2105,Z2105⟩,⟨(R u62 Z3191 62),(R Z7378 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4862 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1461,Z5420,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6068,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3500⟩,⟨⟨(R u80 Z679 80),(R Z5009 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨(R Z2611 u122 122),Z6516,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3735⟩,⟨⟨Z958,(R (R (R Z5120 u20 20) u84 84) u96 96),Z958,Z958⟩,⟨Z1925,(R Z5681 u109 109),Z1925,Z1925⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6895,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4136 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R (R Z5125 u20 20) u84 84) u96 96),Z969,Z969⟩,⟨Z1947,(R Z5689 u117 117),Z1947,Z1947⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6909,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4568,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u20 20),Z5223,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5818 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z7534,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1485,Z5426,Z1485,Z1485⟩,⟨(R Z2396 u109 109),Z6104,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3517⟩,⟨⟨(R u80 Z691 80),(R Z5025 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1744,(R Z5548 u120 120),Z1744,Z1744⟩,⟨(R u55 Z2626 55),(R Z6560 u28 28),(R u55 Z2626 55),(R u55 Z2626 55)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4184 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨Z1974,(R Z5714 u120 120),Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),Z6977,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z292,(R Z4658 u117 117),Z292,Z292⟩,⟨(R u121 Z1279 121),(R Z5240 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),(R Z5850 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,(R Z7733 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4916 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1556,Z5448,Z1556,Z1556⟩,⟨Z2454,(R Z6208 u99 99),Z2454,Z2454⟩,Z3589⟩,⟨⟨(R u71 Z746 71),(R Z5048 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R (R Z5594 u96 96) u117 117),Z1763,Z1763⟩,⟨Z2671,Z6680,Z2671,Z2671⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4359 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z5743 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7135 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5266,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5918,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3380,(R Z7780 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z543 u76 76),(R Z4953 u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5492,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,Z3642⟩,⟨⟨(R u1 Z828 1),(R (R Z5071 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1834,(R (R Z5625 u96 96) u109 109),Z1834,Z1834⟩,⟨(R Z2716 u84 84),(R Z6843 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4443 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5181 u20 20) u84 84),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2071,(R Z5780 u120 120),Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7285,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4813 u76 76) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z5295 u120 120),Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z6012,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3443⟩,⟨⟨Z628,(R (R Z4987 u96 96) u117 117),Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R Z5517 u96 96) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,Z6452,Z2586,Z2586⟩,Z3706⟩,⟨⟨Z897,(R (R (R Z5107 u20 20) u84 84) u109 109),Z897,Z897⟩,⟨Z1893,Z5657,Z1893,Z1893⟩,⟨(R u62 Z2787 62),Z6881,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4151 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1044,Z1044⟩,⟨Z1954,(R Z5694 u117 117),Z1954,Z1954⟩,⟨(R u55 Z2885 55),Z6923,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4595,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5227 u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2157 u44 44),(R Z5823 u109 109),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7641,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4891 u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u94 94),(R Z5432 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2407 63),Z6136,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3528⟩,⟨⟨(R u7 Z716 7),(R Z5030 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R (R Z5563 u109 109) u120 120),Z1751,Z1751⟩,⟨Z2643,Z6581,Z2643,Z2643⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4203 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5721 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6990,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,(R Z4678 u117 117),Z296,Z296⟩,⟨(R u90 Z1322 90),(R (R Z5244 u96 96) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2241 u99 99),(R (R Z5857 u117 117) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,(R Z7739 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z486 90),(R Z4924 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1566 63),Z5458,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6228,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3596⟩,⟨⟨(R u80 Z799 80),(R (R Z5059 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,(R (R Z5604 u96 96) u117 117),Z1788,Z1788⟩,⟨Z2678,Z6723,Z2678,Z2678⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7156 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5273 u117 117),Z1372,Z1372⟩,⟨Z2299,Z5960,Z2299,Z2299⟩,⟨Z3386,(R Z7801 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4967,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5497,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6376 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R Z5091 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1858 108),(R Z5632 u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u55 Z2723 55),Z6851,(R u55 Z2723 55),(R u55 Z2723 55)⟩,Z3864⟩⟩,⟨⟨⟨Z156,(R (R Z4459 u96 96) u120 120),Z156,Z156⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R Z5791 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u108 Z3114 108),Z7337,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4828 u76 76) u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1393,(R Z5303 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2360 62),Z6032,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3452⟩,⟨⟨(R Z649 u109 109),(R Z4994 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1706 u99 99),Z5522,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2598,(R Z6468 u99 99),Z2598,Z2598⟩,Z3712⟩,⟨⟨Z909,(R (R (R Z5111 u20 20) u84 84) u117 117),Z909,Z909⟩,⟨(R (R Z1918 u109 109) u117 117),Z5666,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6888,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4163 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1051,Z1051⟩,⟨Z1961,(R Z5699 u120 120),Z1961,Z1961⟩,⟨(R u57 Z2935 57),Z6950,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z267,(R Z4623 u109 109),Z267,Z267⟩,⟨(R u57 Z1248 57),(R Z5231 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2162 u44 44),(R (R Z5829 u109 109) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3302 126),(R Z7695 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R Z5436 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2415 63),Z6160,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3545⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5574 u120 120),Z1755,Z1755⟩,⟨(R (R Z2662 u99 99) u119 119),Z6612,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1098,Z1098⟩,⟨(R u7 Z1990 7),(R (R Z5729 u109 109) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7003,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4711 u117 117) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5254 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2273 108),(R Z5864 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3352,(R (R Z7749 u28 28) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z503,(R Z4929 u109 109),Z503,Z503⟩,⟨Z1591,(R Z5478 u120 120),Z1591,Z1591⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6252,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3615⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R Z5063 u20 20) u84 84),(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨Z1819,(R Z5611 u96 96),Z1819,Z1819⟩,⟨(R Z2689 u20 20),(R Z6757 u99 99),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4408 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,(R Z5762 u109 109),Z2050,Z2050⟩,⟨(R u121 Z3047 121),Z7246,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4773 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5281 u117 117),Z1376,Z1376⟩,⟨Z2310,Z5980,Z2310,Z2310⟩,⟨Z3422,(R Z7825 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z602,(R Z4976 u120 120),Z602,Z602⟩,⟨(R u1 Z1666 1),(R Z5509 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z6408,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3665⟩,⟨⟨(R u65 Z853 65),(R (R Z5097 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,(R (R Z5640 u96 96) u120 120),Z1863,Z1863⟩,⟨(R Z2744 u61 61),Z6858,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4491,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R Z5209 u96 96),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u122 122),(R Z7360 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4846 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1450,(R Z5310 u120 120),Z1450,Z1450⟩,⟨(R u62 Z2367 62),Z6052,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3488⟩,⟨⟨Z657,(R Z5004 u109 109),Z657,Z657⟩,⟨Z1726,(R Z5529 u120 120),Z1726,Z1726⟩,⟨(R Z2607 u122 122),Z6500,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3719⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5674,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u55 Z2826 55),Z6892,(R u55 Z2826 55),(R u55 Z2826 55)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,(R Z5705 u120 120),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z6973,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4635 u109 109) u117 117),Z288,Z288⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5236 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2177 108),(R Z5840 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3320,Z7707,Z3320,Z3320⟩⟩,⟨⟨Z453,(R (R Z4912 u20 20) u84 84),Z453,Z453⟩,⟨(R u62 Z1516 62),(R Z5441 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6188,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3551⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5042,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1759,(R Z5584 u120 120),Z1759,Z1759⟩,⟨Z2666,(R Z6644 u99 99),Z2666,Z2666⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4315,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5158 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5736,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7024,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1352,Z5261,Z1352,Z1352⟩,⟨(R u108 Z2280 108),Z5886,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3372,(R Z7769 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z535,(R Z4933 u117 117),Z535,Z535⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5484 u109 109) u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u108 Z2497 108),(R Z6268 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3619⟩,⟨⟨(R u1 Z817 1),(R (R Z5067 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R (R Z5617 u96 96) u109 109),Z1825,Z1825⟩,⟨Z2700,Z6837,Z2700,Z2700⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4432 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R Z5775 u117 117),Z2055,Z2055⟩,⟨(R u121 Z3060 121),Z7260,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,(R (R Z4781 u76 76) u120 120),Z334,Z334⟩,⟨Z1384,(R (R Z5288 u109 109) u117 117),Z1384,Z1384⟩,⟨(R Z2319 u61 61),Z5996,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3434⟩,⟨⟨Z620,(R Z4982 u96 96),Z620,Z620⟩,⟨(R u1 Z1675 1),(R (R Z5513 u96 96) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2581,(R Z6424 u99 99),Z2581,Z2581⟩,Z3689⟩,⟨⟨Z864,(R (R (R Z5102 u20 20) u84 84) u96 96),Z864,Z864⟩,⟨Z1876,(R (R Z5648 u96 96) u117 117),Z1876,Z1876⟩,⟨(R u62 Z2780 62),(R Z6867 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4524 u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1202,(R Z5218 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R Z5804 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3192 62),Z7503,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4865 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,Z5421,Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R Z6076 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3501⟩,⟨⟨(R u80 Z680 80),Z5015,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1739,(R Z5538 u117 117),Z1739,Z1739⟩,⟨(R Z2612 u122 122),Z6524,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3737⟩,⟨⟨Z961,(R (R (R Z5121 u20 20) u84 84) u96 96),Z961,Z961⟩,⟨Z1927,(R (R Z5683 u109 109) u117 117),Z1927,Z1927⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6896,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5127 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1948,(R Z5690 u120 120),Z1948,Z1948⟩,⟨(R u55 Z2848 55),Z6911,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5224,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2131 u109 109),(R (R Z5819 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3201 126),(R (R Z7590 u28 28) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z5427 u117 117),Z1487,Z1487⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,Z3519⟩,⟨⟨(R u80 Z693 80),(R Z5026 u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1746,Z5557,Z1746,Z1746⟩,⟨(R u55 Z2630 55),Z6572,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4197,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1078,Z1078⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨(R u121 Z2954 121),Z6979,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z293,(R Z4659 u117 117),Z293,Z293⟩,⟨(R u121 Z1280 121),(R Z5241 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2219 108),(R Z5853 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,(R (R Z7734 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1557 63),(R Z5450 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6212,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R (R Z5051 u117 117) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,(R (R Z5595 u96 96) u120 120),Z1764,Z1764⟩,⟨Z2672,Z6713,Z2672,Z2672⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4371 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5163 u20 20) u84 84),Z1121,Z1121⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5744 u120 120),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u57 Z3021 57),Z7140,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),Z5268,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5930,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3382,Z7788,Z3382,Z3382⟩⟩,⟨⟨(R Z544 u76 76),Z4954,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5494,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R u1 Z830 1),(R (R Z5088 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1837,(R (R Z5626 u96 96) u109 109),Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6846 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4447 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R Z2077 u120 120),(R (R Z5783 u117 117) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,Z7332,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z341 7),(R Z4814 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z5299 u117 117),Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z6020,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨Z631,(R (R Z4988 u96 96) u120 120),Z631,Z631⟩,⟨(R u65 Z1695 65),(R (R Z5518 u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,(R Z6456 u28 28),Z2590,Z2590⟩,Z3707⟩,⟨⟨(R u90 Z899 90),(R (R Z5108 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,(R Z5659 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6884,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4156 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R (R Z5132 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1956,(R Z5695 u120 120),Z1956,Z1956⟩,⟨(R u55 Z2888 55),Z6924,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4603,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5228,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2159 u44 44),(R (R Z5824 u109 109) u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z7650 u28 28),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u94 94),(R Z5433 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2408,(R Z6144 u99 99),Z2408,Z2408⟩,Z3530⟩,⟨⟨(R u7 Z719 7),(R Z5031 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R Z5568 u117 117),Z1752,Z1752⟩,⟨Z2648,Z6584,Z2648,Z2648⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4204 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5150 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5725 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),(R Z6992 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z298,(R Z4679 u117 117),Z298,Z298⟩,⟨(R u90 Z1328 90),Z5247,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2269 108),(R Z5858 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3339,(R (R Z7741 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z488 u76 76),Z4925,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1569 63),Z5467,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6240,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3610⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R (R Z5060 u20 20) u84 84) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1790,(R (R Z5605 u96 96) u120 120),Z1790,Z1790⟩,⟨Z2680,Z6725,Z2680,Z2680⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4402,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,(R Z5757 u117 117),Z2042,Z2042⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7158,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5274 u120 120),Z1373,Z1373⟩,⟨Z2302,Z5964,Z2302,Z2302⟩,⟨Z3388,Z7806,Z3388,Z3388⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4968,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5499 u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2542 121),Z6380,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R (R Z5092 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1859 108),(R (R Z5634 u96 96) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u55 Z2731 55),Z6854,(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4460 u96 96) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R (R Z5792 u109 109) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,Z7338,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),(R Z5304 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2362 62),Z6036,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3454⟩,⟨⟨(R Z650 u109 109),Z4996,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1712,(R Z5524 u109 109),Z1712,Z1712⟩,⟨Z2599,Z6472,Z2599,Z2599⟩,Z3713⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1919 u109 109),(R Z5668 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2816 126),Z6889,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4171 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R (R Z5136 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R u57 Z2936 57),Z6957,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z268,(R Z4626 u109 109),Z268,Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5232 u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2164 108),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7699,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4909 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R Z5438 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2417 63),Z6172,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3546⟩,⟨⟨(R u7 Z725 7),(R Z5038 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5577 u117 117),Z1756,Z1756⟩,⟨(R Z2663 u99 99),Z6620,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R Z4239 u117 117),Z35,Z35⟩,⟨Z1100,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1100,Z1100⟩,⟨(R u7 Z1992 7),Z5732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7004,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4712 u117 117) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5255 u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2274 108),(R Z5866 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3353,(R (R Z7752 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z514,Z4930,Z514,Z514⟩,⟨(R Z1600 u96 96),Z5479,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u80 Z2489 80),(R Z6256 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3616⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R Z5064 u20 20) u84 84),(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨Z1821,(R Z5612 u96 96),Z1821,Z1821⟩,⟨(R Z2691 u20 20),Z6831,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4411 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z5764 u109 109) u117 117),Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R Z7248 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4774 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5282 u120 120),Z1377,Z1377⟩,⟨Z2313,Z5984,Z2313,Z2313⟩,⟨Z3425,(R Z7830 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z606,Z4977,Z606,Z606⟩,⟨(R u1 Z1668 1),(R Z5510 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z6412 u28 28),Z2560,Z2560⟩,Z3671⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1864 108),(R (R Z5643 u96 96) u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2772,Z6861,Z2772,Z2772⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4499 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1184,Z5210,Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R Z5799 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7364,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4850 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1455,(R Z5418 u96 96),Z1455,Z1455⟩,⟨(R u62 Z2368 62),Z6056,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3491⟩,⟨⟨(R Z676 u16 16),Z5006,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1729,Z5530,Z1729,Z1729⟩,⟨(R Z2608 u122 122),(R Z6508 u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3722⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5118 u20 20) u84 84) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5676 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6893,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u117 117),(R (R Z5141 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1971,(R Z5709 u109 109),Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z6974,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R (R Z4636 u109 109) u117 117),Z289,Z289⟩,⟨(R u121 Z1274 121),(R Z5237 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u122 122),(R Z5844 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3322,Z7710,Z3322,Z3322⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),Z5443,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6192,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3572⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5043 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1760,(R Z5587 u96 96),Z1760,Z1760⟩,⟨Z2667,Z6656,Z2667,Z2667⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R (R Z5159 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5739 u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7050,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,Z5262,Z1355,Z1355⟩,⟨(R u108 Z2282 108),Z5898,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨Z538,(R Z4934 u120 120),Z538,Z538⟩,⟨(R (R Z1604 u96 96) u127 127),Z5488,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6272,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3620⟩,⟨⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,(R Z5619 u96 96),Z1828,Z1828⟩,⟨Z2706,(R Z6839 u28 28),Z2706,Z2706⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4435 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R Z5776 u120 120),Z2057,Z2057⟩,⟨Z3071,Z7266,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4799 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R (R Z5289 u109 109) u120 120),Z1386,Z1386⟩,⟨(R Z2320 u61 61),Z6000,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3437⟩,⟨⟨Z621,(R (R Z4983 u96 96) u109 109),Z621,Z621⟩,⟨(R u1 Z1677 1),(R Z5514 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2582,Z6428,Z2582,Z2582⟩,Z3690⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5103 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1879,(R (R Z5650 u96 96) u120 120),Z1879,Z1879⟩,⟨(R u62 Z2781 62),Z6869,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4539 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R Z5219 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),Z5805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3193 62),Z7510,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z387,(R (R Z4872 u76 76) u117 117),Z387,Z387⟩,⟨(R Z1469 u61 61),Z5422,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2391 126),Z6080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3503⟩,⟨⟨(R u80 Z682 80),(R Z5017 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1740,(R Z5539 u120 120),Z1740,Z1740⟩,⟨Z2613,(R Z6536 u28 28),Z2613,Z2613⟩,Z3738⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R (R Z5684 u109 109) u120 120),Z1928,Z1928⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6898,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5128 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1949,Z5691,Z1949,Z1949⟩,⟨(R u55 Z2882 55),Z6912,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4579 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5225,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2136,(R (R Z5820 u109 109) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7595 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4886 u76 76) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,Z3521⟩,⟨⟨(R Z703 u94 94),Z5027,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1749,(R Z5561 u109 109),Z1749,Z1749⟩,⟨(R u55 Z2631 55),(R Z6576 u99 99),(R u55 Z2631 55),(R u55 Z2631 55)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4199,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5146 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1976,(R Z5717 u109 109),Z1976,Z1976⟩,⟨(R u121 Z2955 121),Z6980,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R Z4660 u117 117),Z294,Z294⟩,⟨(R u90 Z1316 90),(R Z5242 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2222 108),(R Z5854 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,(R Z7736 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z484,(R (R (R Z4918 u20 20) u84 84) u120 120),Z484,Z484⟩,⟨(R u63 Z1560 63),(R Z5451 u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6216,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3593⟩,⟨⟨(R u71 Z749 71),(R Z5054 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R (R Z5600 u96 96) u109 109),Z1773,Z1773⟩,⟨Z2674,Z6715,Z2674,Z2674⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4384,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5165 u20 20) u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R (R Z5747 u117 117) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z5269 u109 109),Z1369,Z1369⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5942,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3384,Z7789,Z3384,Z3384⟩⟩,⟨⟨Z545,Z4964,Z545,Z545⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5495 u117 117),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z6360,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u44 44),(R (R (R Z5628 u96 96) u109 109) u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6848,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4455 u96 96) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R Z5784 u117 117),Z2078,Z2078⟩,⟨Z3104,Z7335,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4823 u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z5300 u120 120),Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z6024,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3447⟩,⟨⟨Z646,Z4991,Z646,Z646⟩,⟨(R u65 Z1703 65),(R Z5519 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2593,Z6460,Z2593,Z2593⟩,Z3708⟩,⟨⟨(R u90 Z907 90),(R (R Z5109 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1895,Z5661,Z1895,Z1895⟩,⟨(R u62 Z2790 62),Z6885,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4157 u20 20) u84 84) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R (R Z5133 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R Z2904 u64 64),Z6926,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4607 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5229,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2160 u44 44),(R (R Z5825 u109 109) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7654,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4904 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),(R Z5434 u96 96),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2411 63),Z6148,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R (R Z5033 u109 109) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z5569 u120 120),Z1753,Z1753⟩,⟨(R (R Z2660 u99 99) u119 119),Z6592,(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,(R (R Z5151 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u7 Z1986 7),(R Z5726 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4680 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5250 u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2270 108),(R Z5860 u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3341,(R Z7743 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z493,Z4926,Z493,Z493⟩,⟨Z1574,(R Z5470 u120 120),Z1574,Z1574⟩,⟨(R u108 Z2485 108),Z6244,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3613⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5061 u20 20) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1791,(R Z5608 u96 96),Z1791,Z1791⟩,⟨Z2683,Z6726,Z2683,Z2683⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4405 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,(R Z5758 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z7165,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R Z5277 u109 109),Z1374,Z1374⟩,⟨Z2304,Z5968,Z2304,Z2304⟩,⟨Z3390,Z7810,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4973,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1659,(R Z5500 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R u65 Z849 65),(R (R Z5093 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R (R Z5635 u96 96) u120 120),Z1860,Z1860⟩,⟨(R u55 Z2732 55),(R Z6856 u99 99),(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4471,Z163,Z163⟩,⟨(R u71 Z1169 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),(R (R Z5793 u109 109) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u108 Z3116 108),(R Z7343 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5307 u117 117) u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2364 62),Z6040,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩,⟨⟨(R Z651 u109 109),(R Z4999 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨Z2602,Z6476,Z2602,Z2602⟩,Z3716⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5115 u20 20) u84 84) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5669 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),Z6890,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R (R Z5138 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1963,(R (R Z5702 u117 117) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2937 57),Z6965,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z269,(R Z4627 u109 109),Z269,Z269⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5233,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 Z2166 108),(R (R Z5833 u109 109) u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3318,Z7702,Z3318,Z3318⟩⟩,⟨⟨Z436,(R (R Z4910 u20 20) u84 84),Z436,Z436⟩,⟨(R u62 Z1510 62),(R (R Z5439 u96 96) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6180,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5039 u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1757,(R Z5578 u120 120),Z1757,Z1757⟩,⟨(R (R Z2664 u99 99) u119 119),(R Z6632 u99 99),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R (R Z5155 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5734 u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2963 121),Z7010,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4748 u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5259,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2276 108),(R (R Z5869 u117 117) u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3357,(R Z7760 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z515,Z4931,Z515,Z515⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5482 u109 109),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6260,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3617⟩,⟨⟨Z811,(R (R (R Z5065 u20 20) u84 84) u109 109),Z811,Z811⟩,⟨Z1822,(R (R Z5613 u96 96) u117 117),Z1822,Z1822⟩,⟨Z2694,(R Z6832 u99 99),Z2694,Z2694⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,(R (R Z5765 u109 109) u120 120),Z2053,Z2053⟩,⟨(R u121 Z3058 121),(R Z7255 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4778 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,Z5283,Z1378,Z1378⟩,⟨(R Z2316 u61 61),Z5988,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,Z7846,Z3427,Z3427⟩⟩,⟨⟨Z609,(R Z4979 u96 96),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5511 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2566,Z6416,Z2566,Z2566⟩,Z3672⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u99 99),(R (R Z5644 u96 96) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2774 62),(R Z6864 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3876⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4516,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨(R u57 Z2095 57),Z5800,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3190 62),Z7365,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4853 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1459,Z5419,Z1459,Z1459⟩,⟨(R u126 Z2386 126),Z6060,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3498⟩,⟨⟨(R Z678 u16 16),(R Z5008 u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1731,(R Z5534 u109 109),Z1731,Z1731⟩,⟨(R Z2610 u122 122),Z6512,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3733⟩,⟨⟨Z943,(R (R (R (R Z5119 u20 20) u84 84) u96 96) u109 109),Z943,Z943⟩,⟨Z1924,(R Z5677 u120 120),Z1924,Z1924⟩,⟨(R u55 Z2828 55),(R Z6894 u99 99),(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u117 117),(R (R Z5142 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1972,Z5710,Z1972,Z1972⟩,⟨(R u57 Z2945 57),(R Z6975 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R (R Z4639 u109 109) u120 120),Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z5238 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R (R Z5847 u117 117) u120 120),Z2189,Z2189⟩,⟨Z3325,(R Z7713 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4914 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R Z2452 u127 127),(R Z6196 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3575⟩,⟨⟨(R u71 Z742 71),(R Z5044 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R Z5588 u96 96),Z1761,Z1761⟩,⟨Z2668,Z6661,Z2668,Z2668⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R (R Z5160 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5740 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7126,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z5264 u117 117),Z1358,Z1358⟩,⟨(R u108 Z2285 108),Z5902,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3375,Z7774,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),Z4935,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1605 u127 127),(R Z5490 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6276,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3635⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1830,(R (R Z5621 u96 96) u117 117),Z1830,Z1830⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6840 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4439 u96 96) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2067,Z5777,Z2067,Z2067⟩,⟨(R (R Z3092 u44 44) u64 64),Z7267,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4800 u76 76) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R Z5290 u109 109),Z1387,Z1387⟩,⟨(R Z2321 u61 61),(R Z6004 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3439⟩,⟨⟨Z625,(R Z4985 u96 96),Z625,Z625⟩,⟨(R u1 Z1678 1),(R Z5515 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2584,Z6432,Z2584,Z2584⟩,Z3691⟩,⟨⟨(R Z887 u20 20),(R (R Z5104 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z5653,Z1885,Z1885⟩,⟨(R u62 Z2783 62),Z6875,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R Z4543 u120 120),Z194,Z194⟩,⟨(R Z1205 u20 20),Z5220,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),(R Z5812 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7513,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4873 u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u61 61),(R Z5423 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2393 126),Z6084,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩,⟨⟨Z683,(R Z5018 u120 120),Z683,Z683⟩,⟨Z1741,Z5545,Z1741,Z1741⟩,⟨(R u55 Z2619 55),(R Z6548 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3739⟩,⟨⟨(R Z966 u84 84),(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5685 u109 109),Z1931,Z1931⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6899,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28928 ok28928)
