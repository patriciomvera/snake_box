import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s27648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125352782102539) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 1035927977370370102) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 936831191234035732) (lf 57729796874249) (lf 57729796874249)) (lf 131407076245678)) (node (node (lf 221195) (lf 109958679560216) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 1035937873914544200) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 972862188887408666) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 3288604689) (lf 8486484144393913319452) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 119855224127578) (lf 3959873587) (lf 3959873587)) (node (lf 14564368585) (lf 999895881279586352) (lf 14564368585) (lf 14564368585)) (lf 3260753)) (node (node (lf 85232590957989897410068490) (lf 954862082821095476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 1071961174046523400) (lf 105015844192414) (lf 105015844192414)) (lf 61029942616103) (lf 1026919680415924276))) (node (node (node (lf 1335429) (lf 9060728952) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 1026922977675739194) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 118759604551700) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 64877763379250)) (node (node (lf 95118293082253) (lf 7516897304) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1035940071998275660) (lf 26941055082509) (lf 26941055082509)) (node (lf 941365585509941392) (lf 972865487422292000) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293463)) (node (node (lf 1812111379) (lf 819749698234925100) (lf 1812111379) (lf 1812111379)) (node (lf 101167217918116) (lf 6051162634893771505672) (lf 101167217918116) (lf 101167217918116)) (node (lf 1826911) (lf 972888582937837642) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 18143888236557) (lf 8486529193584326639668) (lf 18143888236557) (lf 18143888236557)) (node (lf 1017928978064261315) (lf 972852293282758664) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 1071983720075411622) (lf 100064618856502))) (node (node (node (lf 2483101701) (lf 819754091852234776) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 8456421440) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 855774099220496406) (lf 44535388921925) (lf 44535388921925)) (lf 7986798679)) (node (node (lf 647185) (lf 128650377510936) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1026937271729553492) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547348) (lf 828759099599880230) (lf 48384216547348) (lf 48384216547348)) (lf 3211559)) (node (node (lf 46732801187861) (lf 8486529189186280128556) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 675614715459846152) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777825) (lf 999917870841004100) (lf 1777825) (lf 1777825)) (lf 125353386082328)) (node (node (lf 6375612447) (lf 100061330014262) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 999876089398591500) (lf 56630687948871) (lf 56630687948871)) (lf 1925227) (lf 9329049664))) (node (node (node (lf 581639) (lf 100063074762776) (lf 581639) (lf 581639)) (node (lf 101166211170440) (lf 954873080219074632) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376005711) (lf 82470351962134) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 1695883) (lf 837755300114546716) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 126451354222678) (lf 1450033) (lf 1450033)) (node (lf 4353827965996922093590) (lf 855780697632538666) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3227973)) (node (node (lf 819742003734659206) (lf 900818886352961588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959767066) (lf 6494019600652427411464) (lf 3959767066) (lf 3959767066)) (lf 1876069) (lf 85771236081692)) (node (node (lf 35736342749209) (lf 8412670160794827784246) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729259987013) (lf 855774098549407756) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 125353654517846)))) (node (node (node (node (lf 548869) (lf 126453166309478) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 100063612108854) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 101165404733460) (lf 114912455614601) (lf 114912455614601)) (lf 62129856716849)) (node (node (lf 1269899) (lf 112157702848536) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 109959216758856) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396576851988690042896) (lf 855780696961450016) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293455)) (node (node (lf 10805715085) (lf 1026906485001322524) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1053967665184194660) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083914) (lf 118760007991384) (lf 51683154083914) (lf 51683154083914)) (lf 3227993)) (node (node (lf 102814874558611) (lf 954862084565925940) (lf 102814874558611) (lf 102814874558611)) (node (lf 532528) (lf 972852292208853000) (lf 532528) (lf 532528)) (lf 61029808136231) (lf 98965375549492))) (node (node (node (lf 1335431) (lf 900805692213133336) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 102262635364410) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 12751536148) (lf 129206509478091) (lf 129206509478091)) (lf 1859795)) (node (node (lf 112710479093893) (lf 1035947767908483096) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299260428) (lf 112158642733132) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107619411) (lf 855777398694952996) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 12013723795) (lf 7822320301741961707564) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 630578719186059272) (lf 1499191) (lf 1499191)) (node (lf 12913288357382309134366) (lf 1071971073275052112) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3219847)) (node (node (lf 17594132414476) (lf 1035926877858742324) (lf 17594132414476) (lf 17594132414476)) (node (lf 55530505183301) (lf 720652908340871180) (lf 55530505183301) (lf 55530505183301)) (lf 62129454243941) (lf 102262098051083))) (node (node (node (lf 4630618117) (lf 1026919677798285336) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 1035953265466703936) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099844) (lf 7674593214670058078230) (lf 43985633099844) (lf 43985633099844)) (lf 16577773750)) (node (node (lf 385031) (lf 8456699928) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 1053958869091172436) (lf 7449468967) (lf 7449468967)) (node (lf 14497259730) (lf 891813892429758502) (lf 14497259730) (lf 14497259730)) (lf 3162411)) (node (node (lf 30238247673875) (lf 1053936878858616876) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 675614717875765256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 936857581124190278) (lf 6913040483) (lf 6913040483)) (lf 9329049624)) (node (node (lf 10805829787) (lf 7822320307239519846454) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 7453160222693544607756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 60480320978986) (lf 9060728896))) (node (node (node (lf 1630343) (lf 102262634922008) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 1053952271081717832) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 972859989864153110) (lf 7449731147) (lf 7449731147)) (lf 3326211)) (node (node (lf 1433759) (lf 7822320292945868685340) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 128650914381910) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603545) (lf 1071961176328224810) (lf 48934106603545) (lf 48934106603545)) (lf 3211591)) (node (node (lf 18143619768329) (lf 98963563216948) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 7674638242969750470664) (lf 105015911276699) (lf 105015911276699)) (lf 57731139018789) (lf 1035922481624170540)) (node (node (lf 35736342700049) (lf 1026920777310191670) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120453641) (lf 855777397084340236) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574823) (lf 9329049686)))) (node (node (node (node (lf 286731) (lf 128651921129578) (lf 286731) (lf 286731)) (node (lf 10773348923200854310916) (lf 102262634971194) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362699792520) (lf 101165807435796) (lf 114362699792520) (lf 114362699792520)) (lf 62129789599792)) (node (node (lf 42333143932933) (lf 1035944469373550616) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 954875278705459276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716465226405969936) (lf 104464342614048) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3227925)) (node (node (lf 11879456905) (lf 1053928082765594652) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1053968764695822438) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 122058139484228) (lf 122610245066907) (lf 122610245066907)) (lf 3211615)) (node (node (lf 120409073901723) (lf 1053941275965440052) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 7969885227341442498568) (lf 4765294659) (lf 4765294659)) (lf 131407143526567) (lf 98964502642699))) (node (node (node (lf 1597579) (lf 85769960259608) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 112158239719488) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 936859778536783892) (lf 129207314800843) (lf 129207314800843)) (lf 2023543)) (node (node (lf 7526974222789667537028) (lf 1053967664244621336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 116555749441620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 101166076166180) (lf 14295916739) (lf 14295916739)) (lf 3211553)) (node (node (lf 945853788618670227) (lf 918828890037256236) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 531454995955236886) (lf 101164196724744) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14967054545) (lf 130854635290728) (lf 14967054545) (lf 14967054545)) (lf 85771235328024)) (node (node (lf 87971467575436) (lf 98964100481076) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021381) (lf 792710503452540940) (lf 55531042021381) (lf 55531042021381)) (lf 62129454243913) (lf 102263910498362))) (node (node (node (lf 9463472261) (lf 98964099989528) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 128650914381888) (lf 12416508041) (lf 12416508041)) (node (lf 114362968260748) (lf 972878684648833046) (lf 114362968260748) (lf 114362968260748)) (lf 8121024600)) (node (node (lf 81605370723245044590002182) (lf 7527082315773431414812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1035947767908483158) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 999900283486847014) (lf 52232775720983) (lf 52232775720983)) (lf 3178801)) (node (node (lf 84023517438318590189256710) (lf 819754093999734836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 7969714090555602108424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772459235) (lf 8781650087062056714310) (lf 15772459235) (lf 15772459235)) (lf 9060728856)) (node (node (lf 10671579287) (lf 900819988549009462) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 828747003226963980) (lf 927851487757353094) (lf 927851487757353094)) (lf 131407411962027) (lf 109959216431111))) (node (node (node (lf 9740205138888510980100) (lf 125351036977176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 981894677983346760) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7969714100451206758426) (lf 14027448523) (lf 14027448523)) (lf 3260681)) (node (node (lf 1187857) (lf 918820093407363100) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1026940569324912730) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 104465416355888) (lf 66526426865737) (lf 66526426865737)) (lf 3342663)) (node (node (lf 48930482233365) (lf 8412616116499787612212) (lf 48930482233365) (lf 48930482233365)) (node (lf 104466155454618) (lf 972878683709308936) (lf 104466155454618) (lf 104466155454618)) (lf 57181383196708) (lf 94567060668460)) (node (node (lf 10805813393) (lf 100064014549046) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 104465953816588) (lf 48933703852101) (lf 48933703852101)) (lf 69826438291503) (lf 9329115222)))) (node (node (node (node (lf 548899) (lf 8053981195) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 8412670162993851039802) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 101166075904020) (lf 1663051) (lf 1663051)) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 116556688949272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 981896877006602316) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 1071961175657136160) (lf 14027432137) (lf 14027432137)) (lf 3162391)) (node (node (lf 14027202705) (lf 7379508371979579588652) (lf 14027202705) (lf 14027202705)) (node (lf 3557179428) (lf 128650914431082) (lf 3557179428) (lf 3557179428)) (node (lf 122060489244826) (lf 130854232637544) (lf 122060489244826) (lf 122060489244826)) (lf 3342697)) (node (node (lf 8043618172539944263818) (lf 8412697181293080428596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 7969930263337716285448) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 1026920777309929483))) (node (node (node (lf 7158066364012550996100) (lf 94563771711512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 116556286296128) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478226456714) (lf 855771900197208086) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147447)) (node (node (lf 139275) (lf 1053968763756265496) (lf 139275) (lf 139275)) (node (lf 95119165653132) (lf 981901275053113428) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 104464611344420) (lf 1744981) (lf 1744981)) (lf 3178789)) (node (node (lf 29139004497941) (lf 954857687458938924) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505339063) (lf 6124994647185017716744) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966988961) (lf 108858631045188) (lf 14966988961) (lf 14966988961)) (lf 116557292929048)) (node (node (lf 10738704524) (lf 837769593765707830) (lf 10738704524) (lf 10738704524)) (node (lf 97926681115943860034904068) (lf 891789696731086860) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500738633) (lf 9328836672))) (node (node (node (lf 1105927) (lf 100061329932312) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 954873077937373256) (lf 12416589961) (lf 12416589961)) (node (lf 13960323212) (lf 104463671820310) (lf 13960323212) (lf 13960323212)) (lf 8523726942)) (node (node (lf 1433745) (lf 810733702887145500) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1053967664244621398) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907527) (lf 909831589474156582) (lf 65427317907527) (lf 65427317907527)) (lf 3326257)) (node (node (lf 819742003734659206) (lf 819754096281436212) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 828752500516749320) (lf 1531963) (lf 1531963)) (lf 15504007363) (lf 1035913685531148316)) (node (node (lf 14966579351) (lf 918834387595395126) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 828750301761896460) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857656139946) (lf 116557561380948))) (node (node (node (lf 13490069641) (lf 954873077803057176) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1026930674659786824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 792718203792261146) (lf 13893198023) (lf 13893198023)) (lf 3195149)) (node (node (lf 5435957261) (lf 954848890963263516) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1035947769116541018) (lf 3691421747) (lf 3691421747)) (node (lf 12691760790363645214744) (lf 104465416650800) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3342667)) (node (node (lf 50031738724379) (lf 7822338320538517733428) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 909831587460890632) (lf 105015911309487) (lf 105015911309487)) (lf 15369781412) (lf 98960341893131)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 972881982512627724) (lf 48933166948361) (lf 48933166948361)) (lf 131407344877774) (lf 119854821228555))))) (node (node (node (node (node (lf 90117) (lf 1053968765970890854) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1035927977907241014) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 972859988789870612) (lf 57730333745161) (lf 57730333745161)) (lf 1076488969238724782)) (node (node (lf 352267) (lf 109959216431128) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 1053952271484534856) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 828752502127362080) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 5436088337) (lf 981870488190664732) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 1035953266137808996) (lf 3691405347) (lf 3691405347)) (node (lf 14564360392) (lf 1071953475720249392) (lf 14564360392) (lf 14564360392)) (lf 3293521)) (node (node (lf 87421711769747) (lf 8043735278220454035508) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 891787497708224520) (lf 105015844126878) (lf 105015844126878)) (lf 57731273252903) (lf 1035926879670681652))) (node (node (node (lf 1597573) (lf 8456699915) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1035930176393625658) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 12751241236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023651)) (node (node (lf 112710479126669) (lf 8053768216) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309604) (lf 1035940072535146572) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728595) (lf 828753601907441700) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 5570207763) (lf 837764096744439852) (lf 5570207763) (lf 5570207763)) (node (lf 12349513906) (lf 6272523563778688778248) (lf 12349513906) (lf 12349513906)) (node (lf 69825364451415) (lf 111063425941578) (lf 69825364451415) (lf 69825364451415)) (lf 3342703)) (node (node (lf 15944730714125) (lf 1026919678603984948) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 999873891047030792) (lf 46734412128323) (lf 46734412128323)) (lf 1108012517094375590) (lf 100064014286859))) (node (node (node (lf 4630585349) (lf 900818886352863256) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1026940568519524416) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 828753600967917590) (lf 44535388921869) (lf 44535388921869)) (lf 7986798647)) (node (node (lf 253963) (lf 128650914381848) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 1035944470044786772) (lf 7449485359) (lf 7449485359)) (node (lf 46734747664404) (lf 8781442903887011250214) (lf 46734747664404) (lf 46734747664404)) (lf 3227943)) (node (node (lf 83417800140907063963435012) (lf 1026915280557473836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 7305586267904576503816) (lf 105015642742935) (lf 105015642742935)) (node (lf 1712289) (lf 118754235842628) (lf 1712289) (lf 1712289)) (lf 125353654517784)) (node (node (lf 2080595991) (lf 1026920777310011446) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 76972793430028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61030076604459) (lf 9060679744))) (node (node (node (lf 1122439) (lf 100063611633688) (lf 1122439) (lf 1122439)) (node (lf 101166882275464) (lf 954873080621727816) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 7674737329858134196246) (lf 7449747535) (lf 7449747535)) (lf 3252619)) (node (node (lf 1302663) (lf 837755300651417628) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 126451891093590) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 8781442906086034505770) (lf 1777753) (lf 1777753)) (lf 3260741)) (node (node (lf 18143619768341) (lf 954862082686713908) (lf 18143619768341) (lf 18143619768341)) (node (lf 32438948806682) (lf 828755799051681800) (lf 32438948806682) (lf 32438948806682)) (lf 57731139264581) (lf 810742494416699403)) (node (node (lf 18143888220177) (lf 8486457137089800208438) (lf 18143888220177) (lf 18143888220177)) (node (lf 40136939708425) (lf 828753600296828940) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929895) (lf 126452897726550)))) (node (node (node (node (lf 155655) (lf 126452293746699) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 100064014762038) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502125705) (lf 104463939616788) (lf 119310502125705) (lf 119310502125705)) (lf 62129454063665)) (node (node (lf 1400971) (lf 112158239719448) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 109959619412040) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901283135817486237712) (lf 792721502327144480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326223)) (node (node (lf 11879456909) (lf 1026906485403975708) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 125352379547748) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083866) (lf 130854635896942) (lf 51683154083866) (lf 51683154083866)) (lf 3277145)) (node (node (lf 120407060603027) (lf 954862085102796852) (lf 120407060603027) (lf 120407060603027)) (node (lf 532512) (lf 74773770567688) (lf 532512) (lf 532512)) (lf 65427854647335) (lf 98965107179572))) (node (node (node (lf 1597575) (lf 954848888546885656) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 102263038017594) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 130854635290644) (lf 120410282221763) (lf 120410282221763)) (lf 1859763)) (node (node (lf 112711552835717) (lf 119854284357656) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1026937269984608340) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 828759099465662500) (lf 6107586627) (lf 6107586627)) (lf 3277083)) (node (node (lf 14161207443) (lf 900814489246040108) (lf 14161207443) (lf 14161207443)) (node (lf 30239925518358) (lf 7453115184498247565320) (lf 30239925518358) (lf 30239925518358)) (node (lf 14967070927) (lf 118760007336024) (lf 14967070927) (lf 14967070927)) (lf 85771235328007)) (node (node (lf 15944663597068) (lf 1035926878395613236) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042054213) (lf 738667307118788620) (lf 55531042054213) (lf 55531042054213)) (lf 66527500755045) (lf 102263910432826))) (node (node (node (lf 2483200005) (lf 1035926877187244056) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 125352379449408) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 855780696290361366) (lf 42336164282380) (lf 42336164282380)) (lf 66528373178456)) (node (node (lf 385055) (lf 774704905331245084) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 116556286525524) (lf 11879702699) (lf 11879702699)) (node (lf 1745106) (lf 909828290939273254) (lf 1745106) (lf 1745106)) (lf 3195179)) (node (node (lf 30238650343447) (lf 94566053969964) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 855768600722751496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 8191327255104513048646) (lf 7181475939) (lf 7181475939)) (lf 9060679704)) (node (node (lf 10805829783) (lf 900819986804178998) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 7674521151578461880332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 60480320782378) (lf 109960223178824))) (node (node (node (lf 1122313) (lf 102263037575192) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 109958679674952) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 6272613645666841002010) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 1695903) (lf 8412616103305648078876) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8053981270) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 8781541985277836836906) (lf 66526426882121) (lf 66526426882121)) (lf 3227975)) (node (node (lf 48930482233367) (lf 98964100087860) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 792708308187611144) (lf 105015911211163) (lf 105015911211163)) (lf 57181383442500) (lf 94565516541959)) (node (node (lf 10625473221738958618640) (lf 1035927976699150390) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57730333745223) (lf 855780695619272716) (lf 57730333745223) (lf 57730333745223)) (lf 62129856897071) (lf 8053768199)))) (node (node (node (node (lf 548875) (lf 128650914381835) (lf 548875) (lf 548875)) (node (lf 10773348927598900822020) (lf 900822188109135930) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118760746303624) (lf 104464342319124) (lf 118760746303624) (lf 118760746303624)) (lf 62129386946608)) (node (node (lf 42334217805837) (lf 1053958868151468056) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 954875279242330188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912858317001) (lf 936853186835775520) (lf 114912858317001) (lf 114912858317001)) (lf 3277077)) (node (node (lf 14026940553) (lf 85769960947740) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 126451891175526) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 130854232637508) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 120409073868947) (lf 98963563397172) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 8191246156226359771144) (lf 5033730115) (lf 5033730115)) (lf 127008828350631) (lf 837769590141796363))) (node (node (node (lf 1335443) (lf 85770362912792) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 116554004594752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 118754235842580) (lf 129207314768067) (lf 129207314768067)) (lf 8523817079)) (node (node (lf 7527046280383705464964) (lf 125351842578456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 116556286312532) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916691) (lf 936849888569327652) (lf 14295916691) (lf 14295916691)) (lf 3244321)) (node (node (lf 46730922074131) (lf 954857684774584364) (lf 46730922074131) (lf 46730922074131)) (node (lf 64874877337622) (lf 104462731608072) (lf 64874877337622) (lf 64874877337622)) (node (lf 1827033) (lf 936857579513495620) (lf 1827033) (lf 1827033)) (lf 98965375057944)) (node (node (lf 10738704538) (lf 98964503134260) (lf 10738704538) (lf 10738704538)) (node (lf 97926090784102505085681668) (lf 101164465160204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500755017) (lf 102263037575179))) (node (node (node (lf 11074084997) (lf 98964502642712) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 8053981248) (lf 12416589989) (lf 12416589989)) (node (lf 114362968260748) (lf 891817189890899990) (lf 114362968260748) (lf 114362968260748)) (lf 69826908110942)) (node (node (lf 1187979) (lf 8043591149838238384156) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 119854821228630) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 101166210678822) (lf 48934106488855) (lf 48934106488855)) (lf 3211569)) (node (node (lf 84023517546404981246148614) (lf 8412535051706494795828) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 720650714149552136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 972891875701358672) (lf 15369789635) (lf 15369789635)) (lf 810733704162213916)) (node (node (lf 12819095707) (lf 900819989085880374) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 855768600991186956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411765419) (lf 109960223457352))) (node (node (node (lf 9740205143286557491204) (lf 8053587992) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 8486529204579442917448) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 828753601236353050) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 1140957193) (lf 8043735265026314502172) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1026940569861783642) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 891817191635730480) (lf 48933972287513) (lf 48933972287513)) (lf 3162443)) (node (node (lf 48929945329673) (lf 8486403092794760036404) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466155389082) (lf 1071957875511640072) (lf 104466155389082) (lf 104466155389082)) (lf 1876194) (lf 94566053412875)) (node (node (lf 88521290514576) (lf 8412697182392592056374) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874309) (lf 101164465553420) (lf 57729796874309) (lf 57729796874309)) (lf 110620845065368920025317422) (lf 9060728918)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329115248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 954865383637680186) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 101166210138132) (lf 50033081294923) (lf 50033081294923)) (lf 811091)) (node (node (lf 81000834017453136398098442) (lf 125351037157400) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 8486529206778466173004) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 891800691847757856) (lf 114912724066449) (lf 114912724066449)) (lf 3211543)) (node (node (lf 7674638256168252833928) (lf 810742498980167724) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557179412) (lf 128651317149802) (lf 3557179412) (lf 3557179412)) (node (lf 122060489179290) (lf 118760007204932) (lf 122060489179290) (lf 122060489179290)) (lf 3162479)) (node (node (lf 8043618172539877081226) (lf 981883682330198068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 8191291192222633558024) (lf 15235342531) (lf 15235342531)) (lf 135805189808295) (lf 100063074762763))) (node (node (node (lf 1089541) (lf 94565516541976) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 125351037157440) (lf 12282290339) (lf 12282290339)) (node (lf 8634058123378647646346) (lf 7969714098252183502870) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523800679)) (node (node (lf 139271) (lf 126451354222616) (lf 139271) (lf 139271)) (node (lf 96768634421388) (lf 8486529211176512684116) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972369429) (lf 828755801064947750) (lf 48933972369429) (lf 48933972369429)) (lf 3195173)) (node (node (lf 46731190542357) (lf 94566053756972) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 6493929528659879837704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826977) (lf 972888576092618820) (lf 1826977) (lf 1826977)) (lf 116557561364504)) (node (node (lf 1302559) (lf 837769594302578742) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 909804095509004300) (lf 1630279) (lf 1630279)) (lf 66528037642313) (lf 125351036977163))) (node (node (node (lf 73735) (lf 981884780365135896) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 8412670170690432434248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 891795194289618966) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 1695889) (lf 8412535038512355262492) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 125351842578518) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 972881984257458214) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 86871553228934) (lf 819754096684089396) (lf 86871553228934) (lf 86871553228934)) (node (lf 32439015923739) (lf 855774098280972296) (lf 32439015923739) (lf 32439015923739)) (lf 15504007331) (lf 85771236016156)) (node (node (lf 14966841503) (lf 918834387998048310) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 855771899526119436) (lf 1646665) (lf 1646665)) (lf 130857655943338) (lf 1035944469373550603))) (node (node (node (lf 900799099506311300) (lf 109956934729752) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 8634112164368642523208) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 8781442897289941483546) (lf 14966972619) (lf 14966972619)) (lf 3244301)) (node (node (lf 2214731785) (lf 1026906483659030556) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1053962167626055770) (lf 3959857203) (lf 3959857203)) (node (lf 103972048106303450790821912) (lf 8781541988576371720240) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 918833285802065972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 936853185225162760) (lf 105015911309471) (lf 105015911309471)) (lf 1876132) (lf 918833289358835764)) (node (node (lf 2886000675) (lf 1026920778115612726) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 104463000731660) (lf 57729259970569) (lf 57729259970569)) (lf 131407344877742) (lf 119856096542810))))) (node (node (node (node (node (lf 155653) (lf 126452897874022) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1035927978309894198) (lf 15235113123) (lf 15235113123)) (node (lf 3837319128084159971396) (lf 82470351585300) (lf 3837319128084159971396) (lf 3837319128084159971396)) (lf 62129856913489)) (node (node (lf 614411) (lf 109959619084312) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 1053952272021405768) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 828753601639006240) (lf 1712209) (lf 1712209)) (lf 3244303)) (node (node (lf 5436219409) (lf 981870488727535644) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 1035953266674679908) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 108864403341382) (lf 1794139) (lf 1794139)) (lf 3342673)) (node (node (lf 102815008792731) (lf 8412670159695316156468) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 909801896486141960) (lf 105015575691422) (lf 105015575691422)) (lf 56631493189671) (lf 98963563118599))) (node (node (node (lf 1138823) (lf 9329164408) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 1035930176930496570) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 114361960628244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023635)) (node (node (lf 112711552868493) (lf 8456421400) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 1053954471044661324) (lf 26391299309580) (lf 26391299309580)) (node (lf 5839167571) (lf 855775199671664676) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 1812127763) (lf 94565516705836) (lf 1812127763) (lf 1812127763)) (node (lf 12148162724) (lf 6493884492663606050824) (lf 12148162724) (lf 12148162724)) (node (lf 12913148743045081579550) (lf 972891881472720976) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3252619)) (node (node (lf 18143888187405) (lf 1026919679140855860) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 675616911396077580) (lf 55531042021443) (lf 55531042021443)) (lf 1108016365720617126) (lf 1035930178205564986))) (node (node (node (lf 1409392645) (lf 954862082686615576) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 119854284357696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 855775198732140566) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575)) (node (node (lf 385035) (lf 8053981208) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 1035944470581657684) (lf 3154468903) (lf 3154468903)) (node (lf 14497259730) (lf 104465954029606) (lf 14497259730) (lf 14497259730)) (lf 3309863)) (node (node (lf 83418980732527781374738436) (lf 1026915281094344748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505322663) (lf 7674521149379438624776) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060287901856) (lf 7969930297422576746566) (lf 122060287901856) (lf 122060287901856)) (lf 126452897726488)) (node (node (lf 6375596059) (lf 100063074844726) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1071933684510261260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 58830516477995) (lf 8053587979))) (node (node (node (lf 1237127) (lf 1026922976333217816) (lf 1237127) (lf 1237127)) (node (lf 101166882259080) (lf 1026930672914841672) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 7674755344256643710998) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 1433735) (lf 1026906483658850332) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 126452293746774) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603593) (lf 972881984525893674) (lf 48934106603593) (lf 48934106603593)) (lf 3342661)) (node (node (lf 13745439023113) (lf 98961818386484) (lf 13745439023113) (lf 13745439023113)) (node (lf 32438948806682) (lf 855777396815904776) (lf 32438948806682) (lf 32438948806682)) (lf 57731139264549) (lf 819749693805658123)) (node (node (lf 35736342732825) (lf 954863184077553718) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 855775198061051916) (lf 48933703852103) (lf 48933703852103)) (lf 69826572574827) (lf 126450683002891)))) (node (node (node (node (lf 548871) (lf 128652189499498) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 100064014827574) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 972862187813158932) (lf 119311039013001) (lf 119311039013001)) (lf 62129789796432)) (node (node (lf 1663115) (lf 116554004594712) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 109959619477576) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716465226540220432) (lf 104465953980448) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3178773)) (node (node (lf 14026940557) (lf 1035913683719208988) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 125352782200932) (lf 12550856883) (lf 12550856883)) (node (lf 50033282596890) (lf 111063023042628) (lf 50033282596890) (lf 50033282596890)) (lf 3342681)) (node (node (lf 120409073885339) (lf 954862085505450036) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362469408) (lf 7453376393276635529224) (lf 4362469408) (lf 4362469408)) (lf 4353927054535982596134) (lf 98964099989515))) (node (node (node (lf 1204363) (lf 1026906483658555416) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 102263038083130) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 111055641018388) (lf 129206375243971) (lf 129206375243971)) (lf 1728691)) (node (node (lf 112711552966797) (lf 119854821228568) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1035944469373567060) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 855780697229885476) (lf 6107586579) (lf 6107586579)) (lf 3326235)) (node (node (lf 12013756563) (lf 900814491527741484) (lf 12013756563) (lf 12013756563)) (node (lf 64874877435942) (lf 7674476113383164837896) (lf 64874877435942) (lf 64874877435942)) (node (lf 14967070879) (lf 1071975471321563224) (lf 14967070879) (lf 14967070879)) (lf 9329115143)) (node (node (lf 17594132365324) (lf 1035926878798266420) (lf 17594132365324) (lf 17594132365324)) (node (lf 55531042086981) (lf 747674506507747340) (lf 55531042086981) (lf 55531042086981)) (lf 57731273498697) (lf 102262634921991))) (node (node (node (lf 4630683653) (lf 1053941275965161496) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 126451354222656) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 8781442895090918227990) (lf 114912724082829) (lf 114912724082829)) (lf 8121139304)) (node (node (lf 647199) (lf 774704905868115996) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 116556689178708) (lf 11879702695) (lf 11879702695)) (node (lf 1769685) (lf 936849888703545382) (lf 1769685) (lf 1769685)) (lf 3244331)) (node (node (lf 47832447000599) (lf 94566456623148) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7305604282303086018568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 972886378143219782) (lf 7181492323) (lf 7181492323)) (lf 8053260299)) (node (node (lf 12819112095) (lf 8412616117599299239990) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 6125012663782550487052) (lf 127007083520195) (lf 127007083520195)) (lf 58830449360938) (lf 1035937874518523976))) (node (node (node (lf 9739988966106397196292) (lf 116553870213144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438613270563) (lf 109959216545864) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 828750302701420570) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 1695919) (lf 900805695434719260) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 8456634454) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106505241) (lf 104465954111536) (lf 48934106505241) (lf 48934106505241)) (lf 3260743)) (node (node (lf 48929945346057) (lf 7822320306140008218676) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 104465953783816) (lf 102816351084699) (lf 102816351084699)) (lf 57181383442468) (lf 94565516541963)) (node (node (lf 10625612834976808763408) (lf 100063075024950) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964745) (lf 792710507210866700) (lf 48933166964745) (lf 48933166964745)) (lf 69826438324327) (lf 9060679766)))) (node (node (node (node (lf 286739) (lf 128652189565034) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 900822188511789114) (lf 11611185315) (lf 11611185315)) (node (lf 972891882211819656) (lf 972865486348091412) (lf 972891882211819656) (lf 972891882211819656)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 116555749425176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 112157702930508) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448525) (lf 972881983854805024) (lf 14027448525) (lf 14027448525)) (lf 3293461)) (node (node (lf 11879587985) (lf 85770363600924) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 126452293828710) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1071965575314260038) (lf 120410684874907) (lf 120410684874907)) (lf 3342687)) (node (node (lf 6862900449933387776138) (lf 98964100268084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 891787499989942280) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 100059853537291))) (node (node (node (lf 1597587) (lf 918828887084204056) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1026937269984591936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 6125039690877872898070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147495)) (node (node (lf 7527046286980976582794) (lf 125352379449368) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 116556688965716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 999900283352629284) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 29139004465171) (lf 954857686519414828) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 972852292208459784) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054497) (lf 972886377069330500) (lf 14967054497) (lf 14967054497)) (lf 109960223064088)) (node (node (lf 87971467575436) (lf 98964503199796) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681079912863791333380) (lf 104463000043532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642341) (lf 109960223064128))) (node (node (node (lf 11074117765) (lf 900819985864507416) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 8456699968) (lf 11879620745) (lf 11879620745)) (node (lf 114362968260748) (lf 972881983183716374) (lf 114362968260748) (lf 114362968260748)) (lf 8523792494)) (node (node (lf 1187975) (lf 8412526031313100505116) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 119855223881814) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 1071957877524906022) (lf 52232641470535) (lf 52232641470535)) (lf 3244337)) (node (node (lf 84023517546408279781031942) (lf 8486322028001467220020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 6272631650169745866760) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 999913473465630800) (lf 15369789603) (lf 15369789603)) (lf 900805696709787676)) (node (node (lf 14966579355) (lf 900819989488533558) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 7969687071156861091852) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 129207851638955) (lf 109960491892808))) (node (node (node (lf 9740205143287027277830) (lf 8456241176) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831861283) (lf 1026930673720262728) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 855775199000576026) (lf 14966989007) (lf 14966989007)) (lf 3326217)) (node (node (lf 2214731789) (lf 8412670146501176623132) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 1026940570264436826) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865689) (lf 909831590145245232) (lf 66526426865689) (lf 66526426865689)) (lf 3195211)) (node (node (lf 48930482233353) (lf 900818889037381684) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816283967642) (lf 104462732001288) (lf 102816283967642) (lf 102816283967642)) (lf 15369781412) (lf 94567329103916)) (node (node (lf 1335331) (lf 981884781841825846) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 909828289194442764) (lf 44535120437257) (lf 44535120437257)) (lf 131407411994831) (lf 8456421387)))) (node (node (node (node (lf 1138821) (lf 9060728944) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 102262635151418) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 104465416192020) (lf 58829979623499) (lf 58829979623499)) (lf 811059)) (node (node (lf 81000834017453136196747268) (lf 126450683002904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 1026932872743518284) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 87967910101024) (lf 14027432081) (lf 14027432081)) (lf 3227927)) (node (node (lf 1204243) (lf 8412535047308448284716) (lf 1204243) (lf 1204243)) (node (lf 3557064724) (lf 8456700016) (lf 3557064724) (lf 3557064724)) (node (lf 120410617757850) (lf 12751536196) (lf 120410617757850) (lf 120410617757850)) (lf 3244399)) (node (node (lf 1286173) (lf 981883682867068980) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 936823496263729160) (lf 14161633475) (lf 14161633475)) (lf 1108016365720846534) (lf 100064618807350))) (node (node (node (lf 872488965) (lf 94566053412888) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 7516897344) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 720658410730946582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800663)) (node (node (lf 253969) (lf 126451891093528) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1026937270790029396) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 855777398829170726) (lf 48933972254741) (lf 48933972254741)) (lf 3227941)) (node (node (lf 46730922074117) (lf 981879284820557868) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802102669463) (lf 828744803935240200) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777873) (lf 972891874627551300) (lf 1777873) (lf 1777873)) (lf 9060401176)) (node (node (lf 2214846491) (lf 900819985864589366) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 936825693675880460) (lf 56630687899719) (lf 56630687899719)) (lf 13282160193960349040712) (lf 125353654517824))) (node (node (node (lf 188423) (lf 1026920777309929496) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 8634031099575349706824) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 909809593067536406) (lf 5436465227) (lf 5436465227)) (lf 3187075)) (node (node (lf 1302667) (lf 819740901605031964) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 125352379449430) (lf 16040583343) (lf 16040583343)) (node (lf 4353854988144777773126) (lf 104464745562150) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178821)) (node (node (lf 100065692762246) (lf 837768494254080052) (lf 100065692762246) (lf 100065692762246)) (node (lf 3959832618) (lf 828753600028393480) (lf 3959832618) (lf 3959832618)) (lf 15772442819) (lf 85769960259591)) (node (node (lf 1318945) (lf 954863182332723254) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 7969714092754625363980) (lf 44535120453701) (lf 44535120453701)) (lf 129207784521898) (lf 116555749425163))) (node (node (node (lf 1138699) (lf 1026930672914726936) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1035937872975020104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 101165405077530) (lf 16040714443) (lf 16040714443)) (lf 3260685)) (node (node (lf 3288473609) (lf 85769423863836) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 119854821408858) (lf 3557187619) (lf 3557187619)) (node (lf 12691900403601495359512) (lf 8781560002974881234992) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 918833287546896436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 972881982244192264) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 954862086377865268)) (node (node (lf 11208532131) (lf 1026920778652483638) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 792716001010696212) (lf 57730333810761) (lf 57730333810761)) (lf 1076488969238724782) (lf 125353654681700))))) (node (node (node (node (node (lf 286725) (lf 126451891093515) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1053942376416755766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 765696601867108372) (lf 119311039013063) (lf 119311039013063)) (lf 62129856913457)) (node (node (lf 1155211) (lf 954875276826345496) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 1053952272424058952) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 7674593220167616217120) (lf 62127843418185) (lf 62127843418185)) (lf 3260687)) (node (node (lf 9731940489) (lf 1026906484464451612) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1035953267077333092) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 111063426596938) (lf 52232909840411) (lf 52232909840411)) (lf 3178841)) (node (node (lf 120407194837147) (lf 8486457135990288580660) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 936823494653018120) (lf 860289795624386718) (lf 860289795624386718)) (lf 65428391780423) (lf 98963563118603))) (node (node (node (lf 1204359) (lf 774704900767711256) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1053944575440011322) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 118760007204884) (lf 120410416455883) (lf 120410416455883)) (lf 2023603)) (node (node (lf 95118293049477) (lf 1026940568519524376) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 112158240014412) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107603027) (lf 828755800930730020) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 10403111059) (lf 94566053576748) (lf 10403111059) (lf 10403111059)) (node (lf 12349513892) (lf 855760904141242376) (lf 12349513892) (lf 12349513892)) (node (lf 12913288357382577569822) (lf 114361960824912) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3187075)) (node (node (lf 17594132414484) (lf 1026919679543509044) (lf 17594132414484) (lf 17594132414484)) (node (lf 46734412161093) (lf 693631310173995020) (lf 46734412161093) (lf 46734412161093)) (lf 9076870067985174806694) (lf 102262098051079))) (node (node (node (lf 2483134469) (lf 98961818288152) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 119854821228608) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 7305658333195195957270) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943)) (node (node (lf 647179) (lf 8456634392) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 1035944470984310868) (lf 7449468971) (lf 7449468971)) (node (lf 14497259730) (lf 101166210383910) (lf 14497259730) (lf 14497259730)) (lf 3326247)) (node (node (lf 83418980840614172431630340) (lf 1035922480349102124) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322647) (lf 7969669054559328321544) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 8191291226307494019142) (lf 1859683) (lf 1859683)) (lf 9060614168)) (node (node (lf 6375596055) (lf 100063611715638) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821732469624815622) (lf 675616914483101708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 60480320979018) (lf 9329115200))) (node (node (node (lf 1368199) (lf 102262098051096) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1035937872303800392) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 936831192845123606) (lf 6375989323) (lf 6375989323)) (lf 3318163)) (node (node (lf 1695879) (lf 85769960554524) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 128650377510998) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 104465013997610) (lf 66526426882133) (lf 66526426882133)) (lf 3162439)) (node (node (lf 48929945346069) (lf 1026919677798383668) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276715) (lf 855780695350837256) (lf 105015911276715) (lf 105015911276715)) (lf 55531981545509) (lf 1026915279751708683)) (node (node (lf 35736342732817) (lf 954863184614424630) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874311) (lf 828755799320117260) (lf 57729796874311) (lf 57729796874311)) (lf 62129856929839) (lf 9060614230)))) (node (node (node (node (lf 155659) (lf 128650914381831) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 102262098100282) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118761216090310) (lf 765699900402040852) (lf 118761216090310) (lf 118761216090310)) (lf 62129789796400)) (node (node (lf 1155085) (lf 1026937269984591896) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 954875276960628812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226540187664) (lf 972878685319921696) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195157)) (node (node (lf 10805715081) (lf 1035913684256079900) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 125352782266468) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 114361557975108) (lf 122610245066955) (lf 122610245066955)) (lf 3162463)) (node (node (lf 102815008776339) (lf 1026919677798563892) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 7674737322161552801800) (lf 1597507) (lf 1597507)) (lf 131407143526599) (lf 98965375615028))) (node (node (node (lf 1335435) (lf 85769423388696) (lf 1335435) (lf 1335435)) (node (lf 56628540137507) (lf 109959216431168) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314784459) (lf 114354578554900) (lf 129207314784459) (lf 129207314784459)) (lf 135255098540210)) (node (node (lf 6346382602072256233604) (lf 1035953265466703896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1053958868151484500) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 104465954013220) (lf 14698586323) (lf 14698586323)) (lf 3178785)) (node (node (lf 14161240211) (lf 918828887755554860) (lf 14161240211) (lf 14161240211)) (node (lf 64874877435926) (lf 792708304429285384) (lf 64874877435926) (lf 64874877435926)) (node (lf 122610177917086) (lf 1071978769856446558) (lf 122610177917086) (lf 122610177917086)) (lf 9060679691)) (node (node (lf 88521223397517) (lf 1053941276905127988) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412128261) (lf 765688905285664780) (lf 46734412128261) (lf 46734412128261)) (lf 66528037642343) (lf 102262634921995))) (node (node (node (lf 4630814725) (lf 98963563118616) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 126451891093568) (lf 11879637129) (lf 11879637129)) (node (lf 13960323274) (lf 104465953898518) (lf 13960323274) (lf 13960323274)) (lf 8121139288)) (node (node (lf 647215) (lf 7379508363183486566428) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 116556689244244) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 972878685722574886) (lf 52232775721031) (lf 52232775721031)) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 94566456688684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 828750301493461000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 999907975907491910) (lf 15504023779) (lf 15504023779)) (lf 9329115160)) (node (node (lf 14966595743) (lf 8486403093894271664182) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 6272586616372495335436) (lf 127007486189767) (lf 127007486189767)) (lf 131407411962059) (lf 109960223391816))) (node (node (node (lf 79791760533807327459983364) (lf 5771886616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 109959619199048) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 855771900465643546) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 7600842271574581133446) (lf 7822338307344378200092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 8456699990) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882073) (lf 1071957878195994672) (lf 66526426882073) (lf 66526426882073)) (lf 3293511)) (node (node (lf 18143619751945) (lf 900818887292551220) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 891813890416492552) (lf 104466155454634) (lf 104466155454634)) (lf 55531914428452) (lf 94567329038380)) (node (node (lf 10805829789) (lf 100063611895862) (lf 10805829789) (lf 10805829789)) (node (lf 57729259986953) (lf 8781442889593360089100) (lf 57729259986953) (lf 57729259986953)) (lf 69826438291535) (lf 8053768203)))) (node (node (node (node (lf 548883) (lf 9060679792) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 918836586618650682) (lf 12148056227) (lf 12148056227)) (node (lf 118761216090248) (lf 87967909806100) (lf 118761216090248) (lf 118761216090248)) (lf 974931)) (node (node (lf 81000833945388945089052676) (lf 116556286296088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 112158239801420) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448521) (lf 104464342908960) (lf 14027448521) (lf 14027448521)) (lf 3326229)) (node (node (lf 14027071633) (lf 85770363666460) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 126452293894246) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 936859785516154954) (lf 122060489244874) (lf 122060489244874)) (lf 3309929)) (node (node (lf 8043492070650799079562) (lf 98964502921268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 7674755336560062316552) (lf 13624729795) (lf 13624729795)) (lf 135805726941351) (lf 100064618528822))) (node (node (node (lf 1597603) (lf 954857684640038936) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 116555749425216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 828750302432985110) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147479)) (node (node (lf 7527046286980775231620) (lf 125352782102552) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634470540) (lf 8412697198885266473044) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 972881984123240484) (lf 14698569875) (lf 14698569875)) (lf 3326241)) (node (node (lf 46732801122323) (lf 954857687056285740) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091735) (lf 74773770174472) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827025) (lf 999907975236206660) (lf 1827025) (lf 1827025)) (lf 109960491499544)) (node (node (lf 10537353356) (lf 8412553067204515938358) (lf 10537353356) (lf 10537353356)) (node (lf 97926681115941660810297348) (lf 76970377510924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129454227529) (lf 5771886603))) (node (node (node (lf 90169349832837) (lf 954863182198259736) (lf 90169349832837) (lf 90169349832837)) (node (lf 12416491657) (lf 918844283200045128) (lf 12416491657) (lf 12416491657)) (node (lf 13758972044) (lf 999903580947988502) (lf 13758972044) (lf 13758972044)) (lf 8523792478)) (node (node (lf 1302673) (lf 810733702350274588) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1035953265466703958) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 891817190964641830) (lf 52232641470487) (lf 52232641470487)) (lf 3309873)) (node (node (lf 100615985488019) (lf 819754095744565300) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416630964) (lf 6493992579054663139336) (lf 12416630964) (lf 12416630964)) (node (lf 15772475619) (lf 999917871512141912) (lf 15772475619) (lf 15772475619)) (lf 954848892238331932)) (node (node (lf 12819095703) (lf 918834387058524214) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 6272613637970259607564) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 130857656139978) (lf 109960223506504))) (node (node (node (lf 13490004101) (lf 918844280247222296) (lf 13490004101) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 1026930674257133640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 855780696558796826) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 3288473613) (lf 954848890426392604) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1035947768579670106) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 972881984928546864) (lf 66526426767385) (lf 66526426767385)) (lf 3244363)) (node (node (lf 1269787) (lf 900818889574252596) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 891817188951375880) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369781412) (lf 94566456066059)) (node (node (lf 2617548835) (lf 981884782378696758) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 936849886958714892) (lf 57730333745221) (lf 57730333745221)) (lf 131407411994799) (lf 1035947767908483083)))) (node (node (node (node (lf 1204357) (lf 8456634379) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 981886981401952314) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 12752191508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987)) (node (node (lf 95117487743109) (lf 128649974693912) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1026932873280389196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 7674737335355692335136) (lf 14027399313) (lf 14027399313)) (lf 3277079)) (node (node (lf 1543675923) (lf 819749697698054188) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 630578715964833800) (lf 101716973740197) (lf 101716973740197)) (node (lf 999919527894007962) (lf 130854635290692) (lf 999919527894007962) (lf 999919527894007962)) (lf 3285391)) (node (node (lf 18143888236565) (lf 981883683269722164) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 8191327221019652587528) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846502) (lf 100064887242806))) (node (node (node (lf 1409359877) (lf 94566456066072) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 8053768256) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 828752501456273430) (lf 1679437) (lf 1679437)) (lf 8523800631)) (node (node (lf 385041) (lf 126452293746712) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1026937271326900308) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547396) (lf 8781415882289246978086) (lf 48384216547396) (lf 48384216547396)) (lf 3162407)) (node (node (lf 46732801155093) (lf 981879285223211052) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 855766401699463176) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564335777) (lf 114356189265988) (lf 14564335777) (lf 14564335777)) (lf 9328836632)) (node (node (lf 2214846487) (lf 954863182198341686) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 972854491231715340) (lf 56630687883331) (lf 56630687883331)) (lf 13282196226605860044872) (lf 7516717067))) (node (node (node (lf 319495) (lf 1035927976698888216) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 954873079682203720) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 936831191234412566) (lf 5436465223) (lf 5436465223)) (lf 3195139)) (node (node (lf 1433739) (lf 819740902141902876) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 125352782102614) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4353854988144777773078) (lf 828759099868315690) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3195205)) (node (node (lf 100066162565254) (lf 837768494790950964) (lf 100066162565254) (lf 100066162565254)) (node (lf 3959832602) (lf 855775197792616456) (lf 3959832602) (lf 3959832602)) (lf 15772442787) (lf 85769960259595)) (node (node (lf 35736342749213) (lf 8043735279319965663286) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964805) (lf 828752500785184780) (lf 48933166964805) (lf 48933166964805)) (lf 1071985919098699946) (lf 116557293224020))) (node (node (node (lf 106507) (lf 1035937872303685656) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 1035937873511891016) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 972862187813503002) (lf 14966972615) (lf 14966972615)) (lf 3326221)) (node (node (lf 5435957257) (lf 85769960734748) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 119855224062042) (lf 3557187603) (lf 3557187603)) (node (lf 12691900403601361141784) (lf 8191291214212866113584) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3244369)) (node (node (lf 85232590957988797898440714) (lf 918833288083767348) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015844192430) (lf 104462732296200) (lf 105015844192430) (lf 105015844192430)) (lf 61029942616135) (lf 1026919677798285323)) (node (node (lf 11476967587) (lf 1026920779055136822) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 101165136265236) (lf 48933703852041) (lf 48933703852041)) (lf 131407344681134) (lf 125353386295396))))))
set_option maxRecDepth 524288 in
private def p27648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e602f823882ab01740aa415180ba05420a9c05d02a5053e02e814e883f021420f4423810a108a04bc07f012d026e03f809a84fb020c13e4425810a109213dc08304f505fe040817e8cc31c9433047098e4a1c2235ec7250d791a4639286908e371c9c716465b8e4e196a38cc7270e351bce39386f28db71b6c39147178db61c6238ac6db0e291c3636d870c8e0b1b6c38246e58db61b92389c7130e411c2e38987168dbf1c7c38546b58e3e1ad232fc7290cbd1aee39486de8cd31ca435d401b8cd2006a332c66500351986330801a8cbf197c00d465b8cb6006a6e5c05f1b953796092805d1bc939ae0de8e6a9b5f022c6d74da9811636a26d5c08b1b5535ee0348d7a886b023421a40b7810e02da059c087016535c60338d70886f023421b443b811a10ea122c06704890a5e0458296851f022c147429181160a42149c08b052535de0458d76852b022c14a43d380d20f4a0b0c06502c101ee031807a8163021c05840af810e02ba05ac0870169056e032815a9ad302246b441978112065a0cac08903290f5603483d487af01a41eb4d95872e36526adc0671ab539be16e8e129cdb05d40f54e6b810204840cf817a9cd3157401c415d80ca05720afc06502bd056603281cb02b119be33787250d6607aa1ecc06907b11be636d86f88d4b1c9c3524e678112075472d4e65839603ba731c63f0c411a1e31e8654846b017c11a40d18d0e034254dc4431535398608c8e5f88e603ba72ec4a91af1396e08c8e5988ea03ba349c71f0d25395e304848a9cab1b9c3354e538d4e1ba2728c19d03e5393e1ca8e329bdf37bc0684dcb858a372a726c1191be11bd639486f49be3022c16580ee8873023421c468180b6034434087270cd601c40038dcc8dd703446f881508d0b034434086850e4e1c9433586eb00de00241e14e4b86860e1a21ec08d0879392603382cd01dd391e1fa84889c8b00f404c4e439c161b32720c0fd08ca38ba71ec45d00b60e5471e4e3f80b638f61f483c49c7703f423585831c5d38e637d848a8d171a2c0684e3781a21a04393866b00e138d602d816902a138ce2e184249c63382c37f4e2f87de198e02d86629c5b1a0406844d589aa18826e6cdcd0469389e02d8e269c57382c36a4e2981f601d602d80749c4f01040364e2582d203ec16086c49bf3016c6f34ddb80b6010c1fd806e8d8b016c6fc87130d8a08cc00a80071bb537e602d86730d4237e26f7cdef0471378600d80d11bc2197a367c7130d9d1b8639286e08de31b6c37846838d0603426c3c0d11b0e1222711c0d1091e361e6c386809c4300fc02d80fb033e01bc34781429c3f382c33d4277810609da70ec7050db619fa704c08702160ac47044e1b894e13d426046898d12034270cc2fb0635385e0e9838686bf0c041af468f8d1e1ca43364e1585f60d7a709c47701dd199e08386669c2301940eb833702b1383e17d83188d931c9c36446c38e4a1b0a706c6b31c171c943374df780ba03446f881548d971b2c6fb82ec8cf31ca433c46d18da20bb2704c055015d37fe041805f03f637fc13c86c11c0f1ca43654def9bde1b0a6f5c05f1bfd1afe0de81a101a2025c34087270ced199e0438051015d197635f86c50cba199c33586ef1bd5381634280d08cc7034434086850cba198c33586eb1bd737ac0384e038e4a1baa700c1d700ca0cdc0af4dff83f608d26fec39509b60f2a6fdc0ef005a056a6fcc06d000a053a6fbc7290da537d60468df388e203ba6f6cded01a11a76392869c9be31a746f7c7250d0937b6343869f029d1b5e33386d69bd700241e246998e4e1a626f4c05d008203ec0b48de780da37260688dc90cd51aae38f86aa9baf375c35f4de58386053a6f1c7270d7d1a9e39486a68dcf1c9c3734de18e521a0a0ccc0890331377e06886810cba377635781ea9bb7053c0368dd98d32375e393866a9bab1ac46e9c7290d1d364e0468d929ba3199c3624dcf8a96171a6e6c6c501a2199c344419b8112066a6e5c1fb0465066e093819a8da303443688dc98e4e1a026e3c6330ca9371631d86549b8702240cd43818c6619321bfc38101d20dfa6e0c0a308b136fe31986569b7b0b841c44dbb860a0c8a6dcc63f0cad36de0a6832e9b6b04bc096862e9b670dc41b98313052136c605181f1036936be10282d7052136b60a684de9b570b541474da985a60a42256c4a7095a0ecc00d86dd0e4e196a6d3c42f089d369631f832c9b47129425f4d8386e20dd404581ff05aa0a42550c3971b052a760468479072e10f254dca9b153a16a42da8aa2953b2a9c2d58aa095372a7c54e85af153536866d08b9907ce2e426d0cd9d173a0fac5c74d9f85da1afc39386d09b3b0ff41f28b9487a301a41e84d9b80c6043c03d4d998dda1a7e38f869e9b2f038407380389b2b01a423c83d09b2711ec21e4d9180c6045c206807a9b1f043c6c6c1cb03e5362e24180ee8e1f1c9c3874d8989121b9c6c3c7270df5361616886009b07023423c84349b03088c2bd4d7f839e07ca6bec06308e610241e94d7b88e610241e84d79883a14226bbc201051d35d620e85ca9ae710742864d718b32356a6b7c12f036535b624b849f01dd35ae31b84ef0c9d35a609781969acf18e43274d65896212cc01c4d638c9e358630c83189abf0b9c3094d5d86020d726adc20105a609126acc2e70545) (ReplayFast.packedGroup 6 0x3e825f3c2a117cd2f2e243860c978f317c5e58441178d317e221844518bd3f061ca8de09f7f16d43264fbd811a021c22b4fbb875a15aa7dcc5e10ca93ede11185749813304460481a117653ed609f831a9f6714042624fb18b6a3ebe31c864c8fc335ac3f04fad843e0ad27d5c2f91f4d3ea617c831a9f4f04e418d4cad8e261a22607c20d1c1d2f8614f829b17d52f5e5f0829d19592f3e2a5856c8efb09c43abc08b179e1d5c0d081a3181d1d5e5e7808701162ebc0cf8bd68ea7021c04481b68e631cc43a9873302821cea3a9c13b02721df2398c7310ea604fc3ab4db78c8a36da77fc4a509d2130226fc645029a13a426f4c6f883a1732635c13f0981301e1048e0e979f021c0458089179e31ac0d28c069827119477f4bdb84360ae25e9cbd31f4e304c0d18bda97a72f4c6374e1f810e02246368bd1034a3022391c03d00de387c3914c0b805a03740b04bd3981606945e94fa7833e06845da4bdd83462f727d2cddb1bb2053a7d1c5ed1b893e86138835c840b080c102862e9f3f020c15f86889f3b04943754f9b810a119c38d4f9982160ab40594f97822a3e560e680ee9f2704547c8c1cf01dd3e3e24083d69f1b0b2c1558f8b83fe0a3a7c4c05300f53e1e2dc85b514f929d62d785b30b5629d27c2c5e915113e0e253850a9f03152c2b74f7f9ede03bc04483749efb110c2208bb69ef70b9c1c44ef19de20f0a7bccbbf02da2e9272ac11702122ef2199c45f07d239541e4432b865618641994f77853609da365c5c30d953dd6283841e9ee716641224f719c62122a742c04d1d093dbe04582d501dd3db625e84f88d1f0fe425e868f00dd3dae08f8125174d1a3e34781449ed304b46e14f678cbe19b2375c05d0dd53d962ac86470c5d3d8e06d80d90bfd3d8615f81f9053609e27afc46d0afe0f127aec1d1024e05827a5c4791e953d6e1b58daa9eb318543294f5787060da475d4f55821602ca7a9c2710bca33a27a8c0ad03713d3e2a4856c8643086c19048078bca19523edc7db100d3d3616a83849e970e5c1e94f2d815a0aea3fbc61d0add1f9608680b28fb71f943ed8f2d09c61fdc263480b895e131a3f2c80b0c661f943274f498c3a15aa7a3c30706e93d1625784ca9e8701fc0418f1a9e8313d43274f3f85f20cba79ec6290ae51f9627387e49e770a1c1ba4f3989ce130279bc5e50b953cd62a885d69e67020404183609e6310bc28b4f2f831a1462796cf2b10151fde0408085094612bc3fb4f2b8c66193a794c2d507053c9e26086170c9d3c9630a856a9e4715542a980388fef14343fb4f218c6e193a78fc1f103de03ba78ec4e30c9d3c6e17382a49e33139c3274f1784460c8278ac2870bb13c4e2a885749e230a1c1b74f0f85f60d8a786c1ff05213c2e2a585cc9e13129c2864e1785aa0dac70b4f0780be1bbc7018dd11c0a004411a4f05810e04240774f0388b210e2780c6790dd13bfe1ca83ef1dfb0f1472ace5500e114460e481f10a213bee0e781171cb13be602e84db1bfa36640aa4ef7808603f41fd80709deb155c2eb4ef380860f8c1e28ef19caa01ba777c0510161056609381589ddb074409381948a2314446b44eeb81b603647418ee98aae17fa773c6050afe17ca755c0951d5607aa772c12d060e0652771c0f90092111c04c4ee1832a066409785168d970a6c0fc86ca9d37180474d85fe9cd3157c7344edf8b1e16543174edd8a0a14ba1cdc39b073218ba76dcdd704693b6600f815a9daf11cc1e94ed583ee389c6eb82329da7118438d4ed180ca075c0774ecf8652057a766c03d07ea111c0378ecb9c3e025a764c1d902c13b1e0d081ea9d8b0b4417a4ddd8d323772761c5510ae539960328e649d8303a40f94ebf858e381275ec50503013aee1c18385061a0dd275cc2cf03b6396a75bc1db1b153ad630085ff1d67155c2ee4eb187220f0a737c1d700ca39ba757c15b006a0f42756c1eb012e3aae33c86b09d53120c7414ea7868e0d043174ea588fe0f62751c2c10b02181c2f94d8b85ba362a750c47f07ad3a7e2a885dc9d3b1a4433d4e9b8aae168a74cc47f07a13a5e352817c9d2b111c04b4e9388e60f42748c1510d3e1992747c51d0a5d3a3617d835c9d17036406b83829b3f0b042c086071b3e08d2744c4db02a938e638d8e389d0f113c0594e85897a0512741c2dd0c013a060ed8e409cff067c0f54e7d83ae057a73dc57d07b105ee1ac817a9cf3382c0384e4581fa0ffc7224e7787220f1273ac2dd1ce7120407746cb857e1b2c13c4e71806604a4191822a9cc30d641be4e4f8cde01b2723c1c50e3537960368dd91bc9391630484630915390616e83849c7f0be418c4def890e11221a8c1691bc90d261a4862706a1373602f8dcc8d7f017c6f744ad81ea1afa255c4ab095938ee0428e409c6b0b0471d465d80c219726f4c1bf1bd138ce07f8e469c5b11842474e25810a38ca710c0851c9d37f62338dfc9bff04847104d9d80d23982394c1bf1c691c9e0df8e248e4b117c71f472380fe3912390c2c51bfd1c7e1ff8d9c80e3016c038406d80b601b2039c05b00e501be02d806e82f702040bd423380be08ca04cc07f0131027603f809c84f3020c13c417d810205f20c0c08103010f1e03083c6878b01841e2409580fe0252210c08508410f0e03083c2879701841e543c980c20f2211bc05f046d)) (q (ReplayFast.packedGroup 6 0x362e0438d8a9a9f04846a74c5b808e316a699c05f1b41327e1f78d3297372e6c64f4feb838a3faa7c3c5ab1f0d3a5607c8e949f2f0b3c7cb44df894a137a766c0f91d9938b60818e2c9c4b11a47124e2188ca38826fec0611bf937fe0b78dfea0931174824503183aa40c26abc0451aad41d60e5815a9c97075c7255001824e4002839c5a91e9d3dce16d8f72a0e30c1c1b74daf8ba236ba6bbc2d31aed41be02a822aa0db162432e506b831a146a834c18d0a3218b41ba50678102020c787506589060b5c07750638a9a1732153c20d054d41860c6904a9dff04fc77f505f8b6a194282ec63d0ca5416e25e81468d0b1a1400180131de13bf677e8236a0b318ac2d14f8181fa1972638c30706e10f1e1c883c697bb043405a465d9dfa19725eac3ad1f011cfe5ea8bdd18e11cee3a7873b09ce1cfa82bc6410c6e18f458b5055916622241d688949cbb148c72e45b18b6e16c42dd8b04a0a70fa43a2505194f62a042f18a8694f717a42f28a7a92e3220c2d7887e91d725c452d814111d5413e56283ad154529d62d485b70b6a29fa539ca7714ea29ca6c5c063020e362a826c40d1fed3bbe0838eeea09712bc28c50498726110420f504786ea0e1a6d4c2011b51411602783f30ad20ed2708c1271c21410e2ae842d0bad17ee0fe82448bf317e407685faa0830a1c159503f8c16388a81ec081024a070c6f0503b8c6a193281cc2f90c413fee2c48ffa9d3b069474e5037835e02c281ac4a7097d2e5e0228b96a0671b0411a50318a26065a817c1bf02021baa7cfc2770d9e3e7a815c3291c2d2f560d2819f17a940a60e38ead89b6054274ec2a10129393e173838c8e8b1d141fa83fb1a910bae1c582ea993b06fc07d803f193937ae0df80fb1939355e0d28d569b43020c0fd865e9aaf03d404b4d4f808a068c0a24d39828a318634886a8972f06947564b45808a03d474e4b418c52132a3a0cf3d09951c7e3a0871f00d2018c5a08b83172a01a403183f30a7a2e3a5a0cb970e3e1d0429e8b4109b631825a0c06500c62d041ee8b449a670f9c8144c618e3e138c3f98f2b0fd91d0638f853d0e820fec1fa8c6100d2352264ec1691c9d326e335806c98b70a8404c474198c201a43a08745a05e34ca3a0c06918c21c7c0328c5b0a7e326c0b48c9d0e9616cc2dc87451fb21d0264ecc6100d234e2630c3ef07d20f8c69f871f0a7e353c1f783e318c205a464e4d4f972e0f8c1f78c6109b61cf26a6c5250e2a1a8a630c06518c1351e2f48dc49a8b1a8c38a85289a6b03f4160871b0dd619ac002806c87d70fac1fb8b8297230fbc1f68c328e3f1c7c5cb854317222e6c5cb806500c634d45a38ba109b6351269ac06500c60fac5a9902b16912e46034806500c634d45c88b43172a13446a2c7e70b761fb269ac069193f327c69a84031a71327e1fc8d4c97370f8c1f783ed1a851c7e034806317361c7c6a28c9f171d35161f583ed17392e6e6a28b9b193d351603480631b422e82631c1fb1b992e6e1f783e91aa52e5e5cb8c63173534de1628dea98c701a46318c9f0a6e352c2018d4e993f01a46a24c6387d20fbc1f68d570a6e354a5cdcb9700d2018c5cd8da1172a01a40318da1174201a40318da107ca2e725cdcb970a6e2e6a369c6690da52e8e5ca83df17152e7e5c88b8907c22e825cdc06900c62e7c5c983eb17452e5e29e8c6300c6327c5cd853317452cb65cb844516592e6e03183e70a662e6a64fcc6300d2018c2998b9298c7138c03480651a6e0fd41fd83e32062351c6318535193e05a43a5873d0c6e192a818c0690a62353a69bc5331a6d40be2008d389a6f01a469b83e907de14f46aa4d4d87f63532816c619063535166a283ff080235326a2cd4508063522815c16b09a61cf2814c3e1170d16962a78574895b020425645a18b4a188c2d04e9d834a3a72813c61f0c321372812c6330ca5408e21785d6a04302b422c501f83ee400a80ec395083d3e760e18f9ca03708342b84e9d812e3a740a24efd8032001c77e50198d7619b280bc5490ad5403e0328063201d3bce1c88ef29c5738ac1764ee98b463ba42d250158c7617a4329501396e205ac59e500f9822403c598806500c640460b18b3ca01f01946088063169d3046608816902de2ffa608cc1102ca30da806c18d036530060b4816f1801402e0338065060a0d3a804c06900ce401e2a785a2a00b19c437683e90786002403750038582373232ec65d046940060e8815a9fff0e441ef83c29ffb07dc7fdc2c904693fe62448e799cf21bfa7fbc051020e01ea7fac023005600c401b8d6509913fce22e8441083e0ecc37086f69fe312041e945df8aae177a7f7c5f50aae1672725c2d91c953fb606d80d90c053fae28381809fd3144c5504cad995a17ca7f3c47d0b9e0e7c21b48f582b60d4a416cfe71fd220b409f88f49fd304e40a0888e9fcf212446a813b130937ee0328dfa9fcb024c0d64fe38b6a0e027f0c54b0ad53f7e2b686150c993f760e68f6e9fb718cc3254fd98a9e15ca7a4cf4906353f5e22c8fd58a7a13127e9c5e51b9d3f462f1854d0b8d3f3e05682b69d6702340458eb29a270b843074b739a262dcc1f18d149f9b2d7466383e319913f2e65d8ccb0b863352114c087011608a415c4fc984360ad27e3c21b064d3b6e76d80709f8b04ec77f4fc38c8615343104c5f8602) (ReplayFast.packedGroup 6 0xb3c1c25197a32e192a152c2a520be467e32791958c6618dc5764dad895236b2899c3ad235d0a96152830d060e0bdc899918d2222152c5748afb140e426c58d5111a24e444431091ad233e253a8c6c62d031a3cbc8bec53b036544ce4d789b112b245d44da50cf929608344d84571875615c281ac5b70bca4652152c2a520692a9657490cf154940d6899917d231a40d455490c3152d45f60c6917d224145264a78a551ef62c72899cab3159e44cc8618ab8a2672b24567818d06ea099c24d85e5159512fe0c28db288a32ba458d90c315f50a962288ae914a22c6c8618afb229225240c6912106ea0a24133842703de06d404782a488a311448999185236a444425f90c315d512fe2f2905d127612fc51f51b595a62bf48c4c63d100d12fe8c484bf0ad246528d6c63d0c7e27ba899cab3159618f48c29133157111465778acf094a253c52a8b1d05ce461458091ad02ee14342288209041a0c944da5185831a0dc41ba826705aa109c296918520d546ce37a86fca363036c2974427a2be06348908db1005203bc213852b20d546be1d58a56a31b463456951ada1d606ca888c4a7222146ae24e849501dd46a656f8d6b116d469e6b284caa33317948cc5151842e08841aa9150a34b085c1108038a347191c11f8559079a168a8d0ca0b129b43944a6519f936a4394506519d9ace3c844f4519b9c3a12228ccc5b5232944ae89589aea32f18542b65195979e183c14d849aa32708841924f9f857e3e7a8c8c1770365463e2da910097ab2bec5ea8a98a31b433c54c518b9ef620f28c4c4511b9d453e019914ea2df148c8b750cd894a13a4866516d8c7a44ce291916c9eb33d642e4444b883a112a228c41905ce0aa40478d590b86114489951878bca126a8c2c4191e15114624284508937152c2e444938926126a739c0691ce5460e1068318a30304fc7d4517f87360f6281ac3ad206945f60109164a2f713d46b35179825605728bbcdd30dd14546183915f00724544072838520e145d62f290ae9e9b0dd47a68370a2e7178c8b8c2e70c1d45be2f2863f0ca545b62f28652a2d711ec21b51698c9e186486b8318a2cf13d48835165836606dc08480b2a17b129c6b940a9804602a485e516385f218e41964db381ba36ca39ac71f0e690096044802522a9456e8a6836ea2a3456c8a8516187a216826a5c5231a95457e044802f2241281631986390c6a28121a4c15b0691254631c863712a145762d1859d047a17fa8adc0e5052145664c98d6b109d455e0e681b292e716ec4b9515586e20dcc045914ca2a702240458372a2a3453401c914f831244828a6c313062a00e28a5c6390c6e27028a4cb1905ce252285ed0bd08ad451e1658290a28b08942bb5143828a37540f551418c8e08fc2a7859ea27f138c266505d8a46417289ec1771ae544ee20e9136a273168c2cf848107a136ce07481db1b6523d61b783711b5206140c488f4a26f17942e386150ca943d617390f4a26b12f4328513385ce1842898c2a1063944be26684e30ca144b631b864ca25743945035129849e1682893c9f721ca24f2892c6470ab618ba120c6290c4a0902891c0a908b144861ba837105aa0a4284bc64f0c66425a56ac6330c6e2b52572c6350c6e2b92120c2410b4d447e315836ea23b116433384108433155410c8574a05b40b43274f1d8c6a3c7288dc30d06f20dba88ccd6709c6131a88bc6270b4544561c2836ea2270c341bb511189522aca887c7130ddd443625e87f78fee0c62885c1dd0a89442631a864ea20f04fc7935105875a130a881c29106dd44061068bcea1ff042405750fd8c4e18ac2ce50fb89b62f0287cc70b0ddd43de1bd8f6ea1eb0e3415481a5063943ce8718e3ea1e3153c86cc64721b143be28a862e905304fc41450ed841a4212875c1dd071943a616b836e816f015405b4e6385f2398a873c5e1215d43961068e3e88970eb4785844b053e2f52871c2090b4943862a685ed0b8d437e02a80b0a1bb0be486850db85c20aca86cc23f0b45435e104857aa1ab0eb4869c14120f143461048318a0f341e426150cf894a43361d684bea1970e5c23c8436a1930c341bd836ea18f0dbc0e98196a18b13ac3254d5195f62c645748b1b150a354458850c38c7a43062918656a17f036c07581f2a17b10f42388458a17703ac1c250258a4640922b8c5b70ae142e638f87d28f6b1c7c3da50b785aa074c1c14f0f82ee3c3a6a8c5e91aa142d627b864ea16718cc7a0449b893603ba858c1dd071542be31f8654a15b05e478750ab82823862854c5af0c99429e27384f114d142962d78380a147359c46e50a1841215e284fc47d0bfd4276816864c9aa3148c1de8d5094fb17942f68a7ca137148c6dc5099820a38e279cc4a51e71386e09d8e1aa12f18dc4cb4a7b94f62a0a84ac4e71e41424e79b8b0a9e73050479c509189321162847c1411f51423630e831aa117244c0a08acaa1130724077508782820c6a842c1410639420e10f857aa103087c2ba507f84020b4c14b507d880e168283dc4c120f3187c18d507785ae17fa82dcd6712b53fe607f8ff89d5703d4755503b809a416a802c5ab20753a760808e9c972f03d45cb4ff381fe40125f0c3931fe52f5e5f08bd69cdb03ec736452988c214a2199c0ff06653be60e38ef89dcf11b477350538c560dc26d0c48520a5))) (q (q (ReplayFast.packedGroup 6 0x3a260e38e88a30b0e441ef84bd076545be2e99076a2db0434238844d0162008c21a4bfd82de05a45fe515f8aa21762115c22b04bd455607e8070a2a3155c78a514f8832175a8a2c5d3086d0f8e1f18d3e87830efc1e08de0a017191c1aa900a96a705940b18b52a26318ac311834ea25701940318b489ecf3d9c038512786020cb2891c49b0412099c15951119e2a0a1c88f4e9d808a3a7287bc16321ed440605684569b17076c6c54c5b81ee316a6f6c05d1bd943de0df8b509fe70fd4021806e9de305a47f983e90d3e1ca400b80051de1429e898838ca103087c2d25071822e384a831c27f06e53e9e17d8fa6a0af129c81ac13b098140261688f929f6f153c7db4c218c8e40242a791a3228a24ca5b8cc2116e20594628501181d203ac2ff4fb18112023428e4b9f97362e7a75dc6250c4e04c2012c0890116037406f8ebb00493e9608380b2967705bc0b18b3a840f08ec1034f9d8d4e19b247ac63311e93cfe2cb862e9e07191c2d14e958392370a743c3111b8536ce20e90629b6300e40c49154867b0cf43174dad84e20a8a608cc11169e40445984cdf85360e22654c08901160dd25f3ccdf17ce329a5f4cbd719c22fa41508ca89aa3076c1b84d35831606da41fc18b107d0b2e16582d10bb130ee0248e94980707fc14a4b47860e0c8a59acb47182a2cd40b48c0296a3047c0a84b4796a22d1c0b78c3a96a3058c0b28b50996b0e7421a4cb381ae46c247ad05711e927264e4894e996318fc79f4c8d89b63e720c3c1870a31320e32389330c5d2abe67b8cb705363392531c34f146704ac31749c9963609c4516493986120c2c01c4933861e0c4401c442780be34d2144c289084d227e056845491272db460f816f19191a16030868490db18cc8d6483f896e146240bc64d07022b9225fc21f057111462a89080884f24cc51c4289907e139c41f84f510dd00ae15284e3099a0a94271802b0512109c25f8450884f0a94213886d1071109e152802b09c60a242139151129e430c49d44278056109c15244bf9126139c27a889e85130c340c682891b620dd48908371092a00a487b4427897e109c49c9151102e32cc8808b1d0b6e2a3249cc30d230912fe25f886d90da139c27a88a523322282436c86d23322ac4495c4ef112921b644c84ef156920fe51984ef10d9109e271830d09320a2422884e3061a12641449151084e24d47bd8932884f2b3c565916d15650a260c683752242298c1448426897f30fc64184bf1077354465a84f309d229b225fc4e3093220fc41d9151126a24ac0ee8545097e14bc23d844e926b2b2c46284e915d524ae2f2892b1c9e24ce51f84e910e524ae82e8ab2907f0c340c68c7114c60de4213483b959e23242748aee80570a9489f802b054a24ac49984f5107e3f8c41d493392723f8c49a492b926600ac49582a4926700ac15284e3196212646d68933139229a62788a68939324cc4e484f510f524ce27384eb139120e649984e709ea20e2499c93309de20da495cdb31255224e55784ef112524ae4958ab11f6227726d9c4e709ea227c450918f108d24ae31b84ef1f7e2252494c92909e2139c4954929926613ac4944dada14e29742758aae94d313dc446402b854a00ac27184cd14d132ce88090c315d616dc5364a6989c636b4659854314d136b6895854b1b5a449c88882f9141a430c4f74dad932a267486189b499670634531918d1e99298e6d981ef0a8900ae152802b1966298a534c18d036a14dc226906a94c7354465a8a6309e613a45344a6389e613a453589cb22ea29ba4e4ca5f139245d45314d519566225c2768a60996b220c27288a299670a94271849919630c1c6598545097e3d340c6852f01da32c41924cb3860e07bc7a68325031a06bc65880ed1e061152658c3851e1a41c2641cac915d213a44614c3f926e24ec274883c983319146d642a5854a19441528bcf8b6a467a505c6330c72282a5b9c5ab0b6a26a23b8c18d0a390a96152877109992d6631684c491eb18ec5714771854a47043b882a516b223d431284ca96b346ec895877106e206348dd8b59224e2dcc49d894f129645bc4904b73a3060be450689ef22da28225acc99512b2267484d89b48ee30a948e087709023036406b83848ee30a948dd853d0a661504830881108a2132c0dc8b7320c212c421d914f06f606cc0bb86250c52128c2808ff706d6056c1bc877122be205c7438d51206a01545e7832922720cd460c8c83196a30fc6598cb116b2058c08181c1023e3e9281ac4b10166359406d8eb507a209026a8d1b5232635cc54b916d154d2dce2808ff70996448c1bc850120c21dc48af86250c5235942278419153a427c8e182411aa22dcc8dc91509d0f083449d893d2186253a408c2a50a6641842a0853d237614041ab8811030a46fa40bc9b1123625dc81a89b4902344847a681b5004200dc06b80eb087a3a1a3b8c821102e20443b890350fa52dce58e8a8d162e178c5b9512ba25625228e1c379213e2a7420c8451066a45442d391b9129e26d410691b4a37f0e1406c82cf05b246fa8e0c62d099546fe1318f8904b946f62d68b12a37700ac1525193a3262bf28dcd0e115c645b458951b5963a464e53a8bcea2a346d4580402b860e0c946c181850646453c8af9193237200ac8a851b9842e469a6d6c5231b5946de0a68c50a35f) (ReplayFast.packedGroup 6 0x40f214fcb550f620d54182823f06423c0c13182610eea155c17082091b5a2052115c22b0f8d09d62a685e304d709c42e4422b84ea011c02d806b01c2037c069808d010e022c044881b053e1dd417a82e7045620242d487fd1d3e20542fe85e319fa33ec6718c7b17de0524232839504e209ac13780f3007a40f43d88c4d0686444a115c01d005e191c11f900704550a7e13a8b630f621e3c043808b0712383c1708209056909de75a85da84eb1e3c3cf874f0ea63eac3b04273829a1fc2092c3ef0e8901f602d808d010e01f40458089197a31d45f28cd9188a335c65281f901e600f409283ef072a3d9a048c4651f81011e023827516be3a7c40a877504e602443d8827104ed02465b1809084e7011c13a8b5f0eea3a7c40a809116c61ec4138829f04e609241a9429f810e022c1288b4c84ef09dc40480471d3e205407080df011617f440d85e319d6160c65f427584ea011a13bc09121e2011a048c0d301be09dc17a809084ef011c043808b097d09d6043808b097e037c06982f48123024406f80dd070909ce043808b164609cc590829b164909ce14e829f16ad02460238e9f011a021c03e808b01122d84396881522a6302c3d88b7716962d945938b7916ce2cfc139827104ea03dc23283950386049413b80d11bc21074355809102f92d8606f802f16c2091412585a496c32d7c3ba8e9f102a1e7c5b0880919d2317c3d84b5f810e022c7d641499986160c67d4047808e2d7c0a44b61810e022c8fa825717d105263fe8149244620220a4c0dd005a05843a7879f011a021c04580890afa2f7c5eb8255049e09646998d0706ee1ec46ae8d05189e2fc46628caf072a05245b04bd797be206c043808b17ae454c15a87b10412086c707878e97af021c04587750f8e0b9c6708ced04ae2f5a5efc0df01ba021c0458089208e0e1c6998b5504a2093c12582b50eea47a46538cab053a2f7a729c0df01ba0df25f4c2b517d21dd2699c62720b133a6045808906ee414c88b4be785362ec25c6cbab0ad22eda5afc7fd103616a44048647047e2d7a5b7c5ed19d12d361258be6808f011c4048b4d0afe37144124b63861a32a25adc08d01161772023c0df01ba022c044804716b6189c323904696b7011c06f80dd011602245af8b630b3a18ac5ad4b6381c2037c046808b1d692d7e07080df1dd12d6e11f904686a7022c5b1404781c2037c06e80d3008e191c1a9404796da15f45a68357011a2de41ca846501162d940438b270f3e0c5c605874f167e05341e586e90dde19a46e88d3716be09241268b5b17ae011c0fc820e86a708fc2d1862b1bf60d4a5b0c2c503f6011c6994b55811602247a3480d9bfa394c7f5476f8ede203413887aa96472c8c5aa82a116c12d369138b6f169a2e347d880e101ba14ba5c6c0df01ba022c04486250c5218b42d18b77066a411a5a6c089169a02345c65227901248963fe92238b52206a5c6c51b171a1fea5fec51d17fa145a910c2ad059e0dd40e980ee9d3f022c0468e9e85ff0a1c82082b9021602c209ac2ff026a0c6a90fc2ad0ccd4876214844e96e716ac45d49a196e626842d789a282a7047c0a9423783ee08da90dc61d063148663738706a42f13d442352158dce1b72909c4611ff1484607f8ff2a41f00c41ec4a5f89ea22042da887c94b7296c2da8a5ea41b16bc459520b90a2083445a520991f204fc46c5207957a16ac561520589ea226a8c2c04d2309480e3238352a403155c2ec51ff9aba0e2486dc26721b5448e170912294c70d2c1a781d714c6056a8fec20d1fbd47ee1418374a013120c80451f7885e41aa6a8c1d51aa1450e08f81bf22853e960288fa48fcb01543f250efa1de0dd2636c48320252f468fb8c6d17a147e604582d720e147de0d28bd0979b06940cf8bcca3eb34142c18cc4a3e7351c46451f18b064742836c46d20d947be26990f6a3db03cc03851eb85ae0a5a60ac47307ad30361d4856a97b32efc60681a118292f465ec819f17a131b60d18c6ca3d31ff43ba820d0f1d479e020806ea0270b742ff4c51a02605d40b48c50812b00f404a51e5824a0542770c205051d2e4e0e9836b1dc12e365c98507171930160b48c04a3c714140cb51e1807a01ba4e5c6390c6e272a8efc0d701d612828eec4d310f52ff60ea8194967707640af4b2f97fa2cec59751db8d4e1ac28ecc1631765475e372867ea3ab040c0f551d388f20e5c1ec47178b023ff436387170b79474678383c5239f004c8e6c0191b99443e1f28488a067443c2f94d339a6640ca497c42f0a3920d649888351e4224ba41ac92f106a24c28e5c45d091520d62778834a32f16d48cb51c98c52146428e839f22d530fe23d84348e2320e461f45258a4a05f43538710a38f08fc32385570b3d47161338e8ca38710cc28b51238a96448c2b651bf89ce3caa7c0c50718e5381e1608f809be7072404481171be509de1ca846500c202140e1868b0d061be47038679083e09dc0bc809a9caf041472b46658726013c3324e3780b638da8ddc10505da122c38286d89f3b00fc090819f01f605f47ce806ea373110482251b5838e13445a851b188d63ffa8d6c45f09a63ffa0a3c69b1ba6051a72cc11300c6076c72c519988ca0e541e15193824206f40be4e6d838239b28c7c12720614636238844d17ba02c40118055208210da347c03f0d1d)) (q (ReplayFast.packedGroup 6 0x2ed419f834522fd33ce08a8ba902222c7c0b481bf0106016c08c8bbd01e20fa477884db23ce2f04335871b058e2ed47548bc499d700dc06d83d899d3117422f8ce39776474c5dc4ce1810605a41628ed51bd20ca466cc46108c62ed45e08e811789335e3738b651ae2356c5dc857d0792330e1f78bc2997f118471147039ada1c0c65ec46317791c0e16183db1ada2ef4304848f0e0617ca657c1db0ba63a3a655cbb304922eaa653c5c1052d32963f88baa991f018c08880ee98f70304066845f08ba11842318bb917762f045e2808d23a6402438c8bb098ef0b041628bb11c9a2eba63ac0c1019a395408a845f08ba11842318bb117722eec5e08bc50e32474a631c3971af531360218bb686772ecc19d8ba4989706ec0df81bd174a2e9c093815a82b307dc160845f020a120c23e8bc1177602140ac8ba9038230dc8014159810a117c0308b7918961bbc7018dd11c0a08cc0e381c506522e940ac8ba698970e54622c3c5186f160c5e14783838e07143c18ba49863043c72a8b1f16f201045f24c2f8082304a605c161174930262318bc497d73adc87d4b2788d62c9c5e04be581fe01c25efc047021e018c5f2839517762fa45ef847d17d6160c5d682db17e303bc5f7c1cd17692fae0878b7900c6117c1e484cf0fb22f025f2cbe517d32f140048bda97cb043c5bc845f17be0f141e1858309a6133c5d68ba517820b6c0e584831bf52f7e70186ff16f2117c5eb8bdb97622f6612c8bb297af0414305848e97a300245e14b7987ba2eda176c29b05d92dde19d8bb296df15fc5db8b8d07c23d7c87c85bc8def0e5471086f71c063d7c1f08bb696cb0cd45d94b618106318a5afcbaf1c2e2e9a5abc0191ff52d3e08282c907d241b25a6ceb71697011c5e14b2788ca117c5dd8bbd011a3962592c51315392c8e19483848527181c2c082c11642020c0408011175e2e9c6cf823506d60b5414c86c705261b6c2e085f296430b0402f8dcd0d121b440fa81fb0e260a645d785f31eb636ac2e0836722411cee2c087c10e75200e23c80690b023dbc5d781fb1a6e367c6f1829b0cd62eac5db8ef7163e1fc612b8bb28fd303345de800917721fc43f48bb48fe30e5c23c8607154210f421f85c109163a8c381c7130e051fa65de800917720e5c0348581019a06ec02382c10fd22e9c0e181c5174a2f0428791d302b6057c00f8329190608e42ab86c723921c1421f8e568fd3144c5e081c7174a38445d947e1977a15f416087c1008e01ac170868108be118c2308bb9178a2f04034871902361f6675b8bb48f83000c0088eda8e3315f40e7847f00d216645d68bc30582011c38c8efb01de2ef40878b1f08021f1c5dd87c11b291f1e042845d0d011f060878535082d1c665e18599175a0b042be82d70bee2ebc04181fb1a6e373436387050e3214e45de87bd88ba36545dd471987b614e45de860b08ba12445dd843f21951b665d2834302c100262bf83e70c12041422f8009078a380c36c40098c1204141f3845f00121b6637f848e8013006400486090586041436c82ed053215fc1f3845f1c161b0c0388235163e2eb41258bab05362ebc6d485c11dce1c6437d848e8db30f9c304810508be1e7c36c47a597620b0c08283e920da2eb43d287ab84922eca3d2cbb107d2182422f81051756010403886750f3f1c14247478f88da2f147758eb68f1306ec0af47839eba2e9a3c0c0470c0a181c5de8bb1059e36723bec589072211b41e5476f80ee105a2fdcbd1181109962fd82648ed3323c5a7816d186d1d8651c88e7028225aa3adcf7d185d1d663ac8c31088a2ef23acc44708822eea3abc0ff1cf21cfa3aac3911ebd1d2622f83e5091d1d1608f8dec8e4703cc391474388821cfc2e186fd0dea108239fc44123951cee16486808e6f03fc1ff848f1c6201ba25fce1d091509ce00b83c284db0dd40e9836e832b04b40ca422987d20f745c540dd812609c478d404784520374139804716aa1eac2d78fb70f49037606e822984da12fa06ec0dd06b209cc74f804704521cdc2d78fb7010e02240d8875910061df43b441a783ca069a139c0470e7616d43a9875b0e921cc4139473b808e1f843a14737810e02240d8875b0ede1d5a398c1e507151cb61aa8dba8bbf021c0458bda86431cfc5ec426d81ba011c1368321062e021c04481b10e6240b2190c047064216ec1368753205a177c09c82b50e6d177e15a875486a73cf47d9426d808e44fc136873a8643011c3a4835301ba177c043808903620c822efd02d008d12fe02387890b6a16bc3c08fd90f050d4e27787e886431d2409c875a856b14042664273808e1ef42da87c081bb0374069875303e509b627784f50fb10096138849a803b00c400e8024808f011c759881510362094403863d0fe108ae0bc835e808f011c070920e808f08ac5aa80df01ba0e0c023407d86aa0c1478b40478456011c1aa8305064209b43ba880916aa1ec407080df0116209403e8e9f102a180c1388b6e80fb09b4913404784da037c017824504562d54605804701ba0df415a879f0e9e0d4c03e858304e6314a1a9c22b0446489215ac26d10110a7e046808b0bbd09b6023806b04560a7c5aa808701162f6c60587b100b6037c069808d010e022c04487751ca61f1c40d82f505ce31dc6708cf317d633d4625826d04d211941ca80f3007a) (ReplayFast.packedGroup 6 0x845dc840b171b03ac06b8b8c97bf395c00a8bbd0b7a00845dc8029175a06ec06b816b23b22efc2058f8904b22eac80f8bb097b3102c5c6c3d1004601ea340c16b177d0d4672b8bef175200545de85bd055600a45d681bb0d020b045da835100ea19a633886b517bd16f607f81030b790aae2be802117722f0c5db866900422ee48e98015177a00a45d6805f037603a45dd87590726122437f86fd0df61b8437a871b2372108416282c1175617045d78bb103fe0aac1484669810a3882010c0211bf100ee1ee8eb08043008426d8728804300545de8bef1752040c22f8029175a017c0dd8bb503a62e9c0408021007638147018b79079100ee0148bad05822ec400a8bbd17de2ea422f81031de200ea010c029186e2eb200ac0211762005401dcbd9163d00865e18015163e014c5d48029175a06ec160810100420f6c2048bb90b06388c8e8402181d6035c8ef8029175a0b045e18015163e03a403d8f89171a15ec010802300762eac0fb8cfd046a1b04334821105320a6c5d7829108ae174c5e291610c0e2c0a67ec57d0b0635f45dc4cfb87ae2ee200acbc3002a03ec67d4015802a2ee41f78bb506a238446ec8074802b00545da8351839a075c5d481691749005600a8bbb1b222f041a88ddb176d0d460148bad00be06ec33586990d4a3e6c1628bb503ae074c1a88ba5174e3dac2838d5d030100560148bad002a06ec6ca83db080e2edc021873b178a33f41628baf0ba6394a67eccfd00522eb402f81bb1bce395e0408ba703a62ed239dc2c90e75394e24c90ca9c9b155c2e9859e802b33cc7268bc5018236445e0846b177200543358467177601d46758cfc9c9b11bc3944e2388d61ca66c88bc0802b378c3528699019e00a45d68e230afa34dc11a8baf03ea00547268ba5176a07340ed8ba917821ca423384d1177636542038bbe9c9b06ec07580e903a207645d38bc108ce2eec1cb85d3052e10f41ac8ebc9c472ed40ed8bc108ce38868e98bba805333ec401802902d237e65d281d71769379608080fd0b7b2ea40298b1e80532ecc1288bb51bf21a646f281bb03ae074c7088ba51ed62ee42de8151178a00a47b94e118376075c0e981db174a3dac7568bc09bf319ac4018bc30e1637a677b8bb69bcb1eac5d5870b02b22c7c020832901fa01b43358699176a0d460e681d703a62ea41a88ba49b572d945da4da98d461bc41e44d9183b62ed267ecbbf1ef205d40e58ba899f72fbc5d44cf588da118c2348bb9177a2eec675c4071b29312e26d83c88b7b2ed40e68ba90b7a2fae0b4880382b22c7a385c673176116f60ac81db178211bc0e98ba703762c7c07d88030b7a2f0a1a8c351174d19ce1268bb28b7b03ac06b80e901c62c7c05f82c705862ebc5da8bb104023f740eb81d303b62ea45d28ba71ed62f040b48247175601040368de50cd619cc19486990e16091439490290afa13445dc8bbf0b262edc2bb8b8d07f621f42de84070c0a2ef2401c0810db731346fc433f80d2011c0778f6f057a0b641678baf175a2ec40fd8c4b046a03f436386db1d46170c4018bba805f116c2398bbd080203fc247402984022ebc0fe8bab005e00a419f859906662fac5dc433f84022ebc0fe8bab006e00bc0148bf11772136c2698bc1177e3adc19f85350a62046a674c59917e312041ec4be983ae05825f3c3ef0b063bf25efc38903d92f4608a8e6496df11741c984208e2f2edc1c88b6e8da7093c5e88bb080a7014c0acc2511765014e5e1810f175a014c3698bbf02b22ee42058ceb1b363e245d7802300762eac5c681fb0e2d05665d68bc30b061b4c5df8bb707c20e4429a8bc108d60f143778dd11a6e2ebc0298bb3176a095c12c81cd175605645d846d380a6043c03186d3177a11dc5ef8ce9175d2f7e5d68bc317be2ee42c186d3177a2edc1fb8d370d8e1bc41e384cf0a722f025efc6d3177a10245f346d380a62f0c023810f00c62f7c5dc848119d62ebc5f88053175a2f0c1688bb1020a182c3f881fb058a2edc5d58b8d009e0a6c17686d304212f9e5d6805319d62ebc0fd8bc3021e3e2403d8bab171a008c01d87179fe215f469b86c10cd22ecc108825917cd014e5e18bad178a2edc67a8053177e0fdc3f8871680a72f1467a8bb717862eb4029871707e614fc5de40539786043c0298f891b22102c5de8be9177133d65e1860717b51c5e5d58b8d0e2d16fe87c85be99e70fec5db4ceb8902043c0318ce99fba2ed20acc2d70116043c03191f9177a05640774c4b808e160c2c08bb91cea2f122cbc08303f6400a1a1c60921310cce0418599177201845e180f101b6035c06c80d306662c7c089810f191e2ef45d48bb108be182c15f829b18961b42199c1f9041216645dc8bc301e201041f780710cd619b4199866917620a6c5c68210866704645de833308be118c5dc859917890cce08a8ba902322ef407880d70d321b9c020857d010633a45dc83330e4a005c67580cb058e2ed45e285910b2e0d0c5d2816909b6053c5e083291d010d0e1a18161146704a45194ceb80b637a438d8ba5037a2e9c5da83431eb933a608c8bbd00822f0c2008be50afa082433586731bc61c2c6748bad0b322f145e184010c0a2e342de4ce983f20b1411a4ce19bae01c219fc119177a33a40788111163e04645de8115175233845d680db01b233cc5dc8ceb048a)))) (q (q (q (ReplayFast.packedGroup 6 0xccc5d681e3066e2ebc0fd845b00be049c5d38081058a047428f8bc5090611f45e08bbb038a2de40688e051b9a1aac70185850b163fac8cc835b09a9147e0fd845b024e2e9c162801f1ff616243638b610de207143928bc1072a11ec5dd442583c60cdc5d7845b01b62ed41998bad024e2e9c162802d08e639bc23a8bb9178a2f042c481c516c1078e1998bad024e2e9c09585bd185e2ef45e2847308ea11c45dc8bc10a3e2eec2c4850703c62c7c07d8ba90a7e2efc267870d15a1078e5d385bd177a11c45dd84751782141c2398bc500a606c42d0805317522eb42de8bbd08e62ee42c4890103c622a219bcbb5084a2ecc19b8788884b116c1998bad00be049c5d38081058a007c06886891c0a1a2c3558dd11c061be46228bc5084a11e42388bb9177a16245ab872588b6036c1e28725194d10960938ba701020b1422d8333175a017c06886ab0d161be46228bc51c0a380c06d811d003e00cc5dd8425052e0d647f58bc108fe11d45dc8bbd0b120e5471e83c5194f2c7c1ed807a884b2eec5e2845b01020b1402f868b0df2381470186890e2617042128507178211fc23a8bb9177a16241ca85f3078a121c210442588b610941c98bb6988b116c08e80330902120c23e8bb917822eec2838feb072a3112617c027005a005407885bd01de11dc5de4beba39a0f2a5bbc58117851bde236846919c5124e01a8027005a005422d846308da10dc5de8bb909263a4a199cb770665198e23686d3163e0fa4331859b8afe2f0a199c12b025200cc12283331772164e2c9859b0c5d0cce0958129006609142c88bc50afa049c5d382c507760ccc0ac8b1f0dee2fac0e28bc108f611d45dd8bbd185e1e9237bc46d023a00cc2de8bbd08e211d45dd8bc117860e5428383ef078a1bdc3748baf0d4e1bd47f58c45884a0d646534beb8b22056458f8bc508da15f40408bea866704ac0948033048a16445e28027005a00540778333163e1b4c0898bbc866700b4013801501de03c40958129006609142c88bc508da15f40938ba701020b141998beb9986198a199c02d004e005407781c5037a2f045d48e551f261e92162c033057a0b146228bc51bb609141998ba5025204ac2c84333805a0af40138015066631145e28033058a376c12285f501de2f0c2be8ce91772033c065811d1c2205545f58b1f07de384c0a6816907922ecc5d486f1049219d46188baa9c2740a40a88bc109a62efc29a85310ce6046a5f5c05304a2093c089807917522ec45de91d90c160f9c44041559d12053c0aa8bc109a62efc29a8beb1751384601682bd004e00541998c45178a00cc1628ddb048a17d40778bc30afa33a45dc80cf017e1a8c34f86f10ce237e41f383c507222eda6fccbbd1caa044c5d48b1f02d20fbc03a4ddb9b560b12617cbb9048a091c2be912917562c7c6178bc299d30b146578c45178932be01a8ce8988b31141624c77804e00b40898e5e86670b141998bc5188b0b0c3854603978217f67f58bba8847180c0aa4333858a0af408e8033066611dc240848308fa2ef45dc8bc11776108c122832916f217f45d284db1d12180e6cc91988bfb00cc16282bd08462ddc1224423866612045dc847d17760e542418bc108ee2ef416280cf023a00d400f8027005a15f45e183e7078a1ba4353842306b245347f58591025e2e9a211c3330afa11f45dd8483178212045dc82c5057a047400a8bb5070e392c1948ef917490cce16282bd004e00b4019801501de108c14b8baf0bfa0ccc6554423805a0af401382c5006a007c8a684230bfa16462c88f3e884700d41ac82c5057a047400a812b096e04bc5d2843d174e2eec301857d0b322ee4406852f17810b1615e8bad05922f1462285ff175a0b145d78bb51bb60dac62282c9178a00542118bc10d5b32bc25b852e88472eb41628baf05922f142e98bbb0b822ed46ed836b174e0d640138c77177a033c08e85071fd61ab437c8f7d0845376e5d68015176a0b147948bae988b2eb45da82bd002a0e0c1648bc508fa2eec2408bb9072a120c5e0802718ee2ef41628baf176a033c08e835906d62e9c7f586a91c062de46224c7785922f1400a847718ed37660e381c5174a2e9c0938d91802a056a6bec1c1197d00be2c082c9046a1b1c382802e84830c3c120912499fb118c2368469177a2ee45dd808d1b390cf63788bb70b7a005467e8bb908be1d248d68fff221e18245d284cf087e2f145e08fe702b62cec5d9831102560cf267ec39708f201a41ed84e30b7a121400a8bc3082e182c5eb849108c610fc5e290cb17e217dc03c80ee97df16f42428bbb0eb22f7e22e8488971b120400a82d11696323a1e9c2c100a62ea40808481037e017c20586c10afa0f4c7a58ea1071e2eec5e08bb71f363df436e904517851b0616081f7046a1b0435d84811b2a0f445dd8bb7071e46e45e1472985a2384a38ac0fb02ea01ba386c5e107761682294c08305361b42014c531177d00865e18e99072e2edc0108bbd08a61d641f9887680433a64011811300f5005600a8b1f00520f6c0108b8d177100560148015177a0d461fa8bb68557102c6ca4029802a2ef401484610e5100a600a8bbd0b7a00a45d681bb05562fbc5d48351163e395c5da81d703a6076c5d28f6b17822f7c67e8bbf09a21bac0a882c90d461c3438a84fd1b8e14a267ec351163e) (ReplayFast.packedGroup 6 0x2c7c34c81691c25164e11f8177176a0b641ad857d03c62e940e1808100422ee402e82c508be198c3458bc50de22f0c1f3858598963a045e0435b8042078c617814e868f14d45d4414f9d7643f42ce8629026100865da81e3174a0174010835b068e2eb42c28ba703860b1404085970d121c4c34186a7178616645e2823d0afa053c194811d006a007c013802d002a1e041be8359229a164c25b81810be61c0c2e08a9d0a5e180a2cbc35b068e2eb411e8027005a005407885bd01de11cc5de4585825a04bc2c943478b0a2c7c1ad857d029e0ca40f18ba5006a165c5da80bd038e070c0a58bc1174e11fc70b8baf1a6e378c33583468b2f053c5da82c506b615f4010858f065200541c2458f859e0b545d88baf1bca2d822c2cbb502b200541ad802103c62e940298ba9037e161463b8bbd0b7a15f45d9825904ae2ec45d58bc3203e0a4c0408bc5174e16542c78db48b0b15f4167823d05aa2ec45d68baf1bca165a010c68100422ed20acc159175900862c28b1f08b600d4013802d002a008407782dd178a35ec65e402180f2044c0108bbd08c22f02340c585163e014c5d4835b0afa078c5d2801f0d0205ac8ec807b177e09641288257022633d45d88bad17562ef43608bc48b0b116c0f18ba5004e00b400a85851ef205a467a8ba9178a2ed416e8c7501dd16162c280c108b600d41a34585829e0ca42c28cd917791c367408bb48b0b00d422d83d1093e19ac6f1845b004e00b400a80ef0b0a0d6c2be8027002a34dc5da8f6f175d0d6e01a835b07b11a8602185bd0eae122c5dd843f1fd114461b58bae86b7053c19481e3174a0b1408e8035006603b422d847f08f211cc240824517822eec5de8bc5175a071c04285bd0a221bac1ea8ba507b61a041ad8b1e8a2311cc5de85bd03c62e9402e845b08fe2f040e382c508f22eec042871b0cd6053c01a814d09a20f545df840b067f2edc7f98b1e829f078c5d2805d058a00d40a7845b08fe11e4239848117822eec5de8bc5038e02142de868b0e0a0cfc1ea83db176e2f0c302873e867f053c23f8bc103c62e9422d81c708e62ef42de82c508f22eec042805d0d161c142408bc501b6007c1e7807b163e2f0c2008605091d053e01a814f07a10cf6029802102d62ea20a7c14f0d3e19c419e8b1f0a222eb43508bb1067e2eda350c0150e1a0b3467e873a8a230cf458f814f0d3e19c43508dd107b60b143cf851117620304386433d829e1a8c38283db005a10242058bbd176e2efc5f7833d17621c345c68c088a230f6c162851100e11e7e8aa8511800e08ca0a7c3db03c62e9401a8015176a053c05e80cd037e070c5d48ba700a604b40978b1f0a222eb41ec879f1dbe3954199c33317891e7e3868bb1058a00d41ec857d1dbe08e45e286c70c121e7a288c2d90a21053e5da83db03c62e94162811d006a009c016814f0d020f6458f857d1ef205a42038ba917662edc5de8bc31f2e010c2de8c7b17621fa43058bad1c6e0cd43cd47e98f821afa340c05308161a045d4470d8b16078c5d282c5023a009c016801501de367464780f1022a2ef458f8ba902d206fc0a78ded0d3e000c338835100dd14460168027002a03bc0f18ba5006a071c0df81c317822ea45d38511025a1c323c4c67317591cee6578bc48e4b04545d481690d891c362c983d88e0711fc23c8bc10a0e2eea19fcef71785078e0f1833f0df32f1437bc2dd17690cfe0f1833f0d572ec42c5c2cf17690cfe0f1833f0b0b2eb426ac2d91769124e6f28589203e32921adc73b17850d1e03a83db07a10cfe1628015067e118c23684690dee2ef45dc8bbb0afa318c5db8b1f17863bdc3358de31d9e08e219fc33f176a37941498bc2867f078c07680d9024e2e9c1628027005a02f406681c5037a2f045d48bb51d6e014c16c8bc5163e2eb419b8bb9198641b219bc01506670cfc5e141e3806a009c016801506662eb40f180ef01e20cdc5e2834717760d6c5dc84931752045c5e88bb109aa0f441ed87e9178513560168027002a078c07784931752395419b8bc517a22ec4304846301e22ed41998bad024e2e9c04085851641124e1ad8bb9068e2eec19b8bc5005a009c00a81e301de03c401a858509aa118c67e8493177a2ec42e087031d2516161ad8bb9068e147e28f8bba89ab049c5d381bd06b62ee41a38bbb09aa147e2be91d289ab0ccc5d6805f024e2e9c04082c5005a009c00a81e301de03c4344871301a21aac1ad8bb9068e2eec19b8bc5176a047401a86bf06520e1c1ac81810a0a10f42e085f30f022f0a1adc337178a00b4013801503c603bc0788bb506662eb40938ba7058a162423684d5175206f41ad44d581e2014c72a842596f241b458f4347884a2ee419b8bc508d210640168027002a078c07780f1176a0ccc5d68127174e04ac162811d006a0f642be83471d1e2f02212c337178a0ccc5d6858908490cde0f18601002a049c094812b176a135419b8bbb0afa3b7c2128bb8866f173c2e983370c5d13560f185fe884b00b4013801503c603bc0788bb506662eb40938ba7058a11941ad81bd1752014c72a8b790cba2c7a1adc0810d7e0ca473e434780be02040e286bf01a20ca4355838706b23faa19bc347208d078e1998bad03c60cdc5d781fb08b6049c5d38081058a0d6c5dc847f09022f045e281c516ee37321adc425177a)) (q (ReplayFast.packedGroup 6 0x2e94162835b175206fc21e435b80422ee40148bad16f200b40138155178a004c5e090091762014c58f8c371c0d05561a280131782009c0688ba706b62ec47338bbd00422ee40148bad0b12053c11c81e3174a0b140aa81bf1752014c212435b80422ee40148bad0b12004c5e08345029e08e40f18ba5058a009c0168155037e2ea40298efb163e2d3c5de4345847200a45d6802117721bdc5e28589176a0b545d78d370d8e1bc43be8bb68473004c5e080211772078c5d284d3177e0d6c0108bb903c62e942698bbf00262f041a28029175a08e41948bb500422ee461b8029175a03445d382c516c2385c5d7423980422ee40148bad04720df45e28387186e0b1401486bf17590df611c8029175a00845dc82c50b121afc0098bc101a22e9c013802d002a02145dd847b0a2632cc077423980262f040688ba7002a03b411c808517760d1e289852e847300a45d681e3174a01741628e050d8608e45e282d71b962eba11cc02117720b142c48238805313540098bc101a22e9c013802d002a00a45e2848301de2ed46598193070500a60148347163e00845dc86730f490d1e01086d317710d160df83468053004c5e0814f00422ee40f18ba5004e00b400a8bbd1df611d45d480ef037e044c58f8169068a134c014434580422ee41628cc30d09053e013802d002a03c42de80ef08ea2ef2009c37d175a004c6f2870a802703445d38bb500260ca4019837d175a0b64122812f025a164470b8baf01062f142be81e3174a071c0108bb909b60174162811d004e1bac34586630de22ef46258dfd09262eec8ec8df31751004e1be8bad176a0b640f18ba5038e00845dc84db01a22e9c097812d058a04740198e890d461bc40a78df7010602140098baf17760f2c1b5857d20fe09142ea83450c5d053e0108bb9185e2f142cd814e892709445e183ef163d0df61be8ba90b1e2ec40108bb90d022f142c481e3174a0b145d9849301f6180a249c1c709b605521bec58f176200845dc8681178a16242c580150d06124c0a7832906fa2ed2341c0d1174e06242c78bb1022a00540f946818b1e2ec40f18ba5038e00845dc84db01a22e9c162811d002a0b4461783871bee1a041948ba9176a04541be818903e50e1e0688ba7006a00cc0418085175e0e1c5dd46818b1e2ec41688c2f03c62e940e380211772136c162811d0dd605a48ec860384b22c7a2cbc5d323d5164e2c481548b1f3794249c1e3174a071c0108bb909b60b1421ecc3702a90e1e23e85d3052e064c21e41559e0e473c1e540d180422ee40f18ba500ba0b1404081c301a22eb40aa8bb10b2637942be83871782136c235868b0de22faa1c3cbb5005a0554013859301a2078c0bb8ebb00422ee41c3878f0b450e1e5da802d02aa2ec42498027002a37942cb80ef03c62e940e1808100ba0b1408e86830d4e180c194838706b2163c0c04603810203445d681e3174a070c0aa8bb11bca164c2be82c50d7d05560aa8bc503c62e940e1808100422ee4162811d004e00b400a82d1185e165c0778c8f022a046458f8ba9177a05a422f8c8d1bda2f042fec3290e19165e0aa8bc503c62e940e1808100422ee402e82c508b611f424184770d162eec5e08bbd0de2165a2c9c155178a078c5d281c3010200845dc805d058a2ec46f286030d161bc42c9847d090611dc5dd8bc1177a165e1ca84db16f20f0a2c9c593176a0ca42498177006a007c013802d002a165c0f18ba5002a05dc0aa8bc51762124c2c98329176a1a045e0802d004e03bc6f281c3058a020402e86030d061a9c08e80151fda0e1c2e983590bf91a06016802701de00d400f8fed070e453435683748c07164c5da8329092605545e2817700422ee401a801f004e00b400a845b08ca03bc5dd8fed0ba6165e1c3914d208d164e5d8849301a22eb40108bb903c62e94013802d002a2ed42c9845b08be2c9c0778e55163e1c9c5d44593976237940f18ba5038602040108bb9058a04746fb84db09a62f042998bbe8b1f141465944938df205560688bad03c62e940e1802117720b142c4846d02aa163c5da435b8b7a14c45de415580422ee40688bad0b12078c5d2811d004e00b400a815506b603c42de80ef177a11d42388bb517822eec730880c86b700845dc846d01a22eb42c481e3174a070c040805d058a1a243458dd10de20d6c2c98bb109263fec58f8019000e0f2c0a68de68b27078c5d280d1175a2ecc0108bb908da070c162808100ba1a246e8858904a63ff45d5435b80422ee423681e3174a070c162808101a22eb42c486be82ab00845dc846d01a22eb42c481e3174a070c04082c506521afc0a7c0211772078c5d2811d004e00b400a80f10b7a03bc5de847508e22f0477c8bba81a300845dc81e3174a0474013802d006600540a780d101e216f46f28bbd17620b3472487291cb609142388bc517820ca45dd8bc30afe3be2068c177029e0d6c0f18ba5038602040108bb9058a03445e28bb304a22f0c58f857f1c5d034604081e3174a070c162805d02ee053c1ad80d10d3e00845dc811d00660b6c122832902a90d6e0108bb903c6009c0168033002a116c236846b178a2f0416d824501de0c4409884b71965053e0bb81e30042053c2c98bbd02ee2ed416c835b03c62e940e1802117720474013802d002a11dc8388bc301de2ea46fc81130cd6) (ReplayFast.packedGroup 6 0x3445d2800501e2036c0298b1f00b61c6c7028de7084e19ac361800700ea08d41ed83bd0afa33ea014c0d1174a00140788053163e020c04080c3175e2e9c81586c480432ed40688ba5000a03c40298b1f022a2ea40df86c506520084041808116bd00860688ba5000a04545d481bf01e2014c36d8b1e802714d45e04009805a2eda002c00917720014009847f1bb22f02009c0091772014c58f800501a22e945da8013002a070c5d3808900d2071c5e08eb7066500160108bbd002600245dc8029000a2eb41608053163e37945db804307ea38dc3e080850a3d017e1ed8d94805b010c1fa8be4804300840048bb900d211cc00a8bc3008e053a010cbc5176a00245dc84730026014c19b8b1e802700245dc8069005200145d68053163e379400a845b01a2004c7bc8bb51ede2ebc0108bc5176e010c036866b1786378c2c08d36804300845e08bb500122ee40348b4c80432ed40048bb900d20054230846f08ce2ef45e28bbb05ba37d2009c009177201a400a8cf5178a004c5e0846108ce2ef45dd86f71be9004e67a8bc501a22e940668009177200a46f28053176e004c5de840700421c647c7401380a62c7c0668009177200a40028bad08ba0fd45dd815523a500260098015005a03340ad8008805f0ca400980150296302a016c053163e00a46f28005175a0b0461b8293178500260048bbd005200145d682c100a62c7c6f28ba5005e15f402f8bc517860a4c235802c80bf014c58f8029000a2eb45d28009177a0b046f2906d08da164c1f684db177e14c45e0402f974a00a40028bad0582014c58f8de500b600bc5e2858908da164c3ed8dcd0d7e1c6c003814d193500be5d28009177a00a40028bad00a62c7c5e1858307de1f6c7038e35005b2f0429c8020801300a40028bad0582014c58f8de507d2117c61b865c800b00141698baf05b62f140148de500a62c7c5e186070f562eac02f86d51c1637a2002c067002a00145de8df5177600b40048bb8805b00145de8067002a11cc0164009800a2ef4033801500122f0423a802d969603ba004c005177a019c5e1802900a62c7c00a804701de11dc5e2857f0586376471d400580ce00a41708053163e00545e18047080203bc017835b177200245e281fd090611f41228bc117760ca41a2833b09b6108c8cc80050de219d4016402f80a62c7c5e18029002600540ac8bb90b3211fc23c8bc517822eec11f8161005e0d0a0acc57d08b6014c58f8401005200245e2847d177638f470186ff17ad017e15f82ec805f071c5d2402980522ec2016c3e917c900a65e187890052011c00a85810b062f145dc82d11ce500a60298b1f005201940338069174a00b45d68bb907de00bc5da8bb304a62eac0fb804100e219ac3738de303c608d45e280cf0b0900be0148053163e01a45dc83ef00ce2eb4032802d065200bc5d58253176500be11b804119c100a63c4805f178a011c00a802f1be203bc5d780291a6e378c3358053163e33cc0298b1f189a01c2017c2c9008e014c58f801501da116c0ac82931772367423f8479177a2f045dd860508021f1c01781c503f62e9c5da8baf06d63e340fb8baa85270fbc32e415980a62c7c068802c80bf011c0298b1f002a009c1688bbd01de16f422d848108fa2ee45dd8e3d0dde374460980411756091c5d68053163e00545f38b231769014e5ed87f117860a4c5e2804700c6014c5de8113002a017c23980ef175605645e18de503ee367c14d8baf05aa2ed2149cbc3008e018c0298bbd0226005402f8473029d017e0298bbd02262f0c0238063002a017c5e28477029f1bdc077405f97722f0c30387f10e2d014e0ac8013002a053c1608de51786014c5d481bf00be2ee422f83e723e1017e0298ba9037e2f0c6f2805f177e102c3de8bb517660a4c12b8bc507a62eaa02fc38700a62ea40df82c100be2f0c3058de5008e018c1fe8cbf17820cf403c842508c61f645e244258582017c81f438785822f0c04280c700222eec1cb8479070e2efc1fe8bd70dfe1b0c73d8234870f02141558bba86fb0e64265420188be0f7473b41fd978a11f45dd848317822de41ca808500c216f422d822d03fa08045d58baf057e0df429486891c0a182c3678e031ec20f0c1e285c509b216321bec3450f050d6e5d8860b1bca120423c8bc517760d6c0fe820117561b2c5d7435b88f22eec23f8bc109022f14122834510060d0e2008342868b071c19d434380b60214161845b1efa0d0a162c60b178508e6009801509a61b620f1cde30dce3fec00c8f5e82ab12146f287e11785053e0ad8ba4805b00b45d280471bca2ec42de8bbd002a00a46ce8bb907de03ec5d485391782136c39e8d6d10f500b607d8ba90b7a00b45de40d180263642016c53f1ef100a66f286aa804f0464394402197522c7c0b480c1019a033c0108067175a2ed474083290d8900865a5801500420b4472d402197622ed45d48b1f00422eb437b8ba9163e05a400a85311ada2efc754859917722e448ee40218bfa1c9a009c015005a009c01a8021177203445d3801308b611b4235846508be2f145e08bbb177a144c21a86f72355004e0688ba703c62e94162811d004e00b400a8013178208e41a28155178a0e1c24180ef00522ef472a8e6702262ea45d88b1f02d240ba014c34500262f040a7823900522eb40108bb903c6))) (q (q (ReplayFast.packedGroup 6 0x42a438f806900c6104c3e7473d99be357239cc0bd00dd07f6104800883f707ec034806303fa1cf439c850108251cf60fe873c8f9307040f5473d8e96425439e41fda01e0194031854103f907ee3e490b90e6a1c7c032806303f6138c79587d68f9342c43da47c3899618b419147b58f921ed479587c28f6b138c3da806900c6104a452c28d06e921661438f3b06e618ac18681db1c823c521f1c62f06da3b82114c229173a0f8c6a448578bae177416b8ee0845336841148b94909b1cec306483b9a62348c2e18ce6901b113c7774803945216dc50947f181124222287c50f08f632d23f4cda902a111b66458bed034231e21e4c46d07911f8651f8a550a46291a322c6370c89026622e84430912387404c47d9879a43f23e3c62f096f12dc25a803887a72f1c1e98bc9088e31923e0c4630c12123a3dec0d508fa3c523d5c4f709d622823d2c8c50f3f1cc4529478f8f1e2dac3048b9c8f1f18143038b688f13157c14285d8800b01c4347803f00091e0e14382b68f03139c495477d88fa45123b4c1930eaf12dc0984755811641923a4c0811c8d06560e9836903291cfe07e8e2b1ded1cee22085c68e53265c273898c8e2f10c438b44df89be2baa393c7270e52218c27388588e5313a427a89ee8e4f215c4ee84ef13cd1c9658b8b1d0b522c3a390c37f229a3d3238cc29d0e411c5e295851a8ab700fc07d816f00d914a62ad85288e270a1c8af470d8c5a12c425991a506491c2e26784d118a51c0e313862b0b3d081e142855f040d1ae60ea81988423196c35c82108df311f421a46f78bee3bd2377c215043a00e236dc9090b6e244a36cc6d9241204ec09c898a8db3225c418814110a11b4e17d8fb48d9f305c5a98c3c8d97067c1c546c782522fa2102c62b0c4e18b4102907f23d6167a362c4631ff11376254852309b9191631c863313e1180e43686451419162e0de8602822f045c2c543ef837a0fba1a2c04306891b06081874884530f9c114410d821a463235fc46520391ab62208b6e8077117c01d46ab82323b12350c0f323c11a3e01e91ec8d1711f48b7468982ce46d2342c4cf23611a0e0cf9192833707440cd468181fa304a339c01f1ce119a63198ae48cc713e441d465d9a9a2d42132c26504c518fe08490368c0703d476345fd8386479204ac29d012917b60e98f6e8bc7144c6c945d587c21d522e2c6230c560cda2dec499089d16c62738da28b2316444d745ad8c7e193a2cdc1ff23d5164e1808db68a1705e42854591932218dc32784ef1099163e2db8d5e8b1b129481a458b88ee00a22c4c4ef236d16162d68549181915de09d8fe48ab7156c58985ed1631156e2f285e9162114a658b8b1d0bc62c6a049c0930551147e0118e92852f155c2ad82968a232ad427a88a489f313e42758a6889f313e427784f514b113e643c84e710f505a66428c4302d22d7226cc5491f75135622f848a892701241d991d7012d120e90d856c887b0344314892e805f00bc2cf44278b6e16d45464425837e07aa211c1711d090fbe0b78f9c87d32e1c2218b8487a72f1c62e439b87360f421e1c0d91d81030627c87070e121b9c35983c3019a03040f5438788d6133c1e18383a43213e21adc56900e640641db435188e210d21a2c3f91cda383438a434382e247546ea8e84867f0484347433d88ce3dd219dc055036d02460428090866f0e6c1ea4333927218ba197caa31a8e2aa200ac0150b620cbc2dc85b316050cbe2d88b0b0ac216c48de4295806e0a3c14a82d720850bb6791857685a70a1c15c42c992720c92162c62f240604ac0ad429388e2113421c4245811a11ec7c84239922604e44d84237846e35543038cfe846f18143048d0084670c3474341fd96e207f45ff8173167907f60b68167166107ee628876883c70cbc2688db882b31064880415589de3caa0a7d20105661784689414b82be3aea06ac2870bb9034621785dc819f113c22b8053821a02ba017c62b0c460d2a014c2dd1f2900860818ed2802b29cc7c38a751511004e2fc860108fa1772003c4291de900165da8005002a2eb2002cbb3000e001416080d1174a014c58f8013175205a406580f100422eac3348e268043001c16082531761004e0038005022a2ec45da82bf175e0b0c5e282c1175a033c0688ba500a62c7c0108bb9005219ac66b823909b6004c5df4029800a04545d880211772001c1608bad186232aa010c007176a0afc5d782c3178a0b045d68b651ae1001e003800510222ed2003c007019a03445d2800501e2014c58f83291b562eb43928007065236ac5d68021090a001406a805318f6046a010c0d1174a00140298b1f177a395408c8ba90e4e2ec2003c007175a2ed400ac00517660cd44084009860e0c92003c0d1174a00140298b1f000e05a45d48e55002a19ac0044015976a014c58f80d1174a001c00280f100b6378c00a871b005e070c6e58ba7175e0dac7454015810602040088baf174e40ac119400780422ec45da80d1174a001406c8053163e005401480070386071c0df8ba717822ea472a814b0cd619d46f18705029e2ee45a78bc51d020ca41c18dcb0a21053e00280d1174a06fc5d48e55038e2f040e18ba700a62c7c0a78bb7058a1a820a7c00501a22e940df8ba91caa014c1a88b1e829700140688ba5037e2ea472a80f100a60cfa003c0211762) (ReplayFast.packedGroup 6 0x19a42d785bb0f8e01f44c382c512d91f1e396807d0cd216bc11287c7060a42cc4d647c78cd208942dd872d058a1f1a334c72d00fa1cb41128fd9136619a44d4430594b60c143968225112a16bc03e884a912b0c1445d88c71f46230243dc5b1132519a67d18590860b08943968647047e4504162900709020c1433489890b7625b2334c72d058a21ec39691410c8e08fc8038481060a213c112c669112a16bc5638aad04492b1e7ec872c8cd31cb47618669112a16bc44885bb0e5a0b1443c46698cd2296e761872c8cd3225443d86691e3216bc44e487b8e5a21ec162c23f008e3084162487b8b7621ea44acac714b62252563d167112b22548cf84e7114108968838f2b158d086610c822500710b162a78647200e167c1e786472022404c162434b89c60d2a55ac63715692c8e86f82b695573cf426248a7914e48145554b219f4a105a556cb21155a13bc4484b2189ea139c44e434da3a644721a5c6690c9d090e01b828e82af191c1a5834d0486055c6fd4b1f858633da1bdc37906f603ba1a7c34b069e0de47684aed8c52131a44cc899108a13bc4c0489989ce485a288c51109ce13bc44c472d8e5a16ac2da8aed15c235ac45d4aed8e5a16d459088a1179e13d45588b1f0bc216d48ca85b50caa2bb2590c72d0b6a3c843c084ef1e8a2c7c45585e1204a231a58fc23f0c8e2d042cf4a5b9ad62ac2453c4ef09ce223a285c4a90a46142a017c647059e0b44017472d94be1cb44538a5b1ad628ea52dcb1f0c66296c1c44b1f8e5a229c6b58ade914f223c45b889b1e8a430c453472d963e1cb48599167134d2c7e45b91bf11351d5e0c5875694bf22cc6b58ada939b04e444d487d82c6450a386c7530e191cbe3a989cc836b02b40da45ad8b5a109c4e98a8d142621f43978a7090fb426c536472f9b720d7c29081772095109e397842710fa16d4440815514d521f6397842710fa055453249cd8e1a131a397c38113aa109c7d745ad8b5a2a3454489d31426357413390af0bc217a42f28a7f24022a122d6cb1f139a109c2d6872e94b7181c32a460f8bca183a50ac3811429273652f8a5a8e5f1cbc4e6442794f2109c5454b1f8c9a0e0431c89d495cb17d42fb80ee95a301046f54aa38c8a193a43dd09510f529d62fa8fef08f23bd2539d00118e111b6173846c94d30bc417980ee94b32964534844308822fca534cd0d088e2fd2099c133165a11042238b2a94b32fdc68b84451a1d28ce15f8cba83d307a40db49f18b6a357a414c1d322ad1d563da882880b301643aa47f180b21fc225bc059096d1c3602c870c8ddf0164377472180b21c8208bc059022d17b602c85ec85db016417642c980b20b22122c05904890cce02c833293df01646fa402780b2009a014c059005126be02c91a6932f0164910499180b2320a49cc05922b524ce02c9008925f01646d8492b80b224e2480c0592355208602c8932903b01648d2480580b245323ffc0591fb91fce02c8f928fdb01647b747e780b23dfa3f1c0591f2d1f7e02c8f048faf016478f47d380b23ada3e7c0591d7103be02c80ee8f9b01646b6403980b200e23e5c0591ac91f1e84a896e8f6b050409d8842871b07941c647a184623c523ceca890f2f28bc3c5cf7b12591d4602c80ad1ea240848808df3036d0c16182839a8e9708342414747897a0c6a15cc0ad0571183e891860e8e6b3c94326472f93a216d44e9471f811e06c2321caa10bad1306315830d1d0217621f4c287223e03521ecc62d0ee10bd6165810b05e90f061e0836b125d0f0621780d10bb6155c75443bf9e6247dc314842f01a22e4c28d433b94c244cc53b433180b212dc8e1803886070024183818d23ee0cec79d916484630164734422f80b2085c8d2855d0f8d07ee050878283d33a540dc41e186d606620bac64707b104f6519815a82670fa459440e587220eca071c4a5098101a65ac832280cf082478940659bc619ac8aa40638a0a10d202cc06300b2039407184e30fad018e0718f1d00b305d407185010f6a038c0fd80e5100a1d2c39a87df027a04cc09f878b06aa1e740f086430e5e1c7c034806700ca018c02c87ed029a07a46238c3516720efc29f8c4901fe3d9c181833083d307ec07180e5100a1d2c3ef8735027e1e2c1aa879d0fda0534252864309c613840fd80e301ca20143a587df0e6a04fc3c583550f3a08bc0a687b5027a04cc0f0872f0e3e019402c83bf0b06197c336912b17ca30f429f8c6683c31cbc034806700ca018c02c816f02c607a40f08b43167208bc11883c10fd91cd63ef80e30fda129427184c08e1704ec7934385a3820c920bac0e50e3e1f34071871f1e3a1f4a073c0b30361039607290b901ca038c27185010fda1f7c252806700d216842f080e70fbe1d2c635878a81cf402c3ce90af104103960ba80e309c6019c03485a101ce039474d86471ace1e5a0bac0e309c63c82071c7cf00ce01a42d0871f01ce0394071806500c63a6c32383850e6a1f4c3a5879d0fda10540a68c55167e1c2c0ba8c570a7230e239ac1fb01ca01a403385a101ce3a6c32383570bfe1cd440e874702aa1f9a39ac0690e3e018c3a8873508261f2a39ac06900c613bc20987348ea3191c0328f2b0ea21e843f9814d18d216d43ff82231e251f3e3e7871f00d2018c20987cc8faf3c843f147cf80d2018c20990b90c6a)) (q (ReplayFast.packedGroup 6 0x88c339806906fe16344498289189e05ae0b5838a91270dfc684458d955a01a419384e311262a8c125840b162a1c942f085a11642351c571890f0b1a2b12590caeb159616344894b1595de2b3c2c6891691270dfc2a088928e4b21b432a45898b121c9243ac38910e92c1e2d488c495cf16d44c34069955a14040344ae18f963eca543c0d9015d26a654389a895b328240a68aea92632a9c4988f7b14612ab65a38aac95af23b43988a2e955b2ab43e1837f0cc63422563cd1b16fa0fec6954ab18a52342a556c7c30a052a1e2dd85b911652a0e462918b10e529f6277886910c60c0453dc4ef107a21a47d088c293f30c1c495829513f119ce339815c94e7322464c86091925296e644860b192527e631589ad125527ae58785e5161116262c485af0b6a2c1a24bcae50b41105624b841493cb2b2c462891320ae2bf226fc9511596137c504457795522b3c2bb891693c720c44568863045621a24f0c55d1272365c30049ad885a17724aac47b0bb5103e1e7840e8eb7252c58c8a2918be2822367c427151229fc6a38a8c880726b450344018d9e05bc60243fd93c2100420183f707fa2e1a1f5cb9f17360fac4aa4147823e051c5a847598eb21d6c61649e1880227841fc83f1173927865c583ff1a7d24a649489d1926e13cc41e4401880227441f983f5174127465cc83fb1aa5273e5a98b4893973e2c2ee49ad9222289c1158afa935323142db88b49183228c4568523119108a611488c082db333c0b68c42932f109c4414583932e16042c18d14932f33242bf8cd48027004c2ec49939c0229ca16bc2d7051d260649c8d85002615746cb49398bb2176c04682308803350c69e8401171108a68288938824b0494114495597362e8a1eac4cb06fa189431483d5049244e24a8caeb15fa148c58e43a18c560e8249cca7d151524be2c68ac8918f345466a85831a31230653d8a868d9738543658e18916308247ef475582aa0e0230dc521221513c630d84c289d724bc3aa803889cf139c27884eb130121ae07f806e8f830e044354755831220a439047438f6a1d54467470d87861f7a363c10310f9039e0af8f5d01ae072c07342cd8e1a132a017c2cd005d180e08287c089bb18dc30141e18c7a137204ac0f30129074e0e981e086830d0436341e38c7a078a1adc45d0e850106020835a8123018404848ab810e265a292c1c50a490cfe0b9833e804307040104665810a199242fd153127121761d086250b45212e13691148f8f1f5c0d94669990230cc6508dff174113be0aa82c58c8a1932112c3cd1a6505560aa84ef0b5e212c3e3807d044a0b1433489e312aa459c42f466990ba212c162866890bb05543e3884b044a01f439342c580fa1f1c0aa84ef109616bc112885d13c6217c27a82c490bb3edc425466980fa193c3348950909701f427785b50f8e27a431b885d0c9d1f1e3e3863909de16d442588072351212e4588d6b15b11f1e0aa87c7109618e4112864f21e62262425c155044a13bc2d78aad1acd1f1e0aa82b50446359c2d284ef0b5e2ab22c4cb0d0b562c52277c07d1416231c0aa87c7135201f427789751416162446088b31096213a2c4c07d0f8e055428088ab135213bc4ba8a0b06ae16245738adb1326212e2a5884b207126a60aa82250f8d25d6280872e914342544d442b185623d52277c8a1105e23f42778974914301f450588a1118f25bc32748a1914201f4505864f09de1cc451e48ab82ba12cc26348a182aa1f1c28088a1118e36e4291880b115526a656d85ab15c1263611588aa930f2dcc459497580fa428a3e3c7c70f031e0455884f5114125ce505864f0f022ac47a088a0876f359c430401b80361b941db497180fa27ec2d58a0090bb27a4277885c92df27b42778860917f2aec78c8ad68f8f01f43e348b98c4a18a48ae48a980fa27942da89e0913b074c7204895831200e2113c227013e0aea448c1911122146c3168d509123064428e48819aa23d323b4c3150ed121fe193822112560c8a3d5c3190aca212c31045b3a27a0dd21a5cbdd164105563d581551b020052162c64f0c6e18e44f54155869616cc3d5887f02aa220443f8d6714ce13bc16248818b5e2a0c17c8fc31097128c88c45b38b6616ec3d5807d140218e432784eb15c113e659182b2869713e41a544e792da139c4b7434b8696212a43fc07d139e16bc4e8434b8f5616cc1a584f109ee2242425cd670f5601f488489ce869716cc3d5807d069645a46b38954869716cc2dc807d1ace27e210cc07d0696109c4e5864f09c608623d5c7ab00fa3f6421347ab8b761eac03e85bb0f8f282c3274125824a327c5c183f3171d1cb609c88788cd3438c6b1434b89f20d2a28fc51f00f50d2e03e8aa2858b25c444042258a0208620aac1550b5e25ca0aac9750b6626a203ec07d0e5a055476182c506960866023857b043213120aac669044a16ec2d78ac714ce05545404669844a16bc03e872d0cd23b0c162889d117e16bc76188b90bca1404812880b115119a611285bb0b5e2b1c43f4225844a1cb41a9807c844b089433485b314d605545454669844a2b1c58a815515c1089603e872d008e0894182cfb30af6086625884b30431089656388bb0b66220203ec72d044a0c1403e8f13044619a44c68155130119a618284f50e5a01f47898223044a425a03ec2250e5a) (ReplayFast.packedGroup 6 0x41f41e6881d0bb218c405b837f04ce3e2c074815f1d7605dc32781f709e60fac32a860706c228a217ac5570bb2033c6bb87030649063e2ab85d91aee1684205909105ea097c1108a871f15052e2ab80cf0296063c19287031aee17620c7c12506fe00c412b82530492105c2cf84850c620b346958cf71a5a346c3278607164241520a5c0cf0aae3bd42ec814b1aee189c726414b853e033c2ab829520463bd42ec8d771c9a0c947c5881d01d206640a540cf864217840c784e3019e0e8225bc3cd1dbe04bc40e43a195460e82190c0310012155c5aa8993019e092409285a1079a20743b48642831f00c40048257060e2d544c982490412049420b849f09be2b941368267031e1c441448d59041d063e5aa80310012095c4c980cf024a105c24f824909be2b9405b820907b60c5c133868b0a862cd4190818f103a0f342ac43218cd20c844138833096e20ba26fc00916aa155c2d0859f079a207475d818f0bb20a2c3e640cf860e002411085930a7a137c2bb889d06de1a2c06744df8b2600c42ab830700122d5429985410a7a138c21f89930492094c12b812507b6167c81185d920861894318881d0262385c2ca85ad0c9e137c11bc2370b3a23022d6cd1f170234bc694804d24251676539816f0f1d16565998c251856308c02186c48b2700c4004858f84ae049424c841689bf137c462457786ea1a2c227446d8e4e2c8c1fec8250e4a2bbc2c98a2c87d70e241b08a1087ab2dfc64b8cb915a231621dbc72522910e8639281f685d7193c32a81f6859b1c4414483b7125d0b0645385b50f01083e3c0893483ef232448b894f14aa07942bb41f391f228e43988896824b00c40f98015062e04947fb825904ae0944004837f197230a45fd8cf919ba347402682a101ee07dc160820f0d7a19ec36a8e9d05d504960f986cf006207cc0928c150a7a0faa092c015024a0b3400483d507f90b361bf8b7f1a3a0fd469341f380620b347fb825704a207cc0dc832503e2189c315807b004644e20f9c031059a094412b82591fee0e8400481f30b1e3f220f9c031059a096412b8251074213bc004837f10763fdc192830b0e0640447b18ee503e605845e9846d0db630a462c8163192d13ce42e8d2719f234c43048aa687433fdc15d8009064a189c699855710ae44e21cdc1ef14d10b361d082cd0736086c004859487370e84166839b09de21fc242859d06fe16b42e884f30a7a2b1a2cec4ef0cc616722cac37f0b2a16b22cec2a50a07140c4a2439b87420b342ce839b06fe165243fc3a1059a0ff42cec4270f39163e1028324874321fc2c783a11faa189431484b11d2622e423b859c81db03b440d910290ff00c440a858f10760e8409283d5070920ee5448a8d13a645d4542446d935211b22c7c3a1107600c2200c30716aa155c10d90411e2a0a1c179826d15c90e861d0837f102a165420044f393a213cc55f8acb0b1e28e22e8c9a90ba1140e5858f7b14950e8643f80310012082440a85030cc6264c2a18b35074111b641888c510e611b441e487f902a0ff420048158c8a109c40a864c9077155c2658625096244e41248384902b16ec2dc8a5e8b2b140c3318ac687370c1c1fe850307d611cc6ca839b0b2a3bd21fec50307f91f0e6118b7502de32423bac0ab00711bde4f58b0a8d032b64462414d95de23240a68a0c8bff230c46285e51191174646188b51fc222d41d5889688032b5c4cb43318802273c59b40698abe01a2191c4ef129e13bc58d8a2d18be2832132c4ef01be03843ba42238aae1bdc4e5406984621744045893880632d1c01880690bf213bc1bf8ab080d30c8c03480310c562d6c43f8023064e17fc219830906160cc4111815d06fe1f0c60f826516462ab40b38c4e84cb00c43158b5b00d221fc011821b13f2088c13281b90a6a14e454d4265856202cc7d282648bff086c18581e913f2459405980d71b8500c65a380308ae303b480990e88743231445a88970ae2265a1bec42d0b7900c60188322804b230c43488b5004a20f2018c03110fe3acc16dc0e101be13bc2ff8814806300c41e6837d107500c61938fc700d243f469982db048e0e841938d33049643f416d802300620c2c0ae837f0afa06742fa89f90fae1f1c0dc80b301ae370c219889316da307c6828ced1a0e00fc340489396fe325c62c8c9d185120ee331850311250e8684f83a0904b1c9446447758bfe1dd240dc0ed21752056023808d01160dfc41d88148eeb022c1bf88150eea1ec44128f531035099606c8264874318b41d0485d97f6349c2238d1c852b0a544d645d18bf208c42e880df13c115662ac885c953734846928d2b15362fe22c6cacb0bca2b3a1d3c58d074e2afa53dccb71a3615a46954a0196162c3c6a38b04921b24345118af7045628024f8d2071595215e2ae8d950732215a4f1c4ef0a522c5c8578a0290eb2a9456442d78bba0b5c2eb43a7874e0eac54f458d87520eac5494069968e01a225bc7250c0e0a8a1dbc78113e2229a180caf1157a386c48340699f8e01a2049cf2b10e901a603483270412085c11182210b1a0edc43488c5107a218c43988c91062278c3a7830105ce21b432b84b714f6024c2908f3111150ede1db8b238f02229c7f18510876f0edc8cb919c955b23148f988bc925f3dec49a4673962a2c84436880715d224bc488458d864e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d340eb8370804b009458984d9154d009619783ad09e23eea002c125000a13bc012821b00ca012c1c2805300ae024c57788c9159e43345544093800a0194092804b05b60094436809306120c2c10280b71f7243f205bc3cd079e00e40538fc9073606e202bc4ef0dee02da029c0ad2121012e092804b012618b47d9404b80ca009410d80050062024c102804b1a660934159404b8096138c00284ef00ae024c185862b0c4e18b4092802500ca0f3406790cb17fa014a067d0910bbe02ac199404b80620014049862b0c4e04940258d3322ba094420a404b800a13bc025805701260c2c3168125004a086c032837f079a29ec10780cf21962ff405b85e50805033e10d84990ede177c164405795de232456784e900ad024e012821b0649014e277804b00a62792032c0250436002202bcb151191014e39285e510e9012e45a8abf15ba3f144844025800a13bc09280310096024c073837f04ca0c8c029802512ea0f6c2be825704a60924601805710da14f47dc824904a6095c27785a105be0f341e7881d0f8e1f5c7ae818b030606e419880ef019e028c58c8aa712962b2c2258afc80af1cbc02b806480a70014073812500a6140427184ef0ce60092029c031024a001404982170442095c12480e704ca300c129857d15c213bc012837f00a6015c6958cf71a4a182c59040578e220a2410782e7031e3072029c3db090a014c166805681cf00c4049831f0492095c1108217041200140928b551b0603b40bb8f5d029603a42b885a1079a20743b4852f0312168454e80d909de0f0c05780e720fa114c49881330eb20f4c0a6816510da17fc460865281cf2b84073854482973c3442540e7890a13bc02581f309320b344988bd5166a42f446140938062001402584ef024a00241bf826501ce024c0a5824d04a208f401283250616057429e8411033a0f3c3eb87c307aa15a406786811881063e0b98b668127039c397800500120dfc025809314f5039e0028009024a039c0a58501045a138c0c740258bfe00920c7c4ef0eb629f40f98323031e40d448888cd11be317c471418f8c2e187c403832d140d052e0028009024a09940a5832481cf00c400284ef001209941bf8125064a18b4102814b049a1324073414b8e0634cc7b183cd1d8a24ac03b825e81cf024c6138aaf119a20f409d893681271c44144820f05ce0a7a02bccdb16fa2fe4672868f1bae34da025c4ef0dee27f48578b0e800b012c2718031024a00143a9805704360c9404985e108022a8c05b404b8062001402b821b064a0c2c092815d0ea6024c2fb85e108020dfc3138a75070a06742ab80e705920f342d182510fae224c02582c1016d012e65b8c2718aa2df464a804b1bd5039e3a9821b064a024c2fb862714ea029c0a5409386160c24313821b0aae167c3ec824d0072029c15d4057812600c418f80050ea6088412b8125031e459402b85f70bea12dc3eb81b90fca1042067ca5b019e089a02bc0050062024c18f87530442063c073824900ae04942d083cd079e20743ab8222831f00140188093042e0c7c3a9818f09c6094c12b80570aae04941ed843f052a0b5c24c881d085e150429981b9036635bc0518177030618bc572863106fe16542d6864f046e28241af8a28831f00c40498257024a104c0c78093024a00c412b84170fca00143a98057079a0f3c40e8d35044710d4111418f8126163c01840cf94b6182c59740b787fa1c945064093800a1d4c05b84e3064a015c0678092816f0c940928031016e01dc1288225125502de0928057064a0c2405b809282971f5c0dc40b78826105c7b986ab04bd024e31380b680af00c4092800516aa002410b822100ae092412b84eb22ca0f340c28497093e104202bc37d09d50016002821b064a18b426581250062024c02b853d031e09440a5422798022dea0c7c093000a086c19280570bc2138c0928d330816097c1708aa30712271c8578a5480af024c2718005024a086c192862714ea0c2c18482f70c5a10047598557006248042cf8ef50fb2099c140824d04a200e402b8227086a03bc296851902ee2a8c1b288e310d21cc45084093824a00c412c818f000a086c192830b024a057418484011d6634cc1e6803900ee097c1708093053f0e24144409385c20dfc20b8543166a024c53d88b480af02ac02b42598062001410d83250c4e0bdc200837f0532155c2cf822d049a094412c8727041e0a7c0f982eb05ea181c68f84bd18550bd667884bd18390bae68e84bd18510a7e322832c84b30dfc6958b7d1a5a33dc68d8b1f0c0e1cfa002c125056a00120fbc009042e088457040b78aae17646bb859e800b001427180b7019f1784067414b8b321042067caa3076d001605b85f70bc2033c1bf85c1024a15f4018814b069611b4002825304923e2c66d8cf717f21c6467240058bc20d2c236837f0b820f6c0fb824d04a235dc67b8b7d196e339407e80051c863d820fbc5e108da155c0fb8259053e10242d1863105d50a7e1a5837f1a5633dc65b8bf91a4a29ec150860b128507de12f86ab082d052e05b85f70bc2033c1bf857d024a0f6c018818f0296095c1298f8b08da019666d8c2719ee2df4672803f00ca34da0c7c2510b32104a0a5c125019e12642ab82951d661dbc16440b7819e00c42ab8125053e052c271818f05ea094c12485a10b3e) (ReplayFast.packedGroup 6 0x3c4210acd9508ad081e10a820685bf126422790910832023c284861b03590b0657285d88307029c0c140759c6201d2112c05305b6089489f8aa2844b2a8c2b082c1154600142b0822485b73d44164c5432041028e22a85d70bba028c02c4259885a00e211ed011004e427c44f422b885e1dc20f3d1911c29014e00282c500a613bc2e0823d04560b2412c81e721ba0b6a0f3c5b5129a16ac2da82df21ca1dac3b681e685bf4394465425984560b142da85ab04b213ba164c2c50ac216d4029804709de08f44ab88dd12e20b240ae891e859315842dc842721da0ad4454422b858a014c2d585b5008e13bc11e8969138a2934872892502bb0a1c16d825704460b7a029c15d05d60b142da84ef0b8208f417a82c90aae08ac02982ff1f4e16d44c642ff8b5616d451587a70f52079a029c0531f56219a115ca0f045629148e280d085930bac16285ab0b6a13bc11e8a2300a60b22175c2c50b6a0bac4ab42f582ba0b1417586390b6a13bc11e891511c2014c48190c111f90bae2da88dd13723e9c430415d847a0b142da895711ae13bc2da815c85bf0c54377415d92ba014c0ae835e85b70a1c82082d30446021c055880510be206c10242d784120ac2166c28710950b262da85ab1219083e21780d507d218a4107423d8ac208f212bc28722a217dc425423d800a0b3412b823d05910b3612b82c90b6a25f212bc1e304123f7c2dc8427056a095a12cc5c104b2235a164c8b103c700140f142378cda01ca0f1c18b046e078c03e82c9225a01f44c789cd21390b2603e912d11f5078e11b818b059a078c16482d71f5622da16bc237031627fa164c1e3031608dc4d341e3859a062c11b82c91e560b5c16d81e3031608dc79586cb05be3ce41c084ef13f622a40fe8f7b12390b7e4db81e385f2078a16dc38113d20e24857860715b50b5e1c08953071242bc30389a2859b062c11b88d5046e062c46d82f911f6242c0f18f2a85930b2403e82cc8593062c11b88e50592259a166c18b046e44b451d42c993860a567d58870846f0a5411b82bb80fa44ba14ac005052a08dc03e873505760b2484e81410c9a18dc54742c992f242544bd42bb91a223bc89a909c856336f48204295852a08da14fc55713210a5603e912f00fa099639a83ad04bf0e0455a864c84a314145504237800a094411b85b512fa08f62da89d711e2097c5488a0b0479097e79c8a94846f09441c0823684a30014128818b04ae062c2dc82b5084d09663c387851366079e1c5838903be079c6e38dbf058611bc65642578b6a282c12b8259159a459c1d6882f211e16c44f642598b6a3cac12c8a37115223dc3ee83891b720be47d58cb1215e04d41c581e3058611bc8174259875a41e486984bb11ba40e42b28e3e84af26241d6887a84a3062c39a83a9084e0ad439a83ad049b193431b863913b908f617c87aa846f3ebc4ed422f8a9208342b6422d8c1246ea113c07d0701089641c88a723fa2262111c55d1359055e18881568443040c6be421b87260d6a10bc3670981083e1e083be80830fec0204205821622aa0fec28705fe007c0118f4503ee18ac8638f3a83ef03543de843483e70a1c78a826d15ca004a0f4c5e51099062e2d2818a813303e404c418f979637bc2f0914e831704ec40b4183803e07a20aec1791335053623b844e829713d4385413b9e260552099c1c70cb90496456841d111503b602a82b081cf3b0c0aa40cf91ea195205bcb0f15e6430c56e4031874e0cea002c0051b7600c2049c07d0c9901962f4917080a70d7c0298d5c800b0d540024057914e4672029c26702ee10f2012ca8514ae107453840098a9a1722002cd81000a0024277852900a6001400484ef0a5200941bf85f900ca015c4f1406589de280202bc5a91a610096002800909de14a4012805704ce019458c849b161501960028009004a015c13384ef0a52019458d849b161d01960028009004a015c13384ef0a5201946a3849b16210196584917513f9015e10d830710960bc4159402589de14a401280539626371458e402589de00942c48b1b162e253c8b98a54804b13bc6a3804a8013049415a8009000a014c10d802500ae01945168a5523fe2832032cd4714a628248ff8a2880af293c50191ff144900960028a0500ca001450280250c9a261c7a089f0804b4294012838080a7002400280532292140c025863b0caa351c4a58a53141228a4893873d0b023d3a029c005140a015c0324025804a024c4c340258b6a22bc8598aba80130494029802512ea001405b80090b122c5c587854903fa15b2004c053004a033c05b80050a06002402585a90c76254432b404b949e2c4c7bd8946801300c402980b70a060c1c02580050012082412b8aad066207747a7838b149d033e183818d11020c0a05bc005140a0194029800500af0e0402b8ae70b6a024e05b89f080af015c04985af114102de8bd8970812725045818f7b1491015e4f88d471575014e183821b050e4104178884a804b2d5409281f700620c1c0258005024a0024110825700ae014c0f98aad0a06009404985a90f3e244a049ca4f0e62243a012c503155a0cc40ee90ff012604ec848802481270e2c47340658b12193202bc00904420c1c0258b550ed219241174053940a1934029900515ce16d47a08ac280a7014c180898680a716bc45f404b9eba)) (q (ReplayFast.packedGroup 6 0x30ec33f8705005a1242006c113199a03c40658cc902362f8c0068111021e33046428cc7088e334c30581a10665003608d8b5d17c6125c0e980010236034c06d80d9019633240728c850fe6330437f8113199a032c664845f092e0032072cbe316ba044c66684e3092e07740b784110cf6331c350866d0d7619ac373803d088e00ec6ab80e301c9046e24b810702122d7464284111c52044c66680cb1992117c24b80f10cea1c14247810b1982044c0168ccc8197032c001c00317c5032e06d8cd3198e125c0898ccd01e2111c0658cc1022a07fc1108cd502363612110c463076d046e6638113199a111c0478001092e03c476f811b17be332a0ffcc8503431bf433c84128237116428740cb8002044c666808f19a6125c170860b0432102c29a811a80e3125c0898ccd01e2334c347860b1ee1000666880011992000c5f18071190a043c5ae803d0226333423084971ff2026e08984b7199901c603f806102263334230849701e2070403882211c0a05bc5ae8111005a3302038c0cb02263334230849706962d740888cc1057e331465d80710dfe1bf470186f50cf2026c66583950886466419e841f09b631cc2828c4306d6066a04dc113199a03c406c85d3096e316c65181ff1e1a165c14c836b0342026a1a5c113199a118424b80f102de1bfc25d416f892e112a065ccd5019633040888b5d022a32140308497022633340b7834b1c5a1bfc225ce0b08950d2e0898ccd08c2125c07885eb0696331a0b7cc8500fe044c6668497004219ac22a40cb80fe01840898ccd08c2125c07882c30c061bec38d8749038e115a016c60b19a5000e085810704c500060898ccd19a211840008be3020e042c5ae8cc100e21bfc705802c800333440898ccd08c2125c000867b0cfe382c382807119820454088845480033344000800319960e5c0658b5d0222043c6608c8505860afc66a8cbb0efa10fc20940cb8196044c6668461092e03c42608cc1022a321460d816f034a19bc35044c1892e01c437f81d39c161a3a0d0c1a118e5000e0898ccd08c2000c37f86fd1c161bd433c81d31982042c08a8be3190a110c20941d38226333415f8cc5197613045f18cc7209230ec2828507033a074c63944c1820e04245ae8c850133156c60d402d805a331a001c49702263334078848908862f8c085800d198100060898ccd19a2118424b800117c6041c0858109198200345ae805b190a044c6668461092e03c437d80030e9205a403cd00118e5000e02d86ff0df6382c010800300dd01c624b8113001a3332000c113199a3344230849701e201fc0008c4300ba071c38d84c08003044c6668cd108c2125c07880db01b2034c0008c85021e2f445ae8cc1007a01c433a8705001b2f5c669400180fe044c6668cd108c2125c06c84c90de6008402d8001001a2d740888cc100f2332c221809908420a64150829d0b82328c7868cba80f3016c5ae80791b29132624b8113199a03c4260c6fb0977122425bc447198d127e66783f1198d125e0898ccd19a60fcc663446d834a377487b43e7999a33241f38cd288af31cc1fdd001188504661fd8cd28227044c08c826288ab2d74642844b87fa1a82209cd57183510466428b5d07fb05bc60d41598a9605621afc35f1c7d0f4e0db82671e1d0f0e0c6828708250c2600289848603167c2d1848120ed0b462ab90d8847b0c04168823c86033cb42cd8fce826342fc1e187f11cca04c20d6ca1d156642ac4ca404b87a62c5c0258411035a243c5628415210e14a430c8654835b1044487804b158a293c582800513560c2483c83ab209e29fc848808f0359012e0258529019e2c5a025c3fd144a012c2258b17041e0c0457c444b809610441fe8a2508962c440fe804b1012132c25884b30ddd112e5898b1711ea201a20ac067210906b620a81ac887b429c0d6441583ca22f2209c85920d1104652783fd144a104457c838b03ba4032208c301162d100e1c581dd1ea10c0657185230601079e0f3838a8803383c104838921b63a321fec3d31c1e3a3410483fd05c2099c14d82b3128d0ff61c48a4e83cf07740f343eb87120b846038f2c87ab42342e443d3800a26aa1e6c3cd119e1ed44b643cd8e861cb447443c18a2630fa17ac2f513490efe0418ebe876f1814245439b8a0e1492176c39b05d90e9e8a88a848743076c3f642198742086454443a195160e04544439b9e2602a21c2cd610c990dfe7c28a7e86d329bc5358a6d06d24294533437d8aa20de68508e0e86d33f645378a6b14ca3f8c5364365980e062a1afc20903150d6e32683810c6a2a021abc00506ad08ae2f291370cb2141c70a40a3885e08ac8fb88910c5214dc0514355841a00144ac434d867646cc824434b888e3624100433b88ba1104719433387ba1352198c1050da238e414c843f1f490cbe1b48f6884e71a6437384db08d609cc814432d808601bc90880fb190d0c9609f8994847711dc300407780ee26bc11d82ff09950c8e905883c85ff189417f4321999211ac668431f8c6e4312188cfd909320d342de4009963627240048b16861f015487f430b85962602184cac50282243a0acc1590b8d07ee1868f111e760de418481f305e607ea184c55d031208c437780a705a50c0e466813910790c0647a8656840f0c3c10342ff8c5218b453142f5936216a44d542eb861a) (ReplayFast.packedGroup 6 0xf45f1416581d600045ec402f82b615040ad8cc7199a306c0068001190a040c0b2816716ba016c908816f0cd619c466586990d6a023423c91d301de0af4017815f188643dc212819f18e605b46688021212a1d32017c02f04c5059e2058d9502ce310c800800282cf331c6668ccb08821174042810318360034000805d037e2e5c5f18087101a06742128ddf0d621adc15e86f50e0a03bc356848d0902179c66a4165999a32140ad8c1b198e00340b28cd108c207040b38b5d081636546658441172e05c67fb8be282cf040c60d800d0002484433886750d6a1c140f58e33033a069421f889717c6437c0f14165801a0594621889702ce2cea0b7d2111c620cea0b2c47f199a32140818c1b198e0134000805d037e21f40ce81a5033e2f8c6398e1f01de0af40b68ccb02ca0fd44068b5c82db11fc1a34165810a11742208d8682b7306c663804d199a333c25e83f102b6310c08f816d190a15140df847f0686067c63981d502c905b60ad8c43198e333c60d84bd001a2234268813c82b7331c0b4815a8217105c08541698396333c60d84bd001a057c44b816780fa334a0adccc7199a333c1f88c1b097a01342a2847f03b2056c0d981658a5e14142898be11995056e6428cc7199e306c25e8c1b001a4004415819f18e5055e1fb8cd2827b14ec668404380861c5204accbb012a3302095c6a101e63b2a094c2bd01dd046e5ae800d00e501d6081800d00e9042e00692110cea1c1419d810a82270e443748e030d761bfc8228ca304aa3304082860b06650446087920d1169043e2d58b06821736546654109a43213ea078ced900f500f60768260801b0034666803d0197150c642407782b6310a006c03d190a306c0068b5d02e601da006c03d190a306c0068c4302ce01de2a08cce801b00f46428541007a32140e5815f001a021c01e8c851fee01dc66780051836032c6648cd300fa14ec66884cf064a2aca065c00d007a32140658ff70816331c6678cd31836059c25e8c430396363c0d784cd02be0bfc03e8ab30a76334428c8ab90a462b3a065cc1b16ba331c1fa80ff007a32140b28c4320ea400401a8c7319a6032c75291d317e233446658cd50a0e110482491b30441032e01e8c8516ba059462181cb02be331c83a80cb001a021c00083cf02ae034e3f18262819740046398d951d5e332c23f8cd10a0e0d32006c00d198d026e07c84bf012d0036006804987e6334a006cbe3088e012424280d301360034065808d1996114c1c983b3000a03c43bd40cb96ba111c024803d190a032c7fc400d81a62d745f186e50019041e83a8c4281a700f46428cd3008e026c0658be304aa328c2b484470092034c35e86e1208a0ee400c821301e304fc60d40d3888e03e437f84888197118c2308cd51266334204dccd317c6111c07c803d190a0004660860b013631cc0e480cb09161bf433c8e511875032e242845f08ba11846648ccb19a20e5c22c83c08137182c22380f909221bf433c80d3187500f601e8c4302c6306a00dccd3000210fc0598299013609547cc801b194632ec1d683af03f2084204dccd3198209743058331055e28ca00dc2551f32328c65d804f0ad207e400d4071888e124a01ed00107fa2d7460d81710006333a016c001167601f401687d3198900b66648cd50b063d7c30285be80070004001801f00f6102c6648061081a333422f810319a60f6c0958cc718e6306c0cf81bd010207740168be3198a39f4753803d198209743058331057e0b0c65d8cd5055e36ba01eccd3000a331c60d8255194615a40d984cb0af620b2001c00302b5003633a868e8007075c6624001807a01c45f18107082201c45f1810716ba016c0858cc10006334401e8c850382044c666800d08c2000424b80f101ae38a433586710cea331435a8705065e07b47168c7305ca1d22038cc1b022633340018cd1007a3214230849701e20694038403d8006334400080db01ae03643ef811517c6330460d809b0d52032c14c829d007a32ec63981c504060a3c0d1812102f5032e04d867b01ae036406d87df17c6044c6668ee3198d026e60d80d701b2036c3ef8be3021e2d7400084971c161a840b2809b1885003600180010c5a1464006819d00020654662409b825241d2006c00d17c6044c666800319a2118424b80f100e3331c016c447233630ea006c001001a0d04662400d8212321408380f1188605a421286b31c160032001c001092e044c0788071190a0444663802d16ba026c19686710d6a07ac001807101963212088c1bf198a0d0462140e587de31ca04dc071000218ac31380d7027a05a2038ccc701b6036406b87df17c6043c5ae8113199a01c4639809b1d9a034e0d18c1a8137035c0878b5d000218ac313813d0a6a05b2038c0d701b2036c3ef8be30226333422380d30fe633040878b5d092e00f4391853501c900f6000862b0c4e18b406c8299053a0f8c65d400d96ba125c71440018006026c06980db0002036401e8c850fe633040168b5d001a333c24b8113199a044435087230cea0a64150829d0e0a328c65d8e451e1a33542e9807108ba332a088c02d16ba0034072cccf02e6306a01eccc7005a2d740068ccf007a125c38a866d0cf2044c6668447082500b6083810f17c6321401680cb834a306a016c10717c6044c6668cc7088e0444660849701e2))) (q (q (ReplayFast.packedGroup 6 0xb3c187866704b5002e02c8be3199e02340008095199a002c668847b0a26075407782bd198e0fc400c819d2062066400f8035025a02c405785e31e2210fc14c87d3059e335466084630459006604a8ccd199e01645f1800b19a211ec2898cc707e2306c25e804d03aa000404680ef001a0084621811f1d0a1a3434b86c90dce1b948d68cc915422c9421f83b30032026c35c81af0d8e321204dc5c1057a0d64145827d197500860058cd103aa144c23d808d0002049c0cd8ec906f60d22005c095199a01645f18ccf1836003405c80bb035e32140e0810303d61acc34e8689188607446638103001a07040f586b70e0a1acc38486910d5e023420c8c1b00020fc42118e2d0016003c04d8129004102ee05c8ccf1836003466384cd097a20aa05cc05917c6106404a8ccd018201446678461011a306c0068001033a3bbc21f8cc7009a12f41f880b909121bfc701869d0dc21c24342868907660ee427f8cc918860e3c02984791dda05d4410834e817302546668ccf00b22f8c0ce841901823bbc66383f11836013421f866708c205dc00680bb0172040c0828c851982363c1568e09188632ec65184d103f204cc255850c81832d7407f806c812b01645f18419089a14dc6688095033a3bbc5ae806d01f6032a04ac0950a2a01645f1853719a2113466780c1030e07247778c8516ba0d1466340c1812a202c000805917c611346678c1b13de030486f8cc703c612f447c40c1812a01645f1853719a211342388ccf011a10640d7883f190a030421b80f116ba03ec03640f180a23e9401c81ff0f11030660d800d071e0e5c6638cc9097a0f7c26780c0812b01645f1853719a211342388ccf183600345508435198e33241c784bd07be0e1a02ccccf1836023c0228059190a03d40d2812b19a202546398cc7097a03c443e8c4281e306e48c7409580b232140958cd11836069400b8ccf03a6076402f86910425017e359820280b3333c60d805916ba03cc02f8c73034607b202fc0590832042c6688539083201640858cd116ba333c02f8cc907da03cc6668017033a463c0a1405f883201640858cd1039e00045ae808d00be31cc2898539002e06746b48197025a04c202fc3971836068c02f809480b301641cb8d7b00b2331c23c808f199e306c6668017088e06740d18c731b1e310c6ca80f119a242447f440f181f21184268825c80b3331c6648ccf028e03c462183df00b2334a078c001039603c20a3ccc9199e306c00683db0342331c66984bd00b2310c29c8cd1099e1a1437486ed1ba61b7c6a784fb18e601f47ae405999920e4460d84bd00c2011403f800d0002047c26981bb19a2073c1308fff078e03342c181471d22016417e8cbb03f20c62130c4bd070506ee3448d990d0906866648ccf199a005c07c819d1b1e050e6218c1b001a04f4269811f08be071c13987e903421bec383848f214a13f2095c4190216306c667800d01ea07040d2801703d61acc6638e030d0a06ea085cb5d01e601b201ec44d1b2a10245ae80fd007a3302072c47f0a5e076c662406d999e332c60d8b5d007e00340368ccd07fe01bc33586e7198e1a140858cc881371b9c665800d08f211f46648cd5099e18141e485870c9a13f203ccc1b039607440728c8480db333c60d8b5d001a01b424c84cd198e0fe425e887880db14846678c1b16ba00fc006806d0cd619c437386990dbe1a246218cc707f212f434284ff19922a84669807d1eba45e428c4071824201e200bcccd198e01246668cc7187619ec348800d1836011400b84b900e2050c04d802f1991026e61d867b0dc2380c33b844700fe018404d839104020ed432d820b20e501c660d811f0242115a00bcc3b0cf61a4407c804500e2005c0a24095811a306c022800d0d4204ac21f8aa10782141404a8c728137117c22383dd0135088629f82211909097603f8c1b001a000408f81c70dd62d4415e869b0fe219e46ab8c84812b306c0d181210cd619b4352867902fa306c0d18001038a3344662847b0ffe1f8c04a4243837e306c07a800d08d90846226821117c619f435a80f518360694110417b88e200040bd8b5d081a12820bdc17b199211c460d800d000201ac07d80990cd619c435a8221033a06945f180b122da2f7401185131f9a10dc6688273188607447768f5d13de0a1c88d4221801a14c43e48cd082f733240ee8c1b001a05ec5ae803f01f608843598e0b1f9a01ba110c1dd199205ec5ae80fb183631cc0de819f001a07aa0bdcc73000214c4668817b17c601440d980b08427306c0cf8121001a333c7428cc68423306c21f844d1aae2f8a101c00113de080c66082cf1989080e0de800d020207aa0ffc2dd1989074e60d81d316ba03ec0f6c33f198d074e6218c1b024200346638e850d1a1a648f781bb98c633220d0c11f09b63514814417b9836011403f846b00c2003409081c5034605cc667853f190a03d42c58eab1bbe1ac414c82bd0d4e05f4735850506b209a41a88243197505ce60d8121001a059e66381658d0a45dc742415b89b60fea08bc00101161f4c6688c1b001a045c23b8c850bda04040e08c73033e141c0f591db0d0500be6668c1b001a331c0ad802f037605945ae921101fe19c435a816708c2334429a81d5190a39fc639416799a600346668b5d242219d438283f51c662f5c21f84471982) (ReplayFast.packedGroup 6 0x11040b7848916ba1bf433c8d5702e1006e60d8cc7009a0f6c0058ccb003233241ca8465001a14c466681030882122437f8e030dc2334c100810f076900660058ccb001a331c2988ccd0032102c0b78b5c803314c423f83d10732132c017400b9836002c00c8c8500362f8c0d2801719d6006c5f18019190a306c0d28017001608440bd401b803611346668019190a00ec6688461005a3324081843f001600846ca8489081601d45ae403b805a332400c8c850016306c6ca803b07b6102c6398b5d07de1414072403b83aa05b2016c05f003611346668cc707ba117c00c8c85020610fc60d800d19a200b40e081eb0912067c37f8c731c06056c01d401b803232146638c1b001a000400d8ccd020600f4075845b08f211ec23e8cc919a200b466a83dd038207ac0ce819f1dde02c46398b5d003e48447798075032e19ac71685050e1e17a4293403d807a017e299800a807b0064642801b199a040c663800d0002334423081c1005a07ac0ce8eef01622d7401183f5242201d421a8e2d0cd61414373870f0a4e00f46648d47040100f67a2802e805b331c005800d0d66382c9088b5d005a0aac664402d8d5e00840068cc70d66382c9088b5d1c06334400c8c85001600ec0ad82730007000c6214021998e0f6c1ee8d951991006e00c8c85001633ac0bd4019801614fc0468ccd00360064664847901a6331200cc00d198e006c5ae92110cea1c1433586e71c1603fc02d803d17c6002c100802d188641d400c81cb003e31cc040805f038a008202fc45f198e02340008e05057a03bc23e8cd5077e17ac1618cbb0666330421f8f98805b002c016800d198e006c5ae92110cd61a648148020805b306c08e811f020d006e01e8be3198e002c046800100a201ec1ed840b1992334c1c8845f0036044c1e2858308fa00a4662401b8016000401e8be300a201ec2058cc908be331c1c8806119a60f6c0468c1b087e18fc63980810242006c0e281c319a200b462140598002014460d8cc7009a003401d8113087e02c431f80b3033a31cc841812111360eb40a2403d8016306c01e8c73034614fc00b403d998e002c60d800d0032310c08f853519a200f402c8cc9064240a426d86a30de23ac402ec3e119a50166675800a807b002c00c8c430a6a33440e38c1b023e017403f8cc7009a00340008ccd01f200f42308cc908f236543f883db08160af46e4811a807b0f7422f902909b61a8c3788eb0804314d46684019824e41d2005ccc70042067401e839708f2002c639801919a2071460d812100b22f8c667800d1d0a133434686990d4a1a240be8c430a0a10d42268ccd068605a46424021807a01645f1802100a20004058844d099a00ba01ec05917c60084028801919a2333c60d80011992133c01e80b1087e11346668cc7007648548c2403d803233446678cc91836002c6398121001a06740b34021803233440058c7300b22f8c667841916ba01b406080fd199a3304226803d01da33241f68021033a05ca010c4cf183600340f18cc7097a0424342401980be01645f18c1b199e331c25e804d089a33341f8843f0032002c6398121001a008465180771d0a1a5c3728cd30ad20ee203bcc1b1946333c66384bd099a334c2bd8569157e28640aa81791b4e2ada010c05f00b22f8c01080ad1836002c63980011c1201dc0cf8d7f190901de660805917c6017c2268ccd19a6182c01080ad1836333c66384bd099a23da010cc1b199e01645f1805f198e113466684cd087e002c6398121001a000403b80af033a3a1401086950d26321436b8671048a484415e8b5d012a09546608cd3020a182c1c582ee812b01645f1805f099a331c0008c1b001631cc090843f089a333403b80af033a00346678e85009a0fc425e86970dca0ee4651856919a501de60d8ccf097a01341f8800d00a201545ae8ca3242219b435d8dd3077240ec106883680bf11ec60d800b18e6048402c8be3199e00340008cc700be02d40598fa5033a008c5ae8e85067e10d434680bd0a0a3a5a02fcc1b198e013423d800b18e60484040805917c6333c00680010532017c011805100aa10d48b58b5d194614142e0805b07f20fbc6428245057a0a0465d81f904f21b347058661242201bc1c88ccd007a332202fc00b00b22f8c000917d0161008660d8ccf001631cc090800d1d0a1a440de8343199a017c0ec81d28033333c60d8021003212f4663402198360134663401986b2306c0058c73001a008464280770d52382c3488cc70002091400c8c1b001631cc090805917c6333c0068e85033a02545ae92110a72333204ac08d00a2199c777827f085620141ba40778002091400c850506b2306c0058c73024201645f18ccf011a00340c0817f019a070c0ce8c43198a1f4c1678cd5198204346c78ccd16ba182439b401986b211ec0058c7300b22f8c6678c1b001a0004663804d097a00846428245039e00646c98a9d052610e401a8cc9199a10fc8c286dd0dce46b403b40218242067c69c8e6a8033170460d8ccf00b22f8c66384bd009a2d1c1ac800b18e60484046800d00020af41458cbb0032051434686c9013609ec66281f503f20a643e98ca322be41ba00cc05917c600040ce80190162008c61f40199836002c639819f190a01645f1819d011a10b400c862b100a0b2c028805504b5006614583771e76)) (q (ReplayFast.packedGroup 6 0x306c00c8b5d007e003403983690016332c233801b198e0e4c006866b0de6107c2918884803700846668017000210fc00d40218016332c663801916ba00340b740198042333c00c8ccd0016332c60d800d198e01341c983f1088212f41d986dd0dc61bcc36f86ad0b82334c0aa84fe804300646668017001600342058ff7198e2964229804910ed00660018c850a7e006460d8ccf198e12f400b840919a60fdc00284cd14c2055403e8ec300a623aa00cc4cd1836333c66384bd002e10240058ccb001a000403d8ff71f1221e40118be3064e0fdc76b8445108a16944438897111e44048fe8928802f000c6428c1b001a008400b8cc70a7e333c26684bd1119005e0108cc90016332c60d800d199a0f9c8cc86f10cea005c5ae803f10d5005e00c819d002e2f8c0018c8507ce002c6658021199246643748dd3199a016466940198006321400c80011b1900860018c850032072c664800b02be400417f8c730a3a008466784cf027900860018c850016332c006853519a2334c283807d115900666648003190a310c00c84db005d006601080191836310c08f800b199633241ca846500c2000c6428085007a4664021869b0dea19e435f84210a0a17040238cd10a0e31cc028819d035e2f8c022809701ee027432f8cc1053207d41379147197501460018c8503920f6c0cb801f1b35011e664800b1996310c00c803d2332000c64285390a6a33341f28cce8087002c6658cc91886006401e839508ca0f2c60d811f001a000481485fd19a231cc66280890fa6017a01ecc1b023e002c665839508ca003400086e90dda1bd434f842102a640a42fe832919a231cc66280890fa6385c7e54021988633240058ccb183600345ae803f007a3f340109198807b310c66484db09a6334466780030a6a3212017ccd109a614d466740278a723342010c6ed0de21a7c33a873916a1006600c8ccd0006032a00cc00b199611046634003998e000c0108be3003233340058ccb08ce0704006844102de2d74024810309121c0435a81eb033a203200dc4730941000e29e80030016332c663801908ce07040428c1b199e00bc5ae801b18e6010c01e802702ae0da2021c00b19960214663801908ce0704001802f16ba306c25e8393001a0f6c20483871991009e0e885210016133c7ae8cc908e63a4c1eb83991eca145c119401b8242067c283842318c21a0a001c01b16ba006402180270002000c28f8cc880070064267815b09b6000c66740278812103466484cf199d006e05f82bd1836331c026800b19960064233800d003601741ed806f0cd601ac6648ef304e6310c028805b19a6330402380270b0501ae1ed8c1b0002101c2398ccf19a61a240238c4300b603ba02eccc7023201ac02e80bf1836331c0268019001a01bc33886b500da332474983990442132c0ce8005079901b600680bf057a002c665846707763bcc2be823b00bf160c669405b8016332c0e88f8100f1010e05f8cc700862d7402d811906d101765ae8cc71836003466784bd07f2133443c405b9836331c026800b19960064233800d07b601bc33586710dce1b7c7588cc9080e3db466740438086310c60d80710086310c0288cc104aa328c06480bf198e00640e0800b1996306c006800100b632ec16381f9198a33543328e6f0d6a02240438bcd03d5016e0218c4300a2330415e8cc70032002c6658c1b001a022c02d8cd5198a075c6ce8cc900ba0594667904d17c611146698d571e02175202ecc1b033a069490f8be280b7002c665801908ce306c01381d118e6067c1cd405180020afc1618cc5197633540458e6e8087032415e800b1996331c1c98c1b009a006423381c1010a003408f90f71d221a6c37a801b16ba090c5f1805100863302028c05103ea002c6658255194607e465d82ad1f320a4421f85c10841010e0058ccb057e0b0c6628cbb022e335200dc69f0ce2026200cccc719a200640058ccb003611a466a8043199e306c02d8b5d007e1c5433686bb08b6000425e83930766111420d8be307de021c63981d503fe03ba02dccd10032002c665801b08ca332422e8ccd0086333c60d8409198e12f401e81d91d2600d47fa8cd314c201f40b0403d9836333c25e800b19960034621811f1fee00f45f14043999e055c663401b8036331201ec445168900be02d83f901f63724021401b8032333c668800b1996306c00081db003611d43f68cbb198e013425e8393005e2d7402d83f901f6010c335866d1c161bcc35d83b3088a2f8c04387d319aa0efc71281bd037e14146398c430336049c1bd8ec8805f306c00c8ccf198e12f4668800b19960034000802f19aa362c3e98be3011211145a2803b824231ca017cc1b198e013466881db0002006c23a87ed197600640ee800b19960b1c01787cf0112021c63981b10bf62f8c3958445095900be6608cbb058e002c66585c30bc2306c6678cc7097a334c1fb8607005e332420484cd0bb62972017c5d50afe40ca016c16f198d006e00c8ccf199a0004668802117c6021c3e98cd5093e040c00d8cc90016332c1ca8cd30c0a3d7c70186ff0d81006e00080870fa633540ed800b199611fc07787ed059e32ec66086090436331a00cc01b19a20064664805d198d006e00d8cd08043306c0d280168037331c00d800b199600646648465183600342988ccd0206) (ReplayFast.packedGroup 6 0x2b7203dcaeb1276393c0ee82e7008e083447f82a900f3023c0dc4043a402012a00cc0390995000e580801900062bd4020c0e70081000e001893f008647f2001c04100062bd4021c5b515fd010656a864c803300144cf4011922624442f28916801f21cc46280111186001400c8079116a003c021883d06460b9c0238dad106200ac03d400f80f222d400888c3001e01042ff8dce808701fc0028011118601e445a84030db20ad4021860f119101fe00280190022230c18d8619100e232203cd0831505017e7e880808023004402f807b00f201fc2288a8280ff012c4458005118a1d3c45a809b0b0a41cc26c888304120c8c44b850103fa00e426240798aae003c00888c500be01ec03c8aa101aa2a0a03cc0010aae15f400280191192016c86c886280bf001400c805f1c1e1004191401180f201ec002801900220fac03f4079918a020c03c8f7b107a02b47e782e121d606e203cc00504ce0a1c41e82e700f20a8a041c005003220c4462808300963b0c45a804720e60b5c41e408381063f6445a40838aae23140028083112e20c400c8047107a0a1c06a91c106ea09b401084ca810720c40028019010622d4876883d01270b5c8424083800a105400c400f801e232202fc00506fa0062007c0050032231402f88b5010620c4023883d001e230c7a288970db2421483c85690c1d003e002801900be22d446280831062011c41e800f00f6083c44590d51e8a225a041c05f116a2314007807b000a0064451863d005e230c1e183231c7e218c32a8aad0bc2471a02fc00f00f6017c041818d118a0e24173883d08a2087c8e485788107028c2ff86871145017e418800500be0062040d0810095017e7a2805f112d003e007807f907a001400c82fb1f42230c707807984123c4c1914011800a00643658830801f001403c400180fe024c0078001002202742288776801f01fc00786390c9a000409d82090022020404e90af0bc21c4c71f80c880030044000807f001e18e432685af0fb616d4040809d0ece454487388008023032c7a18000801f000404e80cb001e1e642288f430ec9003e000807f1fc61e8a000c79b013a01fc31c864d103e42bc6dc85e1001e15f42c0808322be356c1ab8000801f032c03f8d67013a1704008800f018e030c06285f30e3a1a743618235065613440b58150810701fc31c864d200a16048b180cc810302043d9906701050206799807f01961e4c1c090af0712181c0404093844e024c31b87f4819b00143bf40cb80fe032c03e864d0c6e1eda065c0d30f2a01fc065835f0f75032e03f87950c723efc3df409d80fe055404e8650819300143b1408583ca0062041c0050f210206040808306c21ea203fc7c5010a1d7c040807f035207943a64085810a1dcc3e2807f01063c6c40c40858192032c1e18813010a020c06688188197032c3fc40c981921eba065c081010a032a069c0050ef101a603480d4806f028405380ad078606140c482872082009c01b80690615032e065850c819b3cdc41140c9a0ce0322065c4a90fdd0326002878c807318a425984af096200dc0fb8183007102362da80ae8117022c04680df01c209da035c06b12ed03061bf8a8c817f195424d8b1a806f00dc2af80be8173022c05c40bf850a02e205ec039100a47ea05dc08d04b102e62ec86f90bb9010e4d48042816b0c0c48d40b390da1374577409da27e0272057c00500ed02763aa85108137044445d88af013316d4025409787521fda04ac13f20f1022676184ee810f0afc0fc8f76808b01140d790be80f721a4433807b02aa16d4761886480f71f0443440438432010c441807b00b216d41c0888480f7220c03d8209070a01f471f885480f7062c44140798802006202dc38907160ba402d40458392011201ec635007901de8ac89b0800f17d400340758f4a244a034c55700d101c61338d5880db38fc104806c80df32a444a912080d7016403585730af6153c76185f90452188c037830d043e01c403a8d1919de01f4123804b0b8a231a03ac2530492340c03e804b066e0522038c21900e201ce51782e7125901c603e835a80df01bc5468a130432383c10485a51a8e012a037c07d06ca2852036c13b0c9901ae02c806180c2039c4e9406193aa0e044e9405fa1ae421202ed0a10639016602c842714ed016e17c90af1b7238fc6d2846f0382407a02cca77044e29e2028cc0d0752151c0c7404d86f60baa024cdcf0c1a11042b54047841a43d2022c1af0e1900ee01d89208087001400cc019109e214402380431091006600c8849008e214200cc01910a6214402284e68033214400c88531fb62142023c84f0b6a44b442340438e66010c1828842808b0d4c42391bf1089010e2dd831f108d010609288c2807f00144bb403d8c761904577403b86aa27f2017c18d0bca461c6e7826708320f641ba402d8bca0562013cae522a1008628a8d68803712746e040199ace01f44204017815a0f4c15c400d93420bd2005c0a7056d000e10f813a8003331c00d83db183600645ae803f001a08dc60d8017199e12f4006801916ba002c6658393003600fc1ed8cd30082328c0018c8500021aec6e983b3087e11145f190df033a06bc01d8e84802f006c00c8b5d002e002c665800d080e00b4666401b800632140108ccd005e006c013402f998e006408c8b5c8037)))) (q (q (q (ReplayFast.packedGroup 6 0x1444a589490bca253a00cc051136a006403b409386d642da02bc83f0005014e257800280a3014415a80531d861d540298511031608246b1809280a7014c06480568127025c0648093000a416a04bc09701ce0e0204bc053061200140299095131d01f631787bd01aa32d406a828721dd016e2ab8b5b01b203a414082c080a703240294039895e12c4314803880a7016c06284af096218a404b807d09de014c01cc0b900710316265805a81473d9414f408d9e8a000a02dc09701920314051805b0b6a02344eb91811111031606482650b6a25ca051c0c90ac2032c12f85b50b56023445480a3159903067de89ae816f145c00140a9a096000a04ecb630036026424a921c80fb027403e85b5000a01dc8d08f2b12de00fc8728924813b032416240978192089202dc0050ac2032402d4093800a1ca202dc6510c9a0e0412686150c3218e44ff805b12b50226272802480df01bc525408183ca04e421e406f80de02da039c63d0cad01be03789090716079445a406f961e2b7431e806f144206343fe86570a4241a4797862d06e20b5403987170fae4032039d06b083241a41339093161101be525800503ce2692036cd111a1a141c63e405181920142030ca3f00c221ba00bce0f0412005a035ca3f0c6600144b2838100fa01b44e04061819201840448a3a80c3452c030806b0512192a035c06b147a417c51f406b89ee00943dc8305147601841c08a4080c316d451e404d96c60bac143804d0fa62552028c0891029012623780c4808305743de8f150092180200cc5e50b21000e00c80c9003201440208af1200a014400189f5148a0014051899a80a3000c028801900fa01042da89f3000a26640398a428083010400c40518702006657e8093000602045798005133a0824030806f0ff6291c00089f700a2025c00c90171fc2012c57d814f03f6099c1ae8a1e8033000c037808115e601ac54c87fb00c2159c1d681e91572006457d409780a201ac54c808115e6024c0018005148e0824037899d0c3a0bec2b58a1f03d20ac457d40518126000c0028a47133a08240378ad30c7a014417d8a1f0562201c57d40518126000c0408af30ad2003c569863d0aca01440128005133a02543108ab909463eca028c08115e62bf42db806b15320ea47f0805115f5024e0358a9901022bcc002899d012e00144ce806b153202045798025063218742b783ad056a2ae2040cafd00de42040258d47000501be0408afc80d72bf4001809315f61794030806b15e602a4841893d013a151c31585530aaa01bc1358a1e813b01ac2b98af281330c341bd836f06e20a2c0c280ee812701ac7618af280d701ac040c93d1ef6291a035c061015a01ac15b82e10712291a035c06b00be000c1338081143e0a1c8c38afa81031fec0308359010208f483f85a1153a4402040c35900c20a14040859722010206002899d000601848e389f71b720fac3f0406b80060184035802d20422bec242860d00860a043a840438bc217a40214079890e0092030c07900c2003a03fc3ab004901ce000800280c301cc0028ad500c22664073864c80c3018403c835f0192216a03cc079004a0ad403f8ad501023d044794081810201fc8b38fab0192277a040c07f000a234c0a5898280ff291c398890480f301e403f8731148d01fe482807995aa42d201fc03f01450186064806100a627ca039c0c900a501ae002899d0e9624f2030c0050652018402988e5052a259a019c55f00660a3418980e101a2431a030c0610652014c7d7890b161a16ec0028025134e2b7c79c82b51581018631c864d071201841948053000a241c03b8fab116501863038dc680bf16a404c4059945a28a42f28a2680930a0416582b6807f18ec2a49039215e3ea46588db907160e2409185f10bde058c26b809c805f152c0244025804a00bc0648426805f00940648219005e3dec012818b000a018410f835f123100be0128005137a0d7c4b04025807e28bc10c87d500d623b4546879d004a00044e981fb00f100066a38000804b0864039802f00be2a3402c8a85004a3f4a017c2190f2e01ac476805f151a016410c807f078600bc542407f80d623b451781e71425017e517879d00be01e62008a1280bf08643ce807308a22a1403c802500bd01e603588ed00f2298406f836880f34184299880a80e7086403588ed145e1f5403f8a1300f2420c49680731c9e07740dc81b3201a023c0c482a904120bb203cca2f043201ac4768059010224b4039820d1c9e0aa40ee8078810301ac4768403145d01fe03588ed145e08641f5878a80d701fc50980ed125a0864546806b0bc217941d380c080d7284c076892d01ca274c51787d500d62a1404982070562298410e89ae80d728bc0358059151a03b410c87d10936373c04086590caa0e2c17484670c32077c7cf820b063101ae07283170ac201aa076c0e5062e28bc10c804700d503967d5800e81c30c4c45240df9dfe003a069c1cd235d028e8578db908de0be41c4838b1c7e369408081c10145033651c80c9019728e406589bf000a0d7c4b140cb946a28e451b85b51f5e26fa064c07d0ca20e0415d851080b71d1c2b540018002016a063c0010e8903160008dde818700046f040a38002407a04ec001205d026e0008660810730440074081871228ba03fce190272003a03dc07b1d86) (ReplayFast.packedGroup 6 0xec41d28137027e12f430c82fd00f60dd40bb8f831e1207042338091018e030c270816080f7099c1b5871f054d015e7bd830d06e205dc0018f830222148c0ae403d819203340058f7b023900de2f085e908320602001c18d003a00dc001862d06e20dd416a87c6800745f40014037801603ac0d4800303d618a431681ad08f211f41ba8f4d1b06448413382410aea00f2018c07b02b100a60e08f9e801700a40c281890062024c01b806f033a00748d78e41001500de02b8029031a00dc8618112806f00a40c68057095205dc6b98403006d015e014818d021601840ae913b0806052a018c03100ae47041b7406d8a96188202bc029031a061400e908300a2099c143806f0a96015c05040378296043c0e7905c806300c4788836f04ce09fc84180510052063401b806f030a05dc00e8d730a96173424d8419039e240444f403780de129c0839187019100c6014818d060e0c340218031094e041c06680c90002047a018d083060e010c014836d061a0bdc0c6817700a200c4037854b063235cc10482b9021e398c0a84031860e010c17b802921a2007401b82d2805f044c73181208053420c028802f00520dcc133828700de152c0f180a0805300a4018853b036900c6841802910b2076c01780510062206c76e403180de152c186837504ce0282014c0310996078c0d981dd005201b41c580cc80db420c02883ad024500a6841802f00a200a418683751e76029a014c1b303e220a4017801d1e9a206c1ab862b06ce00a42ec81bd00d9029e03782670a9602862e48c6f039d00c601881ef036500c63168f3b06ea099c3148625005e00748418f4d018a03bc05084b1007a029c8d18030814f01b419a8300807b01440258169007a02fa050c02f0c5a3cec00e80c501de420c0378375050609fc13381b7014e028405e87cb0fce35bc2a08543033e012c0b48db303e9067e0cf840f0061067e20786631a7635042838c7e81df0e740dd40c58c5a0dd402bc27f015a240422c402f836e007405380a100ae06a401781a1018900be00e80a700ae06a405081db005e0dec0ef872080af015c001819f017900be00e908303d2014442c81a922d631b40ed806f21960dec1d0839f01de3d340d882d90c4e044408785a700be05a401741b180de06341ba862d0c4e18ac18681b10006106486581ed1d02438416c85a70095002e00587a083eb371408741ed86ea0dcc0ed8f5683d706340dc41e9831a078e16481b481c73cd403740898112038a0efc19f036107660bb81b8807708242d2803a83ab047407286d30205074e07a814101d1074603b8079029d073e0a385e5021d073605c810c8397014c263419b8032066a0e4c07701be021604280431c9e0392012c4050049071e1f08024838b13b401241c3877a00920dfc5b7004906f628284388377141421d40038a32000a0dcc51b000506c628e8002835f10bc00141ad8862000a0c8c191000506ae2198002835314ac00141a18a5a000a0c9c193000506360c68002833f12d400140279d66009a0cecb6303f5010e03b80f5008606840374043835203d40cf8139033a178402182671aba471c09941a981ea351c02541a5a38e012a0d1c52302b106868c48158833f067c0cec19d01e9067e2f09151003106763438158833704e403780f50caa18647d041999fb2012a0cbc2b5004a1d042db80508213041c8478108831f02040074071841a45c42f080712401062e00280de830f00140a74183800a03d20c0cef5009505fe20080ec82fb0ea4012417b823a04f60078eff01cd04b686f81fc818300cc05580c082570c341ba838902ee03c40b281aa82470e2c0a440e19fc201ba05ccfa7001d01be002859102f604f409680b9024601bc070812b0a42148c830800282f704a4096412b81c201cc091406f80de04b409e81298e62003a092cfd900a101be0028591033a04ac09680e1024a04a409180498c7a0e241c586571dfe195408082e503820122028c05100dd010e028804280b3014402c40b580a202d203dc05100f5020e028808280230144008400f80a2003a059c051016502fe02880be8077014401d404b80a2012a0bcc05103590026028800882eb0144867417380a20c0a0b8c051211500c6028803082df01442c6407580a201d20b6c051100505ae02886d882d30144294416780a208e20b2c0510ec1058e028875c82c301443f5415f80a22aca0aec05115d5056e0288a1c82b301444ca415780a228420aac05114a5054e0288a9282a301444ec414f80a225fa0a5c051152d05260288a30828f0144553414580a2244a0a1c051119904f60288910827701444b5413980a2257a099c05112b104c6028898a825b0144528412b80a22b22094c05116310496028880e82470144574412180a2271a08fc05113cd04760288936823701444a5411980a2249a08bc051129d044e0288a548223014458e410f80a22aa2086c0511459042e0288aee82130144506410780a22b3a082c051142d040e028892281ff014451440fd80a226ea07dc051143503e602887b081ef01443d640f580a226d2079c051141103c602888e681db014447140e980a2245a073c05112750396028891a81c3014458d40df80a2236206ac05111fd034602888de8197014447c40c980a22b2a062d06301dd02e60288a2716323dec2008948812f)) (q (ReplayFast.packedGroup 6 0x1c00281c8803b01bc00e80350bca00ca01ad0ab021900ce32a8619210d007603780e901da004470a822b226e19640bb841900d500660178007000a0064074816301aa012406f4019800a00bc037800b003a00640e78835029e050404e4019800a001c005806f003201440e480332312011c0734033808e045a00cc005000e00bc037800b00320c4400381c900160504044809d01cd0066002806f0bca05a400c81d30a9e0172017c06f020e05bc343815e803b01bc003801d02de00bc005811d000a04c40b5809c805f03ec0028021819a001c06586cb02610076037800700421794019801d01ee03b40028139210e00bc84290d3026a187c17e803507aa013c1d1809b0c221b34043401d804e001c010806f0016201c31e801c806b130c18d861d0e75009e00380f1004e0182019c0070042001c0378359100e18f406a800502f10086037811301d2008408680dd022e42ac05340218226002c01840078066001c0898107004200c67bd81168043002c0868005004203d2003c005006a00c404980070082053c0f381048083011402080510062024c1d6800f012a010c0ea4045806a00c4049813103ce03ea020c0331a8e066201ac031012603340ab8005004204ea018c0030062001c0a4803302ae00d403785e504e235d42e485cb1eb2187420c852103b20d8a01ac031017a055c00f8e0e80633dec0194007806600140208031006a01142a88379000d01160208051008a08340bd40459c1e001a020c0050082001a01ac005000e00d4020c017008500d60378005000e000c019803504e2066c0208045022601c46ac4045808a152c0924045800e00cc2f2826a808301bc13a804a806b01bc08b8097019e001c08e8117000a039417d8fd901ce0144252863d00d9001e00181570066001c7bd8102800f000c086803321060144003804b00be17a483982091a263cb2003d08300a2000c08680f90066001c016806e800f016c00387d71ea100ce05780c90006008407f4001805203fc0ab80fd00020432014c005008600f2013cfc5001d008e707802f06390086369800e803f08241068090802705dc29080a8801700a4009878305a6094c01480130f060a1c011911b05a60954186808b0016020c08a81f3048e44c2005c02900260b4c011830d1e76002c093821d0041004e0148023050e002c047801f1b76004c055809f025a13e4170812a8027002c0148023003e0c3479d82872236022c010812f024e028c0099131004e01140414027849e092c8204021861a3cec143911b2192022c118806900260084051401f8052008c1868f3b050e446c045800b004e007c01a8193006602c406d807a806700a4045802305d60a1c052837b085205342ed4027850e002c013803304461dd2013c00b061a3cec14390c923c60bac19c807d0c5208c404f837b009a06b405b40238166009c01188110016420c01480bf050e022c0288041208213e410480550446201412b804b06ae2d1c0219073028a03cc84780c88083009c011881b001600a405f8287000a0814021862b0bb2178404c86550211009e011802905a61e0c06991af03ae095412980828047002c014828707d244441b783730b9e11f4020828706de0c4c18a911107d211f41b9808b0182009c0c88023015602ea011c0b10046018a013c28706de0c5488883e908fa0dcc01391e31b0a06bc27c40c1850e0dbc18a8373018e0fa205fc287011602fc31583150bba03141b980c30182031e06b809f23c606ac40240c3850e18ac2ec87bd0083022c1698783048e361417980410c560a1c2ee802701860642062c287017e18ac2ec87bd0bba022c4088195042e3a0c05480c105a61e0c12380410187094469940c1818204b205fc287059a3c4413680d9235e13e40608782805300a40058113025203a2014c0bf2106014403780050bca0a641ac80431b9e126c40386190c7a0c6403081610cb20e241c581f908ce0ba401440bf82aa002c0948144814f0014021409981320512050c1af089d027618e831b0c320f5414d88070712044a04cc0e901a200040784071841208342d2805080d714840dc4057981e014201ec0770063029c072402f81da050407d402b80c2057400ecf7b01cd000e0018093001a00747bd81112186057200ec113218601aa00acf7b028d00360508031000a0144049802f001a00f402b8f7b00ed0036005802f00a200ac049800d002a006c87280f28037065c8b880710bd2012a00ac0030266068c6dc400d8016014415a802f00560074049801b002a0034005801d0056006c025822f012500be005805100560074001809302760554106802f056a003c04c8121003641cc025409980c2071460c401b800e006c04c402f80a2024c106800b0056000c01e84a709061fdc2b1809d005d029e7bd813a8143024c0898f7b0221019617381bf0c25003603b804b001a0192018c0a10006001400590c300620182050c0030142061c049800b00a20a94050820d0296029c0a9910d0639029e00582a5001e0ad40e240a180a201bc049841d01420834785831904ce187c17b85b28143028405340bd800a04ea053c00502b1028672e806e8127002c08b80032186039a048cf1300a101ee031827680af083471f80571ef603ca02bc003041a38fc253830d00ae0e2c1c487f7063a0c640ee810105c6) (ReplayFast.packedGroup 5 0x2e4008401b800e14cc00281cb002e004c00580510a42010c03a8027000e0ad40df84830412006c13382b305c20072013c06101e2044c2858156803b009c024401b8026002c00b804300360124856810d00e6056a00dc0f1215a055a009c005002e001c15a8001001e007400d814301ca046407380b5038a0c6c0d3902703c2004a00ec1170037006c0078017000e0ad4028820d0e960c740df81668037003c00b80df027601040724017802e006c002803c8037029c00bc017003600740178e0e803b006c00b805701ce18f400e806f100e046a00ec01b002e015c073863d0236383c32a85e10bd2007402581af238e426c01d401b802e0034081800d021a00a400382b500a203fc0b691710036016200bc017000e0ad4006800f02b6071408680ad042a00040289021220203fc016806f035e14dc29e8d4a8053001c15a800100c2044c01480ad001e07140f080531fad00a6006815705f601448c181188003001c2658035008e00040888051009a06fc16d8007008e00d4028810f007205f40704001806a001c0008029007e079c0304001806a0034003810d02b60004027804b0386140402a85230395015601a800d021a0004027804b202a03fa000c035001a0002027c035001a0eec028804f020a001c168806f00aa43642808aec80ab05f40b68fe0809f00d4006804f047e0824323804707763cb415c82f1052e169c3459100809f01440278028808f01440148047041a013e0268483038e1fda026c2b5000d011e01a800d0052001c08180e7022e00fe31e86570a42148c05481771c2900d601a800b00a2011c0028043009202e408680ff02b600fc31e80fd0caa351c2f081a500b10126005817e808f002c07881570172029a022c00f00830794727808100ed00be08b802f00a100d60188033023204a40a14033800e00d4019815c806b001c7bd80610067430c0464031822600c4088402f841a060a013c38d001d008e0d7802180a602da00ec5e10bd2060200cc1751c1d001e00c80af003a001c00c81711c32002c07f401d800e00640a280af0236063c0aa40198042008c08c801d000e03c4066801921da421403380508047007418b80070042059470c800b02ad0086003801d004e008400580228043001c013801d004242147bd8142804f008400e8209004e00bc028820d027900be0338018804f0074003800b02fe007400580190042009c0a090872156187c08291050121009e00e802102820064843907b20f2187c2718f1300a201fc16f8499014100861c4802105ce002c08e4021803a0c5c01080fa803b001c0c580bd000a021200cc02f004e001c0178019003a))) (q (q (ReplayFast.packedGroup 3 0x44028811b106a06fc0be8f488003001400b80010026004402880e503a2019403b4001802e004c008801b0002005441a400180a20064028817d0026003c00081bf00f2357c07381c50049006e0088051020604140b6817d2035005e008800100a2010c00d800f003a056c082816d01fe07140be8016803b010c0f380128037004c02481cd0026004402886cb020a05b407f817d1fc201e4037860d006e112200bc0790049004e00384cb0226001c03090c300a5004600980170021004e0538012802f005c009800b004e0124365810d2186056a008c013000e0014021801b002e002c0288023004201bc20c8dcf00b2) (ReplayFast.packedGroup 2 0xad402581c31556138c0f08116800700240058003008a0512005c001001a002c10485a51e26012c8b9806e801b065c003400b85ce0aa46af808f090a1162004c00b022e002c086800101ea383c10485a5003e05a4004400ba18600aa000c007056a0004005800d000a00440728173001d00460198030801f)) (q (ReplayFast.packedGroup 1 0x1a001c00300163dec000815d022200240a3400b8002039c41a8117001312a4291863d0ca614246bc85e10832038a001c0011fb2000c00380e70002) (ReplayFast.packedGroup 0 0xc8418000800700140098003011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27648 : (runProg 6 (evenMask 217) (s27648,get4 s27648 0) p27648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h58 h61 h64 h74 h76 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4691 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z5500 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R Z7048 u74 74),Z1837,Z1837⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4846 u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z5701 u127 127),Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z7393 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),Z5031,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5837 u124 124) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2279 112),(R Z7730 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3692⟩,⟨⟨Z625,(R Z5373 u107 107),Z625,Z625⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6855 u31 31),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2620,Z4292⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4730 u124 124) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5575 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,(R (R Z7133 u28 28) u74 74),Z1894,Z1894⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z287,(R (R (R Z4873 u76 76) u107 107) u120 120),Z287,Z287⟩,⟨Z1088,(R Z5744 u120 120),Z1088,Z1088⟩,⟨(R Z2079 u120 120),(R Z7484 u116 116),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R Z5220 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6717,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2401,(R Z7783 u31 31),Z2401,Z2401⟩,Z3824⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨(R Z1706 u98 98),(R Z6879 u116 116),(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R Z2662 u116 116),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4784 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R (R Z5624 u96 96) u107 107) u127 127),Z958,Z958⟩,⟨Z1925,(R Z7206 u31 31),Z1925,Z1925⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4898 u76 76) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5778 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7578 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3500⟩,⟨⟨Z459,Z5298,Z459,Z459⟩,⟨Z1379,(R Z6756 u98 98),Z1379,Z1379⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z7812 u98 98),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z5434 u96 96) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,(R Z6898 u74 74),Z1782,Z1782⟩,Z2719,(R (R Z4460 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4810 u76 76) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5670 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1986 7),(R (R Z7270 u98 98) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨(R u71 Z326 71),(R Z4976 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5808 u107 107) u120 120),Z1182,Z1182⟩,⟨(R Z2213 u171 171),(R Z7634 u31 31),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3635⟩,⟨⟨(R Z545 u107 107),(R Z5340 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z6818,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,Z2560,(R Z4116 u124 124)⟩,⟨⟨Z764,Z5467,Z764,Z764⟩,⟨Z1821,(R Z6950 u31 31),Z1821,Z1821⟩,Z2825,(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4704 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5506 u120 120) u124 124),Z864,Z864⟩,⟨Z1851,(R (R Z7058 u28 28) u74 74),Z1851,Z1851⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4856 u76 76) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,(R (R Z5705 u120 120) u124 124),Z1060,Z1060⟩,⟨(R Z2052 u48 48),(R Z7435 u31 31),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3388⟩,⟨⟨(R u71 Z362 71),(R Z5045 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z5858 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7737 u28 28) u31 31),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3727⟩,⟨⟨Z631,(R Z5379 u120 120),Z631,Z631⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z6859 u98 98),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2632,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4739 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z5584 u120 120) u124 124),Z908,Z908⟩,⟨Z1900,(R (R (R Z7143 u31 31) u74 74) u116 116),Z1900,Z1900⟩,(R u121 Z2961 121)⟩,⟨⟨Z291,(R Z4878 u76 76),Z291,Z291⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5752 u124 124) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2095 57),(R Z7503 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨(R u65 Z427 65),Z5248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z6723 u98 98),Z1341,Z1341⟩,⟨(R Z2426 u48 48),(R Z7790 u31 31),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3868⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5409 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1724,(R Z6886 u74 74),Z1724,Z1724⟩,Z2667,(R Z4411 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4793 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R Z5638 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7222,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R Z5784 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),(R Z7590 u28 28),(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,Z3517⟩,⟨⟨Z496,(R Z5308 u124 124),Z496,Z496⟩,⟨Z1388,(R Z6762 u116 116),Z1388,Z1388⟩,⟨(R u57 Z2509 57),(R Z7825 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4040 u76 76) u120 120)⟩,⟨⟨(R u71 Z733 71),Z5444,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6911,Z1790,Z1790⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4824 u76 76) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R Z5676 u107 107),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z7288 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3327⟩,⟨⟨(R u71 Z330 71),Z4992,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,(R (R Z5812 u107 107) u124 124),Z1202,Z1202⟩,⟨Z2246,(R Z7659 u31 31),Z2246,Z2246⟩,Z3644⟩,⟨⟨Z551,(R (R Z5349 u96 96) u120 120),Z551,Z551⟩,⟨Z1485,Z6834,Z1485,Z1485⟩,Z2576,Z4236⟩,⟨⟨Z775,(R Z5475 u107 107),Z775,Z775⟩,⟨Z1825,(R Z6973 u31 31),Z1825,Z1825⟩,Z2830,(R (R Z4612 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4714 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R Z5519 u96 96) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7072 u28 28) u74 74),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z265,(R Z4863 u76 76),Z265,Z265⟩,⟨Z1072,(R Z5714 u120 120),Z1072,Z1072⟩,⟨(R Z2056 u48 48),(R (R Z7453 u31 31) u98 98),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3415⟩,⟨⟨(R u71 Z366 71),(R Z5052 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5864 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R (R Z7745 u28 28) u98 98),Z2334,Z2334⟩,Z3752⟩,⟨⟨Z641,(R Z5386 u107 107),Z641,Z641⟩,⟨(R u1 Z1663 1),Z6865,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4749 u76 76) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5606 u96 96) u124 124),Z935,Z935⟩,⟨Z1911,(R Z7158 u74 74),Z1911,Z1911⟩,Z3018⟩,⟨⟨Z295,(R Z4890 u76 76),Z295,Z295⟩,⟨Z1114,(R (R Z5758 u107 107) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z7523 u28 28) u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3470⟩,⟨⟨(R Z436 u74 74),(R Z5266 u124 124),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6738 u28 28) u74 74),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u112 Z2485 112),(R (R Z7796 u31 31) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z5415 u120 120) u124 124),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1732,(R Z6890 u74 74),Z1732,Z1732⟩,Z2672,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R (R Z5648 u96 96) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7253 u28 28),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z317 7),Z4941,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5791 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R Z7594 u28 28),Z2196,Z2196⟩,Z3545⟩,⟨⟨Z515,(R Z5318 u107 107),Z515,Z515⟩,⟨Z1392,Z6789,Z1392,Z1392⟩,⟨(R u121 Z2538 121),Z7831,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5451 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),(R Z6922 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2758,(R Z4505 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4832 u76 76) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1032,(R Z5685 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z7303,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355⟩,⟨⟨Z334,(R Z5009 u120 120),Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5825 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2256,(R (R Z7697 u31 31) u98 98),Z2256,Z2256⟩,Z3651⟩,⟨⟨Z559,Z5357,Z559,Z559⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6844 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4246 u124 124)⟩,⟨⟨(R u112 Z799 112),(R (R Z5480 u107 107) u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1829,(R (R Z6992 u28 28) u31 31),Z1829,Z1829⟩,Z2843,(R (R Z4616 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4723 u120 120) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z5545,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R (R Z7085 u28 28) u74 74),Z1871,Z1871⟩,(R u57 Z2941 57)⟩,⟨⟨Z270,(R (R Z4867 u76 76) u127 127),Z270,Z270⟩,⟨Z1076,(R Z5730 u124 124),Z1076,Z1076⟩,⟨(R u112 Z2067 112),(R Z7460 u31 31),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3422⟩,⟨⟨(R u71 Z370 71),Z5196,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5869 u120 120) u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7768 u28 28) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3800⟩,⟨⟨Z649,Z5391,Z649,Z649⟩,⟨(R u65 Z1700 65),Z6874,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,Z4347⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4775 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z5615 u96 96) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1921,(R Z7193 u31 31),Z1921,Z1921⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z302 7),(R Z4894 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5766 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,(R (R Z7537 u31 31) u116 116),Z2136,Z2136⟩,Z3488⟩,⟨⟨Z452,(R Z5276 u127 127),Z452,Z452⟩,⟨Z1374,Z6751,Z1374,Z1374⟩,⟨(R u112 Z2489 112),(R (R Z7801 u98 98) u116 116),(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5428 u120 120),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1738,(R Z6894 u74 74),Z1738,Z1738⟩,Z2680,(R (R Z4436 u96 96) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4804 u76 76) u107 107),Z88,Z88⟩,⟨(R u84 Z1013 84),(R Z5663 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z7263 u31 31) u116 116),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),(R Z4950 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5803 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2206,(R Z7599 u31 31),Z2206,Z2206⟩,Z3551⟩,⟨⟨(R Z540 u76 76),(R Z5325 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,(R Z6796 u28 28),Z1447,Z1447⟩,(R u121 Z2547 121),Z4104⟩,⟨⟨(R u71 Z749 71),(R Z5462 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z6936 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2767 u118 118) u125 125),(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4839 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1046,(R Z5697 u127 127),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z7351 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373⟩,⟨⟨(R u7 Z338 7),(R Z5019 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5830 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u48 48),(R (R Z7703 u31 31) u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3670⟩,⟨⟨Z609,Z5363,Z609,Z609⟩,⟨Z1590,(R Z6850 u31 31),Z1590,Z1590⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z4263 u96 96)⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z7005 u31 31),Z1833,Z1833⟩,(R (R Z2872 u120 120) u127 127),(R Z4643 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5501 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z7049 u74 74),Z1838,Z1838⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4847 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5702 u120 120),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z7401 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u7 Z343 7),(R Z5033 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R Z5854 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7732 u116 116),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3694⟩,⟨⟨Z626,Z5374,Z626,Z626⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6856 u98 98),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2623,Z4296⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4731 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5578 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,(R (R (R Z7137 u31 31) u74 74) u98 98),Z1895,Z1895⟩,(R u121 Z2955 121)⟩,⟨⟨Z288,(R (R (R Z4874 u76 76) u107 107) u124 124),Z288,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5745 u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2083,(R Z7491 u28 28),Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u1 Z396 1),(R Z5233 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z6719,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2413,(R (R Z7785 u31 31) u116 116),Z2413,Z2413⟩,Z3825⟩,⟨⟨Z657,(R Z5405 u120 120),Z657,Z657⟩,⟨Z1717,(R Z6881 u116 116),Z1717,Z1717⟩,(R Z2663 u116 116),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4787 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5626 u96 96),Z961,Z961⟩,⟨Z1928,(R Z7217 u28 28),Z1928,Z1928⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4899 u76 76) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5780 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7587,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3501⟩,⟨⟨Z461,(R Z5300 u120 120),Z461,Z461⟩,⟨Z1384,Z6757,Z1384,Z1384⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z7813 u98 98) u116 116),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,(R Z4028 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5437 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R Z6899 u74 74) u116 116),Z1787,Z1787⟩,Z2735,(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4811 u76 76) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5671 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7273,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322⟩,⟨⟨(R u71 Z327 71),(R Z4977 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R (R Z5809 u107 107) u124 124),Z1184,Z1184⟩,⟨Z2242,Z7642,Z2242,Z2242⟩,Z3637⟩,⟨⟨Z547,(R Z5342 u96 96),Z547,Z547⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6819 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2563,Z4191⟩,⟨⟨Z769,Z5468,Z769,Z769⟩,⟨Z1822,(R Z6961 u28 28),Z1822,Z1822⟩,Z2826,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4707 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R (R Z5507 u120 120) u127 127),Z873,Z873⟩,⟨Z1853,(R (R Z7059 u31 31) u74 74),Z1853,Z1853⟩,Z2897⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4857 u76 76) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R (R Z5706 u120 120) u127 127),Z1064,Z1064⟩,⟨Z2053,(R Z7442 u116 116),Z2053,Z2053⟩,Z3390⟩,⟨⟨(R u71 Z363 71),(R Z5046 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R (R Z5860 u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7740 u28 28) u31 31),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3729⟩,⟨⟨Z632,(R Z5380 u124 124),Z632,Z632⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z6861 u98 98) u116 116),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2633,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4741 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R Z5585 u120 120) u127 127),Z915,Z915⟩,⟨Z1902,(R (R Z7144 u31 31) u74 74),Z1902,Z1902⟩,(R u121 Z2962 121)⟩,⟨⟨Z292,(R (R Z4880 u76 76) u120 120),Z292,Z292⟩,⟨Z1103,(R Z5755 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z7512 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446⟩,⟨⟨(R u65 Z428 65),(R Z5249 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z6725,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R u112 Z2429 112),(R (R Z7792 u31 31) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3898⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5410 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1726,(R Z6887 u74 74),Z1726,Z1726⟩,Z2668,(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4794 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R (R Z5641 u96 96) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7239 u31 31),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z314 7),(R Z4934 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z5786 u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R Z7591 u28 28),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩,Z3519⟩,⟨⟨Z499,(R (R Z5310 u120 120) u124 124),Z499,Z499⟩,⟨Z1389,(R Z6770 u31 31),Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z7827,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z5445 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6912,Z1791,Z1791⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4825 u76 76) u127 127),Z141,Z141⟩,⟨Z1027,(R (R Z5677 u107 107) u120 120),Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z7295,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨(R u71 Z331 71),Z4996,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5814 u107 107) u120 120) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2250,Z7672,Z2250,Z2250⟩,Z3645⟩,⟨⟨Z553,(R (R Z5350 u96 96) u124 124),Z553,Z553⟩,⟨Z1487,(R Z6837 u116 116),Z1487,Z1487⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4241 u120 120)⟩,⟨⟨(R Z780 u48 48),(R Z5476 u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1826,(R Z6983 u31 31),Z1826,Z1826⟩,Z2832,(R (R Z4613 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4715 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z888 u20 20),(R Z5530 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z7073 u31 31) u74 74),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z267,(R Z4864 u76 76),Z267,Z267⟩,⟨Z1073,(R Z5715 u124 124),Z1073,Z1073⟩,⟨Z2057,(R Z7456 u31 31),Z2057,Z2057⟩,Z3417⟩,⟨⟨(R u71 Z367 71),(R (R Z5054 u120 120) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R Z5866 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R (R Z7747 u28 28) u98 98),Z2336,Z2336⟩,Z3756⟩,⟨⟨Z644,(R (R Z5387 u107 107) u120 120),Z644,Z644⟩,⟨(R u1 Z1666 1),Z6866,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2655,Z4315⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4750 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5608 u96 96) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,(R (R Z7168 u74 74) u116 116),Z1914,Z1914⟩,(R u57 Z3019 57)⟩,⟨⟨Z296,(R (R Z4891 u76 76) u120 120),Z296,Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5759 u107 107) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z7526 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471⟩,⟨⟨Z444,(R Z5268 u107 107),Z444,Z444⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z6739 u31 31) u74 74),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z7798 u98 98),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,(R Z3988 u76 76)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5416 u120 120) u127 127),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1734,(R (R Z6891 u28 28) u74 74),Z1734,Z1734⟩,Z2674,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4798 u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7258 u31 31),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z318 71),Z4944,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z5794 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R (R Z7595 u28 28) u116 116),Z2198,Z2198⟩,Z3546⟩,⟨⟨Z517,Z5321,Z517,Z517⟩,⟨Z1393,(R Z6791 u116 116),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z7844 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4060⟩,⟨⟨(R u71 Z745 71),(R Z5452 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R Z6923 u31 31),Z1814,Z1814⟩,Z2761,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4836 u76 76) u96 96) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1038,Z5693,Z1038,Z1038⟩,⟨(R u71 Z2010 71),(R Z7322 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R u7 Z335 7),Z5013,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R Z5826 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2257,(R Z7698 u31 31),Z2257,Z2257⟩,Z3661⟩,⟨⟨Z561,Z5358,Z561,Z561⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6847 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z4247 u124 124)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5482,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1830,(R (R Z6993 u28 28) u98 98),Z1830,Z1830⟩,Z2848,(R (R Z4618 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4724 u120 120) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z5549 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,(R (R Z7097 u28 28) u74 74),Z1873,Z1873⟩,(R u57 Z2945 57)⟩,⟨⟨Z271,(R (R Z4870 u76 76) u107 107),Z271,Z271⟩,⟨Z1077,Z5738,Z1077,Z1077⟩,⟨Z2069,(R Z7461 u98 98),Z2069,Z2069⟩,Z3424⟩,⟨⟨Z386,(R Z5206 u124 124),Z386,Z386⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5871 u124 124) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7772 u31 31) u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3818⟩,⟨⟨Z651,(R Z5394 u120 120),Z651,Z651⟩,⟨(R u65 Z1701 65),Z6875,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2659,(R Z4359 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4781 u76 76) u120 120),Z35,Z35⟩,⟨(R u84 Z945 84),(R (R Z5619 u96 96) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1922,Z7198,Z1922,Z1922⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z303 7),(R (R Z4895 u76 76) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5774,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2140,(R Z7568 u28 28),Z2140,Z2140⟩,Z3489⟩,⟨⟨Z453,(R (R Z5283 u107 107) u124 124),Z453,Z453⟩,⟨Z1375,Z6753,Z1375,Z1375⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z7804 u98 98),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,(R Z4012 u76 76)⟩,⟨⟨Z705,(R Z5429 u124 124),Z705,Z705⟩,⟨Z1765,(R Z6895 u74 74),Z1765,Z1765⟩,Z2683,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4805 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),Z5666,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,(R Z7265 u98 98),Z1977,Z1977⟩,Z3317⟩,⟨⟨(R u71 Z322 71),Z4960,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5804 u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z7601 u31 31),Z2207,Z2207⟩,Z3613⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5326 u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1464,(R Z6797 u31 31),Z1464,Z1464⟩,(R u121 Z2548 121),(R Z4112 u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z5463 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z6937 u31 31),Z1818,Z1818⟩,(R (R Z2769 u118 118) u125 125),Z4571⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4840 u76 76) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1047,Z5698,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z7352,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375⟩,⟨⟨(R u7 Z339 7),(R Z5023 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5833 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2266,Z7717,Z2266,Z2266⟩,Z3689⟩,⟨⟨Z620,(R Z5364 u107 107),Z620,Z620⟩,⟨Z1591,(R Z6851 u31 31),Z1591,Z1591⟩,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z4272⟩,⟨⟨(R u1 Z823 1),(R Z5496 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R (R Z7007 u31 31) u116 116),Z1834,Z1834⟩,(R (R Z2873 u120 120) u127 127),(R Z4644 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4702 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5502 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u164 164),(R (R Z7051 u74 74) u116 116),(R Z1839 u164 164),(R Z1839 u164 164)⟩,Z2884⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4848 u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5703 u124 124),Z1056,Z1056⟩,⟨Z2030,(R Z7413 u28 28),Z2030,Z2030⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R Z5034 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),(R Z5855 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,(R (R Z7734 u28 28) u31 31),Z2295,Z2295⟩,Z3696⟩,⟨⟨Z628,Z5376,Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6857 u98 98),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2629,(R Z4301 u120 120)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4732 u124 124) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R Z5579 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,(R (R Z7140 u31 31) u74 74),Z1897,Z1897⟩,(R u121 Z2956 121)⟩,⟨⟨Z289,(R (R (R Z4875 u76 76) u107 107) u127 127),Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5748 u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),(R Z7492 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨(R u1 Z398 1),(R (R Z5244 u96 96) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z6720,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R Z2423 u48 48),(R Z7787 u31 31),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3854⟩,⟨⟨Z663,(R Z5406 u124 124),Z663,Z663⟩,⟨Z1720,(R Z6884 u74 74),Z1720,Z1720⟩,(R Z2664 u116 116),Z4404⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4789 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5629 u96 96) u120 120),Z969,Z969⟩,⟨Z1931,(R Z7218 u31 31),Z1931,Z1931⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5781 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z7588 u28 28) u31 31),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z462,(R Z5301 u124 124),Z462,Z462⟩,⟨Z1385,Z6759,Z1385,Z1385⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7823,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5440 u96 96) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z6900 u74 74),Z1788,Z1788⟩,Z2738,(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4820 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5674 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z7278,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨(R u71 Z328 71),(R Z4985 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R (R Z5810 u107 107) u127 127),Z1191,Z1191⟩,⟨Z2244,(R Z7656 u31 31),Z2244,Z2244⟩,Z3641⟩,⟨⟨Z548,(R (R Z5343 u96 96) u107 107),Z548,Z548⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z6820 u31 31),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,Z2564,Z4195⟩,⟨⟨Z770,(R Z5470 u120 120),Z770,Z770⟩,⟨Z1823,(R Z6962 u31 31),Z1823,Z1823⟩,Z2827,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4712 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z5508 u124 124) u127 127),Z882,Z882⟩,⟨Z1862,(R Z7064 u74 74),Z1862,Z1862⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R (R Z5707 u124 124) u127 127),Z1067,Z1067⟩,⟨(R Z2054 u48 48),(R (R Z7444 u28 28) u31 31),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3412⟩,⟨⟨(R u71 Z364 71),(R Z5048 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R (R Z5861 u120 120) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7742 u28 28) u98 98),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3732⟩,⟨⟨Z635,(R Z5381 u127 127),Z635,Z635⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6863,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2635 u179 179),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4745 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5586 u124 124) u127 127),Z917,Z917⟩,⟨Z1903,(R (R Z7146 u74 74) u98 98),Z1903,Z1903⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,(R (R Z4881 u76 76) u124 124),Z293,Z293⟩,⟨Z1105,(R Z5756 u107 107),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R Z7513 u31 31),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3449⟩,⟨⟨(R u65 Z430 65),(R Z5256 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z6726,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u112 Z2431 112),(R Z7793 u31 31),(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R Z3966 u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5411 u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1729,(R Z6888 u74 74),Z1729,Z1729⟩,Z2669,(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4795 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R (R Z5644 u96 96) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,Z7247,Z1954,Z1954⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z315 7),(R Z4935 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5787 u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R Z7592 u28 28),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z503,(R (R Z5311 u120 120) u127 127),Z503,Z503⟩,⟨Z1390,Z6772,Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R Z7828 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u71 Z739 71),Z5448,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z6919,Z1794,Z1794⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4494⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4828 u76 76) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1028,(R (R Z5678 u107 107) u124 124),Z1028,Z1028⟩,⟨(R u7 Z1996 7),(R Z7297 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨(R u71 Z332 71),(R Z5000 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5815 u107 107) u120 120) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2251,(R (R Z7688 u28 28) u31 31),Z2251,Z2251⟩,Z3647⟩,⟨⟨Z555,Z5353,Z555,Z555⟩,⟨Z1490,(R (R Z6839 u28 28) u31 31),Z1490,Z1490⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4243 u120 120)⟩,⟨⟨(R Z783 u48 48),(R (R Z5478 u107 107) u120 120),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1827,(R Z6990 u116 116),Z1827,Z1827⟩,Z2836,(R (R Z4614 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4716 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R Z5531 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1869 u116 116),(R Z7078 u74 74),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z2939 57)⟩,⟨⟨Z268,(R (R Z4865 u76 76) u120 120),Z268,Z268⟩,⟨Z1074,(R (R Z5722 u107 107) u120 120),Z1074,Z1074⟩,⟨(R u112 Z2058 112),(R Z7457 u31 31),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3418⟩,⟨⟨(R u71 Z368 71),(R (R Z5055 u120 120) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R Z5867 u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,(R Z7753 u28 28),Z2339,Z2339⟩,Z3757⟩,⟨⟨Z646,(R (R Z5388 u107 107) u124 124),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z6867 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4773 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5611 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z7189,Z1919,Z1919⟩,(R u57 Z3020 57)⟩,⟨⟨Z297,(R (R Z4892 u76 76) u124 124),Z297,Z297⟩,⟨(R Z1125 u118 118),(R (R Z5760 u107 107) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7528 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨Z446,(R Z5274 u120 120),Z446,Z446⟩,⟨Z1372,(R Z6744 u74 74),Z1372,Z1372⟩,⟨(R u112 Z2487 112),(R Z7799 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,(R Z4002 u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5417 u124 124) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1735,(R (R Z6892 u31 31) u74 74),Z1735,Z1735⟩,Z2677,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4801 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7261 u31 31),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),Z4946,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5795 u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R Z7596 u28 28),Z2200,Z2200⟩,Z3547⟩,⟨⟨Z519,Z5322,Z519,Z519⟩,⟨(R u84 Z1422 84),Z6794,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2542 121),(R Z7846 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4076⟩,⟨⟨(R u71 Z746 71),(R Z5453 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),Z6928,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2764,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4837 u76 76) u96 96) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1041,(R Z5695 u120 120),Z1041,Z1041⟩,⟨(R u71 Z2012 71),(R Z7323 u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359⟩,⟨⟨(R u7 Z336 7),Z5015,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5827 u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2258,(R Z7699 u31 31),Z2258,Z2258⟩,Z3663⟩,⟨⟨Z564,(R Z5360 u120 120),Z564,Z564⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6848 u31 31) u98 98),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4248 u124 124)⟩,⟨⟨Z811,(R Z5485 u120 120),Z811,Z811⟩,⟨Z1831,(R Z6995 u28 28),Z1831,Z1831⟩,Z2863,(R (R Z4619 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4726 u120 120) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R (R Z5557 u107 107) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,(R (R Z7119 u31 31) u74 74),Z1879,Z1879⟩,(R u57 Z2946 57)⟩,⟨⟨Z272,(R (R Z4871 u76 76) u107 107),Z272,Z272⟩,⟨Z1079,(R Z5740 u120 120),Z1079,Z1079⟩,⟨(R u112 Z2071 112),(R (R Z7466 u98 98) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3425⟩,⟨⟨Z387,Z5216,Z387,Z387⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5872 u120 120) u124 124) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z7774 u31 31) u98 98) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3821⟩,⟨⟨Z652,(R Z5395 u124 124),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z6876 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2660 u116 116),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4782 u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5622 u96 96) u107 107) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,(R Z7200 u116 116),Z1923,Z1923⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4896 u76 76) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5776 u120 120),Z1129,Z1129⟩,⟨Z2151,(R Z7569 u31 31),Z2151,Z2151⟩,Z3491⟩,⟨⟨Z455,(R Z5290 u124 124),Z455,Z455⟩,⟨Z1377,(R Z6754 u28 28),Z1377,Z1377⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7808 u98 98),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5431 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z6896 u74 74),Z1773,Z1773⟩,(R Z2689 u20 20),(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5668,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z7266 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318⟩,⟨⟨(R u71 Z324 71),(R Z4963 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5805 u107 107) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u171 171),(R (R Z7603 u31 31) u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3632⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5337 u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z6808 u28 28),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,(R u121 Z2550 121),(R Z4113 u124 124)⟩,⟨⟨Z758,(R Z5464 u107 107),Z758,Z758⟩,⟨Z1819,Z6942,Z1819,Z1819⟩,(R (R Z2770 u118 118) u125 125),(R Z4579 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4843 u76 76),Z194,Z194⟩,⟨Z1049,(R Z5699 u120 120),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R (R Z7354 u28 28) u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3376⟩,⟨⟨(R u7 Z340 7),(R (R Z5026 u107 107) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R (R Z5835 u120 120) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2267 u48 48),Z7722,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3690⟩,⟨⟨Z621,(R Z5370 u120 120),Z621,Z621⟩,⟨(R Z1600 u96 96),(R Z6852 u31 31),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2613,Z4276⟩,⟨⟨(R u65 Z840 65),(R Z5497 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z7042 u74 74),Z1835,Z1835⟩,(R Z2874 u120 120),(R Z4688 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4703 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5504 u124 124),Z859,Z859⟩,⟨Z1849,(R Z7056 u74 74),Z1849,Z1849⟩,Z2885⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z5704 u127 127),Z1058,Z1058⟩,⟨Z2042,Z7418,Z2042,Z2042⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R Z5044 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),(R Z5856 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R (R Z7735 u28 28) u31 31),Z2310,Z2310⟩,Z3725⟩,⟨⟨Z629,Z5377,Z629,Z629⟩,⟨(R Z1605 u127 127),(R Z6858 u98 98),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2630,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4734 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5582 u124 124),Z907,Z907⟩,⟨Z1899,(R (R Z7141 u31 31) u74 74),Z1899,Z1899⟩,(R u121 Z2957 121)⟩,⟨⟨Z290,(R Z4877 u76 76),Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5750 u120 120) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z7502 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R (R Z5245 u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z6722 u31 31),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R Z2425 u48 48),(R (R Z7789 u31 31) u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3866⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5407 u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1723,(R Z6885 u74 74),Z1723,Z1723⟩,Z2665,(R Z4409 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4790 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5630 u96 96) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z7220,Z1937,Z1937⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5782 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z7589 u28 28) u98 98),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3506⟩,⟨⟨Z464,(R Z5305 u124 124),Z464,Z464⟩,⟨Z1386,Z6760,Z1386,Z1386⟩,⟨Z2507,Z7824,Z2507,Z2507⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u7 Z723 7),(R (R Z5441 u96 96) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1789,(R Z6909 u98 98),Z1789,Z1789⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4464 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4823 u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5675 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z7285 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326⟩,⟨⟨(R u71 Z329 71),(R (R Z4989 u96 96) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R (R Z5811 u107 107) u120 120),Z1197,Z1197⟩,⟨Z2245,(R (R Z7658 u31 31) u116 116),Z2245,Z2245⟩,Z3642⟩,⟨⟨Z550,(R Z5346 u96 96),Z550,Z550⟩,⟨Z1484,(R Z6830 u31 31),Z1484,Z1484⟩,Z2570,Z4231⟩,⟨⟨Z772,(R Z5471 u124 124),Z772,Z772⟩,⟨Z1824,(R Z6972 u28 28),Z1824,Z1824⟩,Z2829,(R (R Z4610 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4713 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R (R Z5518 u96 96) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7070 u74 74),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z247,(R Z4862 u76 76),Z247,Z247⟩,⟨Z1070,(R Z5708 u107 107),Z1070,Z1070⟩,⟨(R Z2055 u48 48),(R Z7449 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3413⟩,⟨⟨(R u71 Z365 71),(R Z5049 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z5862 u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R (R Z7743 u28 28) u98 98),Z2332,Z2332⟩,Z3750⟩,⟨⟨Z637,(R Z5384 u107 107),Z637,Z637⟩,⟨Z1659,Z6864,Z1659,Z1659⟩,Z2651,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4748 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R (R Z5596 u96 96) u124 124),Z932,Z932⟩,⟨Z1905,(R (R Z7147 u74 74) u98 98),Z1905,Z1905⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z294,(R Z4889 u76 76),Z294,Z294⟩,⟨Z1108,(R Z5757 u107 107),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z7522 u28 28) u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469⟩,⟨⟨(R u65 Z431 65),(R Z5259 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z6737 u74 74),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7795 u31 31),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z3967 u124 124)⟩,⟨⟨Z680,(R Z5413 u124 124),Z680,Z680⟩,⟨Z1730,(R Z6889 u74 74),Z1730,Z1730⟩,Z2671,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4796 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R (R Z5645 u96 96) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z7248 u28 28) u31 31),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z316 7),Z4940,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R Z5788 u124 124) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R Z7593 u28 28),Z2194,Z2194⟩,Z3524⟩,⟨⟨Z514,(R (R Z5312 u124 124) u127 127),Z514,Z514⟩,⟨Z1391,(R Z6783 u28 28),Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R Z7830 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u71 Z740 71),Z5449,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,Z6920,Z1797,Z1797⟩,Z2757,(R Z4502 u120 120)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4829 u76 76) u96 96) u107 107),Z163,Z163⟩,⟨Z1030,(R (R Z5679 u107 107) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R Z7298 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨(R u71 Z333 71),Z5002,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5816 u107 107) u124 124) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2252,(R Z7696 u28 28),Z2252,Z2252⟩,Z3649⟩,⟨⟨Z557,(R Z5354 u107 107),Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6841 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4244 u120 120)⟩,⟨⟨(R u112 Z788 112),(R (R Z5479 u107 107) u124 124),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1828,Z6991,Z1828,Z1828⟩,Z2842,(R (R Z4615 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4722 u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z5540 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7080 u74 74) u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u57 Z2940 57)⟩,⟨⟨Z269,(R (R Z4866 u76 76) u124 124),Z269,Z269⟩,⟨Z1075,(R (R Z5723 u107 107) u124 124),Z1075,Z1075⟩,⟨(R u112 Z2061 112),(R (R Z7459 u31 31) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3420⟩,⟨⟨(R u71 Z369 71),(R (R Z5056 u124 124) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R (R Z5868 u124 124) u127 127),Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7754 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3799⟩,⟨⟨Z647,(R (R Z5389 u107 107) u127 127),Z647,Z647⟩,⟨(R u65 Z1698 65),Z6869,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2657,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4774 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R (R Z5614 u96 96) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1920,(R Z7192 u28 28),Z1920,Z1920⟩,(R u57 Z3021 57)⟩,⟨⟨Z298,(R (R Z4893 u76 76) u127 127),Z298,Z298⟩,⟨(R (R Z1126 u94 94) u118 118),Z5762,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z7535 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3475⟩,⟨⟨Z450,(R Z5275 u124 124),Z450,Z450⟩,⟨Z1373,(R (R Z6746 u74 74) u116 116),Z1373,Z1373⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z7800 u98 98),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,(R Z4004 u76 76)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5425,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1736,(R (R Z6893 u74 74) u98 98),Z1736,Z1736⟩,Z2678,(R (R Z4435 u96 96) u107 107)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4803 u76 76),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u84 Z1010 84),(R Z5661 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z7262 u31 31),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),(R Z4949 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5802 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,(R Z7598 u31 31),Z2202,Z2202⟩,Z3550⟩,⟨⟨Z531,(R Z5324 u120 120),Z531,Z531⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6795,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u121 Z2544 121),(R Z7849 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4084⟩,⟨⟨(R u71 Z748 71),(R Z5461 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),Z6934,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2766 u118 118) u125 125),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4838 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1044,(R Z5696 u124 124),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z7344 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨(R u7 Z337 7),(R Z5018 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5829 u120 120),Z1235,Z1235⟩,⟨Z2262,(R Z7701 u31 31),Z2262,Z2262⟩,Z3665⟩,⟨⟨Z599,(R Z5361 u124 124),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z6849 u31 31),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z4251 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5486 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z6996 u28 28),Z1832,Z1832⟩,Z2864,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4727 u120 120) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z5564 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R (R (R Z7128 u28 28) u31 31) u74 74),Z1893,Z1893⟩,(R u57 Z2947 57)⟩,⟨⟨Z285,(R (R Z4872 u76 76) u107 107),Z285,Z285⟩,⟨Z1082,(R Z5741 u124 124),Z1082,Z1082⟩,⟨(R u112 Z2074 112),Z7469,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R Z5219 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z6713 u74 74),Z1316,Z1316⟩,⟨(R Z2347 u125 125),(R (R Z7775 u31 31) u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3823⟩,⟨⟨Z653,(R Z5396 u127 127),Z653,Z653⟩,⟨(R u65 Z1704 65),Z6878,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2661 u116 116),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4783 u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R Z7205 u28 28),Z1924,Z1924⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z4897 u76 76) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5777 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7577,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3498⟩,⟨⟨Z456,(R Z5291 u127 127),Z456,Z456⟩,⟨Z1378,(R Z6755 u31 31),Z1378,Z1378⟩,⟨(R u112 Z2498 112),(R (R Z7810 u98 98) u116 116),(R u112 Z2498 112),(R u112 Z2498 112)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5433 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R Z6897 u74 74),Z1779,Z1779⟩,(R Z2691 u20 20),(R (R Z4459 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4808 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5669 u120 120),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7267 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319⟩,⟨⟨(R u71 Z325 71),(R Z4964 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R (R Z5806 u107 107) u127 127),Z1177,Z1177⟩,⟨(R Z2212 u171 171),(R Z7633 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3633⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5338 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z6809 u31 31),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,(R u121 Z2551 121),(R Z4115 u124 124)⟩,⟨⟨Z761,Z5465,Z761,Z761⟩,⟨Z1820,(R Z6949 u28 28),Z1820,Z1820⟩,(R Z2771 u125 125),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4844 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5700 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z7373 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),(R (R Z5027 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R (R Z5836 u120 120) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2268 u48 48),Z7724,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3691⟩,⟨⟨Z624,(R Z5371 u124 124),Z624,Z624⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z6854 u31 31) u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2619,Z4291⟩,⟨⟨(R u65 Z843 65),(R Z5498 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R Z7043 u28 28) u74 74),Z1836,Z1836⟩,(R (R Z2875 u120 120) u127 127),(R Z4690 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27648 ok27648)
