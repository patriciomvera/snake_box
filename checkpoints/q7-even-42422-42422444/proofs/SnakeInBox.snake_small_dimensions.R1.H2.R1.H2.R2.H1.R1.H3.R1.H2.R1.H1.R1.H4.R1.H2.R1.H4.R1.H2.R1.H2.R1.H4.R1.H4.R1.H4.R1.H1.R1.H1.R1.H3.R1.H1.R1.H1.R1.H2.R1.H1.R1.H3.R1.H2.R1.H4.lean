import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s24067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855355975473992138780) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 1035953265735155812) (lf 2885984291) (lf 2885984291)) (lf 8486430125394151096454) (lf 2007269)) (node (node (lf 1646729) (lf 1116987273641803820) (lf 1646729) (lf 1646729)) (node (lf 1342130965958639626) (lf 134704670769240) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1062970472097464460) (lf 3211543)) (node (node (lf 1812111379) (lf 8043699250522946633782) (lf 1812111379) (lf 1812111379)) (node (lf 3557064724) (lf 101164465651724) (lf 3557064724) (lf 3557064724)) (lf 14564368585) (lf 85770967531548)) (node (node (lf 50029859676187) (lf 8043735289215570313288) (lf 50029859676187) (lf 50029859676187)) (node (lf 1153027620096901280) (lf 972878685722574886) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 135805189808295) (lf 1026937269984591883))) (node (node (node (lf 1204359) (lf 1080949679992946716) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 1103478674856214536) (lf 55528894275589) (lf 55528894275589)) (lf 57729796874309) (lf 1153058410180837560)) (node (node (lf 95118293082253) (lf 8855301945472603127860) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 101164197412872) (lf 97318390243469) (lf 97318390243469)) (lf 7583965261) (lf 3162411)) (node (node (lf 10182836931262867980292) (lf 1026920777712959542) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 891794095449096212) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 990912328639266970) (lf 1026919677798285323)) (node (node (lf 18143888187405) (lf 1080973869248757832) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 999910179359768618) (lf 15235375299) (lf 15235375299)) (lf 66528037642313) (lf 126450951569419))) (node (node (node (lf 2483134469) (lf 9150404810258172526636) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1103500666297057306) (lf 125906229502117) (lf 125906229502117)) (lf 118760746303624) (lf 3162371)) (node (node (lf 1187975) (lf 9150503893848021368884) (lf 1187975) (lf 1187975)) (node (lf 1369155862660481040) (lf 5534689831825006821388) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1744981) (lf 3162439)) (node (node (lf 117110136348821) (lf 7822338327135587500096) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 7231889373497756303386) (lf 16711622837) (lf 16711622837)) (lf 655392) (lf 1116992772475125814)) (node (node (lf 8117414155484147122316) (lf 9150611993433217990732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853827) (lf 107764488405060) (lf 117111478853827) (lf 117111478853827)) (lf 925775) (lf 8412490002516081475612))) (node (node (node (lf 73735) (lf 8855355984270085161004) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 134701986218032) (lf 12416508069) (lf 12416508069)) (lf 1679437) (lf 3244301)) (node (node (lf 3288473613) (lf 8855473082258443518004) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 6125012663782550487052) (lf 3557187619) (lf 3557187619)) (lf 5973368903) (lf 3342697)) (node (node (lf 14564139159) (lf 9150566950839874437184) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 101166076264484) (lf 12953559197) (lf 12953559197)) (lf 57731139018789) (lf 981894675969933323)) (node (node (lf 1318945) (lf 1035944469642133588) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 7969885260326791331908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811091) (lf 8855256896282189807644)))) (node (node (node (node (lf 155659) (lf 954848890023739420) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1117018059967381604) (lf 12013838499) (lf 12013838499)) (lf 1646665) (lf 16712130743)) (node (node (lf 352267) (lf 8043600170231632674868) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 666607518621007880) (lf 1417261) (lf 1417261)) (lf 5436465227) (lf 3162395)) (node (node (lf 12013707411) (lf 8855355989767643299894) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 999910177346502668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1794139) (lf 1116978477548142603)) (node (node (lf 10671595675) (lf 8855392028460266979400) (lf 10671595675) (lf 10671595675)) (node (lf 1597507) (lf 999906880556400678) (lf 1597507) (lf 1597507)) (lf 1108012517094375590) (lf 1026940568519524363))) (node (node (node (lf 1335435) (lf 7527082324569524437036) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 1103492968507588616) (lf 12148056227) (lf 12148056227)) (lf 57729259970569) (lf 2105533)) (node (node (lf 112711552835717) (lf 8043681235024925491252) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 999906878543134728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728595) (lf 3309867)) (node (node (lf 12147925139) (lf 8855473083357955145782) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 972858890352525332) (lf 12416639157) (lf 12416639157)) (lf 14832804045) (lf 98963160465419)) (node (node (lf 17594132365324) (lf 8412670172889455689804) (lf 17594132365324) (lf 17594132365324)) (node (lf 55531042021443) (lf 122058140155952) (lf 55531042021443) (lf 55531042021443)) (lf 7181262891) (lf 1117019160754192486))) (node (node (node (lf 4630814725) (lf 8043645201829859950636) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 134700912672800) (lf 1368103) (lf 1368103)) (lf 99739700883462732043010058) (lf 3252619)) (node (node (lf 1302667) (lf 954862084163272756) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 6124985642184786214924) (lf 132504104607919) (lf 132504104607919)) (lf 48384216547348) (lf 3342663)) (node (node (lf 10256632915856606773254) (lf 918839884214009920) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2039993) (lf 972862187813601306) (lf 2039993) (lf 2039993)) (lf 6913040483) (lf 1026926274868150283)) (node (node (lf 2214846487) (lf 1080976068272013388) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 108864000032838) (lf 125908377182403) (lf 125908377182403)) (lf 1974385) (lf 7379508363183486566428))) (node (node (node (lf 1122439) (lf 8486457131592242069548) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 134703463465030) (lf 12416508041) (lf 12416508041)) (lf 44535388872717) (lf 3162383)) (node (node (lf 5435957257) (lf 9150666023434607001652) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 7453178237092054122508) (lf 12148170915) (lf 12148170915)) (lf 5906251798) (lf 3252619)) (node (node (lf 14564139157) (lf 1035933474525855808) (lf 14564139157) (lf 14564139157)) (node (lf 532535) (lf 7305793448880598712356) (lf 532535) (lf 532535)) (lf 57181383196708) (lf 1035937872303685643)) (node (node (lf 2214830097) (lf 1117009263874359380) (lf 2214830097) (lf 2214830097)) (node (lf 8412670172896167501956) (lf 107759119499332) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2023669) (lf 8412580074508629049372)))) (node (node (node (node (lf 548883) (lf 8855419025868775440412) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1117024657037197418) (lf 12013887651) (lf 12013887651)) (lf 40136939708425) (lf 8121024600)) (node (node (lf 1400971) (lf 8855256909476329340980) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 675614717875765256) (lf 26941055082509) (lf 26941055082509)) (lf 647243) (lf 3244321)) (node (node (lf 14161207443) (lf 8855392018564662329398) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 76972793921548) (lf 3691307031) (lf 3691307031)) (lf 6107512858) (lf 1035922479140667399)) (node (node (lf 14698127515) (lf 9150566955237920948296) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 909818389563260966) (lf 13356277955) (lf 13356277955)) (lf 66527500755045) (lf 1117012563415990362))) (node (node (node (lf 1597603) (lf 810742498040643628) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 134699302060040) (lf 125906229436579) (lf 125906229436579)) (lf 57730333745161) (lf 1941725)) (node (node (lf 7527046280383705464964) (lf 8855337974269622157364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 999907978054778888) (lf 11879702699) (lf 11879702699)) (lf 5704933395) (lf 3309873)) (node (node (lf 10537312389) (lf 9150666024534118629430) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 122058139942934) (lf 136902151184567) (lf 136902151184567)) (lf 122610177917086) (lf 1116991671687872523)) (node (node (lf 86322065875085) (lf 9150539935839179931724) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 96764003221552) (lf 55531042086981) (lf 55531042086981)) (lf 16175177901) (lf 136347495776267))) (node (node (node (lf 10000375941) (lf 7527172396562072010796) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 134701181108260) (lf 12282290339) (lf 12282290339)) (lf 120410416455883) (lf 3350935)) (node (node (lf 1695879) (lf 8486484157588052852788) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 7231790286609372577804) (lf 132504104607917) (lf 132504104607917)) (lf 117112149942421) (lf 3342667)) (node (node (lf 10805764245) (lf 8486457142587358347328) (lf 10805764245) (lf 10805764245)) (node (lf 103366039781530) (lf 891800692518862880) (lf 103366039781530) (lf 103366039781530)) (lf 6913024035) (lf 1080969471201902603)) (node (node (lf 253975) (lf 8486484175180238897236) (lf 253975) (lf 253975)) (node (lf 125908377215173) (lf 111063023288394) (lf 125908377215173) (lf 125908377215173)) (lf 62129454063665) (lf 8486313007608072929308))) (node (node (node (lf 1122313) (lf 981879283881033772) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 134703328395332) (lf 12416589961) (lf 12416589961)) (lf 43985633050636) (lf 3293455)) (node (node (lf 9731940489) (lf 7527172402059630149686) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 7453223273088327909388) (lf 12282388627) (lf 12282388627)) (lf 5973385289) (lf 810733698323546123)) (node (node (lf 14564139145) (lf 1116998268758081600) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 90166933454884) (lf 1581121) (lf 1581121)) (lf 9003074083391570215076) (lf 981896874993221643)) (node (node (lf 10805829789) (lf 8855464095949909688410) (lf 10805829789) (lf 10805829789)) (node (lf 6912811079) (lf 108858631127110) (lf 6912811079) (lf 6912811079)) (lf 2023651) (lf 7527172387765978988572)))) (node (node (node (node (lf 1204357) (lf 8855464061865049227292) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 1103469878763061256) (lf 55528357404707) (lf 55528357404707)) (lf 57730333745223) (lf 1153058410315284696)) (node (node (lf 42334217805837) (lf 8043645206227906461748) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299260428) (lf 882806691161735176) (lf 26391299260428) (lf 26391299260428)) (lf 14966972615) (lf 3211559)) (node (node (lf 1220629) (lf 981884781439172662) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7969732111551181389844) (lf 135802102669479) (lf 135802102669479)) (lf 120410684874907) (lf 1116987273641295883)) (node (node (lf 1286173) (lf 9150611991234194735176) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 101166478917674) (lf 13624729795) (lf 13624729795)) (lf 66527500755017) (lf 125351439925259))) (node (node (node (lf 1409359877) (lf 7822239236948668891180) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 134699570495500) (lf 12148056197) (lf 12148056197)) (lf 119310502109321) (lf 17249018097)) (node (node (lf 253969) (lf 8412634130898297126964) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 74773770665992) (lf 35737416605713) (lf 35737416605713)) (lf 14295916691) (lf 3178821)) (node (node (lf 14295408773) (lf 8486403099391829803072) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 82470352060438) (lf 12953526453) (lf 12953526453)) (lf 122610177917086) (lf 981884783653765174)) (node (node (lf 6936696433977169445004) (lf 9150566957436944203852) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681079912863791333380) (lf 909834889216999492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080994217999302828) (lf 1117024658312331376))) (node (node (node (lf 13221666949) (lf 7822338316140471222316) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 134705073930278) (lf 127005875298467) (lf 127005875298467)) (lf 927853687049044106) (lf 3293449)) (node (node (lf 7600842271574581133446) (lf 8486529193584326639668) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607889) (lf 7969660049559096819724) (lf 132504104607889) (lf 132504104607889)) (lf 9003002018649834406036) (lf 3318163)) (node (node (lf 12416458903) (lf 8412697187890150195264) (lf 12416458903) (lf 12416458903)) (node (lf 1548461) (lf 828753601907441700) (lf 1548461) (lf 1548461)) (lf 15504007363) (lf 1116998270033264704)) (node (node (lf 10671579287) (lf 8486529211176512684116) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 122060287705176) (lf 117111747289221) (lf 117111747289221)) (lf 16175169712) (lf 7822239228152575868956))) (node (node (node (lf 1188989884648439812) (lf 1026915280154820652) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101166882275464) (lf 134703462809670) (lf 101166882275464) (lf 101166882275464)) (lf 130305886871693) (lf 3227925)) (node (node (lf 11879587985) (lf 900819988146356278) (lf 11879587985) (lf 11879587985)) (node (lf 29140413874196) (lf 7453250294686092181516) (lf 29140413874196) (lf 29140413874196)) (lf 5973385289) (lf 918820090991050763)) (node (node (lf 972878684649324680) (lf 8412634141893413404744) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288670369) (lf 882806693175001126) (lf 106115288670369) (lf 106115288670369)) (lf 7047274535) (lf 1117004865827602439)) (node (node (lf 106113677893777) (lf 9150621008329054142554) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 111057654382666) (lf 127007083520195) (lf 127007083520195)) (lf 1859763) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 155653) (lf 9150503880653881835548) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8855473108646722584676) (lf 2886000675) (lf 2886000675)) (lf 1035937878814244998) (lf 2007253)) (node (node (lf 1138699) (lf 9150666019036560490540) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 5460866824533992112136) (lf 11745468587) (lf 11745468587)) (lf 8707854107422429315212) (lf 3227927)) (node (node (lf 1812127763) (lf 8412634131997808754742) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 122058139861004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16711885013) (lf 85769020735499)) (node (node (lf 10404098780955983101962) (lf 8412670170690432434248) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1153027620096835744) (lf 122058140074022) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 135255434215622) (lf 1035944469373550603))) (node (node (node (lf 1335431) (lf 1116978477548781596) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 134702523547656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 44535120437257) (lf 2105589)) (node (node (lf 112711552868493) (lf 9150449850652492824628) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 7305793433487435923464) (lf 130304007577741) (lf 130304007577741)) (lf 5436448785) (lf 3195179)) (node (node (lf 10182981046450943836164) (lf 8855464076158700388406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 891794097059708948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832853205) (lf 1035926879402246196)) (node (node (lf 17594132414484) (lf 1117002666804592712) (lf 17594132414484) (lf 17594132414484)) (node (lf 8338874188302428700867) (lf 909820590197129258) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13282160193960349040712) (lf 1080990361923141643))) (node (node (node (lf 4630618117) (lf 7379562415175108132908) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1103478676466827296) (lf 125905692565637) (lf 125905692565637)) (lf 118760746287240) (lf 3187075)) (node (node (lf 1302673) (lf 8043735278220454035508) (lf 1302673) (lf 1302673)) (node (lf 1369155863667154960) (lf 5682263784414951669772) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 46734814781461) (lf 3227975)) (node (node (lf 7822230220957683957892) (lf 8043699256020504772672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 7305676349792728727578) (lf 1581241) (lf 1581241)) (lf 5906235424) (lf 900825487650652224)) (node (node (lf 8117414157133615890572) (lf 1035940071595622476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571876035) (lf 108863999836230) (lf 125907571876035) (lf 125907571876035)) (lf 876647) (lf 8486276978811053899804))) (node (node (node (lf 188423) (lf 9150503889449974857772) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 1103500667773452336) (lf 11208532105) (lf 11208532105)) (lf 44535388921925) (lf 3260685)) (node (node (lf 5435957261) (lf 9150620987438333214772) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 6272586616372495335436) (lf 3557187603) (lf 3557187603)) (lf 5973270551) (lf 3285391)) (node (node (lf 10805747849) (lf 1026926275271098432) (lf 10805747849) (lf 10805747849)) (node (lf 12685058221) (lf 972878685588357156) (lf 12685058221) (lf 12685058221)) (lf 57181383442500) (lf 1026930675263766600)) (node (node (lf 2214846493) (lf 8855473099850629562452) (lf 2214846493) (lf 2214846493)) (node (lf 8412634141899923931268) (lf 891820485338775620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811059) (lf 9150404801462079504412)))) (node (node (node (node (lf 286731) (lf 8855392004271011168284) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 9150666049822886068324) (lf 15235063971) (lf 15235063971)) (lf 44535120453701) (lf 16577781943)) (node (node (lf 614411) (lf 8412535051706494795828) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 7305586267904576503816) (lf 26941055131685) (lf 26941055131685)) (lf 5436465223) (lf 3195163)) (node (node (lf 14161191059) (lf 9150503894947532996662) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 909804097522712588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 50033349713947) (lf 864785690750451723)) (node (node (lf 120407194837147) (lf 9150539933640156676168) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 891803991053746214) (lf 4765294659) (lf 4765294659)) (lf 135255433986214) (lf 1035947767908483083))) (node (node (node (lf 1597579) (lf 7822230229749414133804) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 134699301863432) (lf 15369281699) (lf 15369281699)) (lf 57730333810761) (lf 2007277)) (node (node (lf 112711552966797) (lf 8412616116499787612212) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 882780300735184904) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 696403) (lf 3178801)) (node (node (lf 14295408787) (lf 9150620988537844842550) (lf 14295408787) (lf 14295408787)) (node (lf 12416639157) (lf 5903651740395191353366) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 1080962875676033076)) (node (node (lf 88521223397525) (lf 8486457149184428113996) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 101166881767472) (lf 46734412161093) (lf 46734412161093)) (lf 58830449360938) (lf 131948912394251))) (node (node (node (lf 9463472261) (lf 864785693569187884) (lf 9463472261) (lf 9463472261)) (node (lf 1324087979878400006) (lf 1103478676735262756) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 99740291179273090748661770) (lf 3260675)) (node (node (lf 1695883) (lf 8855392017465150701620) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 6272559594774731063308) (lf 12953460909) (lf 12953460909)) (lf 46734747664404) (lf 3162443)) (node (node (lf 12282159251) (lf 8855355995265201438784) (lf 12282159251) (lf 12282159251)) (node (lf 12617924778) (lf 972862188887408666) (lf 12617924778) (lf 12617924778)) (lf 7181475939) (lf 1035933476472012864)) (node (node (lf 270367) (lf 1117004865827848268) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 111063023091786) (lf 117111747322053) (lf 117111747322053)) (lf 7584161873) (lf 7527082315773431414812))) (node (node (node (lf 1237127) (lf 954857686116761644) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 134704671424600) (lf 12416589989) (lf 12416589989)) (lf 43985633099844) (lf 3211535)) (node (node (lf 3288604689) (lf 7379562420672666271798) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 7969687071156861091852) (lf 12148170899) (lf 12148170899)) (lf 5503500310) (lf 3187075)) (node (node (lf 12416458889) (lf 8855473088855513284672) (lf 12416458889) (lf 12416458889)) (node (lf 532511) (lf 882795692287361060) (lf 532511) (lf 532511)) (lf 1099008066820260036) (lf 109960223342664)) (node (node (lf 4362346525) (lf 9150666041026793046100) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 972885278631592004) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 864776897476165660)))) (node (node (node (node (lf 548899) (lf 9150566931048665137180) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1103458883646619656) (lf 15235113123) (lf 15235113123)) (lf 48933703852103) (lf 991336)) (node (node (lf 1663115) (lf 9150404814656219037748) (lf 1663115) (lf 1663115)) (node (lf 26391299309604) (lf 6272586614173472079880) (lf 26391299309604) (lf 26391299309604)) (lf 647239) (lf 3227941)) (node (node (lf 12013756563) (lf 9150539923744552026166) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 972854492306014220) (lf 101717107957927) (lf 101717107957927)) (lf 50033282596890) (lf 94565113888779)) (node (node (lf 14698143899) (lf 8486529204579442917448) (lf 14698143899) (lf 14698143899)) (node (lf 13624713411) (lf 122056931409958) (lf 13624713411) (lf 13624713411)) (lf 57731273498697) (lf 1117012562409111563))) (node (node (node (lf 7158066364012550996100) (lf 9150395803058917769260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1103463281961631756) (lf 12148121765) (lf 12148121765)) (lf 119310502125765) (lf 1941693)) (node (node (lf 7527046286980976582794) (lf 9150485879449511854132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 891787499989942280) (lf 11879702695) (lf 11879702695)) (lf 745555) (lf 3326257)) (node (node (lf 12147990677) (lf 7822320312737077985344) (lf 12147990677) (lf 12147990677)) (node (lf 1515703) (lf 891795194960723990) (lf 1515703) (lf 1515703)) (lf 14967062686) (lf 900819985864507399)) (node (node (lf 121506572230797) (lf 8486484170782192386124) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505150469) (lf 972874283515314224) (lf 55530505150469) (lf 55530505150469)) (lf 15906676941) (lf 136348770959466))) (node (node (node (lf 11074117765) (lf 7822320301741961707564) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 1103478676869480486) (lf 15503515811) (lf 15503515811)) (lf 120410282221763) (lf 3178761)) (node (node (lf 1433759) (lf 981883681927544884) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 7305577262904345001996) (lf 132503030833297) (lf 132503030833297)) (lf 119311307415701) (lf 3178833)) (node (node (lf 10134659209) (lf 954868681233039424) (lf 10134659209) (lf 10134659209)) (node (lf 11946770586) (lf 891800694129475616) (lf 11946770586) (lf 11946770586)) (lf 15504023779) (lf 1116998268757737479)) (node (node (lf 10805829787) (lf 981901274113589332) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 118759604551760) (lf 117111478853765) (lf 117111478853765)) (lf 62129386946608) (lf 810733701947621404))) (node (node (node (lf 1188959098322862084) (lf 8855419034664868462636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 828759099600830600) (lf 1103500669115629636) (lf 828759099600830600) (lf 828759099600830600)) (lf 121509793849541) (lf 3326223)) (node (node (lf 10805715085) (lf 7822320307239519846454) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 999889286625263628) (lf 1466531) (lf 1466531)) (lf 8120901717) (lf 819740897712504843)) (node (node (lf 828750302433935496) (lf 9150666030031676768320) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362477601) (lf 999917875538624548) (lf 4362477601) (lf 4362477601)) (lf 1099008066820014244) (lf 1026932871938015243)) (node (node (lf 106113677910173) (lf 9150612001129799385178) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912794691) (lf 972886378143219782) (lf 6912794691) (lf 6912794691)) (lf 2023635) (lf 8412616103305648078876)))) (node (node (node (node (lf 1335429) (lf 9150611967044938924060) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 1103472077786349576) (lf 55528894275619) (lf 55528894275619)) (lf 48933166964745) (lf 1153058410315284664)) (node (node (lf 80999653353768227677749252) (lf 8412580087702768582708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 891813890416492552) (lf 97318390292645) (lf 97318390292645)) (lf 5436465229) (lf 3227943)) (node (node (lf 29139004465171) (lf 8855419040162426601526) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 828753600833699860) (lf 135802102669463) (lf 135802102669463)) (lf 999920078253867210) (lf 864790093561856052)) (node (node (lf 18143888236565) (lf 1035937872572366920) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 122058140106794) (lf 14161600707) (lf 14161600707)) (lf 66528037642341) (lf 1080989262411497483))) (node (node (node (lf 2483101701) (lf 8043600165833586163756) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 1103478675795738646) (lf 15369412773) (lf 15369412773)) (lf 118760746303684) (lf 17249018049)) (node (node (lf 647179) (lf 8486421107193269551156) (lf 647179) (lf 647179)) (node (lf 62126769446957) (lf 999917873659576328) (lf 62126769446957) (lf 62126769446957)) (lf 14698569923) (lf 3195205)) (node (node (lf 14295670933) (lf 900825485704495168) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 828750302701420570) (lf 12953526453) (lf 12953526453)) (lf 5973352481) (lf 1035927978913873974)) (node (node (lf 8117288054694580748428) (lf 8486529206778466173004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115941660810297348) (lf 107764488208452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584178279) (lf 6641602571436743295004))) (node (node (node (lf 13221798021) (lf 8412634126500250615852) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 134701315325990) (lf 127005875364007) (lf 127005875364007)) (lf 981897982156300426) (lf 3326217)) (node (node (lf 1187857) (lf 1026919678201331764) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 999880490532110348) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 9002984002601856041108) (lf 3178857)) (node (node (lf 14563942551) (lf 8486484164185122619456) (lf 14563942551) (lf 14563942551)) (node (lf 1548445) (lf 7453250307880231714852) (lf 1548445) (lf 1548445)) (lf 15504007331) (lf 918844284206678088)) (node (node (lf 14966579355) (lf 1026937270387376212) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 118759604682840) (lf 125907840311429) (lf 125907840311429)) (lf 140753663525040) (lf 8043600157037493141532))) (node (node (node (lf 1188989885118226438) (lf 9150611975841031946284) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 101166882259080) (lf 134704670638160) (lf 101166882259080) (lf 101166882259080)) (lf 1062970472097464516) (lf 3293461)) (node (node (lf 792721505079361672) (lf 8855337975369133785142) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557179428) (lf 999892585160196108) (lf 3557179428) (lf 3557179428)) (lf 8120901717) (lf 981870486713761803)) (node (node (lf 972878685320429704) (lf 918844282260521032) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 141300197630113) (lf 891813892429758502) (lf 141300197630113) (lf 141300197630113)) (lf 57731273252903) (lf 1117004866834595916)) (node (node (lf 864779649745649808) (lf 1080983764853407834) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486189767) (lf 118754235842640) (lf 127007486189767) (lf 127007486189767)) (lf 1728691) (lf 8412634117704157593628))))) (node (node (node (node (node (lf 286725) (lf 8412670146501176623132) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 9150621013826612281444) (lf 11208532131) (lf 11208532131)) (lf 1035941177416278150) (lf 2007221)) (node (node (lf 106507) (lf 7379517383576880857140) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 7305577260705321746440) (lf 11611234467) (lf 11611234467)) (lf 1062970472097415308) (lf 3277079)) (node (node (lf 10134659219) (lf 8486421108292781178934) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 101164465848332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16711885001) (lf 1080949679992307723)) (node (node (lf 85232590831888008332066826) (lf 8486457146985404858440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027619828400288) (lf 101166210678822) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 135255434215590) (lf 1117009264881107028))) (node (node (node (lf 1597575) (lf 9150666010240467468316) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1103489669972656136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57730333745221) (lf 2105581)) (node (node (lf 95118293049477) (lf 7527172400960118521908) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 882780299124572168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7583965257) (lf 3244331)) (node (node (lf 10182981059645083369476) (lf 9150611981338590085174) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986675685179542) (lf 909808493958610964) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 14832853197) (lf 1035926877187244043)) (node (node (lf 17594132414476) (lf 9150666034429723279432) (lf 17594132414476) (lf 17594132414476)) (node (lf 1613893) (lf 122057199845418) (lf 1613893) (lf 1613893)) (lf 13282196226605860044872) (lf 1117019159478976519))) (node (node (node (lf 2483200005) (lf 7527136367765052981292) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 134700912476192) (lf 125906229436549) (lf 125906229436549)) (lf 1663051) (lf 3195139)) (node (node (lf 1433745) (lf 8412670159695316156468) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 5903624713299868942348) (lf 132503030849709) (lf 132503030849709)) (lf 48933972254741) (lf 3260743)) (node (node (lf 1237015) (lf 8412634137495366893632) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 7453250302382673575962) (lf 16711688377) (lf 16711688377)) (lf 5906235424) (lf 954868679756480523)) (node (node (lf 1302559) (lf 8855473095452583051340) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 972886383511928902) (lf 117111747289283) (lf 117111747289283)) (lf 876623) (lf 774704904928591900))) (node (node (node (lf 319495) (lf 8043735273822407524396) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 134701986414640) (lf 12416589991) (lf 12416589991)) (lf 44535388921869) (lf 3293453)) (node (node (lf 2214731785) (lf 1080962874132480052) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 828747003226963980) (lf 12282405043) (lf 12282405043)) (lf 5570617367) (lf 3309935)) (node (node (lf 14563942549) (lf 8855464081656258527296) (lf 14563942549) (lf 14563942549)) (node (lf 12685058205) (lf 122058140057636) (lf 12685058205) (lf 12685058205)) (lf 57181383442468) (lf 1026930672914726923)) (node (node (lf 4362346527) (lf 9150621005030519259220) (lf 4362346527) (lf 4362346527)) (node (lf 8412670170696942895236) (lf 972885277557784644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 679987) (lf 7822284264148849655836)))) (node (node (node (node (lf 548875) (lf 9150539909450900865052) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 1117019159479009382) (lf 11476983971) (lf 11476983971)) (lf 48933166964805) (lf 136356019617974)) (node (node (lf 1155211) (lf 8486322028001467220020) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 675614716265152520) (lf 26941055131661) (lf 26941055131661)) (lf 663631) (lf 3277083)) (node (node (lf 10403111059) (lf 8043735279319965663286) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 972854491232206860) (lf 1499191) (lf 1499191)) (lf 6107578442) (lf 954857684640038923)) (node (node (lf 10537361555) (lf 981894677043822664) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 999907980068044838) (lf 5033730115) (lf 5033730115)) (lf 1108012517094375590) (lf 1080983764853276683))) (node (node (node (lf 1335443) (lf 8412526040109193527340) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 1103500665089097736) (lf 99517413499043) (lf 99517413499043)) (lf 48933703852041) (lf 2007261)) (node (node (lf 6346382602072256233604) (lf 8486403092794760036404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 891787498379329544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6107603027) (lf 3211569)) (node (node (lf 99516339626131) (lf 1080963973644107830) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 828753600967917590) (lf 12953526455) (lf 12953526455)) (lf 14832738461) (lf 1080962874132037643)) (node (node (lf 88521223397517) (lf 954875278302806092) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 972874282441506864) (lf 55530505183301) (lf 55530505183301)) (lf 16175177957) (lf 136347495776263))) (node (node (node (lf 10000343173) (lf 8855301941074556616748) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368157466630) (lf 134701180911652) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 99740291233317385788735498) (lf 3293443)) (node (node (lf 1302663) (lf 9150539922645040398388) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 6493920523659648335884) (lf 16174686381) (lf 16174686381)) (lf 48384216432660) (lf 3195211)) (node (node (lf 12282224791) (lf 9150503900445091135552) (lf 12282224791) (lf 12282224791)) (node (lf 12617924762) (lf 828753601639006240) (lf 12617924762) (lf 12617924762)) (lf 6778806307) (lf 1035933474257109003)) (node (node (lf 2080595991) (lf 9150666036628746534988) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 972888582535184458) (lf 125907840344261) (lf 125907840344261)) (lf 7584161841) (lf 7822230220953321111580))) (node (node (node (lf 1368199) (lf 9150539918246993887276) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 16443490488) (lf 11879620745) (lf 11879620745)) (lf 43985633099788) (lf 3244303)) (node (node (lf 5436088337) (lf 8043645207327418089526) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 828750301761896460) (lf 1499315) (lf 1499315)) (lf 1777753) (lf 3219847)) (node (node (lf 14563942537) (lf 9150620994035402981440) (lf 14563942537) (lf 14563942537)) (node (lf 450591) (lf 972867685371740196) (lf 450591) (lf 450591)) (lf 1099008066820260004) (lf 1117002666804314119)) (node (node (lf 4362346513) (lf 8486529214475047567450) (lf 4362346513) (lf 4362346513)) (node (lf 4899528771) (lf 122058944872516) (lf 4899528771) (lf 4899528771)) (lf 2007251) (lf 8855301932278463594524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529180390187106332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1103463281693196296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 57729796874311) (lf 991320)) (node (node (lf 1155085) (lf 7379562419573154644020) (lf 1155085) (lf 1155085)) (node (lf 26391299309580) (lf 828753600028393480) (lf 26391299309580) (lf 26391299309580)) (lf 13893198023) (lf 3309861)) (node (node (lf 14161240211) (lf 8412697182392592056374) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 828747003763834900) (lf 101717107957911) (lf 101717107957911)) (lf 121510733373595) (lf 1080958476085461003)) (node (node (lf 14698111123) (lf 1026930673317609544) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 91266445082662) (lf 14161584323) (lf 14161584323)) (lf 66528037642343) (lf 1117012563684425818))) (node (node (node (lf 1089541) (lf 7379517379178834346028) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 134699570298892) (lf 11611185285) (lf 11611185285)) (lf 110514274869385) (lf 1810621)) (node (node (lf 7527046286980775231620) (lf 7822338320538517733428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 972852292208951304) (lf 11745452199) (lf 11745452199)) (lf 14698586323) (lf 3277119)) (node (node (lf 14295474325) (lf 8043681241621995257920) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 891795196571336726) (lf 16711622839) (lf 16711622839)) (lf 122610177917086) (lf 900819990092513334)) (node (node (lf 103914386137229) (lf 981896876067078220) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042021381) (lf 122057602695216) (lf 55531042021381) (lf 55531042021381)) (lf 15906676909) (lf 1117024657037197319))) (node (node (node (lf 13221601413) (lf 900814490588217388) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 134702523793446) (lf 15503581351) (lf 15503581351)) (lf 120410416439491) (lf 3211529)) (node (node (lf 1695903) (lf 8855419039062914973748) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 7453151215494289850380) (lf 16174817457) (lf 16174817457)) (lf 121510330671253) (lf 3244369)) (node (node (lf 14563860629) (lf 8855392024062220468288) (lf 14563860629) (lf 14563860629)) (node (lf 1581245) (lf 87967910199328) (lf 1581245) (lf 1581245)) (lf 15369789635) (lf 1116998269764829248)) (node (node (lf 10805829783) (lf 8855419056655101018196) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 14899675216) (lf 125907571875973) (lf 125907571875973)) (lf 17181843692) (lf 9150395794262824747036))) (node (node (node (lf 9740205138888510980100) (lf 9150566939844758159404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 134703328591940) (lf 96768164659336) (lf 96768164659336)) (lf 130305886871749) (lf 3178773)) (node (node (lf 11879456909) (lf 8412616117599299239990) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 828753600296828940) (lf 1466515) (lf 1466515)) (lf 729161) (lf 864776894657298443)) (node (node (lf 972865490509791368) (lf 7822338331533634011208) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362469408) (lf 828755801064947750) (lf 4362469408) (lf 4362469408)) (lf 1892455) (lf 112157300195339)) (node (node (lf 10805813393) (lf 1035947768177016922) (lf 10805813393) (lf 10805813393)) (node (lf 6912860231) (lf 122059079090246) (lf 6912860231) (lf 6912860231)) (lf 2023603) (lf 8486403079600620503068)))) (node (node (node (node (lf 1597573) (lf 1035913683316555804) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1103473177297993736) (lf 55528894341157) (lf 55528894341157)) (lf 57729259986953) (lf 9445854497302812229816)) (node (node (lf 81000833945388945089052676) (lf 8486367063997741006900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 101164197216264) (lf 97318390292621) (lf 97318390292621)) (lf 7583965263) (lf 3260711)) (node (node (lf 29139004465157) (lf 9150566945342316298294) (lf 29139004465157) (lf 29139004465157)) (node (lf 828762948696850582) (lf 101165002522644) (lf 828762948696850582) (lf 828762948696850582)) (lf 999920078253867162) (lf 864790088797028363)) (node (node (lf 18143888236557) (lf 8855473093253559795784) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 7453367404769078444074) (lf 15235342531) (lf 15235342531)) (lf 62129454227529) (lf 1117018059967332363))) (node (node (node (lf 4630585349) (lf 819749697295401004) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 134705073799190) (lf 15369281669) (lf 15369281669)) (lf 110514207752328) (lf 17248952513)) (node (node (lf 9961593097067841011718) (lf 918833287144243252) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 62126769446929) (lf 972852293282758664) (lf 62126769446929) (lf 62126769446929)) (lf 14698569875) (lf 3227973)) (node (node (lf 99516339626117) (lf 8855337980866691924032) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 7969732114849716273178) (lf 1515701) (lf 1515701)) (lf 720976) (lf 1080963973643681803)) (node (node (lf 8117414157133615939732) (lf 1026932872340865100) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115943860034904068) (lf 972885284000301124) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 925803) (lf 7527046286976412385308))) (node (node (node (lf 7231862348606289805445) (lf 8486421102795223040044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1103500667370799146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 981896882577490058) (lf 3178765)) (node (node (lf 1140957193) (lf 9150611980239078457396) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 666609717644263436) (lf 1466419) (lf 1466419)) (lf 9003002017000365523092) (lf 3228009)) (node (node (lf 12416376969) (lf 981890278997311552) (lf 12416376969) (lf 12416376969)) (node (lf 12953559221) (lf 999892586770808868) (lf 12953559221) (lf 12953559221)) (lf 1876069) (lf 954873081225707592)) (node (node (lf 14966579351) (lf 8855464092651374805076) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 14899675240) (lf 125908377182341) (lf 125908377182341)) (lf 17181843632) (lf 8412535038512355262492))) (node (node (node (lf 1122437) (lf 9150620983040286703660) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 16442523728) (lf 1400875) (lf 1400875)) (lf 990904631520952460) (lf 3326229)) (node (node (lf 1204243) (lf 9150485880549023481910) (lf 1204243) (lf 1204243)) (node (lf 3557179412) (lf 7453277316283856453644) (lf 3557179412) (lf 3557179412)) (lf 8120901705) (lf 1026906483658555403)) (node (node (lf 972878685320413320) (lf 8855355999663247949896) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 869298094524989600) (lf 909828290939273254) (lf 869298094524989600) (lf 869298094524989600)) (lf 6912794663) (lf 1117004865827602443)) (node (node (lf 1335331) (lf 1117012562409242714) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 14899019856) (lf 127007486173379) (lf 127007486173379)) (lf 1108019663920054450) (lf 8486421093999130017820))))) (node (node (node (node (node (lf 548869) (lf 8486457122796149047324) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1080989262411546724) (lf 11476967587) (lf 11476967587)) (lf 1035941177349128326) (lf 16712130791)) (node (node (lf 221195) (lf 7527091336166825705524) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 666607517010395144) (lf 783720904639398026) (lf 783720904639398026)) (lf 1695823) (lf 3293463)) (node (node (lf 10403094675) (lf 918834386655871030) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 7969903243938975268876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136354006204616) (lf 1116978478555529244)) (node (node (lf 10404368998033136959498) (lf 954873079279550536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9445602263833815416992) (lf 882796791798988838) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 127008761233574) (lf 1117009263874179083))) (node (node (node (lf 1204363) (lf 7084360466799689891884) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 1103490769484300296) (lf 11611185315) (lf 11611185315)) (lf 48933166948361) (lf 2105565)) (node (node (lf 112710479093893) (lf 7822320306140008218676) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 7969876220142187741192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 101553901283135817486237712) (lf 3260715)) (node (node (lf 10537312403) (lf 1035927976967716918) (lf 10537312403) (lf 10537312403)) (node (lf 1107986125593821334) (lf 81370840432660) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832853149) (lf 98965107064884)) (node (node (lf 15944663597068) (lf 8043735291414593568844) (lf 15944663597068) (lf 15944663597068)) (node (lf 55530505150531) (lf 101166881570864) (lf 55530505150531) (lf 55530505150531)) (lf 7181459531) (lf 1117019159478976523))) (node (node (node (lf 4630683653) (lf 7822284272944942678060) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1103500666699710496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 58829979623499) (lf 3227907)) (node (node (lf 1695889) (lf 8486457135990288580660) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 6051198665889813790732) (lf 16174686383) (lf 16174686383)) (lf 48384216547396) (lf 3293511)) (node (node (lf 3691241495) (lf 8486421113790339317824) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 765696604417376282) (lf 16711688377) (lf 16711688377)) (lf 1859683) (lf 981890281211904064)) (node (node (lf 2214846491) (lf 9150621000632472748108) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 122059079745606) (lf 125907840311491) (lf 125907840311491)) (lf 1648379043383132238) (lf 9150359765465805717532))) (node (node (node (lf 581639) (lf 8412670155297269645356) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 134703329247300) (lf 11879637129) (lf 11879637129)) (lf 42336231399437) (lf 3326221)) (node (node (lf 3288473609) (lf 1116991671688314932) (lf 3288473609) (lf 3288473609)) (node (lf 1482931) (lf 7305604284502109274124) (lf 1482931) (lf 1482931)) (lf 5906251846) (lf 3342703)) (node (node (lf 14563844233) (lf 9150611986836148224064) (lf 14563844233) (lf 14563844233)) (node (lf 12684992669) (lf 101166076461092) (lf 12684992669) (lf 12684992669)) (lf 55531914428452) (lf 1035937874518523976)) (node (node (lf 35736342732817) (lf 1080980466318524500) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670172895966150788) (lf 122058944675908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6577340466) (lf 8043645193033766928412)))) (node (node (node (node (lf 286739) (lf 981870487788011548) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 9150666050922397696102) (lf 12013854883) (lf 12013854883)) (lf 57729259987013) (lf 2039929)) (node (node (lf 1269899) (lf 819754095341912116) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 999881589775319048) (lf 24741897609229) (lf 24741897609229)) (lf 5302214727) (lf 3293467)) (node (node (lf 12013723795) (lf 954863183674900534) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 122055186579468) (lf 30239992635415) (lf 30239992635415)) (lf 6107578394) (lf 1026915279751708683)) (node (node (lf 120407060603027) (lf 8855419050058031251528) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 891803992664358950) (lf 5033746499) (lf 5033746499)) (lf 62129454243941) (lf 1117012562409111559))) (node (node (node (lf 1597587) (lf 8486313016404165951532) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 134705073684488) (lf 125905692565667) (lf 125905692565667)) (lf 57729796874249) (lf 2007229)) (node (node (lf 7526974222789667537028) (lf 900818888634728500) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 7969885227341442498568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5704933443) (lf 3244337)) (node (node (lf 117108525670547) (lf 1116992771199942710) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 101165136740374) (lf 12953526455) (lf 12953526455)) (lf 14967062734) (lf 1116991672695062580)) (node (node (lf 121506840682651) (lf 8855392030659290234956) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 122057602498608) (lf 55531042054213) (lf 55531042054213)) (lf 16175177933) (lf 136348502524010))) (node (node (node (lf 13221568645) (lf 9150449846254446313516) (lf 13221568645) (lf 13221568645)) (node (lf 1324114369164140550) (lf 134705073913892) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 113813212455107) (lf 3318163)) (node (node (lf 1433735) (lf 8412697181293080428596) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 828743704692031500) (lf 106114751766673) (lf 106114751766673)) (lf 119311307530437) (lf 3244363)) (node (node (lf 819742003734659206) (lf 8043735284817523802176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12617859226) (lf 101165807829024) (lf 12617859226) (lf 12617859226)) (lf 7181492323) (lf 105560230330379)) (node (node (lf 253979) (lf 8412697198885266473044) (lf 253979) (lf 253979)) (node (lf 112713432342661) (lf 122059348181066) (lf 112713432342661) (lf 112713432342661)) (lf 7583965233) (lf 8412526031313100505116))) (node (node (node (lf 1630343) (lf 8486484153190006341676) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 16443179112) (lf 12416491657) (lf 12416491657)) (lf 42336164282380) (lf 3260687)) (node (node (lf 5436219409) (lf 9150449851752004452406) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 7453205258689818394636) (lf 12282388643) (lf 12282388643)) (lf 729173) (lf 774704900767711243)) (node (node (lf 14564139169) (lf 1080969471202246720) (lf 14564139169) (lf 14564139169)) (node (lf 174826644226078) (lf 122056797192228) (lf 174826644226078) (lf 174826644226078)) (lf 1099004218327990436) (lf 1117002667811340360)) (node (node (lf 10625612834976808796176) (lf 1026940568922259546) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5302198343) (lf 972886377069412422) (lf 5302198343) (lf 5302198343)) (lf 2007219) (lf 9150449837458353291292)))) (node (node (node (node (lf 1106053) (lf 1026906484061798428) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1103464381204840456) (lf 1351717) (lf 1351717)) (lf 44535120453641) (lf 8121024600)) (node (node (lf 42333143932933) (lf 7527136372163099492404) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741830492172) (lf 7453250292487068925960) (lf 24741830492172) (lf 24741830492172)) (lf 14966972619) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 8486484158687564480566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 828750302298767380) (lf 101717107859607) (lf 101717107859607)) (lf 122610245001371) (lf 1116987273641295879)) (node (node (lf 8043492070650799079562) (lf 8855464086054305038408) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 122056931606566) (lf 15235326147) (lf 15235326147)) (lf 62129454243913) (lf 1035953265466703883))) (node (node (node (lf 872488965) (lf 7527091331768779194412) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1103500665357533196) (lf 15369347237) (lf 15369347237)) (lf 119310502125705) (lf 1153055660864929980)) (node (node (lf 139275) (lf 8043699249423435006004) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 122054918144008) (lf 1450033) (lf 1450033)) (lf 14295916739) (lf 3350935)) (node (node (lf 12147925125) (lf 8412616123096857378880) (lf 12147925125) (lf 12147925125)) (node (lf 16711622839) (lf 972859988790345750) (lf 16711622839) (lf 16711622839)) (lf 14966964382) (lf 981884783385329718)) (node (node (lf 121506572181645) (lf 8855419052257054507084) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 891820490707484740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 1117024657037197323))) (node (node (node (lf 11074183301) (lf 9150485875051465343020) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 134701315129382) (lf 15503646887) (lf 15503646887)) (lf 8043708269824413548682) (lf 3227913)) (node (node (lf 1695919) (lf 9150566944242804670516) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 666609716033650700) (lf 16174686353) (lf 16174686353)) (lf 9003002018649834406084) (lf 3342673)) (node (node (lf 10805764233) (lf 9150539929242110165056) (lf 10805764233) (lf 10805764233)) (node (lf 1548469) (lf 122056528953376) (lf 1548469) (lf 1548469)) (lf 15369789603) (lf 1116998268757737483)) (node (node (lf 14966595743) (lf 9150566961834990714964) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 12348883024) (lf 125908377247941) (lf 125908377247941)) (lf 140753663525040) (lf 7379517370382741323804))) (node (node (node (lf 9740205138888510980100) (lf 8486529189186280128556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 134703462613062) (lf 101166211170440) (lf 101166211170440)) (lf 112713566560397) (lf 3195157)) (node (node (lf 10805715081) (lf 8486403093894271664182) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7453232280287582666764) (lf 1482805) (lf 1482805)) (lf 991321) (lf 900805696441352220)) (node (node (lf 972878685320429716) (lf 8043699260418551283784) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557105825) (lf 828759099599880230) (lf 106115557105825) (lf 106115557105825)) (lf 7047274567) (lf 1080976068271767563)) (node (node (lf 12953329821) (lf 8855473103149164445786) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 122059347329098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859795) (lf 900805694495195164)))) (node (node (node (node (lf 1138823) (lf 9150620974244193681436) (lf 1138823) (lf 1138823)) (node (lf 55528357404677) (lf 1103475376321282056) (lf 55528357404677) (lf 55528357404677)) (lf 48933703852101) (lf 1121531563521802424)) (node (node (lf 81000834017446539126980612) (lf 864790091615698996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 122058139828232) (lf 95119232770189) (lf 95119232770189)) (lf 5436448841) (lf 3309863)) (node (node (lf 46732801187861) (lf 8486529194683838267446) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277862) (lf 122058139926548) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 999920078253801626) (lf 900818890580885556)) (node (node (lf 15944730714125) (lf 9150620998433449492552) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 909820588586516522) (lf 14161633475) (lf 14161633475)) (lf 66527500738633) (lf 1117018061242564708))) (node (node (node (lf 1409392645) (lf 8855256905078282829868) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1103492969715548186) (lf 99517413499013) (lf 99517413499013)) (lf 972888033719779464) (lf 141303889133760)) (node (node (lf 1187979) (lf 8855355988668131672116) (lf 1187979) (lf 1187979)) (node (lf 1369129474381414416) (lf 122054918340616) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 981901281160872082) (lf 3342661)) (node (node (lf 117108525670533) (lf 9150485886046581620800) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 828753601236353050) (lf 16711622837) (lf 16711622837)) (lf 720928) (lf 1116992772206690358)) (node (node (lf 8117414157133615939724) (lf 8855464088253328293964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342723) (lf 122058945527876) (lf 112713432342723) (lf 112713432342723)) (lf 925799) (lf 7822194192156302082076))) (node (node (node (lf 1105927) (lf 918828889097732140) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 134702523875376) (lf 11879637157) (lf 11879637157)) (lf 981897982089117834) (lf 3195149)) (node (node (lf 2214731789) (lf 1035926877456089140) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 7969669056758351577100) (lf 3691421747) (lf 3691421747)) (lf 9003002018649834291348) (lf 3309929)) (node (node (lf 14563860617) (lf 8855419045659984740416) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 909828290805055524) (lf 12953559213) (lf 12953559213)) (lf 55531981545509) (lf 981894678989979720)) (node (node (lf 999887088878043286) (lf 9150611997831264501844) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670172896167502018) (lf 891820483728162884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140753663525040) (lf 819740901202378780))) (node (node (node (lf 1187977) (lf 1080958476085968940) (lf 1187977) (lf 1187977)) (node (lf 1342096881098178570) (lf 134705074339928) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 1062962225558880396) (lf 3162391)) (node (node (lf 1543675923) (lf 7822338321638029361206) (lf 1543675923) (lf 1543675923)) (node (lf 29140413874196) (lf 7969786150348663422988) (lf 29140413874196) (lf 29140413874196)) (lf 136903762026697) (lf 1035913683047514123)) (node (node (lf 1269787) (lf 9150503904843137646664) (lf 1269787) (lf 1269787)) (node (lf 1153027620096901296) (lf 101166210482214) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 127008828350631) (lf 981901273039798283)) (node (node (lf 2617548835) (lf 9150666044325327929434) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 122060287049816) (lf 927851487757353094) (lf 927851487757353094)) (lf 2040053) (lf 918820093004709916))))))
set_option maxRecDepth 524288 in
private def p24067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b218ec31d0bea0c92647cc8f07ed32260428c88992702146614c6b80ca31aa371c0650dc530a606f8c929807022c65a464380ce190a226c08b08991bb627b8c028dd7072466746e9891632ca373c42d185101e6030807880eb018403a4183810e060a125c0650495027e042809e830b021c0c24187810e061a1fbc06707ed026e042809a8897022c225424f80ca093a0a4c063029111260458448813b021404e46e5894211aa140c0890501191e37486468dbb1ba436e46938dd21a4a33cc6e90cf11b863758cac8c831bac32046cb8dd61b2a35bc6b70dcd1b7e35b86e08daf1adc36b46bf8d6e1afa36cc6d90dc91aee36c86de8d2b1b6434a46458dda1912326c6ed0d75005632680148c97192c00a46478c8e0052322c64500291906320801480e703940308072989314ac6244c99838e326230cc6070c31312e1ab8c4a98870d5c6214c3b812230ea60dc5ff183518862ff862088af024c22b40b5811a02d2058c08d016115b6300856c860f181418343098c0a0c2222cc09308b11176049845c84bb01b412e428781220a1a26cc60309b110060378400829f01ac0a740af811a02ba056c08d015902ce04680b28ad718042b545738c0215ca2b7c6010add15c6300857089bf180c26f44db8c06136a26bc60309ad137630184dc860b1814182430b8c0a0c2a181c6050605186e2ff861a8c3f17fc30f461d8bfe18720cbc08f032d100e0378402880b01bc2024c258c0e3142610c6051849301e1cc8c2083df01b4603407383de01ca64cc0870202066c0c146ad8c7e18da0ddc0e7193106e60dd863503710e1604481cf070a060a351c6ad0d451a9e2db847a880f01bc2034385870a0a02346c1d70a6d0e16353868c86fb0e14314837c8da31adc36846898dd61a2234fc01519461a7a667c0ff0291333601783e69997041c0194c9b8296045a633cc9b050102f605e85cf18cd142e28585e6999312642c6424d80ca0932337c66f0179331e03283110dc533162598c0c998731fc04f4cc18b9e129a65fc6c10ca532f603080728dc71b8c05e46cd8dda1b32334c0910562036222dc09308b501de03080bd0cd21bac3298077000a31aa65dc2d301b1117e049845e997301b415980d8996f169c2f34cb581ce123c6574cb380c2105c1fb4cb18da6129a339c673017911362d4844c995f1074324c0610c9132b633480bc98cf319c1614c6b98d60932343c3110d0d322e0308c8a9957195c357407b80c201ea645c03b00e5320e0308c7c98eb0dcc161468780c21a1c36c869f0496003c0028c748d0f018432c868719151b8e641824e8d6b1b8c35a469d802a02f434e86448d531b6435446bd8dd21af263fcc7f017919ae33580bc8d230f0c60941ef8d2207ba654c6570cc1329e259850e84ff022413f46a78dc61a9a64bc6d70d6e199a332c6a90db21992150c08d01ea0a8464b4ca58d520054651c6d90c99319605e8c6500e919c633880bc99430ccc18f4c9f86860dfa33bc6770dda195264ec4ad0bcd1b0e07886c2993702f434e86a28d431bac350469b8dd21a6a348c6910caf1ba432b4c9980ca3262642c9690b7e321264cc03900e5197e376865e98d331a41604c9780a602b264ac6ed0d45320e641869a991b01946464c93838e067405e809d18ff19a4375865c8d93038414882c08d87023402580ac8d2f1f0c3e8821d10291946025804d0381193e36480bd0ca219ca321c6970d3e190c32786530d8e31fa336c66d0179192605e86690cda190c32486530d8631fe63f807699231ba43614c8f8d3e1b643634c8d84060932645c07300060522644c09b057e321e32f86ad8dda1ab2640cc8101791a0e3748682990b25bc2e1896a99071ba43364c818cde309c0a446b18c9e1ac263fc00707ed19fe375867e98fb01cc05e8c6598ca194a63dc6e30d1931c6638869698f31bac34b468b8dda1a2a63bc4970a711b0637586c08d3b1bb433546858d0a1b8c34e4c75829201cc639c67f18e31bac3294c6f8dda19da60fc093183d31b6327869e98d71a7c05e864f0ce131a605e8c678d5631963758668985b08ec6164c6385aa177a630c4fd18bf16843084c5d8c060f2c29484d68c3317fc27f861885f3046410b82f898ab181462a4c5b89ee185262cc4ab0991315e1f884e698ab0b941824c538c1217fc31d83310c3931462ff86390c31313e2ff83370c3d31361ad8133189717fc1738341060931260fa81350379311e1ab833d1885311604084409887180c173813b0609310631d8c3f8bfe0d1430e4c3d8bfe186216cc34d069e0bcc14342c985b20b2406c4c3b856a0a1a61cc5290b660f5c23d4c378c0215ac31884d6986b13c4619c4ab098d0826104820706a130c624c8c1c8a670e642994c2f812612541cc845e985b181419c835d06052abe6168ab5082a2aba616cc29157210645564c2b8186031c2984c298856104c55943ff80de0ffa613c6e30d0930961ab82e70605308e06580d10065082e104820b0bf93086037849507fd307e24b845e983b075c29846218c76188260dc6070c3d306606080cd03f5305e2ff8620982b034c0fd45338126125422b452f8a6603542974c13848a08c40194c118a5a0d9c31b4c0f8a5a18da606c4470a19302e2238512981312dc25c8032980f083415a825c980b12cc2864c0389ea24fa600c2bb0525) (q (ReplayFast.packedGroup 6 0x1bc0348a9b082a2a823a5c06f00d22a2420a8a848e87004c0028cbe8e7701bc035806915221054545461d8e96187439acb970e7518763b3861d0692333c5ee873506d21d0a5eec5050c391d9e1a2863b0c3a1d2c30d8607172e1cec3b38bdd1b151cd6282873497bb01b45ee8b828ecf14143b34c198b5a15aa5fac64d0ca92ac60f0853e951f18241988dbe8e7701bc034873b17ea10bc558473b882e105455f461d8c3a0d245cb8bd88c3b1d2c035806906922f1c5cb817b02f213bc39d861d0c76306409a8a8f085a1d725e3c06f00d211025c6c38b1a052cc665582c0957719341db4a8f80de01ac0348abb151e138c558474b869237e45cb8b308e7718243038621171a1d2c39d4b3180d601bc5ec8bc709c62cc25eec57b17b92e5e06880cd0a6d2e36037806d1bf62e5c2bb8b8c9bf715f42bc8bf48e970da43a54df989da14f26c5c06f178d333e036806b0c120bb419147a786ce1e9a63dc5270c6d1b56037806d0d9f154c2c446438c860932354c2ed0d1f0d641a6466383fe093222bcccf0da900ae00e8025005600c460484da851b12242318449076e1af436741838726115a001c28d0cc6060c001800f1b15198e3478c7b0d52198c13f80050135303e1ad8c0e9bef0e842fe45338a2e14ca6fac2b3053a37ce10682868bb317642eec6250bb937c6088814e9bdf0d546204ded86aa18da6f5c5e305fd37a62a585629bcf0eb42cf85629bcb166c30944c38bc2130c2b34de38c6618c40df81bd00a202c26f0c5530ad5377e2c98ddd8a92158a6edc56d0ad6016c6af4dd986ce16dc05582aa87ab0f0c1ea8032999b00646664dd78c0e36fa6eac11905fd090604680910b6a09041564dd38c76140c30e4cf799ee01d26e8c4fd0c29373e040827a9b9b08741494dcb8a9e179a6e4c093011e149c28f4dc78c0e186a6e2c38f0d39370e1a18dbe9b83128429e4dbf8c76186a6dec2b7053136ee1d884c6962f14b42404b15962e2c540ce8ace9b730b7c17e4db7823207026dac093011a12026d9c54b0ac936c6049808f0a4636b26d7c11905f936b625a85209a0b123c6824dab895a30326d4c1f70701369e63981489b4b015405842118422084c2fe4da3826e0c2a6d0c0f91b3f075c06c4d9d8b2615a26cdc59f0b3626726ccc5950b3216444cb4d97895a143a6cac59b0ad1364e2a585669b2303cc56b4d8f806e3636232809c9b170a3404d866504fd36260e68103030535e607185cf008235e266ac04719a919de21384c50cee01d26c3c0ff02062b0a33bc6770245361632286549b07016c0194d8184020a3c13f4d7f8ab235f630585fc8d470afc351827e9af7124c2bb83f69af31194148809f190e0b026bbc5cf058535c60ec810d029d35be24a8d6e9adb02642384d4d84fa0d2a151c2a301ea02c2620c2ed06951e9e29680ab03851e5e231853c8f1712ac27784c88f0715242b24769868a18823a6c13306091c9611983028dff18ec31b43418682316c3d384ed0a0614143c18769095630d46b8853c8683021c04287970dfe069c08c808b068214443c18d5d0f150d063cb86ff18b61e9c04380851a2e069c3a68119023e310439285f5068235323cbc08b010e1e5c6b64d7589ae35ce2fb856a9ae313b462d87a709ce102c28287688f47021c04585108f4312d426b479786b6149c62d87a70bfe1e843d186390f2e18da620cc5b0f4e345c620874c9adf0e642004d6d8a221e2a6b5c6390c6d35a604280891acf087414b4d658bc6159a6b1c5ad0bbd0fa6045808508dd0f7e1ef801d07d1358602a84771abf0e4c1f04d5d8a4612d426c4d5b85ce0d426acc4b509b934ae04280891a55355e05584849aab06440e04c638c7a318a6a9c4fb0c2935462fb856d0ad6016c1ca83e09a9f08ac0194d4d86ba0c126a5c3d70ae11e862de87a09a93149c6a24d47874a135a6a2c1910a3930de1e88c369a870b7417e4d418aae00ca69fc6330c52175269ec081088534ee31e82d5070d34e609f84dc9a6f155c2aa80329a6b12d428d4cbb858a32ea699c3590c6d34c627686149a5f13b4696c13509b134ae15d82949a53047c0d34d2784760c0a692c343070d348e0b481bc9a43166c3084d1f840e0a1a68cc08b010a346268ec3391841346e04580891a213466250846c9a2f021c0428d1583d60692689c1e107011e5e04580890b5a1e5c3d08d118a9616aa687c66d00160932686c6330c6a11ea685c5250a4134261c8843307fd341e02a80ae9a0b0e3c20e8cbe9a0700f42088cbf87ee32fc03a4d01809602ba67fc5cb0aee171a67ec62103f5082e2fe820b00661554123407386e6072c0394cfb83a20c440a44cf98a5618da1cec39d073617f2633c08918cd33de638824c99eb32b41f0437786f60ddc31b4cf38be2186a678c2e5060533be01b842308d201d4654cca9013933b6284818699d7073c0c14ce9820a053a673c05b07c1339665683e499c712642034ce18932101266fc6790cc133761c88cdb89320ffa66cc4690139335e1c883fe99631b846584cd5898a048a192c2890649334e1c8840699a3199404d4ccf8cae01d2154c38b07ed0a961548633054932d665a86609987195c03d4cb58cae32f2659c39107c932b61cb83950bf91a9616f82fa8d2718e460b422384461a4c3524c8981c201041488c8899470eac26343258332) (ReplayFast.packedGroup 6 0x2b9c1a042d78afa190a07bc721179e005c05b872908c20b5c3cd87150e1603d405b879b011602245d080c50ece0a1c10380f68e1b1784289470b816e1e6c394808b01122e8423080b100361d9c14382b108c202c4025805304e90b5e3908bcf002e02dc39484610c621c2c06380f108b61164018801d07260e7c1cc851d0f3602ec05a81b109ba1c5439085ad048e0b5a385c0b70e52118431882a31b4a02c400d801d0096014c0dd845901ae125414382d70e29177631986310b0f06441f4c51d0bf60d4216bc729011216b41f48b5d087a0b5c3b283ab0f010b5e10e870c85471e6c05bc085011202da0ddc01d00a2356422e40bb818a031c143803108b1005e5e78721010a022400b80b78f561c4c2d68d670f31005e3908bcf010a022463f80b70176005c10b82970e1d005e043808b01122d140ed808515f216b4394879b08c2020c5ad85dd01ea0a8c5d18b9f1b4a005c0258b9d152e108c2b08765087a0b1c24c80d8817702dc3908bcf18fe1e6c3b380bb018a0a1c10382d701ef16b43198625011602140dd8af10e1603dc13a41bb81e209d205dc721179e1e6c05b8c7f01761764043808501162ba40ed876703760ac458582870af2008c10983410cd212642c3470b8116021457e8aef07060dcc3a4870a81771d9c39484610162006c0258053050e0ac413a40b78e422f3c394879b08c218cc05b800d000202ec043808b010a022424b845908b600c400e839307420e6428b8ae115c62d045a180b101e22d1c549840b00ea194c36083f715cf153c2d54ae1810e02143b38287018a02c41a68ae715c217d42be858d068131fe394879b08c21c5638a85b901160214044829708de16ac10b83a50a8e15ba61dc4991a111c3e3cd87150b5a346c387479b8b6a16c468d879a97f304d426e47138f5616c4389470d87621c325e7c7211a321ca23a4c21d0e911dde1d8846e8ee7064458747298e5216b42d9872d8eea16f43bb47298e521dcc2d7879b0b7a1e62394cd690e5a16dc3944bb185da0c7a5cdc349182d1cb668d87128e53346c3ba472197361cb42d687291a361c825cdc5bd0e512e5e3038b958692186a5c9c6071b852e461ab834a971f1314092474399d205f2321c7430c852e2e1d88d92970f16742cb85a114092dc620b8b20933716fc2de899a96ab22ac4c1811f0fe52d4e4f283b1138d2ce62c7859d0b36267a59ac9991b32264a599c1ff04952c460788d00961f12d428e4af78ab600ca546c63d0bb52a161c6846308911d9e1068c3a80930124210856107711d2e24b8d028e77081412e473580aa02b2373c2df0bcd19fe2be824c8c8b14b40e1409b8342026a02fc06b00d2017c322873b15191916542805f00d6105c20e8b3887db14a426e430f835a02ba02fc05f0e6a01a45cb8ab6844b145c0cb41bb810a022c57b405f950a1d2c01c86e70ece05bc5a980e5061e017c65e8417082201b45c3803901fe102406880cd0ca619543658c6f166a2e4c1f683ef08c211dc2988b910a12112202fc1bb01ca107420b8411007203fc204805f17d22dc465e81ff0caa089423b8bf907da022c32241bb80be06ec20b841d04d62ec20ddc1c901ca06ec329865718f20fc41f78d0e861f105c20e867f1622107420b806d172a085c0728039061d19fe072841d082e00e407f806d00be19fc5ca8b3316e119fe20b80d1019a14dc587430f997a068401c80ff00be194c32a867f18de1bac090830f05f52cce0428b3296a7105c20e8b54966707fc64583ed1b091a56199873e8cf700fc04281c91c1a037c63f42258182009400b83e301622cd42ae82890cf61a541124b23979e16a45cd4a859c1e01bc5918b33150a383a59ac0c1004a005c05783e103322cd2599c16f1665026e148809a96432c84211842917e12d460e886869667383c599806f16a201bc2178b52966b13040914b339c1e0394037806b166a2ccc0e4806b00de2ccc036868717152cd6707806f00d610bc59a8e0f085e01bc0368e11171d384e29284809c23383c0e480e50d0d383e034806f0e6a2ab2706c1a101be0272545c03f01be2a2a705c5f709b9382629483d71c0f35cc26e4aa5882a2a92700c291013d2c865908bde97e716b46f04be382de070a3b3c06917e61d9c5f18a9c8ecf2fcc20b876697e701a40378a9b16472c8c5e14b2783d61512557c65319791b9e0378069155e1b9c5938a8515592c9e20c841b15712abe5578e0115092abe0378069155e2af23a5cb270e962fca702c20318d5380e10e83009c03107420b8bfa97e72fcc542c06f15092fce20b841d08362fea593c74b00de01a45578ab300de01a45578abd00de01a4557841315712a1e1488c688e971d2c5938a8717e601a40b48aa09bff06446fcc2ed06992fce03484151bf12a1e5938a870e952c9e3a5806f02d22c9c5e18be3883a2f5a593c06f082e2c8e2178bc8964310bc5f14a8780de01a40b48a9a950b2a14216842f17e52a165f7843117e11d2e03780690e962a14590842f16451d2e3a58417083a2c9a3a5c0690e962a1a552c40f154937f62a9856c9bf305a454e4c29810e30a26c5c63d1bd9162e2c585f10b0d2a2e0d08a8a9aaf17942734d038a2e14d266fc5b71aad333e0ff8c6a951303440128a88997f0e3c2244bdd895a131a548c21d0ad12a2e04e8cdf02452a262d784588ecf))) (q (ReplayFast.packedGroup 6 0x3afe1668e949d7b170c44e4ebb86b20d2a75cc17f069d3ade1668217054d3ad62e188ba9d6730942768b469d63085c17d4eaf8aa615b42b582430726308c22c4ead897a065428e4eab91b62b9c46c4ea99686132a753cc5b13bd3a8608f8ea09d4b047c751c3b11d4312ac2654e9f8762133274ec61510453a6e0f584ef0a7d36ee2558dba9d330bb46bf4e978732125422c4e95846e0a9a749c2df1d2312cc2f34e8f86d22432746c34f02fe1442745c5ef06953a0e65d8e83045e0a9a743c2cd05553a0e65d803301520aaa740ccbb054e0aac05482270065396604380851a512d5e0618e588ec7181c2c640a38ec6028c29480251c2a0d6414280ab059e074c0498c0917f10b3e0498c0909ae13641c981df825e00ca0e9c0930726134c019818d0381028e05185290c060d6431b8e810c7e2d5c0e982850ec6009470a828301263024294868f05ea00cc1c9844f09ba05940aa816903be0df416780d89d03140c5abc28501261d8c0128e15181214a426b8b5709b1332e3048c4e81470a140498763004a385460487631c2a14a40e98285004a024c66580a302ca056c26e839300660bd408b40a3850a38540128093014600cc17a868e81470a0c29480930726113c26e815502ce077c06c8cbb014603ea70ac52907b202a42424ccb804a14a404984d709b20f645abc393025600ca356c4f51345074e1428763004a024c7418c0903a50dde04984d709b20e4c66541d386ee3a040e985290c060d6435641d386ee1d8c7418359050a009413e8e1516ae074c0fd8e59832e031c017845e96af14a46b58e8302fe0094049844516ae3444743810700660e4c72c84d69d0f1114688817f0a52136472cc4ed0c2a14444f94e15850a14a404983d709ba041c72c803296af14a46b58c5d02fe11147458e151d0e07ac7468511131a167c5ab4e8d8a2227f2743c511101d3a0e00c801d1ca7065c06a845e86ef3a040bf85290ec609f42228a8d1d0603540cb810718ba13741eb847706ee1c34729437781aa065c08384dd074a180c1ac8bcf06ee0abc74382171d163a242b44bcf86862f3a745cc0513dd3a262cd859d13453a1e60289fa9d0714a422f802f0726065c26b84dd03a605a4242829d06f93a0629487631d06117c06a8e81032d3a162ce85689d070e4c73c47638a5212d43b1851c9a7314a41ec8d389d03041c73fc50309b139f62768d469743167c27e86108ec71144229827d012611145ae84b518ba1874294876307ae135c2768ba08edf017c3b747639cf6344402f87629cf7017c3b54e798a06135a62ec50118b92d760ca82850a522d7401980a31cef0f642424e47888a391a73ac0d708bd39ce2228e71980a27f230bc4fb0c2d398673088e69cdf0b7c17f4e6d8bca144a72cc3a10ad500960128e589cd709f46884e699a2227ca733cd5313f939962f282fa9cc70b341574e619a22237272fc1f101b1397612b858a9cb706240df4e5981a2117a72bc18d024e070272ac3a50e41394e68885bd13e1392e2228e248e1b1c342d54d9b8742392a109c2131b3539462ca86109c9f0f346f041d983b204340cb4e4d8bca1322725c3930ad5392671289fc9c8f30144e94e459b7224ba721c17f173938762228e1c9c8315243734e3f8aa638c271ec1eb035138ee7128e398b7e27d271bce2513f52e8e1658ba29c6b27844f3443f810210fa719c5bf103938c630385829c5f208408f89e69c5b22541b48884933b16f42e1899c9c5716f42e189e29c53131c273840b0a79389e0f5853e9c4b12b42864e2386d2223a710c369121d387e08f81a89c3b30144694e1b81de32c23eec3690fb938661b4888a9c2f0b342ec4d6b8bfe35aa70ac51112b9384627d84cc8e871d0c0bd46ff8bfe1bfa465c8c90b7a232a707c2070ae138361d78c349c03266c4d04ddf89de131a6e9c11f0f15366e103856c9b330f3c2424d85823e1322690c4f31a4135de12185709ad30f3421e4d45823e16ac2f182fc9a1f17842634d01904a047c4f54cff83a60362546c2d1151933be1ed848499d3085c1804cdf823e0bf266cc5470b5531fe08f830098eb13e427d899898cf13e427d89a2979f0b2c1be4ba3846e0aba5d0c05f0c2a1dba3aec05f0eb915162528544973f047c5cec1eb034527862df89e09723047c2664b8f859a177a5aec283032603625adc8c51a2223225a3c4c91687179417e4b4191d216f44734b0b8c22228a57ec4ab1b952bee0ee814e95f3073c6334af1808e2e3a577c5910c25026e075809a851b0e341464ae1875a377a552c0ef1aed2a5e2498cfe808301047004a93883a2a92542c5911b351e6e0718cd88f3316bc2ef477381c633ba3b2c0eb18e91136248844c8e9b148c3b9474b89122a123a4c1db0e9508960ed82248e530d943a647218a5a337a375c3471ba517762c787828483018c37541bb85ce2e4207bc363048102ee0578055037502ce2d885af016e02ec06380b30162177400e845c817716c42d780b708b611642ee801d016902de05d870b0161005e07b8085011602dc00b8b088e2b116c22c84b507261372389c45b08b20e7c6a240b7816e03dc00b808501122bea387c2710bb11c2e00d801d05470a1c06b8458816f1c845e782a30ece02dc39484610e1e035c22c83990e151c3e3b3872908c20a1c0188459092a1c2e04580890b16) (q (ReplayFast.packedGroup 6 0xa843f484848fbb0dd43ee82989a8315cc2b683db1a813c4e22282fb0bc60b746a685aa914f02dc29282c90546024c70b8ead041623346e888a685933b6c16447dd83420c02164ce17016e0a8c3ee852508a2024c78984f705913c5e352890e9e27149422880930c2a0b263c282c912ad35a616a837e8fbb35a471387dd09ee27a23eece271e2613b40cc852509ee277c10e8db31b260e9421287dd13153c560f58ef79dee0dd2789c4f710d935a646681eb09ee14fa6a7c4f91c510a8e76d8e17016e0a8c77f80930a4a3ab41058d691aa6208c3fc85c31a9e207a714c4ab1c513bfe1ad85251e1d082e29283cd041615ac1ad81911de717e41a64ec18c160c8a735c2170ad935a66e98e17016e14940498ead0546066410586011b163a6c44a889f0b8622746a7cde1074a30d2361cf051c45082e1e684850ad61b0c2fc8d6900de082a418cdfd0ad61fa61ed8d4e8fbb121436184428f33182c760420b8c020f34242856b0ae617dc2f8805304150a8e6a98831016e149470b87dd0fd239ac78482a30f3139ae29287e9088a39ac29284511db6024c38387ef059318f416447e98fd20d6c1518d6b0c7a259a3f4c7e91dfe206a3eecd53106202dc2928e170fba3c4c78887998fa61f14411821d0c723bcc1d28799090a0adc04a82989e27282440b835b1ad51f766a98831016e149470b84450fba39ac7898f15043a175422286290c72344413e86a518821f8a78ac7c70c72170c5cb87c29e271f5431c85c3172e1f423eec7dd1e230d6c787c1910a3a3c362fd834c8fbb206c78287dc9cd739ac2c342a386b606441514f0b81ea1762784c63d0c7225c2783c21d18fd3c1631c8f029063374c4188d531db6239a768c1e106e920c64188ed10ba93bfe2ff8d8a8593362c2f6851d03260b242eb4ed18c7a18e477f8ed106d2224a418c8310ba93c063058f009e071824780c3350c35328612b8ca09dff354c45148318c7218a4176844510623bd66a68d1096b7167c6f448319aa623723f2c21d05f502de05b858710622d6c40485c3100e3a5c2c58c6304ae1f941b487d896b720c474b8e17088a2d6c43589ad01323b6c4f4846f074a18547738613084a261a773c61509da10ea5adc831016e3a5c70b8ef51dc621a42e189ab0132318c2ea895116b63b9a434c5c310d13bf62e188c69deb20c470b8ef49df3014c05a4ef5888a3a5c77a8ef91dfa3bfc10e8f011b7b02646de4f019db626c277fcedb13bd3bf676d886c9df33b6c4664ef59dea170c77e89a9935202642378ef9074a185430984ed084a10ec4c149a9935226ac10e82fb05be162c12b88fe9dfb170c434858b1072318c423483984ae0da441c4efb81323be610e8dbc9def0adc2ec4ef5905622d446280990a96170c463846f1bce0e94777c8a70bb2162c133843c906302dc2c388311dde3b6c6a9882289e708741d884f310463bce2b385e10a92131c40e84ed184913ce2b385e109e6131a777c0b70b0e20c474b8eef1dc63b6c6a98ef18b86207a777ce17016e161c4188d531dde11147788d431db6206a778cedb10053bbe76d87c69dd3087435247fb8ff608747018615098a364a76fcee30b861f4275ac5f51b85350e1d88d1108de0a3c5c545878a4e0d6c2c34831816e385c6a188311db6354c4e58ee911013a8e2768c589bef0e7c6fb487990be3a8c43c4831888a20c476a8edb1dbe239a6a1c0b71d2e385c75a8d431db63b8c6a98eeb1dd23bb62e1887c9dd7170c4e34ee9813234a40bf85d51dcf189c31483e89dc737f42c5825f0bb1350e75a80b71c2e350a37fc3550dfd350e08f8d531dc618d428a8d4306a13b8e771811f088a3b9c04c8d2908da06a40bf851d095214ec2644ee78b86380c772c9c11d6626ea771c11f0baa189c314863d0c720fa4721884e9d9707ac4224eb5816e385c75a8ecb1dc218046c585d51db618a4460883311460fa404c8b5a9d973b2c76fcee11dbd3b2e7658ee18c4e175276fc6011b16111476f809908de0e942b982171b7b36f42ec4ecb8c02362c76888269d6b02dc7658d531c2e3a5c2228ee11d6a0ec423780991db620ca75ac8c11d6a18e4303858b0c3609942eb4ee191ba34fc6b54ecb8c6a3b2a111cd11076211bc5c58099012e08041118d809dbf225c768c4fb1c4d2d6e0bf8d148e27024c38942a38a3a17b431b40b79c2e0a8c76880b716b63b7c404852706b635ac7634edf84fa11146888093100a149c389c71306b6064476ec0d705b12d6e05b8e1705463b4413e8b5b1dbe1d9c13e8e97088a3b725adc4451c2e09f41518ed1016e2d6a76fc86b135a3b644ed4edd9a222b9c2c589d89d571a943ef4d4586aa37e22a7c60b176102de70b82a31da202dc3b3827d1d2e111476d8d451aa6153c41189cb1412149c1ad819103820ec428e81190952132a2a7cd110b56206c2a3854f0a4e0644502858d0be614726a2ce171aa63b6c1518ed104fa3a5c2228eab1a8a22044e58ed914113b6e31c85d49a8b09f42228d449d57398476a8d110b563aac2a38e309db3087476bc099052d0a8e016802f05453b5641888db117a0ec4769c09908dd3b463858d9b08b2084c6114ecf906222f404c81a49d9b014c0574ecb8a2a0d3a764c2df1d613b1e62d89e89d8b316c40642a786b23aec16e82fb042e0a9c15b8ec383d60dd2760c2570b11) (ReplayFast.packedGroup 6 0x3af413e82a30695160e70c8e9706b2111468885c304fa0d2c2fa85f90b060da4446471b95e60bb4059874d0c0616c429183591d5a12d4049871b0b862e3c44e4b6981762e241564af38166148c25a851d02fe1d342228b6915e52e3e3058e990bfa11642ad80c7006602ec7318b898a4612d45b5c05b00ae13725b4c2ed06b23bd2579c7cf10f307ac5ce811909b20b26276853e81670b2443c80b30b5e316c76d89e8936705fc1a640b3816611744d98a8d8b5a366a4d9c2c910f22a3443588c9016611741d0839f13b608744d989e911a23c5a4d9c879059202cc22e8393185e26ca546c0b3059221e422e839307420e7c61785b1151a15ac4ed4a8d8b622a344a989b313d2234471049b38c263b9c2cf898690f326cc43c8a898b5e3b6a4ddc5ad1db526ce059845b01ae21e422e803111b20a1c76d8633069617d44d4c6391729236631c84b091a317fc17686090bf920e641c8286918f11a457948c58b622a3243cc0b3059221e44538c5b0b862792453c5ad185e3b8a43cc2c9016621e422288a7180a275a45cc2ed06a5229e4538445117122ee049844f00660bd41a548b98a9616ac13e851102fe34fc1a748a7985e185427684fd188a260243cc2c91d4d21de66289b08f870eb42b1467b8b5a1752279c0650cf512c62d88b8e859313cc2d880b30b5e1174018801d0b5a091c1c983a1071230bc22287c31c620b2425887bb10560ec43df8867843a2da45b58569082a35ec54b86d90d8d20ae71289b48963236c45e886711be0ec421e8dfb0bb2099c5c442c9816613cc2d7845d0742116c61787c31c6216c406b8031050e16b401780d50c661114164882b04220664712882d1a8612c23fdc8b711a22b8445442c98b860b2441747c3816611143e18445016613cc2d885ad0b5e1fea434c5f50b051fee71287fa89e73b6c279486791b622f446f8ae1115d1f364f789b513ea2b844c644f389e602cc3e648398aae383a418cd6505f5203e712880e902b13e440a44f39db613ca416c5c3136520ae4158dab0b8627b2415c5c3137520561d784c6900f1f1c265881a8e23016c1f244f3816613cc6178ee3088a354c388480587561ff627c8bdc8a9f095c2a744f39c2e02cc22287fd1c4a30bc2228d5310ea13cc10e85c313f21a942c5825712391ff67128d5311ad1fee6a9887509e6350c4dc47e985ba0d2a3ecc2cd1bb11f3622287c39aa639c23e0c0d700620a1a3dfce2510e11ef6483836912911eee71289ee8e23170c71289f889e738944f944cb843a36ca257c0f301590fa62768440866317a42f58582854717d42fc8582844734fc108c197069d02de45c85c31dc622ea059c0b3016e16bc2d685b10c6618c431288a70422088c4d6880910d602644ed821d052e0a6413e82b707d205fc0d281e11a2a34944a94223842202dc2d885af114e02cc11182a30b86201a151c5ad100a16c43df821d0d4a0a8c3ec42238446084405b80b30b5a189419884af043a36f42d789b1043a16bc3128f030d4a23fa257c5af1d2e16c4319844510da3444434827d1c6217e41a5433193be170c5cb89d88447084405980b70b5e16b42d8833104463a5c22286130b2226a2198c5b10b5e3a5c434858b1072222c42342239d2e111443385c31351084605b85b10b5e229c059882b116a1f3404c85ad118a23242d788b51d2e11142e1846f118e0e941d68eee816702dc2d785ad0b62111445380b30422205c3e987c509e61ffa108c5af0b5a16c41088ed5023e380c08f88788423374c46d40b3888a08441988d43016e16b42d885af114e02cc31285c3102a354c5cb881a81670cc41118211016e16c42d788a70166005c31986310132047c75684451a5205fc23681a90a3a0fa40e380ed073e09f43b3870b08b22b9c14b8143090e333c56443318422088c05b85b10b5e229c19885ad0b5e12bc3fd8803184a13b42828e290fe112be2e187fc8663088c10880b70b5e16b4783811f0b86354c7724211844612bc1088331088a12c61d88d11171611bc23582211b02038c6684331895e08447528222842312bc05b85b10b5e229c1118331151218cc318862b0f7a047c75684451a2209f41f4817f03463b2c1088db9106d12be05b85b10b5e229c11183310b5a1f0408f8d531d6621ea198c0170b621eec3f483310b861f0a198c3b10b62111408f846f012e0ec468885c30e222e2c265821b1b0212bc2588ca4863f0bb46f7860906621d9c18f47e98b5e16c42e1885c8f7716b42d885c310ed088e05b85b10b5e229c74b85ad0c6618c422282230f761fa44168d431062222e16a85d8906316bc1b48896905b22e43e78099105a20c45c988dc906311bc1d283ab1dce22aa416c89b1a2a05fc2c5876707d120a628287688f77088c05b85af0b5a11143dd8829110e350c4454829854602da108c60b012635146f785190e16084474c80328f7720c4111c0b70b6216bc45380b70b6211142d685af0f7620b41118828914f18c43894831888a02dc3f4c5af0b5a170c164c8bb1a862362151c5af1d2e3972105cdb9124902de76d82a3041602dc2928f111d89082e76d80b70a4a0b2415180931d5a114c453820b13d21e142e189e50aa620c2105ce17016e14940498ead04161fa46e889868fd3024c70b80b70a4a3ab4105875d08a6350410b8f130c521d746a081990bbe)))) (q (q (ReplayFast.packedGroup 6 0x27c051845b03a6035422e802f06b208442d8839307420e7c05984450ae2085c14d85db0c4e137408c8deb1119074e04f80a30166074c22e839f07262fe2289c2670b1511be10e821483a7027c3e780a398b6028c04f81d2844712a428641d391ae03d62228c048147028c07a80ab0b5e02cc04f8e150a5200940e9872081eb028c1ad80b30b5e316c04f80250126111407a85fb194a302477a8222859f24741b489608447027c05985fb09522e3c62d8c2f0446229c16787c8844702cc04f8c5b0b5e111411183d70b1a0d440bf851308dd03d65c78529088a156c07a87c90a96201c5778215043a213c1b48840900f247477488748f93259c397c369124903d65cb82f301e9156e1ad85290c0611141768cd101ea082c111854b1a2209f47768351043a05fc10a8e6d08df170c4fc42238b862812105c60b0ab617f207ac35b0a5216bc1eb858d09ba12140d88350814702cc29485af18b6027c222820b01ea0d6405188070f92137408c8c411d1a11ba07ac4451a2209f407a84b70972088c22f40f5888a344413e802501ea0f641c9845f1a7e226c45d40f58a5216bc04984dd090a014405680c516ae03d42ed862905b111be6dc891c8417027c62d80b30b5e11bc05188070f920d6429484dd02323104397820a88df02cc62d809f088a11bc60289f297f314ac5fc4d398ece0d2a167c5f70be60b3a692c5570ad532962948ca490d321a41a64cd186b614a42d7802501260bb41a6818d17be3024652c0a71ced2f7e29480931a7200cc1c98485036213725cbc35b0a5216bc01283d71b361634242845f014e22ea5c7c6030b5e14a46c54b898bea0d325b4c49f0a792c2e22e8393073e14ac3324aef8bca14323ecc5b11dc219920e9c1d3050a1f62573c2670bb122762f2821490f31444286817f0bc220e643c834e8b1b366c73a8838859f09642c641d386b6074c167489b85e60d2a446c21110f309f42d5482f890a13740288f0b0159209e31485da900f17ec25b84b91ca60d4a3e8c5e118191f3e22e803108b6035c143802f0447035411147cb8856109420c8bde8f930d642d784771d0d1cbe2d783591d7d11be29485af0cf60f5c6cd8629090a117c06b80c701aa20e4056801904210a9e16f821585fe0a9c2b3409f9116027a05bc523096a135c6ae839300b20f8a04fc0b3096a148c28e817f1d5a1d3404f80b70e5e1f2c2378ef108de08543e447cb9d2e16b47718eeb1dda1f241f48ef08e5f02cc05b809f07ae2fcc3a687cb0e5e3bc23e5c3d717e61f262e1896c8e5f148c1eb84b509ba0464721851c8e37155c38ac22b0ad902de04f80b3016e1bde1eb8697896a148c332cd3109ad132e2d6819306b22d7474140b7813e02dc05984b50a463ab42d684cb01661d3474b85ad1dbd02de05985231d5a027c05b85ad0a4612d4265cd9b08b2185427684d71aba0f7408c8c230602155c73540b7816612d42918ead0a3a027c0bf80b7099511be2d6846e899716b4222872f0b8611bc44e40b79d2e16b42ae82151a2a02dc77180990b8620ba237cdfd045e3aba10ac5ad173a046426e871507ba0e4c61180bb8aae08bc2b6409f81661d3405d84b50a46147410a86970dee11bc62e809f0f8e1fe410e88070b26207c35287e304ae301c2c5409f813e213c49f821d0996364c21284210a79027e2228523096a1474230817f1a2234545ce8119023a136426e84ed074a2c9c6c980e3043a3604332809e88df1bdc059874d017612d4291851d042a1a5c23788030f8e08746c983a5075a135c28087f888df02cc25a85230dee02ec10a84450e362534427809908de0e941d684d70a0224fa38dc87901651bde059821512ce1d3443c881a8d2f05fc22288330faa23744518e6103d6068c0d28119051e13741d28d9287d3026468a43778666153a10ac0bb01660fa43e4871b01661d3425a85230a3a317422286f70f9618546888aef09da09f426b83a507b2364c1bb82170d2e0bcc129855b04291f2e6e887f28e3712d462e871b0f96148c25a8d3109ae0e946f48d930b3e087442147cb9ba224da38dc4b50a4614740bf871b17391f260598d311d2e148c25a84d71aba0e4c02c8c4507c50fa605984b50a461d3441387cf0a960fa462e87c90b3e184473e856287d302cc3a685c30fa2152c3e583e91bce1f221f4ce970b16176413383e90c29209e05d80b3096a148c28e882710f2317444a889b0b3e13f45854879896a148c28e817f10f1209e0bf844510f21cbe44b88270e0f026423781a7054f0e9408c84dc8177316c05d845108a616c40598523096a14740c98ead0e9a024c051872f054e1d5444642a781260a9c383888c8e5f0d642d8872f1d011bde02f8c5d0ded0a9e2d882a6911b32ec2ec458389da223205dc5b10166148c1ac84b50a3a05fc756874d088a160c05d8ae712ce152c2d5827d0b863adc4b68d9316d20e9447784dd05be3752573c523096a2b9c43c83690fc52b9e30184b5088a0bb4573827d1d752da617683590a4612d4301860b1d3217f422c855b018e2da46114ae79a222b9c2d58a050a8e35f205dc583017602ca579c50109b1223608c8d5c8e371c6c30a40bb8b62148c1ac8ead0e9a12d430a84ed09ae35741c9811900b211641808c23018e085c14280bb05591c6e08c84ed09b1160e38d858311363a5c1ac84451a22) (q (ReplayFast.packedGroup 6 0x354c2ee817f0a321f645cf87df11a2151c2b383af0762146446883a10c120bb42ff81950a2a024c38087f70ffe207410583350066186c3128d988f33111463f880e8e27208474d896e8e0f205c74d896288e7279c435880913b608742398f17063e37944f4447392a610ee15d87dc852f0bfc14b80951b6d088e08c81e10379064e07a843b08e61c4c1cf8d49013e084407a84450326088c3dd83b1105511ce296835b1e1e111404f80f5042210ec23982230f7e1eec10e83af0bba38944fa8e67131a389435289190d2f0cdc23ac5051835088e10880f5088a1efc61784450f76087435285671c4a246411185470f3111ce1ad8f0f032510ee2658e46842310ec10883a501ea027c22284730ff61c1c2228475023e384441744738876084407a85b308e60f3404f869709de0e94619469793ce20244c384a518c227a434b81eb0a8110ee108839301ea027c3898eff185e18042d98c0f079a11140c9843b10fe18ec6338e491c4a18442d0898c90ff30bc30085b3181e0f34222863f1c7e32143df8477074a111415d887f0232133471284f9131921fe1ad8ed10c8910ee4c38c6108751c4e22e85270e251bfe15d8ec28423084407a809f088a1bfc3fd87071aa620ba433c4a110bf13bc29e482f9d2e374c41185bf1c7e2072383c7070ff7279c43589ad1012128404c846c8dff027c07a82110dfe16cc3838de10f16047c71947d99ba6208a383ce2f0f151bfe2d989e71bc2278234bc6ff12a516e62a9856e84230844265c5271dfe1c4a108c09f01ea08446178445032610ec7248e3f044510ee4f48e3f13c1088e71d89e0842303d4617861509da13ec27e843b130d064e71b89e681eb03d43a68523096a14740bf8603013e111426581930d2e0e9411185b908ea1f643728211139511d63ff86e51041088e1d285230c0611d41e582230ff6084638382108ff728444408a091d122a42111c7c51042205c11187f68e0f18ec6f6469781ea148c25a84d709ba04640c984cb0a0619964408e031411064e265809f01ea1d342228665074a0f5c1e88e9703261b944e58e3f0b7e270a332c09f01ea1d3429184b50a3a132c0bf844509ae1a5c33287fb105e1c1c2818880905f140c4e547fb89da37043ff469781ea12d4291874d0a3a132c25a85230b66137408c817f0d2e069c04a84848def0a4418046979cf2208a332c5031421132e04f80f50e9a148c25a851d02fe111434b8665074a1bdc3ec86e5137a132c42f47d9939221fc38388208def0f2c3e684f70c211a5e04f80f50e9a148c25a851d02fe111437b8697074a0f440c987d90dca13f44bd4193939221fc410819313411a5e34b80f48fb318442d0897b10aa1c1c3fb47d187ae16cc69240f5813e111462d87d101ea1174018801d048e30144fd887113de26d410e84a116dd03d607a83cb074a027c62d87d1088a30144fd887113de2634111c21d1d0903d62948c5b0446135c07a850313f9088e04f84450be612dc22f80d7018e088c4fd89fd10e21bac16d895d05762ebc2e58bb48fa330bc2228c0513f627f471f8e388f9f16cc6b947cd8f9a166c2d089948f9b281c2cf89a08e1f13b40e946ad8ad619ee29483d709ba16cc01285f90aae0e841a6845f020e03545ef81968ab708ac60444cb843a365205bc3d7016716cc2b5409f8166027c05b8e1c816702dc04f855b0b6202cc76d8e728167132c2ad80b708ba0e4c1cf87d90165156e05b84cb08ba0074018809f01662a34123855b08b611741cf83a101ae031c00e80b107260e246178093088a19ec76d8e310c6218cc26b82d909fe05fc28887cc8cf7220450489cb043a219c4638b6e8ab7132c05b80b316161f3a265c09f016e2a242228c5b1ce1074e09a84de816f02cc05b81d3042b140c3b441d38166180c29180b70c72085425a81d30a3a05fc3a6809f0cf6132c44f87d303d63b3a265c6390a4612d428e817f0422205c3e2821d0d4a3c0c3ef41d3816e074c05942118996148c25a89630422212c10e82ff0bc6159c2818d4689972e74108c1190a06357205bc0b3013e02dc1088523096a14743018d8b0b6205fc3a6844518b6272c4118707110108562d88d328423027c059874d016e148c25a851d02fe316c4e5882312e22e7408c8d5d09da1404593849f1345064e24f8d6c816f027c05984b50a461d3428e8c5d1cf611442298ead012602dc10883d908ee00cc1798193042a236c4738ba1115d08561d284b50c06085414dc4f70d59085610a820b0c2a28244408ee9125d085630a8a091102268c506821d1b39064e2d7819306b232ec5ae82aa842302cc04f874d0a4612d428e84b50a4613742d78485012a135c276811902fe069c74e40b7896a148c62e8e7b0b5e0f5c265882e813f027c31c80b70c62175205bc0b70166027c544845d073e0e4c26b84ff13763b6c2d88633074230bc718845b01ae11740188287073e024c22282d9069605fc16e8211042a14443fd42158a96170c10a8511043a21ba108c5c30a2227b205bc0b3013e084474b89bb0536140c05b429b8c7213fc60b870f08810846059809f03a7148c30186390b5e34fc31b40a3866e2ec204fc09f0146316c0e988d7198a23020e9c09f014611741c9839f01662fe404f80a308b6074c1ac845d005e035462d8445042209f414d8d111cd227043e8888c8537) (ReplayFast.packedGroup 6 0x365a417c1bd038203cc058482b875630d2410c9e904b226c240ec4ad18151f6600d803107c11f3e02782748ed718043b547c1888e11aa27ec61509fa25d44c08259130d1dae2a98d7c8ebf08f42b9474d8ad61c9e2ab85550ff516861e385a08e2b0d6c77985b30ad615b41e382090ff5168636a87270ad908c629685b3014e33ba00fc35b069a0d3c00f82f30461033e2d9852d019e3bfc1ad819108ba14dc2d083db08a2342c25e80d101960f1c01985fb0f811176064845c8b43114423d401f811e007c40744bf89de13dc2d041df805a12fc0ef46ad8fbe0d2a109c21304631ab43fd40cf8e2a02dc11883cd06b61d3400f80cf0ebe0b623a6c3db078e0d6c3b587cf0e9a1fea3e7c08f101d1d3609383c70b6600a4179874c8ed714b42d9835b0c021f743ef87fb005a155c25f85fd0c1a08ac6fe471585da08c41e6835b0e2a0d343afc17f00be329c3af47158e2a0d6c176875b078e16cc093874d8e9a35023adc08f06991d361ed83c706b60d34047872784561fea38ac3db078e14b41ad87dd0ff6155c2d987148b4313d44c5455b804a11ea118c5b3046215542b542318a5a16cc23d85b30a5a1214053808d004a34943fd40b7846231342ad83d707a20d6c29582310e021d3405b852f0e4e205c29581350a061f642a081e10386369407887cf02fa0cdc6b842318ab61d341ee83d107920f5c295835b0b420b9c0a087dd061208c43fd805f0eb61dac662875e8b43156c2d0874d8a5612d43a681910a42125c3de48178942129445245a18ab60f5c05b83d106b616840bf87d98a5604d46248da503811f0610983508b431f042d08b69115e096445447c189ea13dc459455b8a560d6c3ec855a8e57125c29b455b8326156a393c7270e5630bc71f472b917e235447288b1088e1f02393c8e50b8623822adc1350ab51c8e45f88d504b22392356c0cf050d168665388b68ab714ac39186ad09ba17dc3df84b9096e137c276835b0fba02dc2b78817168217dc2f986110ab61b542c28205047a30222adc5a1047a156a2d0ce510b4222b22adc72b0ab51c8e05b852b06b616b45f9856b0bee17e42ab855509ba0d34097813f0282023c01987270b861c8a40bc2451886304c0b780c10162070a407c34d069e02443ef4809811e02441a747fb86b61f7c019818d06991fde0638da48fd718942b647e9994e21d23efc2f305ea00ca3eec08f011a07023e7c1f5038603c40ba470785620a1a356c35b0a5616cc3e784dd0d5a1c1c24146ad8b661ab205bc52b06b602dc3ecc4b51b621d340c88521092e117429b47bd87ae0c7e1c9845884b3111c43c41df8c020bcc2ab85fc832714ac0c940b7816e0f741e883d7074a316c18f81df04b20f443de84f50b7a263a3dec7bd07a214f43e2c4a1093e263a3dec3d70b7a26da12cc35b10f2111c12c85bd07a20f5c27a897c84b3170c2de83d7139a271425984e707d638fa0efc52b06b618042d687011b1609644dc81df13211c4e27a853e84b321e42e18447138e1dec4a6825906d2242a18fcc5b016e0f441eb83a5063e1c4c4fd89b5131a12842c6471387a20e94295835b0e261ef42388541012a07840df81c302fe04645a1850e8f7b128424f89a08e270f441eb89c912f61c3e252858d89ea14f218fc52b06b61c044e589a303bf127c2388541012a078409a81c2816f0c7c387858d016e077c2de89fd136a12842df853d13ea13b43038de10c4a30f20efc9fb13fe170c4fb8553014615bc764891a816f02dc29585b30906023405387130c3a077a389c08d0f22077a2c6c52b06b62fcc38089f90b8627f218fc70f016e16341ad8c39063e21e42e184470b7a27142a9856f194e085c30cc17f0e250c7e3e285bf0a560d6c18f850f02fe1f6425284a112f6272c4e187bd0c7618623ecc52b063e143c0bf835b0a7a13b478684d68f7b37e43de47c58a560d6c5088ca702fe0d342fd8e788b1b14ac1ad86010b5a2fcc380858d0c6e1f1443c85c3088e271a3e2c52b06b63c241b4892f05da0d340bf831f0a1d1c3e295870f0c291f0624f8bf68f7f14ac09a850109bd1eee30582570f33154c2c245e59366143a18fc4a90bca0c7a2c6c5ad0b191c4e1a682dd05f51c1e0d886648e0316b46b5467b8c163282267c5f3099e30f20efc56b0a5617dc2ab855503be13722c6c52b09060d6c33281b10b191996779856a8b1b16cc70345198fd20bea28ac11919d1096617686010aa6182c1a685fd011e302412c8584816f0d6c04980b7092e1d2429a845d81a60b6205bc2f7016d08462d98e4e81eb18042d98c0e816f027c07a82110e9a0d6c22285c310f216f448d89f705be02dc2a982fb08ba085c1c9856e84231d34051821105da14ac1ad86010c7e18dc2d9845b08ba035c0188473850e0d2a18fcdaf09b908466f7821108b61f0422e40b7816e17dc33d421187ae16cc2c68dee81471824176835b06961d9c05141d38b660f5c6f041938a06074a07ac193013e084407a8473063e374c3e2431f813e03d4108819308e6145428c8701043a0c7c6e98eaa863f0c7c383811f0cca0bfc27d8e4c8e0f348441147019ba6205a28cca071c5e087417f85e505be132449684fb063e284228ac09f01ea08440c984730e0e087438987990a2a374c3f54515843a0aec3528c01053209f404a8515117231fc3ef45158d4a))) (q (ReplayFast.packedGroup 6 0x208402fc2e7004b0cf4394401f804a017c00f83cd046216cc27e83c31041007e012801f016e27a44fe84ef0f2d007e02f82131052007c44f8369164e223a012c02500be13e441087910b7a06bc4ff44f9803e084c2de89bb11a9009601284f910420b9c61644f9804a20a402f402580be13e429683cd01ea08c42d984fd104218fc23d8025035d13f61ad86650ad6023c58544f980be02dc27c882109fa1e142de81af13d513f627c882100be12b42de84fd035e30343bd44fd895a30344e644f9803e02dc1ad821313020d6c44685f50bf216f43918c51183213b44d0421386b60b9c10941af86b60b9c3ad82230e4e16b44b78c19035e15b21edc49708b5084e19f8d26835f0634348405f80be06bc1098821016e1d7427c43c38f5e13e202fc1af1042084c1ed83c300be13e61ad82e70b660d340c682230eb61c9c2b5856d078e304a1edc2e71119084e05b835b035e13f410981af078613e41ed861513710f6e0d7821310560f0e6a9899084270d6c0d7882105ce21fa0efcc6113f506be0d782310b6614b41ad87011b6a156c1e381df003e02dc46581af046216cc296835b0e0236d42ad83c703be0e9400f8213048b234c2de88d484271ff400f871f11760f6a0efc5b3042606ea0d7c0b703be007c0d78c4d116906be0ef81af1a9e25da0d7c1df035e007c626889706d22234176888683bf007c05b835b189a077a111c13d048a0c220efc1df08c2088c4c088c88447201412c88ae83bf230c6a788a8835f007c05b835b0c7603d462681af116e22d445d89e6835f06bc0ef88051192232c4168efc83bf22bc2de85c3116220b445641af918620ac454401f86b60bdc385801f035e06444f341af816e0bdc385801f035e20a431d80f503be05fc2d041df83be329c4e941df9b2e353c4c641af83be02dc17b870b003e0d6c0d789e702fe088c1e186d5888e14421e1cdc30b86181c4e84223951e35c43c581190a0a0d1c0fb8176835f0bdc385801f0c7603d42d082f70e16007c1ad82230e0206bc1a28d3a844705fc05b81df06b6088c2de882e844720743e2885e83bf02dc17b870b003e18ec07a8a8f03be26b448389b505be12b41ad85e70a8e365c0bf8b890445077e31d80f503be2e4c2de874c83bf18ec07a835b13ce16b4047817f031a1cdc6f08dfd105a181c02d83c30daa077c019482d8b5a181c5f98dfd12f636fa39bc737105920be12c89d48e9b170c4e247158942127c4c445a186b63bcc1a682dd05fa0bec08c82170ada15bc318882f019f01540e0401f819e02dc1ad801f0a4e0644265861d07b60d342fd85f50a42024c470862513c2186c0b78c3c803f033c05b87151282007c2a98607164e16843a685bd12360da44af474d86b624b443c817f088e088c2de89ae803f250438a801f10ce0d6c3a68879088e170c4a383691209219e05b835b1bf205fc39b874d8b8616f44fb473790f2365c22385c31355007e4a087150e9a02dc118801f02fe023c2ad8867078e16cc46885f90fbe15b4764873691a316cc118821306b60d2a433cd971c551d3638a8867019d156e118852d0b66156c3a6486786b616cc176834d02fe1d6c11880b7138627bc58586090ad623441d284a910ce131a4f7c5c313a1270e1ad82ed0eb61874393850f095223424a0c0cf016e0d6c2d687010c7214b44a08607184a2fcc6fe861b0a0a25ee02d855307c20e44130858892830d6c06787010a5a1c5405b8f05138605fc496894112f60b7c1b48afd12b525ee2e1891692833a3c4a7492d90f2365c223894106d223fa38ac0cf016e2a244968b270c0e154c1ad89ef13ea05fc11189fb12ba21c44bd891884470d6c25687150c4a18c461e84ed0992088c29f45a1819e181c2a985b30a5a08c42b58db50b412c9e05180ce925b2a24593892c92f70aec4bd401f8b660d6c33283c7003d2c9e54480b706b637e40bf8e351b2e38e44fd4b0b8c3a1c9a544c0b706b63c144e1817f13eb27bc6cb895d06d224624f7ce2112a524b64968369190924b649685bf124d27b60b78d2293cf3ad41a6497b85be1a941ba82fd042e078408c856d0c6206f2470cef311c225ea4e1cef30b5a1c561a6856d05ba3ac21edc52d0b660d6c33283db1b6a1c52433c4ed189d033e05b80cf1042270c38589e71182233443388e893cf02dc41080cf13861c2c6a988ca93c30d6c22e8de3018e14da4edc35b1bfd27262de89ea93870644293835b09960d342fd8521137b2a344d9c49708b11c2e41080cf0322149c1ad834f069a17ec16e85210e160bf408c882e8997064429384cb0a3d25ee6ed8d510a412086410897b11ae02dc6a988c292f702dc410897b119a033c46084ad181a239a4d0c3a517b925ee0678821016e0d6c4bd898109f626842fc8bdd074a30642de872293430d6c05b80cf104222344c0c259116925ee6a988c892df16b4470c34d0cca0bcc17a83d49043033c62d8821016e275c27789fd12de247425582df098e372c1d288e113f125be17685c313f21dac25484c7074a23865f988778b7a27fa410c87709de21dc1ad87971b2e05fc45382ed1b5620823cbcbdd13961e5c7244877816e21dc4f448c78c4a15ca45dc17f1b2d229e1ad834c914b16b42b9489b82fe329a410c9cb121621e416f85a70a1513f627e89811ba2275a27ec4fd104122361ad887f9366) (q (ReplayFast.packedGroup 6 0x11f2443c57d191e19fa43fc423007a01d237bc6f706e921e611b8dfc8e4b0d8c3924483811a024c24143278642098419342c7858e1762438c5ad18c521b670b801e81e3182c12b8584816303c4058486b8aaa0f242b5486982da070a3afc5ad07ba1d7a433c68b0ca9217e0b4816704f121361728d7e90970f2425b84dc909318a40e148478b5a15b202ec13100b920b6049882c907f0d940c6812d03811f960c787e4907b14dc28f479b80861e6a417c2e7060920b61c980329043114c23d44598a4e12f40c784590fd326cc29044598a4e1fa428e8459031e308a40ec60b103a17f2191c323022217f2175c56d0bf215542ab8309025a00ca174c2e905d600ca40ec2ef103905ee0ee817a903b0bc4019410b81562c5a084c109021617f2402c52b17c613623fec1f51cbd1fa6293851a814302840df47e5897a14723c8c8bf093e22c239bc4a50f8a25da397c053016113ee24c844088df0644290445d850e0ac42ec444990fa087447143b58722100a1d4c593141d0a4e1da830281470ec405142599106087447440a3875e25fa00fc4490146007c12c8a0909ee007c051844904b21854504425998b6007c22480a305260d6c23783a90bf611744f9825913822e3c267c5bd141511be22480a3003e259c1d482ed0e5d0ea61d48449889217ec267852b1a5e185427d846f01462204267852b089217ec28544fb88de112417380a30c2a239a267c46f08920bb417382930f2213ec464890f1dd221aa237cc5b0146133c2a5844905da11bc42087371d2621d2237c4cf052614ac2a5844905ba17ec23744cf88920b9c2fd80a3099e117446b47c98ab22bda3d7c21d0ac91e4630a82928ef7020413b475d878a1372393c32d0c311bae46985bd1116235230cc63d1ad1112662d84488a170874265c30105f604642f1877b09b911262248509052614ac051802506b6132c453817f0fd2143c10e84a90bc2227227ec6a51081133e051835b099713f447344498146229c0c8802511ae21d410e852f08920a4c295801f06b604d41998b650696191410385f3048e016c26e4449804a132c14980a30892201a265c2930146235c224c4b508b90ed6114823900650a4e051801f06b60a4c4ef8a09076a17ec16e85ef0bf2112426589f3095a32dc43c44cb94120d6c0c885270a42170c2de8a0514161bac74b88688893007c0518293076a0bb43e443b585260ea6051801f14120d6c33289f310f2169c267429380be028c2858293106622042a583a90bf60bb4420845d0c3221d21d4c0a306b60ea443f887487530d6c0c8845d0952132a149c50b00be0a4c16e85fb0fca028c473854b08ba327446b42938a16017c051835b0cca1e44051835b03321c9c3ae8d4d043a364c1da83a9075e34446b382930b7a1714070809d0cba199c34486cb0dae11242538d970a823264180472781460d6c1a6817f0e4d1e4643f89fc8ebb09645c5821d11ad1cde2fd845c8dd718f4375450b814627a42a5835b0a16028c02f88cd06b60644436821d0d4a37e4489450b8a16275a394c0ef0b9e31a2393cca711ad1bae2d78c0e8dcf0ec41d7897c8c8b0bb469c8bb0814f029c32244cb8996179a30cc4ad0dcd0a9e29582a68147028c109c63b06b6084a153c6eb0be61c7a14bc4ef1b75084e1a38da88147084c00f8297054e0d6c30c872901460d6c12c83690e4d028e1b480a312051ca61b480a3122918664b1894504b22562153c297189a0a9c1ad86190e5209641b4835b100a30146538767099e05fc05185470a920d3449385f50b091ca630c835b06d213f43ae450b90f2133e65384cf0a151c8e31c8f008c330d6c391861904b2212a30cc35b04b2227c10e8619194d1c8e4a484fd8a9612cc65385e7099f05fc265c2dd06990a9e6268723003e0a5c10982a709960da4051883a899713f43c8863906d21ca426587370a56064c267871e89972e2c10e84ef09951cde051890c89fb26dc31c83691e062402153c8991286257c4ae8849043a152c2e18b8b0146256c4a784fd054e13fc6124723852e084c62687af0e6e1ff42de83690e451ff61ad82bb0b7a0da42df875d094214f427687fd043a0a4c13e88059d72329a3fec8df111e0cdc60d475d8146241a39bc213189a1d742de88d3043a1a9439b47af86b61c2c2de8ca702fe16fc1a6834f12d217d42fc87670b091e5e19f861e8e9b0d2430f47278146248214bc29702fe0d6c296869104261c9c3a68ca70f230da4051891a8ef70e942b3475d8b7a21c23a6cca706d21cde2de872981462462393c727194e257a393cca70e151c8e051883c8e1716f44ae4297803e0d6c2968691052e1c2c051872306d22482391c3690b7a248a385c9630b7a259214bc0a30e160d6c2968691069a0d3c16e827d0e460da414b883d0b7a20fa391c297109a16f4425470b86b637e4626835b0a5a1a443918e2306d21c2a391c89f0b7a228214bc21d052d1c7e09a8e7e8e1716f444846918b5e35aa22ec52703220d6c6a4852108ba1caa332c191114d1686732850e8ab7164c3c144fd893e0eb42358d93088a0874423884909f314ac0c88dac854f24d44998895108623ac29384b5043a0a9a265c8cf1b7622da1e1c39d080d007e109801e84631cac290421389960d6c0c8845d0a6e032c76e41af8a0a22ba05bc23b067a308200fc01f0c1e) (ReplayFast.packedGroup 6 0x1c1fb447f88fe077656081dd15b511fe56b848b05162b240e28c2f158a03b456d81db1586361c188808708fd30be0eb8ada985b2b6c615c28b159207140ee824c984b33b422f4c1d81d6039c609cac502d62a0a145cacf04d22b6c0eb828b1589250e6088acc851730440698acd15060dcc0728b6f158e250c144828b1be62b2a608c265159d0b0e2e682c2981f31ac557c6e1000a2aba5f9c49915b52fa6271814915b207240b78ac48d6f12241c6844a8cd7099c54b8acc8b8f09a45674401881210a4200839115a114e615a8acb01120acc566806301ae034c077848d0b9e19cc33586b70d16171c2d48ad515b614e428485171586361c0c34be38b9e386a5efc53b15b12f1e56a885d15a52ed620e8adc84df09bc5634bb183961b825d7c0890cd92e8e0ac8ace974305845674b9f98e2093a18bcacf062e2b225cdccad1b052e5e2bd8adc971700ec5b24b8980763412007c00f04952d96074807482d705ac5674a97801a2b723b7c317159d1b660448e048d8f15f42498c910d360fdc009867e82e305c456746b38a2e30ba357c48d15ad09be1378ace8b4700040058cf68713075c24c8536858301ec541424d8d0e2b02006c389154a15dc20a85cf01de122c033800d07ee1b1c64886bb0db2168c54b8d1b0581003600680ef0916019c12682c186d619b2126c013000e173c077838905820a242bb84150cae1a6c03a824d15062b241318ac705161d9c5654389882a122c35786b319221b5c6bd876f07120e3c2308ad513662b6a16bcacd01de105c16b8ac916ca2dbe1308ace96cb2b3456e8577082e173c0778ac7007601d45aec6590d762d5e62d85a496872b3c5a0c15d02c22a0c20d8ad89677122c56b4b338cfe2b4a598c5af1bc52c562cb8b148e771cec13d4b2792ae1fbc08f88a2964b14b423d4b2196422c942338ad6964311a42318ad488af03a422b8836961f0e2c6bd4b0b81fe11fa4bec0550c02180c4be414380b2050a4bec39312f920de231883695fb325c2534af780aa25da29ac53501920362579c63917352aae20b840b15552bb62108bee912b020444a4ae58132387a44ac50111291d0662d874095130f442dc488f8b6614a41eb8482907b16d444740c981960324049808f10791d36282874c949316dc60847418eb21d02152c21705491d063a083490122023c1a9834f0bea18a430d49f7883a2c824fac48f1b8922e62d98db48eb3024404788b88e831d041b487590122023c0cec355069d000e0ce800293df024404783571ab5279e2d98d4093c716c46b5488d8a520f5c705888c901f07dc09a87a68d5b0d6440782850d59203e0198195101d27862da83dd1aed08be2ab822f11192766171811b05f9270e51889c314f927162e88a48936b26d44664981882e108c4c08a789387105c53c49b5876223024d6c517183926ae07480e714c126862f182fa930329d402d8976884f109c2168a7092fb11dc1f3487f81d221fa4bdcc7513bd25de30086031965165630085ff0c06277c4f5858f13c9164630086030b2216542cd89d88b23180430189dd0b22278a4b7c6230c561752206c047081902f607780bc8c330ce430c49698c060d9c67c4963821200ca4aec2370b6a15b24a4c1db0699251e1b98c88804700c4014802300360d6c3564943857e322a490c6030a4618da058c04b0161241e02c84d690f316d443c45978b2e241c49049418b6615ca49ac52b09b924ce1948cf08b2f068449042d789260b5a147c28f08ce165a496c0dd00e9249e29484de92432bb40cd8ae4920f067c59d490598560362481c361037d060e24b8182920314240cb42bf99560afa44bc38f091e0fda351c20105161a8a333c6bf0ccd21862da856a90bb12541cc840690b70e4c4d9485986aa14841c9880e908b039c59880748b2f165c43186150b2e13dc43148378912129a2cbc3490b2e305c41b850310b120de2cb861b0956181c42e8c1709da141462b88508b2f18e431d8845112e2184428859d10b6165c42e855306d203c441b48978c722184313889710b213fc60d861f10ba17cc2c784d707a2216a44bc86109de225a181c33f04761fac18186330c5233cc2b647eb8bea17e43f5861a860b0ba40198129060923861ab830891a718cc2b643a18bee147429083a1136523462938d6a909b181442648cb85aa18f464f438386be0b4431e8382917f016c41648978b9614f2433c5b11b151e16035880f021a00ca192c57d0af22f2213fcceb064a09fa3b7c0ef19811d560308c648e7f00e4080819b01ca061443380748d2b04040e381848cef0434112461d807219da206c38b081a13141db431d894215020b9c523161d03460738074819b1dbc698876f01a2033429b806d00d605cc0b4861d0d2a0c7439f469582d213b43c288bb0622225a0b9c1730c3a0d0c3aa83690d2922ee25584e882e71dbc276806b00d22ac40b9478591761e123b7c76f0c2a13dc3b7c61d178e1dba45dc5010edd22de10b8274910f124c0ff8886916b14ac69648b18a5604d457948a98956139a208c41117d122761e88c18912f01b45c1489587a2110a34fc1ff0d3e2cca447c35f1745026e01f809a88df149c237471f8a561c7a111c365044522362d98d4a8083038402047e58a4e1f9205dc5b5017520be1ab882e8f43148c3d0447f80c6320223ec47f0c62))))) (q (q (q (ReplayFast.packedGroup 6 0x18400680db000231f2004c171150600f4039400180d62b04000800b00122b1c039865318f201dc5b78ac880e7003406d8171197a2a0a004c00d00e62b146c88171150600240358ac103a2003406d8c8b02d619643588369154901ce0b88a83010e2b0c0458ad50002001c0398199044a2b6a07dc06b1582074400680db018205c45418007061a03ec56481470112022c0048acb15aa08340ae8ad1117e2b1c0b5c14918e6322a0aec14700120004186806b1582074400680db02e22a0c56b84231b4e01d20a3c06b1582074400680db02e22a0c03086e10ca62b5c0a3887f15a1051e0358ac103a205c4541800d01b6030405f800714662b3c1898319021a2b1c01d81870ea904361028b9a81f701ac56081d1001a036c0b88687150501ae00381dd029e0c5c0358ad3172e05c4541806b15a61abc00680db1686190a035cba115ae2b6400381dd029e1abc186800d01b6031c0b88a83146610b40358acd01f22b140be826506360c5456483c3039615d4101406b82e2003415b8ba301f500360a38ad317e6057400681d11581003656b86af028e2b4c0068ac902e22a0c00381dd029e0c34035865318f2092c12780050aea21746698ad5021a2b42035cad7028e2b4c0b88a8300d6307443f807b15a2102466b415d95ae1abc0a38ad300d600345648171150630740ae8ad1007a108c3aa85a30116171a0aec6af028e2b4c035800d159205c45418c1d00c20e440b5866d01162b540ae85750b461024603415d801a2b240ae834082d7051c569816b07fe05ac0a38ad3092a2b5404584030aea09320b5c171150601ac204816a849b1abc035800d159205c45418c1d00c2303a0a3cad700d6003456481711506307420b848b172e190a006c00d00d62b5c0b88a83000e077454b8ad315b609342ba825b029e2b040e88538801b2b5c036806b03ba2b743a080d917e60034569406b959a01ac56e410d88462c8422b838d16ca16ec32986cb089501ae0868579050205c4541806d159201ac3248146850305c454181dd05020a2c564858b058219a45658649191a31e4329807b02e22a0c214843115a22b6461d8ada85171d040ee8cb917e62b4c56b8c1305520a2a140c28102190aa60b88a830076341456a849715b50a060b88a8303ba0b043348acb0c92323463c865305022b4c24982a8850305c4541840105010b060b88a83090e19241548bf315a50aa620e8642850305c4160426f8916102c154424d98221264566840707222b4401e839915aa093456c842d08ae174456e424d9876061c568885d007a2b5456e8c11159a174422b416b983a330a0a3cac103a20932010c6871591001e1408ad3167619241408ad3000e2b041618ac915b609bc56180fd004207240a38ac502d62a0c15a8ad50afa0e3c56b86e90d8a309c5f48ace8043001c56082c315920c4416b82c315920a04569857d0dc62b6c1378ac30042009c0ee808b15aa125c28b890485af2b6c1378ac303ba035c16b808b1a062b5216bc2c31592001c56080630cda1a6c1408ad30afa093a161cad705862a0c1408ad318220b5a161c2810cd62b4a15ac497135909be324828115a6124c15a8ac9000e2b040e6808700c619c463682c3159a09bc33f8aaf15050b0e0038ac1056a2b24567828115a6124c0e6808700c619c4636857d04d6198c56342b58c921abc0038ac1039a021c1408ad3159e09a456e8a830aee32ba158c113022a144a140cbf315b6077429b42038b461b8a0c3c42f15b904366088ac880ef0c441254007800e01dc56682b105662b2c564810d0d32061c2ba8c8c830f043434c800700ee2b341598ac905622b2c1018b33000e035c0178406821b0434561800700ee2b341588acb05662b2410186d901ae03f40178c950d160a040c385a908fd01de15a8ad300ee2b2400380d7005e095420342b5856a2a0c030810d1586307436c8087092619c435882c306e60fda161cc1d05862b7215ac00700ee2b2415a8acb02d62b141b98c1d0d46098c563426f983a15f4667826e80ef1abc0328c1d0db2043456180870ce21ac403b8a8302d62b143b285cd15b901de36c8065021a2b0c043866d000e035c017807715a62d0c3634077880e0ffc2ba840900ed1b6608681cf1585171e56a857510b911fe284845f15a9001e32485c7000e2b6a0aec57915b9001e36c802f19c62b4c567847f159215f4032810d1586021c0e7866d0cae32440ae8b41000e2a0a36cc49309222f1a2e3c575021a2b0c0e7847f1592043c01685c715961abc36c45c78d1e0a1a23fc76f0222043c0168a3304ba11fc56985138afe16042fe447f805a0fac28985c71506192456d849715aa2b5c23f82d68c93304c56b45138a262a0c3358ad68a27009c01081dd01b2036c016825d092615d40868ac3010e144c5da86488a27009c01081dd01b2071c56d8ac51b22368416b447f95a6097412f85750a262b1c5418b8915b90d4e347876706a50fde5d18ac48517097c563417182e22b5c0b58bdf1589077656b8c1315b607746158a8283bb2b5c0ee848915aa11fc569828b15b210dc603428b95ae2b6c0eb853b1589077656b8c1307ee07741458ac915ae304c61681c5198d30b60438ac303b62b6a609c0e901da304a1fbc57508fe2b4c56b8c2d150605ac56283f7086e2f7a1fbc47f15a60354202400780ea) (q (ReplayFast.packedGroup 6 0x5b460d84be809311f45de8049161a2bfc5898adf160e2bac2e880ef0842018c0e6808b08c632c2024c04916962cf416b8b48809301340248b2905ae2c62026c085166e2eb45fd8b6d0b3e018c0e683ba80932f340cf879b0cc21af4234838d17fe01245b9400b8bda17bc08b400384a601f4611849901aa095c134806f0006054c0af8df1021e306c26d8513097e29fa001c06f04ce094c03e8c23019609a42bf858104c601a40058167009a04e40838c1b0c9e12fc3b38a63148e28dc52e8a410bb2000a005c2531846125424c80cb0b0216e40bb866303be199c311862900160ac415787670cb22c7c23e8b030b2e19ac5cc8bbb16c20a3c5e5466b8cd62ee416b8b5e8cd7119459187fe8ccf05dc2c0861b0a0d077e30181df1812144a331c6250c62186c26e85068cb32d9c5d58b0517ae35e45e840bd891a02f2327c62f0c56098c13382ae87c310d41da406f886a0ed421a804f12ee0e44131806907c2335c0658253181201bc28943e187ca0f842d98dfc8c93103c57640df810a022c574400381be000a26ecc0909b9190e09c84da873f12cc4a7413781260e7c09b44bd897a12ec019439f873e213231ac03f033e3632308c4f709de27aa2fac0c7018614da2ecc1d1039e072c59545c780ea00dc01c8000809b01a40268962864b0c945c245a3891a2f8a2cfc5cd1759151e0ea814e85df0efc17744e78072039465e43d389021cd423d4379879634f2178c2f119350576280815c854b025415240418082321c36443658a8e0d920bac0e302e90d961d2810a85b30e9410b810a850f0b346b1423580122f6a107c227046a00ca0bac4650912324a037c2f303be17ec03781390fbe136c6ae82f505da17ec0ef88b500b20f4c02d804f00aa13641ff86310c6a035c06380d5029e065c0bc817503f60de415782d883bf17e42fa85010806077c107858483bf077c127c4ed07d6083625984e683bf14041ff8c0709320d9406b840303be08344c685d90bf217d42c282cd04ca0a1c591420d86ca263c2de898c83bf140460383ff093201bc2768503019604e40ef8d3106ca035c2fd89fd049e08344dc849f17ee16a45d2828705da2314167424f81961f7a0efcc0707fe12641b281df10ee27f20efcc0707fe12641b280d7019617ec03781df18720fb41d28c5f13f62d6c4f841df86ca17e41278bf703be16a42de8ba5050e1f7c4f086110b3e27c209cc12b027200ca16cc80905b116660e3873e8b2b1054555459181ce01ea216c02d085915962478cbe8a8b118c35b4539885e2e2a12dc5eb04b50c6631d8318851718f4145423f866e08fa28bc5290eb9124e2c88594806f00dc496447f83361a521b2c5231a690bae1b282ea86470bc41914459891a1ca2216c01908b1100609a880485df1494410420b85de082a1fbcc0709010f0e39d827881e703cc683430f81e60c3a007c6830d36003c67d43bb81c22a1a1d4c517183d096e2f885f904b50c5e67e8742835f06bc21642118a1a111459241af835e18e447283a90422227c29e84a5080106be1dd81af07520fdc45e83170786140c61e44578b6225a21fbc5ff07ee10c6524801e87ef0fdc4728211113e1f4c0f5843107770eec60b4431875214142a288ae878708441e1889e87ef0844361889e8787182471143bb8422227c19b8e22875313d44578211113e1b0c47282110752227a108c3c30776239c21883f7042222f21ddc43111ca1c3c1dd421184222392218c43110e2236a218c3c3085a2e4c46f8829115e2b8445e8b8f11920ebc619442d98b6239a203c44319a61102200c3a9115d084662f8e510c2222bc10888de87ef370447243c389ee13d447383bb905222ba1d4c5bf11be1a5c711437f866e153a1b9c36713c50d8e2828af286570f0426b431b8b6e25a2108c59b0422236a18cc607187d0c5e46484ab1945061e1158186862b16d41af82cb1d2904361af863d02190c4e0f7834a8347047c0d14309860a283c2e18a10860b16f42df8a0c826f0cac182813718a90a6604c82988087010c1db866701390c1e4d08564849b019c12642d788420b5a174c6e713120eb44d742d788d215844bc42d1805a00c43ec89e707c90b0e02c8ce48583158403c8bf50775015e02b805303810aa604589f485170d7c2d889208503041c0cb405180a202ba12dc39d0805093e39b87c5136d00260048b87049e167c2cc8a02849f2e1c505855d170e0ea2126cb0f0926193a125c5b11661061e69b856e827b04f40c3423f8a0a182430f414d829a08ce1768320844b0d8c1748308841b0f641f6420585ca0cac09b830684070d9c0de41dd86c608cc4994187847e001a0b8c093092e367a0b5c6250c660dfa086c2d106fd01b6036810c82bb0f2c493414787a2136c2fb8c18821716d42b840fb86b6352423789490e5503060198c09078a24d205fc5b7003d01ce313862508f501ae2db810a806b06844a3402181fe0c4434f400d86220904342824e8017189c4244009966a2a1459c89a480031abc000400785ce2382000c06b1582003406d8171150607440108943001a036c0b88a8300d62b040e8802101f601ac56081d102e22a0c030800d01b60004370865300122b44005803500762b1c102800d018a030405f81711506001c12e8575006620b41c88ad515a6300c56e400b80d62b040e881711506) (ReplayFast.packedGroup 6 0x27bc0a082e706ba310c6108217016e0ce430281c10102183435841c18012070428382350fd2184c4bd435d867202dc3218c43105e04644f7814105ce18142ac835d0566181c60d83df0bfa0e74276816704a612a426486990a790d764f7814100621adc1ae8081016e310c321882f05ce0fe424287070695121642f82550e510d7619c80b7105e04646108c4307be141c25f835d090a09b42cf8c5b0fb90d761ef835c8ecf14143cb46978ece1f7c4ef45698d2e15a23f4c5690c261d9a35bc2391b450ace04084750a0a2bcc06187430d6e101a13dc27b056609da3efc3ab075e27023b3c3ad075e26c2147c4a5051d030e06980c3078507060e086c9927e0da447e45d981ae1b221aec1c10bb1030e06980c305b5065e0cb834c86730134321833906ba27bc0a082e7006202041a587070ece09e23eec61113d6282c74f89cc846308c428e437b8c4e0dec48146d98db227723eccb2f06222dfa3e9c02f07c9121624287d30842108c55e47d3956a10a45fd428f934a12844bf404d851e0132374c6e915291d764ce8e008af315e42bb8b7a8dd32dec2cac41716fd12165f58be5085e2a9a19dc05907c90c2e14f8350809b165419c86e906ba121419d804d0616046462d875c809b1ba4242833b0a0e08ec026833917b51ba662d87d284a71ba4129459f8b3e2ecc2e78bfa8fa70cec2de89a51a9e27aa1c0c49f13990cee19d86210c760d741c08c4a8ebb31644f4448589ea13bc4c3422f875e343c2b140cd911a223c1eb85290b66212c2428053019a08bc05680c708be30e234ac4b50eba0e4c29046859afe1a5434247cf82fa136c0bc81d51be11f362838b8085af0e9c16b47c98a4e06441d047c5911a0f5c117824301990ab6048808d05590e7e255839e8f0b0f5c158475d896a1fa40b946699a2e1c12175cc1f013d04fe09f812f0cfd088e390866900d503de11d80f70b6a15b42fc822285670acc12e422384460baa251c3d71281050617384a2800f0504003425186520942169cdc905a50b161b382c481430d7c050463581c618d2168c02905a1198e204875c8a2f02cc33143c19b620f02289c5270a2510b6017842c8167155405940df810e037a25bc4b70a2d00860328020858300ec16042a980ce0aa2168c01b05a11dbe0758bb08ebb10bc4c0475590121e122c4cbc11792102c5eb43a3874617cc2c443e780b20f9a343c2db04f50eee04283ba8b3f172c2cf44a3867a0d5c251882e815314942db848501521a1a39fc4ed1a791cee08c82b08e6f16f4487441187a222921bcc50106f10cae32782cd8a021364280832b027107e639083bf0e820b340fc8227041e00bc00c841087f3110422183f907cd1cd604f84808e57027c28f416b85aa05aa2cbc1350a0222c425c85968e530b9c1ab8c211a3e0d2a393c3431b9d1c561b489388dd327dc5498aa308422ab2373c1db0a6d1b661d589be870305940b483808d93031c16d40b3878e02ca363c0810a02110a11ec23d045600ca34dc56f0ae617dc34d46c59366027a1eec3dd0cfd1b0e2ab81388d6f031c06a81fa8d6332b41ce843c878314046ae83c10f411abe2fa83d28baf0d54393416b8c7a05ac2eb43d98c66209a1e2c52907b2136426b83c502710f6629484b70c9e04e41ec84de8d5b14dc0ed85208d47241c26c469f80b61f3a1e0c3c10271153e1428410865b0cb42a7425184a208a413b42058472081234dc63109ad1a6638a89748c330e942c3c4a11ad907060e086190c260da42c3461983820da449b438383c20e0a2cac35d0c3108b61b380ab0a5a06fa0e0c8f50b2a184a062c4b50a46142a060c0c51829001e1ad852b015607040c687dd027a001c11680c08d2f364c026459782fa05e40f8814e89bb0d9c2cb40cd819a1372024c0cd009112f606684bc826f033409b420f819a083a09cc0cd02710896066822482e303340b842d1819a0b4234ac0cd0f911a2e0668b9a818303340604687819a1ab2342c0cd103919fe0668d368a6b033429a4671819a2162335c0cd0ff90bae06682ea8cd303344164667819a1f7a331c0cd13cd0f5606683d48cb3033433440d9819a0362019c0cd0065193e0668c088c870b9c19e87248bb326944bf80a30bb117b608f8c588bb312845f2421197ba0e9410845b9843a0c1a2cbc5b701560ab22cac8fb0b3623f22c3c93d0b3624fa2c0cf0511e115fe2fd846e8147262c05189988a270d6c6aa44a382520a4e0668292830f03340c34411819a1fea169c0cd0b0e352414284bc858b033405581f9058a0b4c29687a7038201240358497000e027a1a9c38b076d0b5e251869c8563148c6ac41f986ce02ac2db82ae826704cc41740a183f20282067c059019d094e1298ab908222fc2147c33b1885094e5b885951565077e2d98e0882ef0f4427f8c3d0c4a189c6ba4147918e30f42f8856e821f17c42f984ff186d01a6280814680072b9c134806f04c601a403e8253000602341ff849902ee180c2ff8507021d05de03e825302ee000a087c5b91836043c25f8bff177a2f4c21085cb132e15845b1417780d2023401982b105ea0d4a001c00307fd01363e68a091d122842024c08f19fd000e129826700fa09a4037826300d2032c611800302da306c0878049056212fc535404982da058c0ab8499092a121c2dc804d0091043e6048642809b))) (q (ReplayFast.packedGroup 6 0x25c68881750a81000643e80f5103e00044f2802511c60b947838a051d5231fc1d28217114a0c22000c7a903022814059887d019a25b408582bb141e0604502875f0b5a1c6c034886b01ea207c3d489c7016a026409c800080d303344b680f5103e1ea408c81df138e01a44cf849f03d60a020c0c0cd12da21f408582bb0572009447180f5103e1e941a08449060e0bec18085e30232159c1d282b113f230141288ca70912108423181811961042e066896d01ea3b0c40f40f5821603344b6886d141e21f415d80f5140a0d6c01288e3089237340c6c27d0a31042e43680f5140a1ea4085818d141a152c1d28de90ace002410b83cf077e153c26e418d941a21b450789c70942042c1d280250376238a085c02511c621b4507818d138e042c2508a0d037711c43728095088e130c4fc89e50a260464754418d817e063410889e4831b0334436863f0635042e07a8a05138e2d4c1d687bf133d03d64368a0f031a271c2508483003e03d4142827d141a1ea40dd89f90a4e06441d0842d02160f5411283388377111c3e083650b5503d643680cd01ea271c436801f141e28341ad81bb06960d3c47185f905da064449589f90d4a111c16c86e4831b21b406680f58c7e03d2096c13d05ce0d6c0c6883f061604b2261c445088e13e44fc4211898608444fc44c3819a25b44ed83691255033606688c506110a0627a8542819b222c261801f103e21f428b892b141e03344e380990942009447182df09fe0d0c502844905fe04641408471010214041d287ce89ff130c066815d938e2254191899e819b130c28b892b019a281401288e305be112450782ff02320574387899e819b145c49584c3003e033408c80251b72238a261c4ff13ca007c17284c318b1145e50685d70b7a283a27fc02511c513ee01281ae822f17dc2fc811689bf0fac26f826704da15e45b388871709137e2bb8aa089b7172c25344bb98b624c225cc5090a5d12b60a28c5b1349120e11b801e828b120c304834905da0c840a2861f09da140c45d8988890723ec241848586aa18ec1a4862109da0b02241c369127911ce30389a887bb105c2e3429386920a4a19fc885043a20d2036c5f30bee161425c85fb0c0630f419f862500da37f2039c4f700e50e8e2768c32873b019c045848f0cd9091e4b281eb1031081e1038025048d09461288540870f301c1da847a837b11f468686a7037a02b21c0c5030e3e17cc30f437d81de31a4658828908c202c21abc0190fa50cfe26d84df0be6189c61e42438c4e186a118c527046102ee05d80330486145a19ec4a5094225e219cc99f13ca20ac4e3421189de0842034c5ad113a01a443586c286532ac41be40b38fa202ca191c4f516d108462568210816702cc09c81de8623096c1da856a827f0f7409f43038c12186c3128de11bfa154c2ff82570d9e0c8c177c39104790ba6411811f13d10b964f2811f103d0b0e725806a8583344c29f428180120a02159c4ef11990a3e147838113490aae294847a8527140c60d428185260a0414987830556218c1d6885685270a4c6ee887c855708742af88c10f8622ca14bc50319950a4e5488ddd11c50a064cf83ad138d09460cd8ca68123024404682aa80470a1401140a787ca0cec05340e781de039c54e417d86c20d0c0be424d9dd2210a054c9ef009a16dc17780a88473195403c422f8a921eba114c3430596373a112c5230d2900a600d8028801f0c44007417786920ba2087c10f02ed061e207824c8043011401040298052061a102c42905810776197810c825b00bc096822480bb029402e417d83ee0e1a09fc5f7027e24d20bcc167028104ee25e8670826f05f42a38178825333144e0410589de244a07cc4ef13bd03363c280cc816f206c0f5896680e713bc40640258c0a00944f7835705ce1214194860b04ae3b0462a8933020a08a43458293026e0e7407c405f8b3a08ba012c025067e0c0c02f8605090a0b9430480b7027608143b381291e06187c313816705860944039410789fe332a05bcc4b004b12140ee801f090a0ca40ee802500be16bc1ab8933047208a462a82e713de0a041a68525097a041c149845309750096173802518b60d5c242832918aa04641738339069a05fc62383a3173a1e2c40640738c4a01cc24182b280bf017c05b423b89f6101a05bc33d016e20bc08c8c2104760b9c1ab8c5b06720d340bf8c470ab23c1423985c3052e13222acc357067a0b9c39280b718b60c24304864481471a5c05144cd8c523c0a14bc9e5052e271a264c78b13bd130e27789e4874725cc1d1896c89771abc28d447392e22e744114281869a0a040698472890b0cf405b43f9934625fc2238990874716ec4b8435d81320a5212ec0d704b90c4e4b382bb10f50ba62818692856737dc019413382f61d0a05bc357026602da129c2e90db108d62828692838338ac71a4197899a130c2634141816221a207cc5590745030e4a48536816f070405b89ef0282190c061802f05ce065c29284bb0a3603e429b41c1816e27bc0a0802f0c860b9c22981970187034c39440b7816e190c1638728816f190c41780b718860b9c19c835d0626070415980c3080a03e606b872881870acc08c80c302ce1e2c1ef82350b121f2c3248be5082a2f82061c3df018609e412982351d460c5c07c8742846b26142df89888383) (q (ReplayFast.packedGroup 6 0x335433a867d0d421a2435f83bd076e15740098053040e09fc5ba4053807a038c57a80b908ee249c5bc810b1636049c59f810108c22dfc02580ad03322e0466a8047083e131433e86bf077a2d642b08b84809700f458d8b81098a011c20f804b00a62a545ac887f0caa193463783bd15e208743bd8852817302e400e89b28173216c5bc8497007a2c6c0938b3f0202038c57a8b81021602bc0cc8cd50cea1a240c08b4d08b614240c280b9039a187459681571529049e5c08b83024e2cb427186b316f5049e0718af5170619dc0d6834a81c700f458d809d813a00fc5a6409d807a2c6c008819f167e0ad45c14095807a2c6c01fc1a1002100de24c839908bd004601b803d1636004407f8b2d16fe057c5c0815702b900460088127007e11840a8403f96fe02545c080e3007a2c6c01f809d0cc219e42778122824f02545bf80e3007a2c6c01f8b7d08ca02743308679024602ee2778b80812b2dfc071803d163600fc05d8a95012a2df465a8d8e812b02ec54a84ed00222dfc071803d163600fc04a814516f60f7432986550d1231bc09182c9007a2c6c00883a517061d245ee847f167d02ee2768011074a2dfc01e8b1b087205b45a6815f165a010c5bd848b024e2df405d8b7f17061d2459f8153093e1284256415380c600f458d803f1851049e2328a8b09ca131a021c15300232dfc5bc828116fe2de43cd865d0d96198433c8773152a11a401e8b1b007e02540088b81008604840938b7b086e301c23e816d0fe206e40848b82824f1e6c33086bd19221974234808500ce049c1c5826f07721904066c21b0bb9010e01e8b1b01fe0332008c79b0cc219e407184c519aa004402140bb81762e042e48b7f007a2c6c01f816316fa119424483390559058e5c180bb17022dfc0ae810b058e05c20a8c39313662e0a093c48b024d02ee01b8b7f01c600f458d803f01762dec21b8c0716fa119404e865d0d9605440a9cc3b1705054621b8c0716fa2dfc5bc874b0a1214bc5c1414382da2d3205dc5c916fe00f458d803f091602ec5bc812788d2102c15640bb96fe122c2e4803d163600fc05d8b7d08ca03d415640bb806e10e40278b7f01ea0e4c5bf848b0b9200f458d803f055a11845c189bd07c500de5bf803d163600fc54a877316f2049c01b80bb08c211945be8b830e92060c59f8509028505162198c06824f2dfc0938a94828700f458d819f0202194c34481cf030904ce31c8dc6824f10bc5c240dd8d12362205dc03701ba32a2028c4f7056500f60288b81017600f45bf853b169a058c22040bb96fe01445c0853b169a0e245c1405196fe00f40b2816702aa2d3454a8b2d00a22dec2198b7910fe194c3658b83021202ec59f410989321d240ed8b7d042214c205dc87f0ca6072403080ed010e1234370405182ca2d340aa8b2d0392059c54a806116fe03b401e840909162e0c0288b3f010e19b46618a9480a32a5401e84090e922df4661839c807b049c01e8165169900f60938167152a04245bc813300a202ec01e405182122de4085846100a22bd42348b7e807b04245bc803d07160b9a01ec12702ce2a540848b79007a039403a86550c9a13b408c8c59076d04ce0938167152a04cc0848b7903322dfc0a1877315e9050e17281e1021606d40d881b7167e050c04381c7095a059c0768a9500c221fc329849d0dc1050e1258d6a8267049c0998506824f04cc09384bf1701049e5c0810916f22e0c5bf812702a62dec60d8ce0824f14bc2848a9510fe194c365874b16fa125c346817b0a6d04260938b81021205445bd4127828611840998165169a059c54a80e50a0e04245bd8b7f0dd2122c5c1812706760e5c1c9852f16fa14242b286cb0da6129c3b1899a824f2dfc09385068287059c099850702120f7c5bf86e9024f26ec0a285cb1709042602c813314aa32cc0938143076a154c0848607097e1f320a1c0250285049e3a0812702660164659839100660bbc168413386362dec16c839102660d4e66d8b8285b32dfc16c8b8106362dec3d0830a86972e040ae8b7e867310ac5c2431b85b22e040a8cb7f09c62cb40a8815c82670b6462282d91a7a04d45c2840905b22dfc08583cb09a21354683843515ea2a5407180370cb61b5c099885d16fa119409c41338e820b3452a83fb04162e0c3468132861714ec5a68c3117050b66280830b08c20b62185cb7f09a62de417284c102ce2a5401e887f0caa19341a983b705cf2dec1c68c0716f90b96211816715290b662698b7916fe13041728b7b02ce301c54a8b7d084600f443f8463071a0b62172c4d316f22dfc260810b08160e2c09a816700a22a5457a803d10fe11a416ccabb0ca90ab60718afd01390a062108b8484a3056c596404388d2010a108c5090e9506ee2218c0683032e0429d8b7e82bb14ec5a6415389c6054c5964139891a136a085c5f5170503d620a8b8481c30724066c15f165902ee2148b84816b05c4035406980d202ac29683670b6a08dc1568e57017501a61e3855510c10006066896d01ea207c000806913ca07ac01288e305ca36e40d1892b012f05fc3544069819a25b407a881f03d60004034846105121e941b4836b12560dd4354817f141a2e7468a803f01c217146494069819a0004144896d01ea207c3d289c703d60574502836906d624ac35482ed02fe3aec5068d1504fa) (ReplayFast.packedGroup 6 0x24dc07288f518b62a3c4cc40e998b62662072c0e3126e013445582df01ca1fcc0748cdf130503a6071893718b626642568503063216fc4c940e581c624dc62d89990c7617fc2568431067a14f427782a71305038e071836911e9038e256899518b616ec4cc837f1325038619a830281bb16f40d740d3843a10ea066ca8f01930cb42eb80c198b60c2205dc5290f8902e631c8286816301d417540af854a3452056ccc5035d027601288b280eb149403a8e17003e16bc7098f0b07a501d60128e1700a618a42298075013e006c1d4845d069d02562bc832480eb014c3148075013d02362e18a0880eb149406484530752199c1a640619d1618da029c5af0ba9012e2bf835080870094448403f895613bc29f8c590a7a072c076848d161613a201ec35505060d3a01bc1f7179d004e1a2816a802300dc5a6805308c2010c5bc803f16fe004c5be846515ea03cc02a804b152a102401e8b1b007203a403a865518de06641878b3f0202048c00880ba80a7012c54a803f081200f458d803916fe03a403a865b0dae004c5be848909b62e12021c03f081200f458d804b152a00e411c803d163600445c084c500962a540098b7d071a00fc01c8409170a08145ac8037169a042c3268c6f076e11842338af51d9a06640d6804319a9004601f840900962a54008801316fa10cc5bf8b8516f203a443f84630cb61b5c09c403f96fe004c5be805316f2012c54a887f0caa00fc5c1405380220e441a9404b8022012c1c8843506a5012e0258b8116fe00440098b7d007a2c6c5bc8047083e131414685090615012e01b814280232dfc5bd80531702012c01b8b4d02ae2a5420d803d163600e40ea84e100262df41c78067011603a403a84ef0ca619543608c6f112e00440a780fd0c820254092401196f6014c5c0804b006e2d340088157152a106c0098b7d007a2c6c01c80e900ea194c36088970aea195432f86cb09ee01845bc810b03aa07ec0a58c53011a2bd402a84af021a0c22046c037169a012c0ea8b7b00262df401e8b1b0c6a119459f89010ac9014e01b8b4d02b6012a008c037169a012c0ad8053152a06645bd8b81083602345bd801115ea2dfc02a806116f102365c18053152a2dec5c0841b006e2d3402581d5013a012c088803d163600e40cc8037169a004c5be8b7b071e019c045801115ea02340d68b3f16fe0404074806100ea2de432983950c8207f4019409d833200dc5a6852f002208c40d68af4812b154417085e680a700dc5a6815700972dec01b8b4d165a014c54a804b16f6165401e8b1b0072004c5be8b7b071e123c5bf80e900ea194c32d86c10d961b5c44b844b0b76129a030c01316fa123c43f80e90ca6196c5c686cb0dae15142dd883680972cb45bf846100262df45bd8037169a11942318af516f20154079830f03322cfc02580e9152a014e0b684e31701012e01e8b1b16f600dc5a684e3170205b454a86e9007201d406e86528087040459f403783022e0c01b8b7b008603d45bf40498eca1dbc3554043970600dc5bd803d1636010c54a803901ca01d432981cb00262df4247806701161b82021c09515ea2dfc07680e100e2004c5be803716f60e3c24780670116010c5bb84df112e32441ce40438b9e0df201fc6cd09721d2a01bc1e1007a2c6c61d8b7916fe00dc21b8a9510fe194c34486cb0212326459f403789320ffc1cd8ce1002600dc01f86ad0a5d00de01b849907fe0e6c00e810b007a30ec28382b1126a14c405781db15ea2c54021403f8c4e371a01bcce109320ffc085803d1876004c25b85070c0e090c24c83ff003a1b9c0de4013807a2c6c0248b4d002600fc57a40139706012c5bd8049169a004c01e8b1b180e1acc2048437167e2a542cc8509006d012e0248b4d00c22dfc230803d1636012c5bc8053167e021c08081c70336102c245838b00ce03b402386e10cda32c434e86750d72324409083b9019a09ba029c0531706076c681406180a6018454a80b116222e0c024803d0e92080c293845a80c32dfc0258b79170601245a6803d1636111443f86530d121d2459f8101038e066c60281848093012c5bc80130126042c5bf809d152a21fc3298689015a02e45bd84950732018406c8049038a309459f406180262dfc04e80b916f612540ad8b2d00962de454a887f0cae034c5bf8a9501d2018408581d104f2123432c8baf16e902e600982510916012c5bc809d152a21fc32b80e900c22e0c3a48b3f010e073433640ad807a2c6c07f8250813b05b4009404b807a2c6c025809d15e9012e0258053892e2e0a025c477063d004e5c1803d1636038c57a8b810172118423b8b7f16f2004c54a887f0caa193420681bb16f5004e05c80e315ea004c055803d16362e0423b8b79098a011c5bf841f08f211840938b3f0202012c5ac805319aa19f435f8b850ac20ef2029c03d1636066c5a681d7007a2c6c0cd8b4d16b22e045bc84c5124e042c5c2857319fa1584753404b8172038c57a8013015600f458d8b8108ee2de45bf841f024e2cfc08582a116ee2e142e8804b03362d340b880c1118a0204256404b96ee038c57a80b916fe2e142e88013015600f458d8b8108ee2de42628927021606044058b4d118a03040b84013807a2c6c5c080e315ea02e423b8b79098a011c5bf841f124e11840938b3f0202042c02580ad0332)))) (q (q (ReplayFast.packedGroup 6 0x23e205cc0130172061e2df84ac817300941b880b90139004e0098186831b085404e4123824608ba0c3c5c3127502e67828e2c802b00943128187002a004c71640158c6618c400a80e3002602e404e8701018b12b42de893a817300541b480b8802b004c3128015018a061c47540c580260054062824c802b0054318809d0c6606342568691018a214410e86a50b010636062818d0b7a21520c6c0150c4a02742ff821d01a61a940c388f108621f5a00ac09d031a12b47828199043a183c35285b905f623e439982e105c6364c2e183b3074e169435d80148333004c062883506d2210a0c6c2f7018a18cc312819906d2061c41a833f031a30020ccc0c50026210c312809d1dd23c0c47540c58026189404e80c512760da478188f8818b18cc04e863113c603120c3cf030139004e00984ad013a2e4c4cd40138026027662d809c82a703bc0a94139832212d40cc409d93460274062c5bd0959027606285d7018a24fc04e89910eda21b43fc81eb0272268c354854102fe0dac2888375088e059209cc857127e21b43fc80c5004a22cc186876d0272046e0f5821d0a820c0417d836b023a046c2f182e106ea159c0798164818b1b2446288fd018a038c42b80251dd222ca062c8710d91027604e8187003e1fe406286010b5a067c47e82df19be262c2918d8b0d91067e062855d05ee0c3409c40c58ff2061c42b80e31e0e03144c54199844a2fe20c3c8c5030e0bb43644187918a0d641a6866502fe1fe4012893f03d622cc0d18b9d1c4e160c4c540df81de037a0c2c2e90f1503960728300813f01d4058809f089e2524298418398b600020c0c18112aa16f44a94181830225442e18952830311cc62d89568093247435288d6802f005c024403f802e00fa079c01701e505f600b81868043005c010417b802e320a0b2c0170b4502f600b80bc82c7005c34e415d802e11620abc01718d5054e00b8cb082a3005c325414b802e19ca0a2c0170cdd04ee00b86e08263005c3364015802e0052085c0170c8d03de00b86e281bf005c63440bf902e1e42052c527032201a43e485b5062a20f411b8285014a04ec2b8408b9b8e18946fe40899d862582043c5cb0b9a2e9a042c8c10faa02644194083951a02c200bcc5b004a005c042814b010605dc14987510b7e0d0200bcd17002e0224379814b0dea02fc37780831e0a021a044c017004a1bc40a586f5017e1bbc06f86a505761c140458089042e087437e884719b21c0a06fc017017e054437740879a561c12042c0170296021c04286f501ee1c7205fc0bf002e021c04580df0a221bea06fcd1701bd03de6948744817f005c05f80df01ee346468b86f881ef037c041801701ee18e433440f7802e345c258870481bf052c3a785bd0ea216c476d8082817f0d64041814b0a4a1a4405f874f0b7a1d4205fc0830a4a005c1ac8691017e16f468b8702817f005c334408382961d5c00b8d170e11005e00b81450e32005c04580890f6234443ce80690efa346443687b6802f052c00f8083002e037c05f810b18ee03da085c18903e208b207bc0170692021458140bf817e2c5a06fc0830a5e037c0458085002e2c2206fcc4d01060f6c04f815c8107005c1b38083010e021404485270322144c06f81bf15c60a1414180f7085a19ac0988455184503de2938367032206fc228866a802f005c0558367010e022c0a986390b62115c46880f7021614443b8410b82c6055a07bc6390b6202ac043808b011203dc0858b45053a177a0b1c08b010a1e8c3bb877e82af021c0ab4153802e054c3a883690d521cf20a9c0ab1a32054a00bc191002e18e4055815d8e5a021c04580891a321eac386878c82af1e046cb878882a716f43ba401783660d9c2ff80170c6d054604280890529052e0a581510f461e4a0a8c7a30ed2140c3bf85051a9e1d820a5c4850295005e012801682971ec4012814b0e12149c1b080870116007c0c8803d014216f43db88670e5617bc51f8949092e14d20a5c14b004a1cc20a5c087010a054438c8d290f0e069c0a5873a82a339643c3828b0f6e16f43d8414b874a022c04280891ace1e7476983d70ef90516144801e8287237446689b5032d04e605c88b2825b200c0f5894c824f18f422b40238046007a015c403076a00aa092c403080a00c412e41238b1e164c2564121804a03f2088c59b00010436414895882170dcc04f852707b5012e0c8804a82130fc45f740b181621b12013c027025902ee44780ba8167223c0594029805a00a207ecc5b11d103ce24d82d681d315742b440e5852238f205cc0b901c6039407480fd074a03cc1eb8c5b0ff23a844c540fd81ca03cc07ac069003d03ce0798c5b1346007c078c87901e103ce1d28c5b01e60bb442b87f912fe268c76983f91d42262c25a876b01e103ce43c8c5b134603c62e1800081d3038c05c80e901e230643ae40e98aa61d742aa85f105da22943ac823d02960c9a072c33505da3c0c314875b06063c143ae40b981c603a4256886d0fae16b405c883518b623f40728c6311e223ac0f58ae502ee23ca05cc0b918b623f2074c5bd11f103963eb80e511e6077c28a84a281cb047c63f8ea9042e0e944a040e381c603cc0728937009a18f445580e9151e23d416f82fd16aa0b540be40e586d2039447a40f381c605dc07440e581c63c1407440e381c6) (q (ReplayFast.packedGroup 6 0x1c4c009403b866a204a00ac01518b600ec4fe85d710ed00ee00a8c5b007601c62de89fc80831404040869b05f21f3a01dc0150076316c4ff403b98b6010401d801513e6231400a88068083005462d887113fd00ee01286ea802b20a40098025042a005401d870f11a900ee46189bb1c1a233a00ac829002600546a78215139e26ec0204015842a0d1c4148013002a00ec020c70f13a900ee6eb89d10b2608bc4628864802b20a4706801280170b74347883a801300ec020800b0bd617a4004807704d21612004c0150c4618ac2ed801300e218042ff8331001229e42098a7c8083004c038804114d210645374041802601c40208a67084a29ba038c00b0c0217ac2f485ff00e200ec4b78a81001216141348a6a80e300ec03840778082004c00a86230c56176c31686010bfe180c0048d6f14ca29f453a847b0b9e094a038c5ff0c06141a01dc081001500e620f8012801725bc2ff860301c60ccc005816f0072316c01d8a7f06d2041201dc03b0016316c2f585e90bfe1a3466483088073038c005816f0686180c0c0803909de29ea01cc0e30686005407c80a30076174445b86010bfe18143098967060e228a005c015007609d462d80a301f2038c0ac8333068617fc00582170072180430184c90576180c30085ff0c0a0c0441988cd09de07ac0a181971caa1f5201cc5ff0c0a316c4518e6f11dd002e071834301b60ccc07c800b014600ec0688c5b02b2085c01c85ff002a26ac3008077051201ec0a680710d4a24920a6c1190c0618042ff8605119a13bc0f5814d028501c62ee83070ba2295c352807082b32714522407b857e01ea03bc5ff0c0a056403b82170bfe181415d84fd1065056630085ff062503e600a803b04f20ccc07c85ff097503e600a803b116e17fc30286a501f9038e00a803b04f1002e511800b142a038c06d801302d2110a005c15901f2002a0acc0e301b6110c00940f982de288a005c11901c628945158a2f01f2118423184691452284c04980db002600ec00a862d0c5e09d413c8443087a05841cc853313da002c1078ef881f3036c515803b143a01940518a1901c6004c00a82790886058450b81c902c9038e0688217074a28ac05186010bfe28c42e88c5b1422364c50540db8076005413a84090c02180c06d80e3144a28ac3888391144e105451840e381b628ac2108a3081b7038c07c8a7101b629f207cc0e3081203e430086030076005434f8cb281c7198c068c03b01a10106301860107be18b43158040814700545308a210076294c4d5801514be028c5a88a3a814700540b0815914c614ec521404195ee0fda01dc03b0bfe030201dc0e30146061c1988a7d007629441308a6e8077173c3008603007610242118a7507be2bdc2308041147100ee01d85ff0c0a173c07e86010c06211410e8a0b0c2e27720c3c0a31461038e051801514c9028e07180150146098452f40e381c600540518a2114c210bc2ba8a4b16ba14e2071c0150146172c53040a38b9a15d4071818708122d5c36f80a2830f1804301801301b610742178a7714e232cc1ef8af700b6118451a80411499038e300860314561744071801301b610545128a2707be2bdc65984611426016c0208a1a81c728ac2e88575030e185451684091456174400a86010c5e17fc31586050b4a282c36d86c11446098450d80e304b210cc1578a2712fa225c51441878bfe180c308412388122d5a088c58f0221038e50d85611449034600a82748147196c2c84071973e0342030cc5b13d50056038801504ce0994511401581c6018430086230bfe18ac00a82710baa0024537401598b6038c03880610c5a17fc315800101460e1c00a40e38bd617a42c280e30661028e03880610c0217fc30180a281c718ac03080710c5a18042ff860304ce097c5188a1b18b6038c1fb80a387be028c51240e398b601c40308c07145218042ff8af71bea289450f85610b522822038c07100c218ac603862d0246038c1fb41238c02180c03083df002617fc2138507024505363d387d480e301c4030801313860184009842f083a29da091ca7308522a0207cca77083a29f2071caf708f5036e2148421145501e627b80f880c317fc030807907f625bc060407998b601e427680810bfe25bc21e8331074a000407184930956036a071ca790afa038c52d40db898e124a03cc06112de31142ff83fb018101de451807911dd018603b808100c101e6774884e80c318b42f7862f0c4618ac29b8a2f00f201841a686591ae2036c51e8b5114b209945364079866629b203bc5e900ee0ccc0a6407781021024091826504d617bc31789490bde18bc5178a59149e00ec0ff834d00f235c43298a3d18f201da091c5ef0c5e252453640e384ca29ba04ec5c3013902e650085bd140502762df8a06802b28742be8a268027005400982970139004e05c8015013a038c5c9830d002602740c08123095a0cd412b8c1b002213b429f853d03da079424e80f682471c8c04e40e3802a0316186803e817300541868013007e261200ac09d01722e4c07180c5002a3b6c04e40e386d202e404e8293007e23ca05cc01311ee1c540c68013009a22b44c280b91ba61fd205cc2130139004e2ba875d0026236404e4013813a004c4dd8186802702e4009809d06d220d478281868173038c05c809d043a048c3528f050b86) (ReplayFast.packedGroup 6 0x940d78db90011000600080e48013316c4978c5b0082077419683088003316c004800110460134005801b13d2012c4e58d1d1d4a06ba025cc5b003627a4004804d0016010403a8a110452017a00dc04105160024165872718b6012a004cc5b0012013400580410f66085c00d85230516015c4e582270656004c1d680e880af316c020801b051628441bc80708037000410b84fb18b627a463f88228013002462d801b00820a2c1e0804b80e22842004cc5b0002009407d81ae8003316c020835f0f66149c0c8805700021944067805c8003316c020835f0f660004025846f050a12f2000cc5b0082064401e800905a6149c0508a1106be05c41a6822d1d2e16fc151800080af149c0c880a1007a0d7c02b820905a612f42378171037e0a7c0ce404d98b601043d980a5009a010416580cd107a08dc18a8879162207bc1a18272809b316c020804d035e01a40668e4480d3316c034811901760ba2026c0a9079a0132020cc5b06aa010419786450c16232c18440418686316c08289e90082310c0d7404198b604144f4892f003e208c1aa888105be0104005821d05fe232c08c8a110e1e004c1bc85010102272c30c87ce8083316c00f8823125e0b7c08289e9110221c450885bf0002074c4e583230b0e004c1d28040820b316c00f84c1004a06140d740fb830a27a202fc01318ce017a06ec0dd01f902e63f28006813b027405c40f9896a001a07ac2b1000d03c625a80fa81cb329c00340e38a36001a06dc173000d03461b5815c80f30eac009406d89e2004a005c06d0016007c40d400b801601e205bccb70a1901e601280e311b9002e03c80070966282405b8967001630345c789c080f328242de8a0b00ea036a036c025141201e40368075099d01e605b896701a2002c5c78079070614fa068ca090252001a05bc0d106e202dc77b8a0b06d22494176867b0609036e012806d81b6206c46e806d01c7277c08f84c880db27040368501011b0c8c009406d8a4612d446e8d5d0d460464095879f1b720bf449282dd00da023400040db81b603444b340db803e002c004c63d001103461b4892505da276c45380a39136001a004c3590b620022044c1170cfd00260048c7a80db0024342405b801210c201dc00919c900c60048cf4805700241054015801217f2005c4cf1411001e00a8031000e060401d8d4f0025001e00a8031000e016c4dd895f0e8e00ec009800b0a061c7c09a806d005613d4252810912b5016e00a803112b2016c4af8007002a00ec009803102ee022202dc015006225642df895b000e005401d80130062016a044ce0d0301016e7068293030100ee00388290076001c4dd80310e16257a01dc025000e20a402d803b006222640038505006223b4005834918360e044ad839f1c8100ee018810d000d00c60128369006222240038f05048900c61b4800700763c14003803b047e00ec04480310026001c14b8e0d13a9022601d8031000e02242ce80a2811300ec01880d101120aec003823f0026036c6f485630bc220544e940db80160e941d683af134e1c8443240d1800e0cdc1c0800a8113001c018803b066e0dd42e980ed06d616fc2e080f700220c1c110817b0a5e2ea41338a9e807700c400380db12360d8c0bb80131c1a2432018c00b01a204d400381930e3e140c0188369011200ec39c810f00da004c2528917076a13d408440d186d200c401f890c81132454018c007011200c478289f08063001c051800b011200c400389bb10e601a419189b68113016c038c70f0025016e11f800680630a24044400798b6001c0388e1713fd001e01288d7000e26e401889f3001621d410e82fb0bc6159c1d283ad0762004c3df89d680b308744184031811203c44fe4007801601c44ff879501a2007c07a80310e42001c02d80590589001e39080ab0b5e0d6c29683e50cce001c04f84808063007c018802f003b007411140d183f2007a057c18901b1022600f800a81070d6c0f98e5a80930ebc009403b922a26ec48d400b804a0224005808301a1002e01d80491e0a022400583690fb5002e02480890076002c08f81771d1d002e0448db903d62e740bf8e3d05fa1bdc0054089809200ec0bb8015030200543f380251ba62262041c0491e0a00ea024c0150092316c4b04049807601242d68c5b10261e5401288d7002a385c43a808901ca046408f871b13ae21ac041875f13720b3c327803307d205fc1784049804a316c409801513e627f404482b70f1e235c0578875043a0124176867b01c502be0128813002a235c0f5878f051202bc13e8d11059e0dac354854102fe2e7468a811d02e9038e000855b0235020e04185ad07ae0aaa068c3691111028e11f80128077028c01d80d1002a009407183691131038e00a82df06d2257c66f8181052616fc4ad403b8076246c06dc5bd123102be1ac8ebb069e0b740bf80af05f5034600a803b18b60b3a051c03b0fb600541b487e680770bb462d80a31026182401d832103b213341a640a398b6028c06880db10ea0dfc2df886e81b70bb434781d90b7a27f430483350641034600a802501a21bfc44c40d1802a038c06880da81c71bfc4b040db852e1bfc00a89590302047c63f8ea1168e085c1d284ed028d034600a85b91e0e034c2ce818112c2041c00940a3802a257c40881eb18b627fc03dc23f00ef))) (q (ReplayFast.packedGroup 6 0x9a04fc0ef0739024e6b68ed70532159c6c980ef0a9a2be2041c051021233140ba80f9010501c60288379013e06ec0388092813f01441bc80a281270284005407180a20de40d081b70a79018602d801c80bf0c1c10d822100be27640b1405b8002009402d81530192222c2de84bb05be0094030815280b7009444580c9016a016c028837901260464038809e812700944458355016a002c02d805106f2024c1d281910001024e02883ed01ea12a42fd85e480b702d4011888b017a0e9402d811d00b9016e012800b1116024c005821d0176016c0e340bd91160144363816500a214f43638192816b0474039805103a6222c01183550192050c02e84bb01f604241a180b51bfa2a2431280bc816b0dc410b80b5000102f60c982c0816b026476b829906da16a405e846c8167045c05d8830812305d407c84ca80e7060c2e1800080db02cc028403381f20752003c033030e001a030ceb10121014608e806106860142030c06102d60142030c02300c203ec09081691d422d1c1d284ed1a7a01b2028c0c300a1017e15e81e706e901460008161004a033402f8023003607ac028405f8046033405a80c500be3a840398c32818b03340628f151d8903360c080c3816a12ac6ef40b58046009405a818102b21e2a05ac023007e0e9476281eb037a1cfc29f405f86d2017a058c3d102e102ae08c85010389029619b80ab1542029404b8bc8814b3c0c3138625066e332c14b8c0717ae06c45e08d0907220ed406580a481573c0c3138625066e0a5c3a0809701562a6c54e8c07033e2a641c880a5076902ae3a08f030c4e189419b8297033606bc5dd8bc30722100c60380a5814a120402a80e1196502966738dfd07bd025e04b81a7036e2a7204bc1b31541001e0c689b3000d024600e82cb0e4e0d0c0c98328807f0da401f402b9c4e17b40c0401d9c2e00042de8001003a03ec09480910b86060c0128153005605a404b402b8252007407d81bd00020de40848147198a1aa40ba802a81230244094400980120da402040a19bd2000204fc00b02de076407e40939b260002041c025010502461b484ba8107142c07e405b827203f2026c093031900f60668369019d009e01280ce8047007c00ec35b004e061401e85b70156016c00e863f06f60244011403d8002009c0c2835b069a17ec01e8150804f020c026802700160d6c000809f118a1aa40508447014a0432050c54b1071027e0008083023a042422380270016152c5778e908107027c026c04d02fe020a026c04d0142049c02d880f0c7d0286026817f014200041618160809b05fc00e8083009a02866cb811e81071b54000403d82ee0d6c0c680071d2e125c15180c2804714b40558083030a08b401e80a1016a03640c58022813f016c00e822d03ee18fa013ce1710f20302011c18502ee063a00ec52d00460074013813d04450076011836700d6027c05882f5003900ae0bf802b03ba0002015c02b059907762548c0b01f101b60368c5883b7012461941918a96159c6f4819102dd076673784ba83af331400041cd839a11ac05d41d582ea038a0e6c831022e071e01b8d6d00350136012804c838b03e40ba84d8836706cc5eb41bf822e16e408d41bd8326389a028c0510a7d02b6056811680270fbc00941bb8816004a0dbc415002506d620980128367105c00941b18846004a0d7c42f0025069e20e8012834710ac00941a18832004a0cfc421002506762078012833710a40094199894a004a0cbc425002506561f88012832713d400941918b3a004a003c51d000d063e28f8006831b1484003418b88a2001a0c4c18b000d061e0ca8006830b064400341778a4e001a0bac523000d03ce1d980f282e7332c18b40a7814e0f7a0b8c50109ad054e08e8e1701f905462e181828273128408b4097812e2e72093c109023b16f4000410f81d207ac02b4107984e0542078c3ad0025039621b8ce081a33a4c08e40bb822e087408d40a9893e004a051c58d002501d6083812d021a14fc1ba85c506d613d40a98540809b16c4295804d015601d4297873480d3063c003404d809a028c03480a586d20472051c127021a01a60008cc50272001a026c2ed01e2001c04b8ca6800301a40728001017601341b480a50d52276c0514069800202ec026828900d207ac2a080d106e90136026801f01c9013602680010176043c37f80a8821f05c40b9810f06f20a6a087c0010176007c072804d021e07ac04c8369014a0dd468a82ed056e05fc1ec834c82e7007c07280011c4e02ea0b8c001017605c41b480a482e30c3401f8ec68017316c005408598b60212096cc5b025905be62d825882d3316c680416598b60a3a0b0cc5b1391056662d8b26829b316c38b414798b61ee20a1cc5b0f6904ae62d87528253316c4b9411f98b626c208ecc5b1215046e62d8862822f316c460410f98b6272a086cc5b1299042662d89cc820f316c3bc410598b6200a07dcc5b104903a662d87c681cb316c41140cf98b6228a066cc5b112502ee62d89708153316c50840a598b624ba034cc5b0f59017e62d891280bb316c441405798b6213a026cc5b1101012e62d88408083316c3f7403798b620ca00dcc5b0fa9002662d87e28003010401b8c5b004a06bc4118041000205fc1af87b3069a0bcc00482e9033614fc27683c5118a272c18e8a108013) (q (ReplayFast.packedGroup 6 0x3541e1817305b625740358ccd07ce04da002c0810b2e101c06380d502e5000e00080030a0a020423a823b17a9000e01a8011008200840af816702da2cbc58e8b4f001a0104010815f165e05b45a781c917ae000c5d3803b001e00d40088013080a2f2c5e1848f0af60012001c001006a000c020850304da2a745eb800703362eec1da839100121c42007c487174e00ec01a801100ca0104022813b0262194c0078b2f02be05540ad8a9d163a139c5a74045808207440e58b2f02b62d3a01dc04101ce03ac0b68b4e800b00d4008804102ae03dc00287d902f6057c54e40358006098c010ca9d17ae001c0cd8bbb19ba2f52001c0010082000c0998f05006a057c0b3816d165e2c745a781c901fe00840228267174d0086020803502be2cbc0b38b1d16c200440098bcb004200040208035000604cc0284035809609da001c003049209dc01a8bcb16c2000c020815f02ce2cbc58e803b00432f0c1c78020807701040af8b2f02ce2c740b68b4f000600ec006c575001900ee00080410a06096c1da856f008e2eea01ac003002700040208c071786140c5eb8097009a06740af816702da01f45808bbb165e2c745a78d5f00261184279400396c20104008804b02ce05b41338b1d169e2e9c5eb8003009a00d2001c0010046012c02a8607172a189c12a808b17ae1d04133804102da2d3c03f8b6100762eec2b0819d1786000c043839b07fa091c057805680770004303808b008201f4281806f054600ea02bc18d09722f5202ac04b04ce2e9c020816d169e03ac0af8b2f0392059c58e80ff17ae2d84022830d04821a04341865f01362c040268bcb00aa0f841ce8bc280ab01045dd819d178601460728bd4809b000402085031ac2301c5dd819d1785011600080eb16c201145eb80410a0607bc0928b99178608040ce82a917762f2c6b08035806a2c02025c001153a010428180a517ae001c0cd81251776181c04583df19662e5402a86250c4e0fda020c001183601045e983b51776065c5eb4047813a01240e0404197a62f0c0d08bd6807b00f4011818103d601dc000802303020da4020836312210106011818106d21cda01ec023030207ac03d8000806f000478288fe8067078403b402985a200a2013c1951151008e2428000803b066429e401b803600740d7819f1551007655b819b17cd006e55f8bed03622ff200bc0971536001e04b80071791002e1498000801300043038798800f06bc5e1400180b6007401280170016009c00380a3002e002c00d8027000e172402d8001015201d2003c05102ea03e40118009113a10442ab855516d6001a013c00b00a2005c07c81750012009c0588164804f0374013818300a2005c00480a307a22a2428a80f4804f15d4060401b802e006c028800902ea03e4011802700d204fc4698017004e06240058051006e04d4028817501ea070c3fb8032806f005c028805b01f221b40138189003606ac0d681c501ea05b420081f50066035c3434033801201443de85370065009e00b800b00a205d407c80db031a216c5fc401b80a2005c07c800900360f245fc401b80a2005c0ba80f90016006c01380690172063424b868d037217d4397402780a2002400b817501f2008c11e401b80a2005c0ba80f90036008e047804c80370144097823d0011005e039800b015a002c259850d0012000466285a70f760342005c06d0013008c01280610036012c00481d70235002600d800b004e12cc287801709d6040c0bf8c0506d60da40048037007a0bb469f834c806f018c10e8e0310620bec023838d05c2041c0a4401b80c2014407c80371162016c013836b00360534087854102ba0dd200dc00b00a203e40ba850b004a014401b80270096006c04280ab1c7900de046805b0046012c09680768013012c004802780b60074011800b00b6012c086805b0082015c01384a10252009477d80ce804f016c0208057004e016c2a081e3025607a404c846d0922051435a814b0da235b41d38ed9089a12cc01b82df06dd012e00b805b00a20de402c804b0dda0832025c0610046017402580e880bb01441bc81bc80970094025805106f2005c005821d0b7220c417d81971aad0166012805106f201dc00580510a52008c07c805b003a012c285810e8097008c028837900b6006c0de80ce802f008c00b403d80b600f201bc0b70001005e03080710016016c00b803700120104094810d004a033c2dc821d0b9a0a62004c02500b6002c02580fb003616e400483770221012e00580dd01a6020c000403780b6005c005805700ba03a41b583690096009401b837700ce060c08883f507e6017a00bc07100b6002c00b805706d6009402d80e90236015c2e48067006e276402c821b0122024c08783748127046c033809308e2073424783ba8127019c24580de8123016c08780f30a81016602d8051106202446028463021e150200bc0710016014400b8105004a006c10e809105f601646028cc505c60b8423385a1070a359a00bc0710016005c04980250165024e038805b021a0dac096800b00b604341ba82b9004a05f40df40178016005c07883a507d60144280843e802f1724033800b0126072c6b6848b01da005c1ae8baf0dba02840db85770245024e005809900ce016c6b68ed309160e3c0d281a9039e0404049821f04320874085809f06ea) (ReplayFast.packedGroup 5 0x1a000c0028001000a057c00180570465000602c80008007000c00280590012001c0078016801300442c58003000a004402c80090026003c0058afb029e035400a4011800a000c02c800f00222bec0a780d5002e0056684801a8023000c0088055004218a40168019005e1d52008c00500b2003c0928016801f000c0af8004801700bc1ab8cdb0035001e2018405005e03540a7400380b6002c00180610c4a154c2b5800f19ba189c6038055000e001468480cb07fa08f400a824f031d003e0058003000e002413180168007002c003823700220074002801300ce13b4012831108060e6c00186310c6616cc0238179017e00a42598d85001d0076001800b000e00441318067012a00d2008c0170016001c11b8067024a10140088278800f00140058065000e1c6c13d81670ada15cc02785f10042189c033805b00ba004c01888b9011205fc33f83a5003a329c034401d800a13b4619800f803a003a003c05b00160194033800509da189431886330b6a16cc01085f1000615bc1d28013000e09ec0b38141186600f4014400b8056007c005800500b200cc00284ed004e008c1b4891e80670014276801d03b60102015c01f000a016401c84ed006601446198053005500ce01f801f800a016401c804d003e0da402885d5011a16bc01b401f80720134002805909da00741b489108017016c031800b000602a40cc804b06d22422005c0050026002c00f8055004218a4390806b072600cc053402380920e8c002400b8076000c031800509da0664005804306d2248a005c0450016008a021c19900860da43f04043800a13b402180130079010e0248b908077018c01280030332010c1b4803a80b701640024039802600160028002806b00d40cc83691251001602f8005007100d60cc80348073016c01c83b500da068c0da8bc880db016c01c83b5178a06dc5ed403980b600e45de81bb178a33845ec403980b600e40da8bb7080a06d45db8499177d011e6038ce101c5005608a8113002900a605481991001001e1158028800b0014003402b809a012403c8046800302940004023804600aa033c9bb00010196045800080c704cc00040619b8e000202fcccb000101763f5800080b7306c00040598a0a000202bc60900010156303800080a318e4000404d80460602025c0231295011e0118944808b008c3f640418046259201dc023114100d6011896a8043186c00040138a060002008c0230bb1003e01e880a801b0d24000400580020a4c2818004800f000411a80230002141423a874d010231142f88443080e21741c880d7018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24067 : (runProg 6 (evenMask 217) (s24067,get4 s24067 0) p24067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u47 := (R u63 (R u48 (R u43 Z2407 43) 48) 63)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u23 := (R u55 (R u31 (R u7 Z1149 7) 31) 55)
  have u95 := (R u31 Z1553 31)
  have u119 := (R u55 Z2825 55)
  have good : Claims4 f s24067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5009,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5853 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1814,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5308 u117 117),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R Z1049 u23 23) u29 29),(R Z6694 u116 116),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,(R Z1974 u104 104),Z3424⟩,⟨⟨(R u1 Z392 1),Z5456,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6996 u28 28) u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u76 Z2283 76),(R Z4106 u117 117)⟩,⟨⟨Z603,Z5664,Z603,Z603⟩,⟨(R Z1655 u95 95),(R Z7593 u28 28),(R Z1655 u95 95),(R Z1655 u95 95)⟩,Z2659,Z4567⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5051 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z5986,Z884,Z884⟩,Z1830,(R Z3123 u116 116)⟩,⟨⟨Z287,Z5349,Z287,Z287⟩,⟨Z1114,(R (R Z6846 u28 28) u116 116),Z1114,Z1114⟩,(R u48 Z2044 48),Z3517⟩,⟨⟨(R Z461 u12 12),(R Z5495 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1390 u95 95),(R Z7153 u104 104),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2346 u125 125),Z4291⟩,⟨⟨Z663,(R Z5702 u117 117),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z7675 u47 47),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2683,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5220,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z6278,Z908,Z908⟩,(R (R Z1869 u104 104) u116 116),Z3317⟩,⟨⟨(R u71 Z319 71),Z5371,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u23 23),Z6884,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,Z2136,Z3642⟩,⟨⟨Z485,Z5598,Z485,Z485⟩,⟨(R u76 Z1436 76),Z7335,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64) u176 176),Z4364⟩,⟨⟨Z703,Z5741,Z703,Z703⟩,⟨Z1740,(R (R Z7746 u28 28) u116 116),Z1740,Z1740⟩,(R u63 (R u55 Z2833 55) 63),Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5265,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R Z6514 u104 104),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1924,Z3375⟩,⟨⟨(R u7 Z337 7),Z5409,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),Z6919,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u43 Z2191 43),Z3800⟩,⟨⟨(R u76 Z582 76),Z5630,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),(R (R Z7526 u28 28) u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2576,Z4483⟩,⟨⟨Z758,(R Z5779 u117 117),Z758,Z758⟩,⟨Z1760,Z7799,Z1760,Z1760⟩,(R u57 Z2945 57),Z4963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5017 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5858 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1818,(R u121 Z3048 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z6746 u116 116),Z1076,Z1076⟩,(R u7 Z1981 7),Z3441⟩,⟨⟨(R u65 Z421 65),Z5461,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R Z7024 u47 47),Z1339,Z1339⟩,Z2295,Z4115⟩,⟨⟨(R u93 Z628 93),Z5669,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1659,(R Z7609 u47 47),Z1659,Z1659⟩,(R Z2663 u116 116),Z4627⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5197,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z6006,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1834,(R u126 Z3203 126)⟩,⟨⟨Z292,Z5355,Z292,Z292⟩,⟨Z1125,(R Z6860 u47 47),Z1125,Z1125⟩,Z2083,Z3524⟩,⟨⟨(R u76 Z469 76),Z5500,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1422 84),(R Z7168 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2391 126),(R Z4299 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5711,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1720,(R (R Z7694 u28 28) u47 47),Z1720,Z1720⟩,(R u55 Z2735 55),Z4704⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5239,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z6342 u116 116),Z917,Z917⟩,Z1893,Z3322⟩,⟨⟨(R u71 Z324 71),(R Z5378 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,Z6888,Z1217,Z1217⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3651⟩,⟨⟨(R Z514 u12 12),(R Z5604 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7388 u104 104),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u57 Z2509 57),Z4447⟩,⟨⟨(R u7 Z710 7),(R Z5747 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R (R Z7752 u28 28) u116 116),Z1746,Z1746⟩,Z2878,Z4940⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5272,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R Z6542 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1937,Z3382⟩,⟨⟨(R u7 Z341 7),Z5415,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z6926,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171),Z3854⟩,⟨⟨(R u76 Z588 76),(R Z5643 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z7539,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4495⟩,⟨⟨(R u48 Z773 48),(R Z5784 u117 117),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1764,(R (R Z7810 u104 104) u116 116),Z1764,Z1764⟩,(R u121 Z2949 121),Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5033,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5869 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1822,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5324,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z6762 u116 116),Z1088,Z1088⟩,(R u55 (R u7 Z1993 7) 55),Z3471⟩,⟨⟨(R u65 Z428 65),Z5470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1358 31),(R (R Z7029 u104 104) u116 116),(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z4233⟩,⟨⟨(R u93 Z635 93),Z5685,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1689 65),(R Z7618 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2668,Z4642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5204 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z6022 u116 116),Z899,Z899⟩,Z1838,(R u126 Z3207 126)⟩,⟨⟨Z296,Z5360,Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z6866 u47 47),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2093 57),Z3550⟩,⟨⟨(R u76 Z477 76),Z5506,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1427,(R (R Z7254 u28 28) u47 47),Z1427,Z1427⟩,(R (R Z2449 u107 107) u112 112),Z4307⟩,⟨⟨Z683,Z5715,Z683,Z683⟩,⟨Z1729,(R (R Z7725 u104 104) u116 116),Z1729,Z1729⟩,(R u126 Z2813 126),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5247,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z6394 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1899,Z3328⟩,⟨⟨(R u71 Z329 71),Z5392,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,Z6893,Z1223,Z1223⟩,Z2171,Z3670⟩,⟨⟨(R u76 Z573 76),Z5612,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7469 u104 104),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u57 Z2522 57),Z4459⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5763,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1752,(R (R Z7757 u28 28) u116 116),Z1752,Z1752⟩,Z2897,Z4947⟩⟩,⟨⟨⟨Z141,(R Z5288 u117 117),Z141,Z141⟩,⟨(R u84 Z1013 84),(R Z6610 u104 104),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3388⟩,⟨⟨(R u71 Z361 71),Z5443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z6953,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u43 Z2244 43),Z4059⟩,⟨⟨(R u76 Z592 76),(R Z5648 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,(R (R Z7559 u104 104) u116 116),Z1606,Z1606⟩,Z2611,Z4523⟩,⟨⟨(R u76 Z785 76),Z5825,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u43 Z1773 43),(R (R Z7825 u104 104) u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u121 Z2955 121),Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z5970,Z871,Z871⟩,Z1826,(R Z3118 u116 116)⟩,⟨⟨Z267,Z5344,Z267,Z267⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6840 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2021 71),Z3500⟩,⟨⟨Z440,(R Z5484 u117 117),Z440,Z440⟩,⟨Z1376,Z7091,Z1376,Z1376⟩,Z2339,Z4247⟩,⟨⟨Z652,Z5696,Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z7647 u28 28) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2674,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5212,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z6094 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1859,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z304 7),Z5367,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,(R (R Z6876 u104 104) u116 116),Z1196,Z1196⟩,(R u121 Z2119 121),Z3632⟩,⟨⟨(R u76 Z481 76),Z5593,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1431 84),(R (R Z7285 u104 104) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2453 u107 107) u127 127),Z4340⟩,⟨⟨Z699,Z5730,Z699,Z699⟩,⟨Z1735,(R Z7742 u28 28),Z1735,Z1735⟩,(R Z2821 u117 117),Z4724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z6438 u47 47),Z958,Z958⟩,(R Z1920 u117 117),Z3357⟩,⟨⟨(R u71 Z333 71),Z5403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1228,Z6897,Z1228,Z1228⟩,Z2185,Z3756⟩,⟨⟨(R u76 Z578 76),Z5626,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7491 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u121 Z2547 121),Z4464⟩,⟨⟨(R u71 Z742 71),Z5774,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z7763 u28 28) u47 47),Z1756,Z1756⟩,(R (R (R Z2927 u104 104) u116 116) u119 119),Z4956⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5299 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6646 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z1960,Z3415⟩,⟨⟨(R u71 Z368 71),(R Z5450 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6976,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,(R u48 Z2253 48),Z4079⟩,⟨⟨(R u76 Z596 76),Z5657,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1649,(R Z7589 u28 28),Z1649,Z1649⟩,(R u55 Z2620 55),Z4545⟩,⟨⟨Z798,Z5830,Z798,Z798⟩,⟨Z1794,(R (R Z7835 u104 104) u116 116),Z1794,Z1794⟩,(R u121 Z2962 121),Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5854,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1815 u107 107),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z194,Z5310,Z194,Z194⟩,⟨(R u93 Z1051 93),Z6713,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z1975,Z3425⟩,⟨⟨(R u1 Z398 1),Z5458,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R (R Z6998 u28 28) u47 47),Z1336,Z1336⟩,(R u76 Z2284 76),(R Z4107 u117 117)⟩,⟨⟨(R Z620 u29 29),Z5666,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1656 u95 95),(R (R Z7594 u28 28) u47 47),(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R (R Z2660 u116 116) u119 119),Z4571⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5052 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R Z5990 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1831,(R u126 Z3200 126)⟩,⟨⟨Z289,Z5350,Z289,Z289⟩,⟨Z1118,Z6856,Z1118,Z1118⟩,(R u48 Z2045 48),Z3519⟩,⟨⟨(R Z462 u12 12),Z5496,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,(R Z7156 u116 116),Z1391,Z1391⟩,(R u126 Z2380 126),Z4294⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5703 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1706,(R Z7676 u116 116),Z1706,Z1706⟩,(R Z2689 u20 20),Z4699⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z6306,Z909,Z909⟩,(R (R Z1870 u104 104) u116 116),Z3318⟩,⟨⟨(R u71 Z320 71),Z5374,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u23 23),Z6885,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,Z2145,Z3645⟩,⟨⟨Z491,Z5600,Z491,Z491⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7336,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R u48 (R Z2479 u47 47) 48) u64 64) u176 176),Z4422⟩,⟨⟨Z704,(R Z5743 u117 117),Z704,Z704⟩,⟨Z1741,(R (R Z7749 u28 28) u104 104),Z1741,Z1741⟩,(R u63 (R u55 Z2836 55) 63),Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5266,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z6518,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1925,Z3376⟩,⟨⟨(R u7 Z338 7),Z5410,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),Z6920,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u43 Z2198 43),Z3823⟩,⟨⟨(R u76 Z583 76),(R Z5639 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1544 126),(R Z7527 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4490⟩,⟨⟨(R u48 Z762 48),Z5780,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1761,(R Z7801 u116 116),Z1761,Z1761⟩,(R u57 Z2946 57),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5018,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5860,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1819,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5321,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z6757,Z1077,Z1077⟩,(R u7 Z1984 7),Z3443⟩,⟨⟨(R u65 Z422 65),Z5462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R Z7025 u116 116),Z1340,Z1340⟩,Z2313,Z4203⟩,⟨⟨Z629,Z5670,Z629,Z629⟩,⟨(R u1 Z1663 1),(R Z7613 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2664 u116 116) u119 119),Z4631⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5198,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R Z6010 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1835,(R u126 Z3204 126)⟩,⟨⟨Z293,Z5357,Z293,Z293⟩,⟨Z1126,(R Z6861 u116 116),Z1126,Z1126⟩,(R u57 (R u43 Z2086 43) 57),Z3545⟩,⟨⟨(R u76 Z470 76),Z5501,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1423 76),Z7173,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u126 Z2393 126),Z4302⟩,⟨⟨Z679,Z5712,Z679,Z679⟩,⟨Z1723,(R (R Z7695 u28 28) u116 116),Z1723,Z1723⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5243 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z6358,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z1894,Z3323⟩,⟨⟨(R u71 Z326 71),Z5379,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),Z6889,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3661⟩,⟨⟨(R u76 Z522 76),Z5605,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),(R Z7393 u116 116),(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,(R u57 Z2512 57),Z4450⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5748 u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1749,(R (R Z7754 u28 28) u104 104),Z1749,Z1749⟩,(R u55 Z2884 55),Z4941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5273 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R Z6554 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3384⟩,⟨⟨(R u7 Z342 7),Z5431,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z6928,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171),Z3866⟩,⟨⟨(R u76 Z589 76),Z5644,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z7541 u104 104),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,(R Z2607 u116 116),(R Z4498 u117 117)⟩,⟨⟨(R u48 Z774 48),Z5786,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1765,(R Z7813 u116 116),Z1765,Z1765⟩,(R u121 Z2951 121),(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5034,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5954,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1823,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5325,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6767,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u55 (R u7 Z1996 7) 55),Z3491⟩,⟨⟨(R u65 Z430 65),Z5471,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z7032 u116 116),Z1369,Z1369⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4239 u117 117)⟩,⟨⟨(R u93 Z641 93),Z5693,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1692 65),(R (R Z7624 u47 47) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2669,Z4643⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5206,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z6030,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1846,(R u126 Z3208 126)⟩,⟨⟨Z297,Z5361,Z297,Z297⟩,⟨(R u71 Z1161 71),(R Z6867 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 (R u43 Z2095 43) 57),Z3551⟩,⟨⟨(R u76 Z478 76),Z5588,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7273 u104 104),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z4321⟩,⟨⟨Z687,Z5727,Z687,Z687⟩,⟨Z1731,(R Z7728 u116 116),Z1731,Z1731⟩,(R u126 Z2815 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z6406,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1902,Z3351⟩,⟨⟨(R u71 Z330 71),(R Z5393 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,Z6894,Z1224,Z1224⟩,Z2177,Z3689⟩,⟨⟨(R u76 Z574 76),(R Z5613 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z7472 u116 116),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,(R u121 Z2535 121),Z4461⟩,⟨⟨(R u71 Z733 71),(R Z5764 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,(R (R Z7759 u28 28) u104 104),Z1753,Z1753⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5289,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1017 84),Z6614,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1955,Z3390⟩,⟨⟨(R u71 Z362 71),Z5444,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6956 u47 47),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u43 Z2245 43),Z4063⟩,⟨⟨(R u76 Z593 76),Z5650,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u31 Z1614 31),(R Z7561 u47 47),(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R Z2612 u116 116),Z4531⟩,⟨⟨Z787,Z5826,Z787,Z787⟩,⟨(R u43 Z1779 43),(R Z7828 u116 116),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u121 Z2956 121),Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5045,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5974,Z873,Z873⟩,Z1827,(R Z3119 u116 116)⟩,⟨⟨Z268,Z5346,Z268,Z268⟩,⟨Z1103,(R Z6841 u28 28),Z1103,Z1103⟩,(R u48 Z2032 48),Z3501⟩,⟨⟨Z446,Z5485,Z446,Z446⟩,⟨Z1377,(R Z7097 u28 28),Z1377,Z1377⟩,(R Z2342 u125 125),Z4262⟩,⟨⟨Z653,(R Z5698 u117 117),Z653,Z653⟩,⟨(R u65 Z1700 65),(R (R Z7649 u28 28) u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2677,Z4683⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z6190,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1865 u104 104) u116 116),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z310 7),Z5368,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1197,(R Z6878 u47 47),Z1197,Z1197⟩,(R u121 Z2126 121),Z3633⟩,⟨⟨(R u76 Z482 76),(R Z5594 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u76 Z1432 76),(R Z7297 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u48 Z2472 48),Z4350⟩,⟨⟨Z700,Z5738,Z700,Z700⟩,⟨Z1736,(R (R Z7743 u28 28) u104 104),Z1736,Z1736⟩,(R u55 Z2826 55),Z4921⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5262,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R Z6442 u116 116),Z961,Z961⟩,(R Z1921 u117 117),Z3359⟩,⟨⟨Z334,(R Z5404 u117 117),Z334,Z334⟩,⟨Z1232,(R Z6898 u47 47),Z1232,Z1232⟩,Z2186,Z3793⟩,⟨⟨(R u76 Z579 76),Z5627,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7506,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u121 Z2548 121),Z4470⟩,⟨⟨(R u71 Z746 71),(R Z5775 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R (R Z7764 u28 28) u116 116),Z1757,Z1757⟩,(R (R Z2928 u104 104) u119 119),Z4958⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5301,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6674 u104 104),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z1971 u104 104),Z3418⟩,⟨⟨(R Z386 u104 104),Z5451,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6979 u47 47),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u48 Z2254 48),Z4091⟩,⟨⟨(R u76 Z597 76),(R Z5659 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1652,(R Z7590 u28 28),Z1652,Z1652⟩,Z2623,Z4546⟩,⟨⟨(R Z808 u112 112),(R Z5832 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1797,(R (R Z7844 u104 104) u116 116),Z1797,Z1797⟩,(R u121 Z2963 121),Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5015,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5855,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1816 u107 107),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5315,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),Z6741,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z1976 u104 104),Z3427⟩,⟨⟨(R u65 Z415 65),Z5459,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,(R (R Z6999 u28 28) u116 116),Z1337,Z1337⟩,(R u76 Z2288 76),Z4111⟩,⟨⟨Z621,Z5667,Z621,Z621⟩,⟨(R Z1657 u95 95),(R (R Z7595 u28 28) u116 116),(R Z1657 u95 95),(R Z1657 u95 95)⟩,(R (R Z2661 u116 116) u119 119),Z4582⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5054,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5998,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1832,(R u126 Z3201 126)⟩,⟨⟨Z290,Z5352,Z290,Z290⟩,⟨Z1123,(R Z6858 u104 104),Z1123,Z1123⟩,(R u48 Z2047 48),Z3521⟩,⟨⟨(R Z464 u12 12),Z5497,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1392 u95 95),(R Z7158 u104 104),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u126 Z2382 126),Z4295⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5705,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1712,(R (R Z7679 u47 47) u104 104),Z1712,Z1712⟩,(R Z2691 u20 20),Z4701⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5236,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R Z6330 u104 104),Z910,Z910⟩,Z1871,Z3319⟩,⟨⟨(R u71 Z321 71),Z5376,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z6886,Z1212,Z1212⟩,Z2151,Z3647⟩,⟨⟨Z493,Z5602,Z493,Z493⟩,⟨(R u84 Z1438 84),Z7337,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z4431⟩,⟨⟨Z705,Z5744,Z705,Z705⟩,⟨Z1743,(R Z7750 u28 28),Z1743,Z1743⟩,(R u63 (R u55 Z2839 55) 63),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5269,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z6526 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1928,Z3378⟩,⟨⟨(R u7 Z339 7),(R Z5412 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R Z6922 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u43 Z2204 43),Z3824⟩,⟨⟨(R u76 Z585 76),Z5640,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1545 126),(R (R Z7528 u28 28) u47 47),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4491⟩,⟨⟨(R u48 Z768 48),Z5781,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1762,(R Z7808 u104 104),Z1762,Z1762⟩,(R u57 Z2947 57),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5019,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z5864 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1820,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5322,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z6759 u104 104),Z1079,Z1079⟩,(R u55 (R u7 Z1987 7) 55),Z3446⟩,⟨⟨(R u65 Z424 65),Z5465,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z7027 u104 104),Z1341,Z1341⟩,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z4215⟩,⟨⟨(R u93 Z631 93),(R Z5683 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1666 1),(R Z7615 u47 47),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2665 u119 119),Z4639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z6014,Z895,Z895⟩,Z1836,(R u126 Z3205 126)⟩,⟨⟨Z294,Z5358,Z294,Z294⟩,⟨Z1127,(R Z6864 u104 104),Z1127,Z1127⟩,(R u57 Z2089 57),Z3546⟩,⟨⟨Z472,(R Z5503 u117 117),Z472,Z472⟩,⟨(R u84 Z1425 84),(R Z7217 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u126 Z2394 126),Z4303⟩,⟨⟨Z680,(R Z5713 u117 117),Z680,Z680⟩,⟨Z1724,(R Z7723 u104 104),Z1724,Z1724⟩,(R u126 Z2809 126),(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5244,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z6382 u104 104),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z1897,Z3325⟩,⟨⟨(R u71 Z327 71),Z5380,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1221 84),Z6890,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3663⟩,⟨⟨(R u76 Z525 76),Z5606,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),(R Z7413 u28 28),(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩,(R u57 Z2516 57),Z4451⟩,⟨⟨(R u7 Z716 7),Z5750,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z7755 u28 28),Z1750,Z1750⟩,(R u55 Z2885 55),Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5275,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z6558 u28 28) u47 47),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3385⟩,⟨⟨(R u7 Z343 7),Z5435,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6936 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2242,Z3868⟩,⟨⟨(R u76 Z590 76),Z5645,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z7557 u104 104),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,(R Z2608 u116 116),Z4505⟩,⟨⟨(R u48 Z778 48),Z5823,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u43 Z1767 43),(R (R Z7815 u47 47) u116 116),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u121 Z2952 121),Z4988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z5958,Z859,Z859⟩,Z1824,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z247,Z5340,Z247,Z247⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6808 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2016 71),Z3495⟩,⟨⟨(R u65 Z431 65),Z5482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R Z7058 u28 28),Z1370,Z1370⟩,Z2330,Z4243⟩,⟨⟨(R u93 Z644 93),(R Z5694 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1694 65),(R (R Z7625 u104 104) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2671,Z4644⟩⟩,⟨⟨⟨Z35,Z5210,Z35,Z35⟩,⟨(R u84 Z902 84),(R Z6082 u104 104),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1848,(R u126 Z3209 126)⟩,⟨⟨Z298,Z5363,Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z6874 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2115 121),Z3610⟩,⟨⟨(R u76 Z479 76),Z5590,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1429 84),(R Z7276 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2451 u112 112) u127 127),Z4322⟩,⟨⟨Z695,(R Z5728 u117 117),Z695,Z695⟩,⟨Z1732,(R (R Z7730 u47 47) u116 116),Z1732,Z1732⟩,(R u126 Z2816 126),Z4721⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5254 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z6410 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1908,Z3352⟩,⟨⟨(R u71 Z331 71),Z5394,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),Z6895,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2180,Z3691⟩,⟨⟨(R u76 Z576 76),Z5614,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z7481 u104 104) u116 116),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u121 Z2541 121),Z4462⟩,⟨⟨(R u71 Z736 71),Z5765,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,(R (R (R Z7760 u28 28) u47 47) u104 104),Z1754,Z1754⟩,(R (R (R Z2925 u104 104) u116 116) u119 119),Z4950⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5290,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6622 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1956,Z3412⟩,⟨⟨(R u71 Z363 71),Z5448,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6961 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u48 (R u43 Z2247 43) 48),Z4071⟩,⟨⟨(R u76 Z594 76),Z5653,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7568 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2613,(R Z4539 u117 117)⟩,⟨⟨(R u76 Z795 76),(R Z5828 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u43 Z1782 43),(R (R Z7830 u47 47) u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u121 Z2957 121),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5047 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5978,Z882,Z882⟩,Z1828,Z3120⟩,⟨⟨Z269,Z5347,Z269,Z269⟩,⟨Z1105,(R (R Z6843 u28 28) u104 104),Z1105,Z1105⟩,(R u48 Z2038 48),Z3503⟩,⟨⟨Z457,Z5486,Z457,Z457⟩,⟨(R Z1388 u95 95),(R (R Z7132 u28 28) u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R Z2344 u125 125),Z4263⟩,⟨⟨Z654,Z5699,Z654,Z654⟩,⟨(R u65 Z1701 65),Z7661,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2678,Z4687⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5218 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z6222 u47 47),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1867 u104 104) u116 116),(R u126 Z3305 126)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5369 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1202,(R Z6879 u116 116),Z1202,Z1202⟩,(R u121 Z2128 121),Z3635⟩,⟨⟨Z483,Z5595,Z483,Z483⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7316,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64) u176 176),Z4359⟩,⟨⟨Z701,(R Z5739 u117 117),Z701,Z701⟩,⟨Z1738,(R Z7744 u28 28),Z1738,Z1738⟩,(R u63 (R u55 Z2827 55) 63),Z4926⟩⟩,⟨⟨⟨Z87,Z5263,Z87,Z87⟩,⟨Z969,Z6478,Z969,Z969⟩,(R Z1922 u117 117),Z3372⟩,⟨⟨(R u7 Z335 7),Z5406,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z6899 u116 116),Z1235,Z1235⟩,Z2187,Z3795⟩,⟨⟨(R u76 Z580 76),(R Z5628 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1539 126),(R Z7509 u47 47),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2560,Z4474⟩,⟨⟨(R u71 Z749 71),Z5776,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R (R (R Z7766 u28 28) u47 47) u116 116),Z1758,Z1758⟩,(R (R (R Z2929 u104 104) u116 116) u119 119),Z4960⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5305,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1023,(R (R Z6682 u104 104) u116 116),Z1023,Z1023⟩,(R Z1972 u104 104),Z3420⟩,⟨⟨Z387,Z5452,Z387,Z387⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6986,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u48 Z2259 48),Z4099⟩,⟨⟨(R u76 Z598 76),Z5660,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1653 u95 95),(R Z7591 u28 28),(R Z1653 u95 95),(R Z1653 u95 95)⟩,(R u55 Z2632 55),Z4547⟩,⟨⟨Z811,(R Z5833 u117 117),Z811,Z811⟩,⟨Z1803,(R (R (R Z7846 u47 47) u104 104) u116 116),Z1803,Z1803⟩,(R (R u121 Z2964 121) u125 125),Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5016,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5857 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1817 u107 107),(R u121 Z3046 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5316,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R Z6743 u104 104),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z1977,Z3428⟩,⟨⟨(R u65 Z418 65),(R Z5460 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,Z7023,Z1338,Z1338⟩,(R (R Z2289 u107 107) u112 112),Z4114⟩,⟨⟨(R Z625 u29 29),(R Z5668 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1658,(R Z7607 u104 104),Z1658,Z1658⟩,(R (R Z2662 u116 116) u119 119),Z4583⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5195,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z6002,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1833,(R u126 Z3202 126)⟩,⟨⟨Z291,Z5353,Z291,Z291⟩,⟨Z1124,Z6859,Z1124,Z1124⟩,Z2053,Z3522⟩,⟨⟨(R u76 Z467 76),(R Z5499 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1393 u95 95),(R (R Z7165 u104 104) u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u126 Z2384 126),(R Z4298 u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5709,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1718,(R (R Z7692 u28 28) u104 104),Z1718,Z1718⟩,(R u55 Z2731 55),Z4703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5237,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,Z6334,Z915,Z915⟩,Z1879,Z3321⟩,⟨⟨(R u71 Z322 71),Z5377,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),Z6887,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3649⟩,⟨⟨(R u43 Z512 43),Z5603,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u76 Z1439 76),(R Z7338 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2507,Z4440⟩,⟨⟨(R u7 Z707 7),Z5745,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z7751 u28 28) u47 47),Z1744,Z1744⟩,(R u55 (R Z2848 u23 23) 55),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5271,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z6538 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1931,Z3380⟩,⟨⟨(R u7 Z340 7),(R Z5413 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6925,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171),Z3825⟩,⟨⟨(R u76 Z587 76),Z5641,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1546 126),(R (R Z7529 u28 28) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4494⟩,⟨⟨Z772,(R Z5783 u117 117),Z772,Z772⟩,⟨Z1763,(R (R Z7809 u47 47) u104 104),Z1763,Z1763⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5032 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5866,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1821,Z3071⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5323 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z6761 u47 47),Z1082,Z1082⟩,(R u7 Z1990 7),Z3447⟩,⟨⟨(R u65 Z427 65),(R Z5469 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R (R Z7028 u47 47) u104 104),Z1355,Z1355⟩,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z4231⟩,⟨⟨Z632,Z5684,Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z7616 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2667,Z4641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z6018 u47 47),Z897,Z897⟩,Z1837,(R u126 Z3206 126)⟩,⟨⟨Z295,(R Z5359 u117 117),Z295,Z295⟩,⟨Z1128,Z6865,Z1128,Z1128⟩,(R u57 Z2091 57),Z3547⟩,⟨⟨Z473,(R Z5504 u117 117),Z473,Z473⟩,⟨(R u76 Z1426 76),(R (R Z7252 u28 28) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z4306⟩,⟨⟨Z682,Z5714,Z682,Z682⟩,⟨Z1726,(R (R Z7724 u47 47) u104 104),Z1726,Z1726⟩,(R u126 Z2812 126),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z6390 u47 47),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,Z1898,Z3326⟩,⟨⟨(R u71 Z328 71),Z5391,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z6891 u28 28),Z1222,Z1222⟩,Z2164,Z3665⟩,⟨⟨(R Z545 u107 107),Z5609,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z7448 u28 28) u104 104),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩,(R u57 Z2518 57),(R Z4455 u117 117)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5762,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1751,(R (R Z7756 u28 28) u47 47),Z1751,Z1751⟩,(R u55 Z2888 55),Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5287,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z6562 u28 28) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3386⟩,⟨⟨(R u7 Z344 7),Z5441,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z6940,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u48 (R u43 Z2243 43) 48),Z4055⟩,⟨⟨(R u76 Z591 76),(R Z5647 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u31 (R (R Z1574 u23 23) u29 29) 31),(R (R Z7558 u47 47) u104 104),(R u31 (R (R Z1574 u23 23) u29 29) 31),(R u31 (R (R Z1574 u23 23) u29 29) 31)⟩,(R Z2610 u116 116),Z4506⟩,⟨⟨(R Z779 u12 12),(R Z5824 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u43 Z1770 43),(R Z7823 u104 104),(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u121 Z2953 121),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5043 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5962,Z864,Z864⟩,Z1825,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z265,Z5341,Z265,Z265⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6823,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2018 71),Z3498⟩,⟨⟨Z436,Z5483,Z436,Z436⟩,⟨Z1375,(R Z7072 u28 28),Z1375,Z1375⟩,Z2336,Z4245⟩,⟨⟨Z647,Z5695,Z647,Z647⟩,⟨(R u65 Z1695 65),(R (R Z7630 u47 47) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2672,Z4675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z6086,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1853,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u7 Z302 7),Z5365,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R (R Z6875 u47 47) u104 104),Z1182,Z1182⟩,(R u121 Z2117 121),Z3613⟩,⟨⟨(R u76 Z480 76),Z5592,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1430 76),(R Z7283 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z4338⟩,⟨⟨Z696,Z5729,Z696,Z696⟩,⟨Z1734,(R Z7741 u28 28),Z1734,Z1734⟩,(R u126 Z2818 126),Z4723⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5256,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z6430 u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1919,Z3353⟩,⟨⟨(R u71 Z332 71),Z5395,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1227 84),(R Z6896 u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2183,Z3696⟩,⟨⟨(R u76 Z577 76),Z5615,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7486 u47 47) u116 116),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u121 Z2542 121),Z4463⟩,⟨⟨(R u71 Z740 71),Z5766,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1755,Z1755⟩,(R (R Z2926 u116 116) u119 119),Z4954⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5298,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6634 u104 104),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z1957,Z3413⟩,⟨⟨(R u71 Z365 71),Z5449,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z6965,Z1288,Z1288⟩,(R u48 (R u43 Z2248 43) 48),Z4074⟩,⟨⟨(R u76 Z595 76),Z5655,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1646,(R Z7578 u28 28),Z1646,Z1646⟩,(R u55 Z2619 55),Z4543⟩,⟨⟨(R u76 Z796 76),Z5829,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1788,(R (R Z7834 u47 47) u104 104),Z1788,Z1788⟩,(R u121 Z2961 121),(R Z4998 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5049,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5982,Z883,Z883⟩,Z1829,(R Z3121 u116 116)⟩,⟨⟨Z270,(R Z5348 u117 117),Z270,Z270⟩,⟨Z1108,(R (R Z6845 u28 28) u47 47),Z1108,Z1108⟩,(R u48 Z2041 48),Z3505⟩,⟨⟨Z459,Z5494,Z459,Z459⟩,⟨(R Z1389 u95 95),(R (R Z7134 u28 28) u47 47),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R Z2345 u125 125),Z4266⟩,⟨⟨Z657,Z5700,Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z7673 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2680,Z4688⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5219,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z6270,Z907,Z907⟩,(R Z1868 u116 116),(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u71 Z318 71),Z5370,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z6881 u47 47) u116 116),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R Z2131 u107 107),Z3641⟩,⟨⟨Z484,Z5596,Z484,Z484⟩,⟨(R u84 Z1435 84),(R Z7322 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64) u176 176),Z4362⟩,⟨⟨Z702,Z5740,Z702,Z702⟩,⟨Z1739,(R (R Z7745 u28 28) u47 47),Z1739,Z1739⟩,(R u63 (R u55 Z2830 55) 63),Z4927⟩⟩,⟨⟨⟨Z88,(R Z5264 u117 117),Z88,Z88⟩,⟨(R u84 Z997 84),(R Z6494 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1923 u117 117),Z3373⟩,⟨⟨(R u7 Z336 7),(R Z5408 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z6913,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2188,Z3799⟩,⟨⟨(R u76 Z581 76),Z5629,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1541 126),(R Z7525 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2570,Z4482⟩,⟨⟨(R Z754 u95 95),Z5777,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1759,(R Z7798 u104 104),Z1759,Z1759⟩,(R (R Z2930 u104 104) u116 116),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5307 u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z6690 u47 47),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,(R Z1973 u104 104),Z3422⟩,⟨⟨(R u1 Z389 1),Z5454,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6988,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2282,Z4103⟩,⟨⟨Z599,Z5661,Z599,Z599⟩,⟨(R Z1654 u95 95),(R (R Z7592 u28 28) u104 104),(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2655,Z4559⟩,⟨⟨(R u1 Z814 1),Z5835,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R Z7849 u47 47) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5008 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24067 ok24067)
