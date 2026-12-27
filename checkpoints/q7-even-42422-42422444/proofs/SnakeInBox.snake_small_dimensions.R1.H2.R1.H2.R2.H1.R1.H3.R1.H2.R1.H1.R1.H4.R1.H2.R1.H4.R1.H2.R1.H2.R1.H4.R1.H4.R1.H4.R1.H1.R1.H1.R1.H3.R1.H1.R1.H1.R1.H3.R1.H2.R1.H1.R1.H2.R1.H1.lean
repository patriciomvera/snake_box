import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s11780 : Store4 := (node (node (node (node (node (lf 90117) (lf 12148056213) (lf 3522861) (lf 1080983770222166080)) (node (lf 7527046286980775231620) (lf 12027736546106338197510) (lf 85770967351324) (lf 7305631310497920057364)) (node (lf 10671595675) (lf 14832853149) (lf 1080989262411497483) (lf 10671595675)) (node (lf 15503515811) (lf 140203773452495) (lf 1026906483659014172) (lf 15503515811))) (node (node (lf 1597579) (lf 12819194011) (lf 3375445) (lf 125352379449428)) (node (lf 3288473609) (lf 1495237412451287052) (lf 819754097288069172) (lf 122055857782806)) (node (lf 121506840682637) (lf 1826977) (lf 119858310512664) (lf 121506840682637)) (node (lf 1417261) (lf 1728691) (lf 864785692092792876) (lf 1417261))) (node (node (lf 73735) (lf 1564735) (lf 3457383) (lf 122054918258696)) (node (lf 12013756563) (lf 16040714439) (lf 100064618512438) (lf 12013756563)) (node (lf 1318945) (lf 15369781412) (lf 112155823800344) (lf 1318945)) (node (lf 11745452199) (lf 140204243140798) (lf 864790090139303988) (lf 11745452199))) (node (node (lf 1269899) (lf 175926222913568) (lf 9060401163) (lf 7010438362724686807048)) (node (lf 98966046916740) (lf 22817710148) (lf 126452897726548) (lf 98966046916740)) (node (lf 55528894341157) (lf 15235375275) (lf 774704903452196892) (lf 55528894341157)) (node (lf 12953460881) (lf 3244303) (lf 8855464075059188760628) (lf 12953460881)))) (node (node (node (lf 548875) (lf 170428463505430) (lf 3522869) (lf 119860458324044)) (node (lf 1433745) (lf 1630345) (lf 1080949679992307723) (lf 108861583835156)) (node (lf 14698111123) (lf 1826911) (lf 131950456012912) (lf 14698111123)) (node (lf 1368229) (lf 202317723713584) (lf 119857237393436) (lf 1368229))) (node (node (lf 872488965) (lf 104466222497946) (lf 3490133) (lf 17046634582)) (node (lf 10805715085) (lf 990906280989769868) (lf 98965106884660) (lf 7674593220167616217120)) (node (lf 8117414157133615890572) (lf 15504023779) (lf 864790088797028376) (lf 8117414157133615890572)) (node (lf 97318390292621) (lf 16577781943) (lf 119858310840364) (lf 97318390292621))) (node (node (lf 1237127) (lf 12953575583) (lf 3375481) (lf 87970862596116)) (node (lf 46730922074131) (lf 1513271052884099088) (lf 105562176651328) (lf 46730922074131)) (node (lf 10805829789) (lf 196819964190758) (lf 14630420504) (lf 10805829789)) (node (lf 16040452263) (lf 3195139) (lf 918833285667848244) (lf 16040452263))) (node (node (lf 42334217805837) (lf 13624713411) (lf 105562176487448) (lf 7305658325498614562824)) (node (lf 819742003734659206) (lf 186922681532436) (lf 17046339595) (lf 819742003734659206)) (node (lf 125905692565667) (lf 15168258218) (lf 1144008873821437980) (lf 125905692565667)) (node (lf 1499315) (lf 3490073) (lf 139650057306164) (lf 1499315)))) (node (node (node (lf 1138821) (lf 9076653868811560468630) (lf 3522881) (lf 139651667918924)) (node (lf 1302663) (lf 13758980291) (lf 864785690750451723) (lf 87970996813846)) (node (lf 1279038238836817932) (lf 17114587355) (lf 864776894657298456) (lf 1279038238836817932)) (node (lf 1450121) (lf 16175186096) (lf 810742496564248620) (lf 1450121))) (node (node (lf 9463472261) (lf 1548469) (lf 3539287) (lf 131956026048624)) (node (lf 14027202705) (lf 6376005711) (lf 119858847449095) (lf 8191291208715307974694)) (node (lf 6375596055) (lf 15504007331) (lf 1026919677798285336) (lf 6375596055)) (node (lf 846773498580074636) (lf 3080313) (lf 1026940573351444524) (lf 846773498580074636))) (node (node (lf 1122437) (lf 12819292335) (lf 3473785) (lf 1704016)) (node (lf 46730922074117) (lf 16174948557) (lf 139650862153739) (lf 46730922074117)) (node (lf 12953329809) (lf 1108016365720846534) (lf 125358956118040) (lf 12953329809)) (node (lf 62126769446957) (lf 3514795) (lf 98961818550324) (lf 62126769446957))) (node (node (lf 112711552868493) (lf 46734412128323) (lf 9060679704) (lf 82472767504396)) (node (lf 18143619768341) (lf 122610245066955) (lf 131950455947350) (lf 18143619768341)) (node (lf 15369412773) (lf 16175194343) (lf 1144013271868014620) (lf 15369412773)) (node (lf 1466515) (lf 3440925) (lf 1026940574022533174) (lf 1466515)))) (node (node (node (lf 1138823) (lf 12886393012) (lf 3293511) (lf 131956025983060)) (node (lf 1695903) (lf 8043708269824413548682) (lf 119858310512651) (lf 107762206408726)) (node (lf 86322065875085) (lf 140202699612367) (lf 139648445939736) (lf 86322065875085)) (node (lf 1417387) (lf 2023635) (lf 1144013272941756460) (lf 1417387))) (node (node (lf 11074183301) (lf 12953559197) (lf 3514795) (lf 139653278531684)) (node (lf 12013707411) (lf 14966989007) (lf 98965107179572) (lf 12013707411)) (node (lf 12819095707) (lf 23891583012) (lf 918839882200645656) (lf 12819095707)) (node (lf 7449600047) (lf 140204310257855) (lf 1144039661221216300) (lf 7449600047))) (node (node (lf 221195) (lf 140200551833759) (lf 3219847) (lf 81372987424776)) (node (lf 99516339626117) (lf 1712273) (lf 112159246712908) (lf 99516339626117)) (node (lf 11476983971) (lf 1108016365720617126) (lf 139653278367768) (lf 11476983971)) (node (lf 12953460909) (lf 3326217) (lf 1026940573888315444) (lf 12953460909))) (node (node (lf 6346382602072256233604) (lf 1026932878448541828) (lf 819740903148535836) (lf 6051207677487115059220)) (node (lf 1261025489527685140) (lf 999920078253801626) (lf 125358956118027) (lf 1261025489527685140)) (node (lf 56628540137507) (lf 16040911055) (lf 8412580074508629049372) (lf 56628540137507)) (node (lf 169328347742228) (lf 3309863) (lf 105558888316992) (lf 169328347742228))))) (node (node (node (node (lf 286725) (lf 846776247694688404) (lf 3391797) (lf 119859653312576)) (node (lf 81605370723245044590002182) (lf 15503777987) (lf 85770967367708) (lf 87970862596116)) (node (lf 10537361555) (lf 1810637) (lf 125353386246244) (lf 10537361555)) (node (lf 15503581351) (lf 9372026984762097385646) (lf 1080949679992766492) (lf 15503581351))) (node (node (lf 1335443) (lf 12013887643) (lf 3391829) (lf 139653278367828)) (node (lf 5435957257) (lf 114912724082885) (lf 864790093561856052) (lf 7305658335394219212826)) (node (lf 8117414157133615939732) (lf 1810641) (lf 1080958476085461016) (lf 8117414157133615939732)) (node (lf 1351106279510458404) (lf 135255098540210) (lf 918828887621337132) (lf 1351106279510458404))) (node (node (lf 319495) (lf 35738356211759) (lf 3457393) (lf 81373255860236)) (node (lf 14161240211) (lf 16040845519) (lf 100064618528822) (lf 14161240211)) (node (lf 35736342749209) (lf 125909249589412) (lf 1080976068271767576) (lf 35736342749209)) (node (lf 12819226795) (lf 140203706269886) (lf 981890283963154484) (lf 12819226795))) (node (node (lf 1400971) (lf 12953559217) (lf 9060679691) (lf 7305586267904576503816)) (node (lf 98966516703364) (lf 22817710100) (lf 131948912214027) (lf 98966516703364)) (node (lf 10773132750418740527108) (lf 15973761226) (lf 981879287236100124) (lf 10773132750418740527108)) (node (lf 16174817457) (lf 3293455) (lf 1026919679140855860) (lf 16174817457)))) (node (node (node (lf 548899) (lf 12819292311) (lf 3359031) (lf 1080976068271833164)) (node (lf 1695889) (lf 1712325) (lf 85770967646236) (lf 122055723565076)) (node (lf 8043492070650799079562) (lf 1576312102153994270) (lf 17046757496) (lf 8043492070650799079562)) (node (lf 1368201) (lf 202317723467824) (lf 8855464061865049227292) (lf 1368201))) (node (node (lf 1409359877) (lf 103366039781530) (lf 3539285) (lf 1080989269525135460)) (node (lf 11879456909) (lf 990904631520952460) (lf 98961684070411) (lf 8191102054232423186464)) (node (lf 4228128799) (lf 1876195) (lf 918833285130780696) (lf 4228128799)) (node (lf 846773498580123812) (lf 139654554501302) (lf 1026915279752036396) (lf 846773498580123812))) (node (node (lf 1368199) (lf 17114341567) (lf 3408249) (lf 1212436)) (node (lf 29139004497941) (lf 1513271052884082704) (lf 119859652853771) (lf 29139004497941)) (node (lf 12953329823) (lf 127008828350631) (lf 125351037141016) (lf 12953329823)) (node (lf 16040583343) (lf 3318163) (lf 981896881033019444) (lf 16040583343))) (node (node (lf 80999653353768227677749252) (lf 14161600707) (lf 9060384792) (lf 7674593206973476683784)) (node (lf 86871553228934) (lf 52232641372183) (lf 14630838358) (lf 86871553228934)) (node (lf 12148121765) (lf 130857051963562) (lf 7527082315773431414812) (lf 12148121765)) (node (lf 12282388643) (lf 3522841) (lf 864791189650931766) (lf 12282388643)))) (node (node (node (lf 1204357) (lf 1499317) (lf 3547567) (lf 14630436948)) (node (lf 1433735) (lf 14698520779) (lf 918828887084204043) (lf 7305649325995941199894)) (node (lf 1279039888305586188) (lf 14967070879) (lf 918820090991050776) (lf 1279039888305586188)) (node (lf 96768164659336) (lf 132507124760752) (lf 981883686356418604) (lf 96768164659336))) (node (node (lf 10000375941) (lf 1548461) (lf 3162463) (lf 17047437432)) (node (lf 1812127763) (lf 7449747535) (lf 119858847449099) (lf 1812127763)) (node (lf 10805829787) (lf 1859779) (lf 1080962874132037656) (lf 10805829787)) (node (lf 3288719399) (lf 3080313) (lf 1035947772606201900) (lf 3288719399))) (node (node (lf 1187977) (lf 17114325175) (lf 3506553) (lf 5903624711100845686792)) (node (lf 46732801155093) (lf 16174948557) (lf 112155823800331) (lf 46732801155093)) (node (lf 864779649745649808) (lf 1108016365720846502) (lf 14630715416) (lf 864779649745649808)) (node (lf 11879702701) (lf 3178761) (lf 119858847711284) (lf 11879702701))) (node (node (lf 95118293049477) (lf 55531042086981) (lf 17046757400) (lf 7305658327697637818380)) (node (lf 13745439023113) (lf 122610245001371) (lf 9060679766) (lf 13745439023113)) (node (lf 15369281669) (lf 17114734831) (lf 981884784794320924) (lf 15369281669)) (node (lf 1482805) (lf 3195173) (lf 139650191523894) (lf 1482805)))) (node (node (node (lf 1204359) (lf 12819341483) (lf 3391821) (lf 14630715476)) (node (lf 1695919) (lf 1679437) (lf 1026915279751708683) (lf 7674737329858134196246)) (node (lf 121506572230797) (lf 140202699612319) (lf 810742494416699416) (lf 121506572230797)) (node (lf 11745452195) (lf 2023603) (lf 819749695819005996) (lf 11745452195))) (node (node (lf 13221666949) (lf 12685058221) (lf 3391845) (lf 82472499068936)) (node (lf 14161191059) (lf 16040730831) (lf 139650057429044) (lf 14161191059)) (node (lf 14966579355) (lf 195719848296484) (lf 105558753935384) (lf 14966579355)) (node (lf 11879702699) (lf 140203773386943) (lf 139649520435244) (lf 11879702699))) (node (node (lf 352267) (lf 9371810785588483047582) (lf 3416479) (lf 6124994647185017716744)) (node (lf 810733704834072708) (lf 14698569923) (lf 9060401236) (lf 810733704834072708)) (node (lf 8338730055520019054755) (lf 16040878283) (lf 17046634520) (lf 8338730055520019054755)) (node (lf 11879686289) (lf 3195149) (lf 1080983769416859700) (lf 11879686289))) (node (node (lf 7526974222789667537028) (lf 56630687883331) (lf 819740903416971292) (lf 6493929535256949604372)) (node (lf 1261025489527685128) (lf 990912328639266970) (lf 131956025982987) (lf 1261025489527685128)) (node (lf 56628540203047) (lf 16040911023) (lf 918820091528314908) (lf 56628540203047)) (node (lf 169328347742228) (lf 3309867) (lf 119859653017664) (lf 169328347742228))))) (node (node (node (node (lf 548869) (lf 1499191) (lf 3424565) (lf 1144039662563393600)) (node (lf 1187975) (lf 1035941177349128326) (lf 119857236639755) (lf 7305658332095684329492)) (node (lf 14698127515) (lf 1810589) (lf 139653278367755) (lf 14698127515)) (node (lf 15503646887) (lf 1974385) (lf 139648446398492) (lf 15503646887))) (node (node (lf 1597587) (lf 104466222563498) (lf 3424597) (lf 139654083772500)) (node (lf 5436088337) (lf 112713566560397) (lf 864790088797028363) (lf 8191102050933888303130)) (node (lf 8117414157133615939724) (lf 1712289) (lf 94566053412888) (lf 8117414157133615939724)) (node (lf 1351106279510458380) (lf 17114783975) (lf 981896880496148524) (lf 1351106279510458380))) (node (node (lf 581639) (lf 35738356211743) (lf 3482023) (lf 82472767504396)) (node (lf 7748434236364146507923) (lf 1712209) (lf 100064618807350) (lf 7748434236364146507923)) (node (lf 35736342732825) (lf 15369535652) (lf 112158239719448) (lf 35736342732825)) (node (lf 16040452267) (lf 3162371) (lf 8412580087702768582708) (lf 16040452267))) (node (node (lf 1663115) (lf 869299194305052832) (lf 85770966892568) (lf 82472499068936)) (node (lf 47830433718291) (lf 186922681532436) (lf 9060679764) (lf 47830433718291)) (node (lf 12148056227) (lf 15973761194) (lf 8412490002516081475612) (lf 12148056227)) (node (lf 8855301943827497320592) (lf 3326223) (lf 1144039661758087220) (lf 8855301943827497320592)))) (node (node (node (lf 77978150488493595035746308) (lf 16577454263) (lf 3350935) (lf 139651667624012)) (node (lf 1302667) (lf 114362498449544) (lf 139648446816284) (lf 7305604289999667413014)) (node (lf 1286173) (lf 192420910841886) (lf 17046634507) (lf 1286173)) (node (lf 1450149) (lf 132507191877809) (lf 1144039660147474460) (lf 1450149))) (node (node (lf 2483101701) (lf 104465551409306) (lf 3359063) (lf 125358956281956)) (node (lf 14026940557) (lf 990906280989720716) (lf 98965375320116) (lf 7674737338654227218470)) (node (lf 2080595991) (lf 1892579) (lf 98961684070424) (lf 2080595991)) (node (lf 846773498580123788) (lf 3080313) (lf 139649520140332) (lf 846773498580123788))) (node (node (lf 1630343) (lf 140200686117039) (lf 3424633) (lf 91269531746326)) (node (lf 46731190542357) (lf 1712335) (lf 1026926274868150283) (lf 46731190542357)) (node (lf 10805813393) (lf 131407143297191) (lf 131948912214040) (lf 10805813393)) (node (lf 1450033) (lf 3449251) (lf 8855355988668131672116) (lf 1450033))) (node (node (lf 112709673787525) (lf 15235342531) (lf 125353386082328) (lf 8191102041038283653128)) (node (lf 100066162565254) (lf 188022797295638) (lf 125353386082390) (lf 100066162565254)) (node (lf 15369347237) (lf 1957999) (lf 981883685282676764) (lf 15369347237)) (node (lf 12282388627) (lf 3162395) (lf 119858981929014) (lf 12282388627)))) (node (node (node (lf 1335429) (lf 1581239) (lf 3162439) (lf 17046356052)) (node (lf 1695879) (lf 14698537163) (lf 94563637493771) (lf 90170020102166)) (node (lf 88521223397525) (lf 17114587343) (lf 1080949679992307736) (lf 88521223397525)) (node (lf 1400875) (lf 16174940336) (lf 8412526040109193527340) (lf 1400875))) (node (node (lf 11074117765) (lf 1548445) (lf 3244383) (lf 1080989262948466788)) (node (lf 10134659219) (lf 6375989319) (lf 1026919677798285323) (lf 10134659219)) (node (lf 14966595743) (lf 1859747) (lf 98964099989528) (lf 14966595743)) (node (lf 3154468903) (lf 1802428) (lf 1080983768879988780) (lf 3154468903))) (node (node (lf 1138699) (lf 17114325167) (lf 3539321) (lf 6124985639985762959368)) (node (lf 46732801187861) (lf 132505178579089) (lf 119860458258443) (lf 46732801187861)) (node (lf 2617548835) (lf 1071983720075411622) (lf 17047437336) (lf 2617548835)) (node (lf 106114751783085) (lf 3211529) (lf 1080962874132299828) (lf 106114751783085))) (node (node (lf 112711552835717) (lf 15369609413) (lf 774704900767711243) (lf 8191102043237306908684)) (node (lf 18143619768329) (lf 999920078253867210) (lf 17046757462) (lf 18143619768329)) (node (lf 125905692565637) (lf 140203907735783) (lf 864776895999770652) (lf 125905692565637)) (node (lf 20669964324) (lf 3162407) (lf 918839882737614912) (lf 20669964324)))) (node (node (node (lf 1597575) (lf 12685041819) (lf 3244369) (lf 17047437396)) (node (lf 7600842271574581133446) (lf 44535388872717) (lf 94567060668460) (lf 8191246163922941165590)) (node (lf 88521223348365) (lf 14967087265) (lf 918828887084204056) (lf 88521223348365)) (node (lf 1433771) (lf 1859795) (lf 981884785868062764) (lf 1433771))) (node (node (lf 13221798021) (lf 12685058205) (lf 3506533) (lf 87970057289736)) (node (lf 10403111059) (lf 14966972619) (lf 139650056749067) (lf 10403111059)) (node (lf 12819095703) (lf 195719848296484) (lf 119859652853784) (lf 12819095703)) (node (lf 12819243183) (lf 140204243271902) (lf 819754093865517108) (lf 12819243183))) (node (node (lf 614411) (lf 175926223028272) (lf 3383707) (lf 6272568599774962565128)) (node (lf 85771907383428) (lf 14698569875) (lf 14630420491) (lf 85771907383428)) (node (lf 1351717) (lf 16040878251) (lf 6641602571436743295004) (lf 1351717)) (node (lf 16174686381) (lf 3162383) (lf 119858848006196) (lf 16174686381))) (node (node (lf 7527046280383705464964) (lf 56630687948871) (lf 864776899422322716) (lf 7305586274501646270484)) (node (lf 1261025489527668744) (lf 1810651) (lf 14630715403) (lf 1261025489527668744)) (node (lf 10846928735012479320070) (lf 17114718415) (lf 1144026466007744540) (lf 10846928735012479320070)) (node (lf 12148170901) (lf 3391789) (lf 1026926274868314176) (lf 12148170901))))) (node (node (node (node (lf 286731) (lf 34638307581975) (lf 3506485) (lf 139650862612544)) (node (lf 1302673) (lf 1712327) (lf 1026906483658555403) (lf 8191102047635353419796)) (node (lf 14698143899) (lf 14832738461) (lf 126452897874022) (lf 14698143899)) (node (lf 8486322024707295297670) (lf 202317723713616) (lf 1026940572277702684) (lf 8486322024707295297670))) (node (node (lf 7158066364012550996100) (lf 104466222563482) (lf 3473749) (lf 17046634580)) (node (lf 9731940489) (lf 990906280989769924) (lf 918833285130780683) (lf 7305658338692754096160)) (node (lf 8117414155484147122316) (lf 122060556337312) (lf 139649519812632) (lf 8117414155484147122316)) (node (lf 1351104630041640972) (lf 17114783927) (lf 1144026467081486380) (lf 1351104630041640972))) (node (node (lf 1122439) (lf 12953575599) (lf 3252619) (lf 1146892)) (node (lf 1220629) (lf 1513254010252525584) (lf 139650191646774) (lf 1220629)) (node (lf 35736342700049) (lf 61029808136231) (lf 139651667558424) (lf 35736342700049)) (node (lf 12819226791) (lf 3187075) (lf 1144019870548492340) (lf 12819226791))) (node (node (lf 1155085) (lf 4765294659) (lf 98965106622488) (lf 6125039683181291503624)) (node (lf 47832447000599) (lf 186922681532436) (lf 17046757460) (lf 47832447000599)) (node (lf 15369281699) (lf 15973564586) (lf 8855211860285916020764) (lf 15369281699)) (node (lf 1482931) (lf 3408153) (lf 1144046258827952180) (lf 1482931)))) (node (node (node (lf 1106053) (lf 16577388695) (lf 3440961) (lf 119860458618956)) (node (lf 1433739) (lf 13893214411) (lf 810742494416699403) (lf 7305631311597431685142)) (node (lf 18143888187405) (lf 14967070927) (lf 774704900767711256) (lf 18143888187405)) (node (lf 1351817) (lf 16175186128) (lf 139648446693404) (lf 1351817))) (node (node (lf 4630585349) (lf 1581245) (lf 3408215) (lf 139653279334500)) (node (lf 11879587985) (lf 5436465223) (lf 98965106901044) (lf 8191246172719034187814)) (node (lf 6375596059) (lf 15504007363) (lf 119858847449112) (lf 6375596059)) (node (lf 846771849111306380) (lf 3080313) (lf 1026915279752052780) (lf 846771849111306380))) (node (node (lf 1188959098322862084) (lf 140200686117023) (lf 3449251) (lf 108861718052886)) (node (lf 29138736029701) (lf 1712333) (lf 105562176946240) (lf 29138736029701)) (node (lf 12953329821) (lf 135805189808295) (lf 17046339608) (lf 12953329821)) (node (lf 62126769446959) (lf 3482023) (lf 1144026467618357300) (lf 62126769446959))) (node (node (lf 95118293082253) (lf 1613893) (lf 125351036649483) (lf 7305586270103599759372)) (node (lf 819742003734659206) (lf 188022327394326) (lf 126452897726550) (lf 819742003734659206)) (node (lf 12148056197) (lf 62129856897071) (lf 8855247889082935050268) (lf 12148056197)) (node (lf 1466531) (lf 3391773) (lf 139650191228982) (lf 1466531)))) (node (node (node (lf 1597573) (lf 1581237) (lf 3227975) (lf 125358956118100)) (node (lf 1433759) (lf 14698504387) (lf 94567060389932) (lf 91269531746326)) (node (lf 88521223397517) (lf 17114587295) (lf 85769960259608) (lf 88521223397517)) (node (lf 1342097980609806346) (lf 2023651) (lf 8855247897879028072492) (lf 1342097980609806346))) (node (node (lf 13221601413) (lf 12953559213) (lf 3318163) (lf 1144046262049177700)) (node (lf 10403094675) (lf 14027448523) (lf 1080962874132037643) (lf 10403094675)) (node (lf 10671579287) (lf 23891583044) (lf 139650056749080) (lf 10671579287)) (node (lf 4228243495) (lf 140204310388927) (lf 119858311135276) (lf 4228243495))) (node (node (lf 106507) (lf 17114325151) (lf 3187075) (lf 6493920521460625080328)) (node (lf 99516339626131) (lf 1974481) (lf 1026932871938015243) (lf 99516339626131)) (node (lf 2886000675) (lf 1108012517094375590) (lf 1080989262411497496) (lf 2886000675)) (node (lf 12953460911) (lf 3227913) (lf 139650057011252) (lf 12953460911))) (node (node (lf 112711552966797) (lf 125907840311429) (lf 810733703893778460) (lf 93467883945996)) (node (lf 18143619751945) (lf 999920078253867162) (lf 125358956118023) (lf 18143619751945)) (node (lf 1368103) (lf 17114718439) (lf 981890282352541724) (lf 1368103)) (node (lf 20669964308) (lf 3227943) (lf 981896881838325824) (lf 20669964308)))) (node (node (node (lf 1204363) (lf 12819259547) (lf 3342673) (lf 1080989262411497556)) (node (lf 1140957193) (lf 1495239061920104460) (lf 139649519812619) (lf 114359276273686)) (node (lf 103914654638221) (lf 1827025) (lf 94563637493784) (lf 103914654638221)) (node (lf 1400995) (lf 1859763) (lf 8412535047308448284716) (lf 1400995))) (node (node (lf 1105927) (lf 12684992669) (lf 3539301) (lf 108860778528776)) (node (lf 14161207443) (lf 16040714443) (lf 139650057461812) (lf 14161207443)) (node (lf 14966841503) (lf 15369781444) (lf 1026926274868150296) (lf 14966841503)) (node (lf 16040468655) (lf 140204243271870) (lf 981884786404933684) (lf 16040468655))) (node (node (lf 1155211) (lf 175926223028256) (lf 9060384779) (lf 6493929528659879837704)) (node (lf 98966516703378) (lf 119860928987282) (lf 125353386082388) (lf 98966516703378)) (node (lf 29140078338083) (lf 16040681643) (lf 6715389547731715719196) (lf 29140078338083)) (node (lf 106114751766673) (lf 3211535) (lf 139652607934516) (lf 106114751766673))) (node (node (lf 7527046286980976582794) (lf 12027664488512300269574) (lf 918820090991050763) (lf 6125039689778361270292)) (node (lf 10404098780955983101962) (lf 14832853197) (lf 17047437447) (lf 10404098780955983101962)) (node (lf 10847144907794593103878) (lf 17114718383) (lf 119857237098524) (lf 10847144907794593103878)) (node (lf 12685058197) (lf 3440941) (lf 1026940574693621824) (lf 12685058197))))))
set_option maxRecDepth 524288 in
private def p11780 : Prog := (q (q (ReplayFast.packedGroup 6 0xc0411a87488ebb0b5c1c7475b806a01ea3acc2dd02120bda1e8c3d107611b061cd86c08ea309a43a847458e8a0f023abc07503590f6e1ed81f88133026412d4417882e0ec23aac10102490b9e1738753883e10f21afc24b06bd1d3e13a874e88131024171451981aa034c28c46d18d720e8a288c0d501a61442207c40f075d0ba636882e88687077c0d8427784ee05d41a1475182da0d0a3a7c16d06891d360b6834086bf0d7c1e1474b8de60ba21ebc0a307ad0fc617f83f08e030c043a542f382760bca375c3030e0107260e486ea8d8308bc360474b820a0be23a4c1050e8f0bdc1d0822a8e8b0e6c112474382c2069a3a0c14f0e251cfe02d805702c2069c377c3ff080a07d21c5c38b0dde0eca002c0a100091cf60f38231044d0f76056807e800b0f7400245438aae150c139854c888f029c22343318662009a35bc3050d6d1cee0cc81aa8e7300dc03c473780921a4208bc11700f50bce179810a86470c8c1da473583a20982399c2ff05510f461e882e082af055c0224731820a07a41134723874e1c8a376c72b07690d6610086ec86ab0d641cb83548e5f1c541d9472d85260d8a1bac3a506e9140e24e84b902c2140a1eec00b00060f72394c2350e5110fe21f83388e57006c00780dd047a0382394c301020a048a393c40303ed1c66073869086eb0134025837506b11c5e38b87188e4b0c041da472380960124129841d83d20842194c04d00960ca41ab417f81a60b8a002c00502fd0f5e16383d708390dae196836a854b0a94390c26905311c7e1d383be8e3b08d435a471b807609e238cc46508d6035423347178e2e11dc06984808e2f033406584a88e2b1b6c225411380d2044a215c22f07691026215840903f11c4e182832687e30a4c155411382260fc417346df839a0e2221fc6df087d1c46032806308510486090804e8e1f0334171470d818e0b8a385c06500c20c0417c470180ca017c380470984e60cda383c41f05c11c1613982e08deb0bf437a470381a61bf2380c2cf05511bfe06a86fd87b607da37dc45507611be606581f68def058435946f580ca018418882f88de707dc204842a878b0194031843887270dcc1c94043808605541e2416382aa058a0e1c1c3013a018411546f187121bbe1e784508ddb00e407046eb869a061a0e1c06303860272374c00d07a91b9e0ef823700e206b2077c137017a03ba372c1950449038e21d833881bf038c00980de8dc709d419f46e18386096a36fc40903e91b760f3822a8db710ec19b42a184e60a8236cc1e307211b5e0cc86be8dab1b4417146c785fe1b1a369c301020a0bda368c41f08a60ec2367c26f066d1b3611983b48d970ec4207825e829b05340a4809c8d9307440d2421b84360ed2088c0d502211b1e14982f48d8b06641b246bb86560d0222dc199044911661b9838e87730ee411344198086106410586c507c2001c0bf445785fe0bea1eec28107ba013a094c3050251111e018807a888b0f4c027442388460e0a19ac3350d9109b60de81e484d709b413583a282431b1c0bf411f8242047c1da426384c60ed2220c32b067d10e61b98366886f096c11a81e904550926124809c882706f409f844684ff04fc21b426784ce09fa161c2c3082510de0e586ba88530cac1b44423865a0d5a209c3bb03960e0a1ebc3d7009d02d609e80b487db0b5c1ca412f825e104a07fc3d307da03fa022c043084500160228004809f0104027417d808605f207fc05901fd0a06022828080d7015c035427f808a09fa0cbc05b032d106e22d841a87fb116c1fe43ef88b60fba209c457086d0f1622b83c48823104c208440988261022200c41308010fae20983ea883f10e4214440d888a11021f9c40d083d003622c800c879311641f9400d879200321e2c3c500190a6603282988103017c040407d80be01f20c3c04b030d03be02480ee80f7017c03d407980be01e203fc05f00fd03ae02480ea81870184061410b80c2042a0acc04b02b102d602480b48d930ccc0134285809a0a1222ec2330451113e1b983c2889b0e641e043ed88ae0fb20bfc04302fd111e05882b901390f7e0eb809c87bb0f7c1e940838082020c1ee845707a6013c001842287cb0f94041444381060f7422b83d3009d10de1ee80828847110c0bf40e9801a020c07483c887f710dc1fd441784c2103e20b840e87a30f442144417889e11321f1c3e301050fe622d8422878f029c1e343f7888e0fda1ebc44707ad0fd60fa83db88ba0eba1e5c45907b50f1e02f803100f100161fa83f9078e0f2c1e9841900090f861f08082800b0014027420b888e105a076c13d0092082c0764005800a0a02363c6c707e9105622b83f487bf115c20a40e988b20f7a05ac0b501d11b1e22b83d28d8b0f2c1fc444387f2020c1e583e2879f0f3c22143d187a2114a22ec44b0807116c20143cd889a0f34207825c884b073412e440b88ba102a104c0e704110fc61f8844f08490fa61e883e8885b11742164405889e1012361c2ff05260a9a360c24b044d1afe119822a8d7b08dc1da46bb8586027235cc0bb05bd10ce22b8432855b0c0c15642b7837e0e0a151c06504d20a8c15b82988d6f08fc1da46b5860e0ed2359c3af0672112c21dc45b08750b6618183b4859b0b3416c809c8187030c08541c183a20e2a0acc1590382061a0d1c1d10345) (q (ReplayFast.packedGroup 6 0x13b4025804d06aa0db427883b30896114421d83cf0129024e3c48092812b01340238337086e0e1a049c09304821d1c1ab84e7098e11cc07383b1089210b422583f90e1e0bb424683090da613fa049c3b10892102c22583f908e6024c10484c6812711cc025804d06aa0254049804704260ea425d842305ae1ecc27346cb82e21aea35fc1450d7d0d5e1ce8399009a012c1ab450b84de1102267c7890a15132607c876307cd128e182823c840f081c365428b86560a2a234c469099d11f6396839d0d8d11a61d7844b07f211a4264870f08fa0c140bf84a3047b08f41da47b381a60a3413782e48f6308c416c47af87420b740cfc19f045502860a38417014203f23d6c23304491eae1d182dd85ba0b6c01347a98ae20afc3624757846606640d640c582120b74062412f80b204ba39cc24b045e0892390c2950e111456156851501aa14ca0f5c2dd01b902360f5808c8e130bf418782f88c6b092c1a7458583321e7a173c27305ce1c22154c2a90e720a9a28fc2c505550c6e15f872085830e9c18883c0841b0dac28f85850196175a0dfc58b0bc2187c37f8634822f06dc16040c184961b7204fc233018100a611c820c804302c40df40198052027a008c02100220062083c31b020d02a6054811686df09cc39741cf839e0dbc1c44649819a192235fc0e70d7d088e11187570ee11d4e3a982e08de31bc41d7443185de03ec1f584308ea71d4c19b41c7819a1b52089c273019a044a0acc1c702b208923d3c31b03d91e9611a8301020a1dea3d1c32b0dc51e860cf815a838f071c0c340e382c2038a3b3c33506d10e0606580d30ae90cbe1d2831507020ef213ac2750689008e00a802301b9049e06c80d7065d04961d283c0807304940198122806b00e401a81268e0302dc08542a586d206bc15f82a48dbf066411981ae8d7f0ecc07c83e908a50ab615680cd01a615ba156c583019617520dac2cf055904860da8120826b04d40d5836d0dbd15c60cc8368871b0a4c1b4434f847209920dfc1bf071a07921a5c383057e0da2041c1e70f41001e00380828583081c0be420f86960d3c1d141ed877a0e5c1b140bf83da02fc107428585820a122b0c08b0509055e051804e8243016c0ab40078002001c090455d86e60efa28cc2330a31147e1b5854e8a1f143c28f856101a6157228fc0cb019a1642287c51f0a1e035428d45198d7e04e4112436b8a321d9c2b8406580ca018c1b5467981ce19e222ec06300c2117236ec06300c21b061178228837b018c03082310db906a611981a9037a08ac09c809c8d170cac012819903e21b1421486bf057e042414c4689833208cc03dc1df035e02ac03d415582aa07d209ac32d06c904ce09a81330d810d4e1bb832d074a0d4a33dc0330101197e0ae86b28caf0ebc20cc44b08060f960fa82f382ba1aea140c2930e0104fe09d813e814f0bf4182810a806300c405340c1833208a4112839f01820bcc1b4409f813e013a095c12b014a0f92126c24d078104de11c8124817b1a2c1758688808b19ec32f8656801702f409b400988320a04004800b00890bde17e831105ed1c9e06987268f4308c410142bd857a0a62221c1d903bd09a614b82f4807b00f4134400583660012020c041088519ee07b80f50cf51e261bb87888f3f0cac1b2439186e60e423cec37306c91e5e3cb83f48f3702840274799865a1b121dcc39b07320414369823507711e5e0ae81928f2b041411a822688af0a4c22b47938e2e1bf23c8c35f05e903a613d827d01d11e3e1a38696888b05c434a4043805a010c222478d8092011c33246e98dd2013a3a3c04d009601241d48747073e084222dc23308b51e26026804b06a91cee36281990ed110de13782c505190d0e180878883bf08cc39d41d583be075404e42ab85fa0aaa127c0cb0df90936127824d01390aae1888326841b01bc1a1408f80be0194155408d841a0e8a00cc23500c2018c046808f086e0062053c0a700f91d4611c80ba8cbf03dc078865e8e9b08e40a781288e8f0ea41ab46bd80760382107c20f074509a60328268827f04fc1134137826e03aa134c269004d0eee06b802683d707ac0f6802681770c141da40b9817202ec1d1424986561d3211fc23f065606641b286bd0492041418087470452072c1dd813f086d09261248199047e01dc0b681ae876f0edc1d146bd8f1a092418386bc84930664195836906ca0afc3a88298848f091c124478d86021af23c5c10104511e2608282fa8293052408a86e08f0f0224043825a8f0b09bc397433186121d020e2c255038a0892197c32f06611e0e0b2816f004d1e0612d81cb038e0d523bfc0c70da91d8e1fc82e28b5f034c0fb443f82c210fa1a0c1e503250cfe07385ae85170cfc1a0828b0ec51b8611586e1044d1df60e883888de7034c37941bb837608923bdc123024e02a403e477583a20f3200cc06100321dd23bcc77104491dde0c682648eeb089c11480630ee11dce030806304511dc60f781f1004d1b06360876e838b07141df476f84960f023b6c24107851d9606a81f686bf08bc1af87648ed700cc05580788ed30e7c11243cd879a0eba383c25b044908b60f4822c887b1c1c21e46db84e61b6a3b3c0cd0a6d1d961258744820f041c12b844d05ed1d8e0c68394884b090421246f38de605fa3b0c2d3071d1d7e01a80808e93) (ReplayFast.packedGroup 6 0xbf43c8400986e61b62002c00101b20eea000c00d00120074007818d00021aec13c400180020014004830704c50036023804d00120a34007801b0002085c070800503b20214167807d0e990016006800500321e4c2334019801a001400c84770e06120200cc3b108960fe4127870f09510036007801b000a036c04280090002076403c804908e2127424584f30972032c321806909b2003410a8275098a140c33c400d831a002600480470096064c0ae8471000a12e427280d303f2101c20f817e8013000410a8005001a0c941d884490816006425484db08d6130412782090012120200cc00d000a000400c8239064500661d8844b07f21c5c171400d800a00340008019042a12841d8844b08920fe42168467000212a4257870f01ce11dc19882ec8033003402580470f2d003600284b908e20134023828d04de1394069874a801309041a74005842e0002001c0cd05cd0006000800304321c8c2394003800a031c00140058002003436a846a8007010c11a8001001a079c04a82028003010c182800302820004275823d0036003c070872880030004073800509821c8c2734005801a0ec422583f90002000c07882e2800700341d8845307d2112c2018001000a039c00c84c1042612a400180cf01fa00b40fd4003800611a400683b108aa104400c8001000a039c26082130952097c225840302aa045c20a83d304c21e6c00440198002001400683b108960fe417180f300130134023863d0c7e0c841758640800f08d43984005801a0ec4225840309b600142d784ae800b000c000800d08d2084c10384c28007011c0258001000603d407886550e5602ec02140038002010c182804b000e000c00480f3000a1bb433f4005821a012c1908687022a04743528675025a0012004c04b008e199c190866c80070004001800d02620bac26d83b108960fe400480c701a612bc041815d02e21acc2764009861610d4105826705c9001e086804d0096011c33486a701e60c8434286af022a047409886a30ce6001605980ff0031000e026804b008e000c00282af056219a435780f506421a9a002c04d0096011c33586ad01ea0ad435483210d61000e026804b064a0c7c00180f50d4e0ad43554003809a012c023866d056a19a2000c04b00921a5c00680930002000c27783b1089210b417782b505d9000e0008003000e024c234800d09de0ec4224842d05de001420b400788d200340a381430142001a001c001001a024c0268049008e198c00484ef0762112421682ed056a000a004c00d01f60fac37d40038092011c02686630002010c2348147028600240908305036e197410d866080030124023866508d200ac0a18147028200341d88451079e112c21d804d0092006c07b8001000600b4017803f0cfa0d64349403f809209f401f833b0d2a125c0b684ec8007003423483b108a20f3c021810d0092013c1ea83d907960f241f98041000601ac04882b504fa13d427583110d41024602680490036003c33e835901c21a4c0f9816280d7003423483b108a20f3c042804d0092003c0d0807d05360b3c01f869b05661df4165404180d60134024864f007f0d1c13e877d09ea13ac27882d70555000e02486708003003423483b108aa104422583f9087601040008003005a00bc19d8091009200fc1f083f702fa081410c844505ca137a020c00d07621124216804f07a610cc051804108c20c3417640a3801a11a4050c3b108aa1044048c1b703660972015c00d08d20ec422a841108a60fa422883cf008604340268049007e003c07c80fb00560244347832506421a6c34e80a30562055c1eb83d307aa0f6414d83cb07e60b2439a806b039e19bc09780a90d19024600684690762114c1f480f901f600ac22a8411008604340248737064a1a7c05182af02ae0f541ec83cb07e60b2408f873500d619c2006c0930a0e11c404884e501a612e410984c50096012427980e70c9a024c283847109ca024406984b90426131427980e708d2034406480a108c60134024803f02f20034347843105de0c94190842f0d361a741fc80a305620f5c374827105c10036049850708e2139404880d30972084c262817901ce11a406880c90142118c024803f04f600341ea878d02ae1a44192869e8143118c026804b0092011c01f80f701e2051c0a186630cb605e40bd80e909e5024604880470036003c23884f3014203d407384c50426038432c40a189ca13cc025804901420b1416b850905c6109c21083cf085a0bbc3c783868143139404884f3008605041718421085a0bb41848712812311c427284f30122131407384c88123024419084f309ca11c400d800f0426038425c872707ce03e402680bc812313cc238801b001e0244262821301c21a0a048c0490e31010e021848b008611942418091010a054c02480e50e2e0284109871908f1039602183b108960fe4171848081431194024804701ee03c431d40438036003c06e804308e211ac1d8844b07f20b8c38b8083012b05740b886b308d9010e048808502a611a40248145012a139426d869108d20ec422983e90126138422f801b001e0374048808502a60134025804701ce0394260821309521c5c1ed80a10ca619fc340827b008502562348145012202140a9801b001e03743244093899e024c04a837509e9025627a83a50652))) (q (q (ReplayFast.packedGroup 6 0x1cd2001c005037a000c041815d02ca05bc043804186220bf40f18040810f1acc30b8551038e161a001c231005a000a010c3b108960fe417185750bd616842fc85f501ce01a432240038042031c10b823105b2000c37d86d5082215fc2a485a9021a186203ec32d0da1000e10385770bee000c2fd4021818e085c03e86fb076210441f5844b07f2055c171861f0a960514010407d8daa17f203cc0c7039d01960c6839080a30ccc1d2837704d60d4201ac3b9020a00041d140218e6a03e419f859e803706241a9400589461b2c00d8083000a06341f6401b800a008400d80250f620fb416b81910e3604da010c75d0009006e00283710eb9001636582170036001401a80210c6500d60f38231020a054c01a402180ca031c101401b83ce085c0b5819902da077a002c217000a0144041815d003618cc1d7845508221acc010401b810605bc10b823103ce01e40de80c50756006a03cc0ef0dc204f4113405183ce08c4002821704021ec403c8051012d01e60118159004a064c0dd81eb044e089405b819d007607942b0828c80a3031c02880dd016e1b8409f81e3040500862c681a90c09001610e80050042020c0b7871d0f4a18cc032c1ed0105008610e80208063089400f825a8043085c00280830f620574118802d03ba025a00fc225027208aa002c21d00f2007c0ff81fd042e0014029818b00620a241aa8305037a05243aa8116800b007c010818100ca060c03c80d903fe07f410080c7042e06f40028205060a052403e8227020202a40fc4021803e07f410080c7042e064c0f5802104de1e540f94021803e07f41008021051a0a0c002c1bd016a0012032c283039201940024021842e064c10d802101620a0c0328113000901e600f81ff0d69007e043818b0322014c02881ff03fa080410b80dd00f2111c0d8801f018e0a240e1813f03c6026a03cc32d010e014405c8399016e115c03c826f018e07ca03cc08700a2014c10e80790369044e196818102b6066c1a040b5865a087a043c087007609bc063832d004a06bc05b82790732115c0f9408783fe021c191828c8137080c04b4087850e021a04bc55b0b1e16ec30381450225021e10e8283010e1b0c0ff81fd016a0804063809b041e064c3b582090766112c1fc86d5012d07ae3c3826c81370874141808703d600cc36181ff03fa02d404d82098c22082c08a409b843a0a0c04381eb00661b0c0ff81fd016a0ecc22583f9018e1c3404bc09b012d021e0ff81fd0402085c35c820f0326021c104422182d6020a0b6c1d302d906c611d81b0837702c413681bb03c9087e0c087a0843b079c0de832d02d6077c362819903b6146408b421b832600841aa420b8c52156c07385f284131c0437042078a7e14ec173853880fb1e1c3c0807d0ea90816082830105b60a5c17d409b8c1a17bc30a80e70229026604d809884071b5430e408b8112022c1c141f9851a09bc0f9c61d05d218ca0f6c15d03b9078e17e875883bb1acc317409785c6153a043c097010e079205ac0ef016a089a0eac5430a9a1d4c2ab41cf8daa185a0e1c11706a906de0f183ec8227184431c86270226163a0d9c29106d1045634f8699053a19c2076c0ed022906be01d80b8804b009400b80dc835b041411a830506861c2407a80b3007106ae12982c0835316e431b810d0ab10686137871482ff05341d2832f038a041c04e406380c6017c0d7417d8a220e0429d417b8a2a0ab42a6417986da0c443b6414385fa050a01ac70b006905361cd814c80d708cc0354171854a0d92079c21d01e503a602f80e881b71dcc06d416d84661464383414d8742053417b40bd84ae095405e412584ae04fc092416385c6160a0abc2e30b0105560ce809c82a704fc37040c583e203120a1c14b028503fe07f828c826304c40d5414d8622087c1e0400b801610720a3c37d053102e605c80dc82870c4c1934137850a0a32098c75b035904261d38259021104be0ee81de825b00e403e8136824f0e7417a41218af21714127853e823f0354204411d84661cea05bc0b701b9045e1bc837b01390456005873c821b051439a40d38202034a084c317078103fe1a6819281cb1b740f080e481fb054404e400d8622003207dc0ab00fd03de0ae8338800300043d740f580020b72046c001011903ce000822281e30004093403d800200f2074c0010351039600083de81c3000412640db80021de2069c00103a903460008246819f00043c140c980021dc205ec001038502ce000814c813b000404e40a980020b32013c001004d00661b9819900320ef2051c1bd062200d2050c02f0d89025639a81c10282147a049c3110d8d02461b98311003a00fc22783990f3a088417b4019887200643ce408580020dcc1c78391078a07b41b18413072e1572036c00108ae0424363829304421d9c1b3827f05aa01b4399406b83321da42b8404d809a088422b404f87f2142c170404d85260e341b3832d0585012e363839d008500d61808034809301a43234035800208c408280350da603643d74047846a1c92021c2ff05260e3411082f88083000416e8269004d00d604181e70462041414080350dae1dea01fc2fd06220e741cb82f506b60072017c001066900b617e83b480570ddc3cc401d86220ef200dc00102ca1e0c19987aa80330ccc15e400f833a1ce2006c76f0732) (ReplayFast.packedGroup 6 0xc00f82390d6a006200ec07b0ead006600f801d00420ecc225801901c6008c2d187030a39008e00e80190766112c36d80e3001a16a200cc01d003e0064010c1d9029e18d200cc01d003e00842e4877f0031008600f814f036e00741d9844b0db617542de8635039a07842e8838b008a006429680e7058a040c07781190d7a045200ec01d003e0ecc225843b01ee00a2000c10506021b4c01c8000803b019400e401f8006004c0258037004201041d783f502ba007c01180490dfa032c37b8520809311441e780528047004c01b802107ea057400f83af0896012c0114041875e1bdc1fa844b08a2057421d83cf003e159c2b186cf00a100860248041009600dc00980210bb60ebc22a841108a20f3c14d86b302ba007c2e184b30962164c3ba877d03821cd412182b3014a04ac1f982c680a70684028c29305fe1b0c1f8808f058a02b41c3836d08fa1e9c1b3831902a9012602486f7006e004c02886b302ba014c2ce801f8466066436f807500e2013402f80c901b6007c05e8005051e0d9a029c01305fe1bdc37e872f01aa09bc04780170b350146009855f08f6005c2b94049806e004c01085be806f012c020801300921bdc1fa815d006e08cc0cc81df0dbe013402f80750192036c04c80808093179c25f85c700a201242cc4051875e11441e7844b087601440e082ff05260b1436782a68097004c02583030d9900c60cc80308097012c01980128097004c168804b0f0a1b0a025c3af0896100c028807e8093005c2ef4041802608bc16c4017852615c4035839d0095004e32f800f8006010402486bb002e093c2a8800f0d76005c020804900d2093c2ac840f029a1aec00b83af08a20f3c2258403037e004c04a805280d30104024824f0d76005c2ac80910aa1012635d8017001e179402485e10d76005c1d7840f08a217641e7814d002602542ca404981221762020c00f002e1aec2c680170d760ebc20784510b0e0f3c048814d0b16004c04a8564801f1aec00780170241004e36f86890dae116c0ef8081002604e408580a70f520c3c14a8126807f116c21281de802f012401f872f002e000c13983af08a20f3c034802b0466066409a8624802f005c01fc3af0896100c01f86fd008215ec37c854080831c0c06a8512807f000c020856a802f000c00783af0e5e1154139841100d200fc37e817d033208cc0ef81cd03a60974120806b023a1eb41ad834b029a005a01fc0030bae174c25681df05fa00fc08381db000a1b12034c00f00d21bdc28786fc80d311441e785c10bae17542c885d30eea05e43be4049825e0124001806900f2024437b85a480d3173c04885ca809304bc16b80490e5e191c14e8650808317240e3852a8077000c2f240238806038c01140378dfa16b406a8568803b175c1b785ce801f110c00e800f036e1aec00183b30896114420183f9079e00dc1d98451079e112c201836d000600ec1c481cd06fa0dfc117824b008100de1b6806d058a0f741c3817b006e008c03e806902c501b637a82ab02860544002400f803a01b418b8315001e07840eb80c10139003e117824b077e01041cd800e80770754156803a80db092c1e1401d8d76000c00e40518dee177a00ec3ad0896100c028801d00d9010636e804104c901b610681f70bad013619981b2809701b4026804a80c301840794081815603a203fc5270ad21be42cc405180a2188a017c199013e1d12014c1df0dbe00a402f807300f603443d4839f005e040c36b407d85c6182a03dc19900d61b0408e82bf01a501e637b85a680cb1bdc2d3836f0b59014e2d585950eca1592028c58d0dfe1792024c0fb07ba0e52022c14f060a08e40964041829603f200cc14f04720c14091824b0c6a0404072831500321d0201dc1f70bb500de06f817b0c8500d6119819902e1009634480370dbd008e2cb85670df2148a00ec3ad08960fe41b7857d0e1e151a00dc7110009006615d82b9078500560cc8015003100161bf837d0139000e1098003000a079c11881bd0036007407880d9006a000c00283a503ce006c0de801d01e20e8c06b82df03ce0144001401d800a006c0208003074a008c01281e7046206f400e831105fa071409281e302fe02a401380cf00a60aac01d80af01fd010600d8003000a0e940f3802500f9006e04180050036000e3d8800280670dcc3b0400389460104001816b006501061108002802b0e5c3ce4003800600540ff802c8007000c00a8045002a080435d40158006084c00a80410a4a151402485168083084c0018005037a020c0b2816f0082192c2c480cd0c3500563af80fb078e01fc0408193011200540c34045818e183c31682e70c35000e001823b05b2000c0b5804503ce020c36b81190dbd0116001816b008a00ce34480330dbd01161108002802f01ec1b48365002e051a001c6cb0005010e13782c50d85000e109800280430c4401f809300861132001c00504620b6410b80030122128c032808301da031c33d80210762112c1fc82e30bda15242bf86bf0c250086010853c8007001400180a3008a01e432f808280f3011411882d903ce085c06380790df610041d884510e2a1b541e785a90c1218640e0877503a20a7412086e5034901e636a85fa808b08c416c8003060a085c03c808302de063c0c6877b0bfe03bc37d84110c5615442d881d1008a)) (q (ReplayFast.packedGroup 6 0x408f400b8012002a008c235017500060b08000800b0024002400d84660032000c0010031003e00085ba8017000431340078002163a002c5e90003001432b80050002003a002c0090006175c1d8844b0002013c01d4001800a1adc000400580261bac000801700090006034801b0012004400a800503d208d41828105000e00041028721001608ac12880b3035a00e417883610119005600d8009002208d41828005020a000418986e103e20c8400a401b8012000c10686d5001216b437b85d6802b08d4082820500160052000c1050e4208d43a480210001006600f80030bc61bcc31040158072009a007c00900a21562006c02d0009002e0f7819e80130034002c01d000a0024318801d000a002400180530bba18b430d80330c1e005413985b702c20102004c00f0012002a007c00b042a0064011862a8017003c005874f001e002c019806d0c55003e0058003003600cc007401b8f46002e005801b0516006c011c6bb02ba000c1fa85da8037000c00783730eb9003e2ed85b50dee18aa005c00b006e00543158601081e00fa005c0370d7605a401e8440800b00740058005006e008a002c385049611741258005005600d2005c01d005e006c0058603001e00c42db80290f3d00c63018031065610a422086e3063500c62db8029832a0bcc024400f8b6e00bc21f862c8017007400d802f00161bdc007836d0cae17fc0e886f0801f011437b86570bfe17c400781d10dee13dc1fa83cd0dfa0ebc378838b02be06e412280c70896115415983fd08221cd40a080a507c60fec0cb86c900ce043c2c382350251002e00e802f0016195c2d8400b803a00a41d78451081a0e9c0f4825302121c7c1b680310422002c075822d06ba02fa018c177030a0d242d9401b803a00bc00e8031049608bc35d87770266092c215831d02a2006c1e14031806218b41d7844b0aa21c9c30b4031842a006421f85b6805f00c400185dd0006174c0218751005d00c600185dd0b8600c40e88593049201b42ec4031800617741d7844b07fa1bc41b685c3006217641d7845508220db400185c304ba090438f802880631aec124879f02ba01ac2c9402f838e15b2012c50b0e9500762aa861d00061bcc2ef4005849608e400e81990e8a047403782290276001200fc553001a156a007c00f089600c2007c055001e007c01284d3002e1374012c00f003e0fbc02c805700b600bc0128003096604440cc848500ee19da017c05907de015c26a8003094e0444026847e804b015400b401f804a1aec023802f00b2015c00f83fd00b61b240ae800308060fbc0b9805d094e135408881fb009611fa02ec16702e601641f7805500ae0a2c27d84b7052603d408883430911011e01283fd003e015c02d84950d920a2c271402587fa015c02d802500c600941fe801f00ca015c02d802f0e861b2400184a70966011c02f402f892601d402c83ef00ae044438e8474804b0ff400f805700b6126c26b86c909f2011c280400f88360ff400f805d00ae016c012800f005e1aec24d86c9034a140414f81cd058a0e4c282402f88060ff40ae8071000607d4247400f8536003c0ae802e801f019435d800f009a13e2017c29b0806000c0fa8055096a01842594025883600940174063892a1d0c039402f89d2003426e401f803e00c2012c05d00ae0a8200fc01f00c6009403c823700aa092c00e8199005e1b0408d83b480f3019400c85050006106425e407180ae016c0d34025804a1264006849e804b01c4001802480e3019400c844b07fa015c02d81a702ba01c403c83fd00b6015c0d3815d00ca100c0078239060207dc08280c7029e048a03cc44b07fa016c02b81a702ba019400c84030d7607dc38e8487019611ba038c6bb09f10096032801908960ff402b805b004a12d2031c215003f018c00f849100ca015c02d86f7099a00c422583fd0049007e00f803709a100c61d78064803f018c02b805b003e124439f84cd00e20ffc012c2f3034d007e02a801f099a08fc01880250995007e032801f009a132a03ac003091d01ce00184aa80cb13f4006850c80c7000c252403f803e197c0cc823503be1b7c01f8063039a02ac03981f1079a0194120878a80e310141f240258e220092022c3a7008901ae0ca81a28097031c3d2403d86561c442b8823f007a00c43454035809600d2012c061004900360d58003001a0862032c0050141010e0328531008614d2032c53500ca14b2021c0690a5e14dc02180910a65010e29480710a3601ac0e8852b0e5e010c1c540718a6e01b601b802880d714d439782730a5901a610a8018808f0a4c02382d30e65011e17f8069008e01ac16982a880d702ac16a839480d308cc17f83b480bf017c2ea8065888209bc1e84061865615c40b481750d160a5c013405f80be17842ea83b108960fe4382871d0b99017e2ea83b108960fe42b7870f0a65014e22c808505461102028c7030c45013618086cc809708dc22d8199023a01ac04f804d073608a437382bf01c20adc0304035846e066408e806b013e0d7c15f808b056e04c2012c32b047e06641a28035071a0092024c6ef0345011612983be803b08cc125801d005d00c61198017065616140cc8277009a036c06481cb0dae146401880c3076d010621e833c806f07a4129845a80530064011c003043100860ce80b28033) (ReplayFast.packedGroup 0 0x22003400580010012003a000c003000a00241b58007004a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11780 : (runProg 5 (evenMask 217) (s11780,get4 s11780 0) p11780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R (R u61 (R Z5947 u52 52) 61) u116 116)
  have u92 := (R (R u61 (R (R Z6563 u28 28) u52 52) 61) u116 116)
  have u108 := (R (R u61 (R (R Z6695 u44 44) u52 52) 61) u116 116)
  have u112 := (R (R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108) u124 124)
  have u100 := (R (R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108) u124 124)
  have u48 := (R u112 Z2454 112)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s11780 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u92 Z1328 92),Z3534,(R Z5629 u45 45)⟩,⟨Z298,(R Z1788 u36 36),(R Z4082 u106 106),Z7075⟩,⟨(R u93 Z628 93),(R u126 Z2384 126),Z4683,(R u93 Z628 93)⟩,⟨(R u84 Z947 84),Z2868,(R Z5015 u106 106),(R u84 Z947 84)⟩⟩,⟨⟨(R u65 Z30 65),(R u93 Z1487 93),Z3707,(R (R Z5777 u106 106) u124 124)⟩,⟨(R u7 Z340 7),(R (R Z1949 u46 46) u54 54),Z4254,(R (R Z7290 u52 52) u116 116)⟩,⟨Z693,(R u112 (R u108 Z2487 108) 112),(R (R Z4776 u45 45) u76 76),Z693⟩,⟨Z1076,(R u121 Z2963 121),(R Z5237 u106 106),Z1076⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1553,Z3789,(R u61 Z6019 61)⟩,⟨(R u65 Z430 65),(R u71 Z2022 71),(R Z4330 u106 106),(R u65 Z430 65)⟩,⟨Z758,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4849 u76 76) u106 106),Z758⟩,⟨(R u71 Z1167 71),(R (R Z3260 u125 125) u128 128),(R Z5342 u106 106),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3939 u107 107),Z6755⟩,⟨(R (R Z490 u76 76) u106 106),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R Z4570 u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z882,(R u117 Z2764 117),(R Z4927 u106 106),Z882⟩,⟨(R u84 Z1225 84),Z3385,Z5405,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z3570,(R (R Z5709 u45 45) u106 106)⟩,⟨(R u71 Z321 71),(R u108 (R u100 Z1853 100) 108),Z4111,(R (R Z7156 u52 52) u116 116)⟩,⟨(R u93 Z644 93),Z2401,(R Z4722 u124 124),(R u93 Z644 93)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5034 u45 45) u124 124),(R u92 (R u84 Z998 84) 92)⟩⟩,⟨⟨(R u1 Z36 1),(R (R u93 Z1497 93) u125 125),Z3713,(R (R (R Z5816 u63 63) u107 107) u124 124)⟩,⟨(R u71 Z362 71),(R Z1974 u118 118),(R Z4274 u106 106),Z7418⟩,⟨Z704,(R u121 Z2535 121),(R Z4786 u76 76),Z704⟩,⟨Z1105,(R u121 Z3059 121),(R (R Z5269 u45 45) u106 106),Z1105⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u93 Z1582 93),Z3858,(R u61 Z6111 61)⟩,⟨Z444,(R (R Z2055 u36 36) u48 48),(R Z4430 u106 106),Z444⟩,⟨(R u112 Z788 112),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z4860 u45 45) u76 76) u106 106),(R u112 Z788 112)⟩,⟨(R u71 Z1174 71),Z3319,(R Z5363 u106 106),(R u71 Z1174 71)⟩⟩,⟨⟨Z267,(R u65 Z1692 65),(R Z3998 u76 76),Z6811⟩,⟨(R Z540 u76 76),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z4587 u63 63) u106 106),(R Z540 u76 76)⟩,⟨Z897,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4936 u63 63),Z897⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3437,(R (R Z5417 u63 63) u124 124),(R u121 (R u93 Z1274 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1393,Z3619,(R (R Z5752 u63 63) u124 124)⟩,⟨(R u71 Z327 71),(R u117 Z1903 117),Z4203,(R (R Z7200 u52 52) u116 116)⟩,⟨(R (R Z677 u30 30) u46 46),(R u112 Z2430 112),(R Z4738 u76 76),(R (R Z677 u30 30) u46 46)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5198 u106 106),(R u92 (R u84 Z1013 84) 92)⟩⟩,⟨⟨(R u65 Z62 65),(R u126 (R u93 Z1533 93) 126),Z3724,(R (R Z5835 u45 45) u124 124)⟩,⟨(R u71 Z370 71),(R u7 Z1986 7),(R Z4281 u45 45),Z7624⟩,⟨(R u7 Z723 7),(R u121 Z2548 121),(R Z4793 u76 76),(R u7 Z723 7)⟩,⟨(R Z1128 u118 118),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z5286 u45 45),(R Z1128 u118 118)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u93 Z1590 93),Z3862,(R (R u61 (R Z6683 u52 52) 61) u116 116)⟩,⟨Z455,(R u100 Z2068 100),(R Z4467 u63 63),Z455⟩,⟨(R u112 Z804 112),(R Z2660 u116 116),(R (R Z4877 u45 45) u76 76),(R u112 Z804 112)⟩,⟨Z1197,Z3337,(R (R Z5373 u106 106) u107 107),Z1197⟩⟩,⟨⟨Z289,Z1717,(R (R Z4042 u76 76) u124 124),(R (R Z6915 u52 52) u116 116)⟩,⟨Z547,Z2332,(R Z4610 u107 107),Z547⟩,⟨(R u84 Z905 84),(R u117 Z2852 117),(R Z4951 u63 63),(R u84 Z905 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3454,(R Z5482 u45 45),(R u121 (R u93 Z1280 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u92 (R Z1443 u76 76) 92) u124 124),Z3649,(R (R Z5765 u45 45) u106 106)⟩,⟨(R u71 Z331 71),Z1919,(R Z4223 u45 45),(R (R Z7270 u52 52) u116 116)⟩,⟨Z683,Z2441,(R (R Z4750 u63 63) u76 76),Z683⟩,⟨(R u117 (R u93 Z1058 93) 117),(R u121 Z2956 121),(R Z5207 u63 63),(R u117 (R u93 Z1058 93) 117)⟩⟩,⟨⟨(R u65 Z69 65),(R u126 Z1542 126),Z3763,(R (R Z5862 u63 63) u124 124)⟩,⟨(R u65 Z421 65),(R u71 Z2012 71),(R Z4306 u124 124),(R u65 Z421 65)⟩,⟨(R u71 Z745 71),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z4827 u76 76),(R u71 Z745 71)⟩,⟨(R u7 Z1149 7),Z3256,(R Z5302 u63 63),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1598,Z3868,(R (R Z6746 u52 52) u116 116)⟩,⟨Z483,(R u112 (R u100 Z2074 100) 112),(R Z4546 u124 124),Z483⟩,⟨(R u65 Z849 65),(R Z2664 u116 116),(R (R Z4893 u63 63) u76 76),(R u65 Z849 65)⟩,⟨(R u84 Z1219 84),Z3359,(R Z5391 u45 45),(R u84 Z1219 84)⟩⟩,⟨⟨Z294,(R Z1763 u106 106),Z4062,Z7039⟩,⟨(R (R Z569 u28 28) u44 44),(R Z2345 u125 125),(R Z4627 u45 45),(R (R Z569 u28 28) u44 44)⟩,⟨Z932,(R u117 Z2863 117),Z4985,Z932⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3505,(R (R Z5608 u106 106) u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1339 u122 122),Z3564,(R (R Z5630 u45 45) u124 124)⟩,⟨(R u7 Z317 7),(R u100 Z1794 100),(R Z4086 u107 107),(R (R Z7080 u52 52) u116 116)⟩,⟨(R u93 Z631 93),(R u126 (R u112 Z2388 112) 126),(R Z4686 u124 124),(R u93 Z631 93)⟩,⟨(R u84 Z950 84),Z2876,(R Z5018 u106 106),(R u84 Z950 84)⟩⟩,⟨⟨(R u65 Z31 65),(R u93 Z1490 93),Z3708,(R (R Z5778 u63 63) u106 106)⟩,⟨(R u7 Z341 7),Z1951,Z4262,Z7325⟩,⟨Z701,(R u112 (R u108 Z2491 108) 112),(R Z4781 u76 76),Z701⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5258 u106 106),(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1558,Z3829,(R u61 Z6031 61)⟩,⟨(R u65 Z431 65),(R u71 Z2023 71),(R Z4334 u107 107),(R u65 Z431 65)⟩,⟨Z764,(R (R Z2611 u118 118) u122 122),(R Z4856 u76 76),Z764⟩,⟨(R u71 Z1169 71),(R (R Z3261 u125 125) u128 128),(R Z5344 u45 45),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u92 Z1643 92),(R Z3967 u124 124),Z6757⟩,⟨(R (R Z492 u76 76) u106 106),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R Z4579 u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R Z885 u20 20),(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4929 u45 45),(R Z885 u20 20)⟩,⟨(R u84 Z1226 84),Z3388,(R Z5406 u124 124),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u92 Z1373 92),Z3572,(R Z5714 u106 106)⟩,⟨(R u71 Z322 71),(R u108 (R u100 Z1855 100) 108),(R Z4114 u124 124),(R (R Z7170 u52 52) u116 116)⟩,⟨Z647,(R (R Z2423 u45 45) u48 48),(R (R Z4730 u63 63) u124 124),Z647⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z2904 u52 52) u54 54) u64 64),Z5044,(R u92 (R u84 Z1004 84) 92)⟩⟩,⟨⟨(R u1 Z37 1),(R (R u93 Z1498 93) u125 125),Z3715,(R Z5825 u45 45)⟩,⟨(R u71 Z363 71),(R Z1975 u118 118),(R Z4275 u106 106),Z7420⟩,⟨(R u7 Z713 7),(R u121 (R u117 Z2538 117) 121),(R Z4788 u76 76),(R u7 Z713 7)⟩,⟨(R Z1124 u118 118),(R (R Z3069 u107 107) u124 124),(R Z5271 u106 106),(R Z1124 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u93 Z1583 93),Z3859,(R (R u61 (R Z6163 u52 52) 61) u116 116)⟩,⟨Z452,(R (R Z2056 u36 36) u48 48),(R Z4439 u45 45),Z452⟩,⟨(R u112 Z794 112),Z2655,(R (R Z4862 u76 76) u106 106),(R u112 Z794 112)⟩,⟨(R u71 Z1175 71),Z3326,(R Z5365 u45 45),(R u71 Z1175 71)⟩⟩,⟨⟨Z268,(R u65 Z1700 65),(R (R Z4010 u76 76) u106 106),Z6813⟩,⟨(R (R Z541 u76 76) u107 107),Z2207,(R (R Z4590 u45 45) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z901 84),(R (R u117 Z2771 117) u125 125),Z4941,(R u84 Z901 84)⟩,⟨(R u121 Z1276 121),Z3439,(R Z5433 u106 106),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 (R u84 Z1422 84) 92),Z3620,(R (R (R Z5753 u45 45) u106 106) u107 107)⟩,⟨(R u71 Z328 71),(R u117 Z1905 117),Z4211,Z7208⟩,⟨(R (R Z678 u30 30) u46 46),(R u112 Z2431 112),(R Z4740 u76 76),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2928 u118 118) u128 128),(R Z5200 u45 45),(R (R u84 Z1019 84) u116 116)⟩⟩,⟨⟨(R u65 Z66 65),(R u126 (R u93 Z1535 93) 126),Z3750,(R (R (R Z5837 u45 45) u63 63) u124 124)⟩,⟨(R u1 Z398 1),(R u7 Z1987 7),(R Z4283 u45 45),(R u1 Z398 1)⟩,⟨(R u71 Z733 71),(R u121 (R u117 Z2550 117) 121),(R Z4796 u76 76),(R u71 Z733 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5287 u45 45),(R u7 Z1135 7)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u93 Z1592 93),Z3863,Z6733⟩,⟨Z456,(R u112 Z2070 112),(R Z4515 u106 106),Z456⟩,⟨(R Z805 u76 76),(R Z2661 u116 116),(R (R (R Z4881 u45 45) u76 76) u124 124),(R Z805 u76 76)⟩,⟨(R u84 Z1209 84),Z3351,(R (R Z5374 u45 45) u106 106),(R u84 Z1209 84)⟩⟩,⟨⟨Z290,Z1729,(R (R Z4046 u63 63) u76 76),Z6964⟩,⟨Z548,Z2336,(R (R Z4614 u107 107) u124 124),Z548⟩,⟨(R u84 Z906 84),(R u117 Z2853 117),(R Z4958 u45 45),(R u84 Z906 84)⟩,⟨Z1288,Z3489,(R (R Z5508 u63 63) u124 124),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1475 93),Z3672,(R (R (R Z5766 u45 45) u106 106) u124 124)⟩,⟨(R u71 Z332 71),Z1924,Z4231,Z7273⟩,⟨Z687,Z2443,(R Z4768 u76 76),Z687⟩,⟨(R u117 Z1062 117),(R u121 Z2957 121),(R Z5212 u106 106),(R u117 Z1062 117)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1544 126),Z3776,(R u61 Z5963 61)⟩,⟨(R u65 Z422 65),(R u71 Z2013 71),(R Z4310 u63 63),(R u65 Z422 65)⟩,⟨(R u71 Z746 71),(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R Z4828 u76 76) u106 106),(R u71 Z746 71)⟩,⟨(R u71 Z1158 71),Z3257,(R (R Z5312 u63 63) u124 124),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1604,Z3875,Z6751⟩,⟨(R Z487 u76 76),(R u121 Z2126 121),(R (R Z4554 u106 106) u107 107),(R Z487 u76 76)⟩,⟨Z859,(R u117 Z2757 117),(R (R (R Z4903 u63 63) u76 76) u124 124),Z859⟩,⟨(R u84 Z1220 84),Z3373,(R Z5394 u45 45),(R u84 Z1220 84)⟩⟩,⟨⟨Z295,Z1779,Z4064,Z7042⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2346 u125 125),(R Z4639 u45 45),(R (R Z571 u28 28) u44 44)⟩,⟨Z935,(R u117 Z2864 117),(R Z5002 u106 106),Z935⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3524,(R (R Z5609 u45 45) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1341,Z3566,(R Z5642 u63 63)⟩,⟨(R u71 Z319 71),(R Z1817 u107 107),(R Z4091 u45 45),Z7100⟩,⟨(R u93 Z635 93),(R u126 (R u112 Z2390 112) 126),(R Z4691 u63 63),(R u93 Z635 93)⟩,⟨(R u84 Z952 84),Z2878,(R (R Z5020 u63 63) u106 106),(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z32 65),(R (R u93 Z1495 93) u125 125),Z3710,(R (R Z5787 u63 63) u106 106)⟩,⟨(R u7 Z343 7),Z1957,Z4263,Z7329⟩,⟨Z702,(R u112 (R u108 Z2498 108) 112),(R (R Z4782 u76 76) u124 124),Z702⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z3055 121),(R Z5260 u45 45),(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1559,Z3830,(R u61 Z6035 61)⟩,⟨Z436,Z2030,(R Z4362 u124 124),Z436⟩,⟨Z770,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4857 u76 76) u124 124),Z770⟩,⟨(R u71 Z1171 71),Z3317,Z5346,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1656 u128 128),(R Z3974 u76 76),(R (R Z6762 u52 52) u116 116)⟩,⟨Z497,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R Z4582 u106 106) u124 124),Z497⟩,⟨(R u84 Z892 84),(R (R (R u117 Z2767 117) u118 118) u125 125),Z4931,(R u84 Z892 84)⟩,⟨Z1232,Z3390,(R Z5407 u63 63),Z1232⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u92 Z1374 92),Z3613,(R (R Z5716 u63 63) u106 106)⟩,⟨(R u71 Z324 71),(R (R u100 Z1867 100) u116 116),(R Z4118 u63 63),Z7181⟩,⟨Z652,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R Z4731 u63 63) u124 124),Z652⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2914,(R Z5046 u63 63),(R u92 (R u84 Z1007 84) 92)⟩⟩,⟨⟨(R u1 Z38 1),(R (R u93 Z1499 93) u125 125),Z3716,(R (R Z5826 u45 45) u124 124)⟩,⟨(R u71 Z364 71),(R Z1976 u118 118),(R Z4276 u106 106),Z7613⟩,⟨(R u7 Z716 7),(R u121 (R u117 Z2544 117) 121),(R (R Z4789 u76 76) u106 106),(R u7 Z716 7)⟩,⟨(R Z1126 u118 118),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z5276 u63 63) u106 106),(R Z1126 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1588,Z3860,(R u61 Z6183 61)⟩,⟨Z453,(R u112 (R u100 Z2061 100) 112),Z4447,Z453⟩,⟨(R u112 Z799 112),Z2658,(R (R Z4865 u76 76) u106 106),(R u112 Z799 112)⟩,⟨Z1182,Z3333,Z5370,Z1182⟩⟩,⟨⟨Z286,(R u65 Z1701 65),(R Z4026 u76 76),Z6815⟩,⟨(R (R Z544 u76 76) u107 107),(R (R (R Z2212 u41 41) u44 44) u59 59),(R Z4598 u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z903 84),Z2825,(R Z4944 u45 45),(R u84 Z903 84)⟩,⟨(R u121 Z1277 121),Z3441,(R (R Z5465 u45 45) u106 106),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 (R u84 Z1425 84) 92),Z3642,(R (R (R Z5760 u63 63) u106 106) u107 107)⟩,⟨(R u71 Z329 71),(R u117 Z1911 117),(R Z4215 u106 106),(R (R Z7213 u52 52) u116 116)⟩,⟨Z679,(R u112 Z2435 112),(R Z4748 u76 76),Z679⟩,⟨Z1023,(R (R (R Z2930 u116 116) u118 118) u128 128),Z5202,Z1023⟩⟩,⟨⟨(R u65 Z67 65),(R u126 (R u93 Z1536 93) 126),Z3753,(R Z5860 u124 124)⟩,⟨(R u65 Z415 65),(R u7 Z1995 7),Z4291,(R u65 Z415 65)⟩,⟨(R u71 Z740 71),(R u121 (R u117 Z2551 117) 121),(R (R Z4797 u76 76) u124 124),(R u71 Z740 71)⟩,⟨(R u7 Z1141 7),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z5289 u45 45),(R u7 Z1141 7)⟩⟩,⟨⟨Z194,(R u93 Z1594 93),Z3864,Z6735⟩,⟨Z459,Z2072,(R Z4523 u45 45),Z459⟩,⟨(R u1 Z814 1),(R Z2662 u116 116),(R (R (R Z4882 u45 45) u63 63) u76 76),(R u1 Z814 1)⟩,⟨Z1210,Z3352,(R Z5379 u106 106),Z1210⟩⟩,⟨⟨Z292,(R u100 Z1750 100),Z4055,Z6968⟩,⟨Z551,(R Z2342 u125 125),(R (R Z4618 u63 63) u107 107),Z551⟩,⟨Z909,Z2856,(R Z4981 u106 106),Z909⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z3498,(R Z5598 u106 106),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u93 Z1479 93),Z3691,(R (R (R Z5767 u45 45) u63 63) u106 106)⟩,⟨(R u71 Z333 71),Z1937,(R Z4246 u124 124),Z7275⟩,⟨Z689,(R u112 Z2484 112),(R Z4773 u76 76),Z689⟩,⟨(R u117 (R u93 Z1064 93) 117),(R u121 Z2961 121),(R Z5214 u45 45),(R u117 (R u93 Z1064 93) 117)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1545 126),Z3782,(R u61 Z5971 61)⟩,⟨(R u65 Z424 65),(R u71 Z2018 71),(R Z4311 u63 63),(R u65 Z424 65)⟩,⟨(R u71 Z748 71),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z4830 u45 45) u76 76),(R u71 Z748 71)⟩,⟨(R u71 Z1163 71),(R (R Z3258 u125 125) u128 128),(R Z5317 u106 106),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3881,Z6752⟩,⟨(R (R Z488 u76 76) u106 106),(R u121 Z2128 121),(R (R Z4559 u45 45) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z864,(R u117 Z2758 117),Z4921,Z864⟩,⟨(R u84 Z1221 84),Z3382,(R (R Z5395 u45 45) u124 124),(R u84 Z1221 84)⟩⟩,⟨⟨Z296,Z1782,Z4070,Z7046⟩,⟨(R (R Z572 u28 28) u44 44),(R u126 (R u112 Z2377 112) 126),(R (R Z4643 u45 45) u124 124),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z938 u20 20),(R u117 Z2865 117),(R Z5011 u63 63),(R Z938 u20 20)⟩,⟨(R u92 Z1317 92),Z3528,(R Z5611 u106 106),(R u92 Z1317 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z1358,Z3569,(R (R Z5652 u63 63) u124 124)⟩,⟨(R u71 Z320 71),(R u108 (R u100 Z1849 100) 108),Z4099,Z7104⟩,⟨(R u93 Z641 93),(R u126 Z2394 126),(R Z4702 u124 124),(R u93 Z641 93)⟩,⟨Z969,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5030 u45 45),Z969⟩⟩,⟨⟨(R u65 Z34 65),(R (R u93 Z1496 93) u125 125),Z3712,(R (R (R Z5788 u63 63) u106 106) u124 124)⟩,⟨(R u71 Z361 71),(R Z1971 u118 118),Z4271,Z7416⟩,⟨Z703,(R (R u112 Z2504 112) u128 128),(R (R Z4783 u63 63) u76 76),Z703⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z3057 121),(R Z5267 u63 63),(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u93 Z1581 93),Z3854,(R (R u61 (R Z6095 u52 52) 61) u116 116)⟩,⟨Z440,(R (R Z2052 u36 36) u48 48),(R Z4366 u63 63),Z440⟩,⟨Z775,Z2632,(R (R Z4858 u63 63) u76 76),Z775⟩,⟨(R u71 Z1172 71),Z3318,(R Z5351 u63 63),(R u71 Z1172 71)⟩⟩,⟨⟨Z247,(R u1 Z1663 1),(R Z3986 u76 76),Z6780⟩,⟨Z503,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z4586 u63 63) u106 106),Z503⟩,⟨(R u84 Z894 84),(R (R (R u117 Z2769 117) u118 118) u125 125),Z4934,(R u84 Z894 84)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z3433,(R Z5416 u63 63),(R u121 (R u93 Z1268 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u92 Z1377 92),Z3616,(R (R Z5730 u45 45) u124 124)⟩,⟨(R u71 Z325 71),(R u117 Z1900 117),Z4191,Z7195⟩,⟨Z663,(R u112 Z2429 112),(R Z4734 u76 76),Z663⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z5056 u63 63) u124 124),(R u92 (R u84 Z1010 84) 92)⟩⟩,⟨⟨(R u1 Z39 1),(R u126 (R u93 Z1530 93) 126),Z3718,(R (R Z5827 u45 45) u63 63)⟩,⟨(R u71 Z368 71),(R u7 Z1984 7),(R Z4278 u107 107),Z7615⟩,⟨(R u7 Z720 7),(R u121 Z2547 121),(R (R Z4791 u45 45) u76 76),(R u7 Z720 7)⟩,⟨(R Z1127 u118 118),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z5279 u107 107),(R Z1127 u118 118)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1589,Z3861,(R u61 Z6207 61)⟩,⟨Z454,(R u112 (R u100 Z2067 100) 112),(R Z4462 u124 124),Z454⟩,⟨(R u112 Z800 112),Z2659,(R (R (R Z4867 u63 63) u76 76) u106 106),(R u112 Z800 112)⟩,⟨Z1191,Z3335,(R Z5372 u63 63),Z1191⟩⟩,⟨⟨Z287,Z1712,(R Z4027 u76 76),Z6910⟩,⟨(R Z545 u107 107),(R (R (R Z2213 u41 41) u44 44) u59 59),(R Z4602 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z904 84),Z2832,Z4949,(R u84 Z904 84)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3452,(R (R Z5472 u63 63) u106 106),(R u121 (R u93 Z1279 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 (R u84 Z1431 84) 92),Z3645,(R (R Z5762 u45 45) u106 106)⟩,⟨(R u71 Z330 71),(R u117 Z1914 117),(R Z4218 u107 107),(R (R Z7225 u52 52) u116 116)⟩,⟨Z680,(R u112 Z2437 112),(R (R Z4749 u76 76) u124 124),Z680⟩,⟨(R (R Z1049 u29 29) u53 53),(R u121 Z2955 121),Z5205,(R (R Z1049 u29 29) u53 53)⟩⟩,⟨⟨(R u65 Z68 65),(R u126 Z1541 126),Z3756,(R Z5861 u63 63)⟩,⟨(R u65 Z418 65),(R u71 Z2007 71),Z4303,(R u65 Z418 65)⟩,⟨(R u71 Z742 71),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z4798 u63 63) u76 76),(R u71 Z742 71)⟩,⟨(R u7 Z1146 7),Z3255,(R (R Z5290 u45 45) u124 124),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u93 Z1595 93),Z3866,Z6737⟩,⟨Z472,(R u112 (R u100 Z2073 100) 112),Z4531,Z472⟩,⟨(R u1 Z823 1),(R Z2663 u116 116),(R Z4891 u76 76),(R u1 Z823 1)⟩,⟨(R u84 Z1213 84),Z3353,(R (R Z5381 u63 63) u106 106),(R u84 Z1213 84)⟩⟩,⟨⟨Z293,Z1757,Z4058,(R (R Z6980 u52 52) u116 116)⟩,⟨Z557,(R Z2344 u125 125),(R Z4625 u45 45),Z557⟩,⟨Z917,(R u117 Z2862 117),(R Z4983 u45 45),Z917⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z3501,(R Z5600 u45 45),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1485 93),Z3696,(R Z5776 u106 106)⟩,⟨(R u7 Z335 7),(R (R Z1948 u46 46) u54 54),(R Z4251 u63 63),(R (R Z7285 u52 52) u116 116)⟩,⟨Z692,(R u112 (R u108 Z2485 108) 112),(R (R Z4774 u76 76) u106 106),Z692⟩,⟨(R u117 (R u93 Z1067 93) 117),(R u121 Z2962 121),Z5216,(R u117 (R u93 Z1067 93) 117)⟩⟩,⟨⟨Z88,(R u126 Z1546 126),Z3783,(R u61 Z6003 61)⟩,⟨(R u65 Z428 65),(R u71 Z2019 71),(R Z4312 u63 63),(R u65 Z428 65)⟩,⟨(R u71 Z751 71),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4832 u76 76),(R u71 Z751 71)⟩,⟨(R u71 Z1165 71),(R (R Z3259 u125 125) u128 128),(R Z5319 u45 45),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3935 u106 106),Z6753⟩,⟨(R (R Z489 u76 76) u106 106),(R (R Z2131 u106 106) u107 107),(R Z4566 u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z869,(R u117 Z2761 117),Z4922,Z869⟩,⟨Z1222,Z3384,(R (R Z5396 u45 45) u63 63),Z1222⟩⟩,⟨⟨Z297,(R Z1787 u36 36),Z4079,Z7069⟩,⟨(R Z621 u45 45),(R u126 Z2382 126),(R (R Z4646 u45 45) u63 63),(R Z621 u45 45)⟩,⟨(R Z940 u20 20),(R u117 Z2866 117),(R (R Z5013 u45 45) u106 106),(R Z940 u20 20)⟩,⟨(R u92 Z1326 92),Z3530,(R Z5626 u45 45),(R u92 Z1326 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11780 ok11780)
